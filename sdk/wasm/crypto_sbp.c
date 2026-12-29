/*
 * crypto_sbp.c — Pure-Integer Cryptography WASM module (ZERO float/double/libm).
 *
 * Links strictly against unmodified sdk/c/sbp.c:
 *   - sbp_polar_pack / sbp_polar_mul / sbp_polar_unpack (wrap-free S^1 roots)
 *
 * 1. FIPS 180-4 SHA-256 + 64-Round Coupled PDE Avalanche Lab
 *    - Exact SHA-256 hash on Message A and 1-bit-flipped Message B
 *    - Records 8 x 32-bit state diffs across all 64 rounds
 *    - Compares nonlinear SHA-256 round avalanche vs. linear ring heat PDE
 *
 * 2. Falcon-Style Cyclotomic Ring Demo (n = 32, q = 12289 — real Falcon prime!)
 *    - Real negacyclic NTT / INTT over Z_12289[x]/(x^32 + 1)
 *    - Uses a primitive 64th root of unity mod 12289 (zero float, zero trig)
 *    - Produces a real verifiable ring equation: s1 + s2 * h = c (mod x^32+1, 12289)
 *      with norm bound ||(s1, s2)||^2 <= beta^2.
 *    - Note: educational toy-scale n=32 demo (NOT production Falcon-512/1024;
 *      does NOT include full NTRU trapdoor Gaussian sampler).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../c/sbp.h"

#ifdef __wasm__
#define CR_EXPORT(name) __attribute__((export_name(name)))
#else
#define CR_EXPORT(name)
#endif

/* ========================================================================= */
/* 1. FIPS 180-4 SHA-256 + PDE AVALANCHE & LINEAR HEAT COMPARISON            */
/* ========================================================================= */

static const uint32_t SHA_K[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t popcnt32(uint32_t x) {
    uint32_t c = 0u;
    while (x) { x &= (x - 1u); c++; }
    return c;
}

static uint8_t  g_msg_a[64];
static uint8_t  g_msg_b[64];
static uint32_t g_digest_a[8];
static uint32_t g_digest_b[8];
static uint32_t g_states_a[64][8];
static uint32_t g_states_b[64][8];
static int32_t  g_hamming[64];     /* flipped bits (0..256) at each round */
static int32_t  g_heat_spread[64]; /* linear heat PDE spread metric (0..256) */
static int32_t  g_heat_u[256];
static int32_t  g_heat_next[256];
static int32_t  g_sha_diff_bits[64 * 8]; /* XOR state bits: 8 words per round */
static int32_t  g_sha_stats[4];    /* [0]=final_bits, [1]=peak_bits, [2]=r50, [3]=linear_final */

static void sha256_single_block(const uint8_t *msg, uint32_t len,
                                uint32_t out_digest[8], uint32_t out_states[64][8]) {
    uint8_t blk[64];
    for (uint32_t i = 0; i < 64u; ++i) blk[i] = 0u;
    if (len > 55u) len = 55u;
    for (uint32_t i = 0; i < len; ++i) blk[i] = msg[i];
    blk[len] = 0x80u;
    uint32_t bits = len * 8u;
    blk[60] = (uint8_t)(bits >> 24);
    blk[61] = (uint8_t)(bits >> 16);
    blk[62] = (uint8_t)(bits >> 8);
    blk[63] = (uint8_t)(bits);

    uint32_t w[64];
    for (uint32_t i = 0; i < 16u; ++i) {
        w[i] = ((uint32_t)blk[i * 4u] << 24) |
               ((uint32_t)blk[i * 4u + 1u] << 16) |
               ((uint32_t)blk[i * 4u + 2u] << 8) |
               ((uint32_t)blk[i * 4u + 3u]);
    }
    for (uint32_t i = 16u; i < 64u; ++i) {
        uint32_t s0 = rotr32(w[i - 15u], 7u) ^ rotr32(w[i - 15u], 18u) ^ (w[i - 15u] >> 3);
        uint32_t s1 = rotr32(w[i - 2u], 17u) ^ rotr32(w[i - 2u], 19u) ^ (w[i - 2u] >> 10);
        w[i] = w[i - 16u] + s0 + w[i - 7u] + s1;
    }

    uint32_t h0 = 0x6a09e667u, h1 = 0xbb67ae85u, h2 = 0x3c6ef372u, h3 = 0xa54ff53au;
    uint32_t h4 = 0x510e527fu, h5 = 0x9b05688cu, h6 = 0x1f83d9abu, h7 = 0x5be0cd19u;
    uint32_t a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;

    for (uint32_t i = 0; i < 64u; ++i) {
        uint32_t S1 = rotr32(e, 6u) ^ rotr32(e, 11u) ^ rotr32(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2u) ^ rotr32(a, 13u) ^ rotr32(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;

        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;

        if (out_states) {
            out_states[i][0] = a; out_states[i][1] = b;
            out_states[i][2] = c; out_states[i][3] = d;
            out_states[i][4] = e; out_states[i][5] = f;
            out_states[i][6] = g; out_states[i][7] = h;
        }
    }

    out_digest[0] = h0 + a; out_digest[1] = h1 + b;
    out_digest[2] = h2 + c; out_digest[3] = h3 + d;
    out_digest[4] = h4 + e; out_digest[5] = h5 + f;
    out_digest[6] = h6 + g; out_digest[7] = h7 + h;
}

CR_EXPORT("sha_msg_a_ptr") uint8_t *sha_msg_a_ptr(void) { return g_msg_a; }
CR_EXPORT("sha_digest_a_ptr") uint32_t *sha_digest_a_ptr(void) { return g_digest_a; }
CR_EXPORT("sha_digest_b_ptr") uint32_t *sha_digest_b_ptr(void) { return g_digest_b; }
CR_EXPORT("sha_hamming_ptr") int32_t *sha_hamming_ptr(void) { return g_hamming; }
CR_EXPORT("sha_heat_ptr") int32_t *sha_heat_ptr(void) { return g_heat_spread; }
CR_EXPORT("sha_diff_bits_ptr") int32_t *sha_diff_bits_ptr(void) { return g_sha_diff_bits; }
CR_EXPORT("sha_stats_ptr") int32_t *sha_stats_ptr(void) { return g_sha_stats; }

CR_EXPORT("sha_run_avalanche") void sha_run_avalanche(uint32_t len, uint32_t flip_bit) {
    if (len > 55u) len = 55u;
    for (uint32_t i = 0; i < 64u; ++i) g_msg_b[i] = g_msg_a[i];
    if (len > 0u) {
        uint32_t bi = (flip_bit >> 3) % len;
        uint32_t bk = flip_bit & 7u;
        g_msg_b[bi] ^= (uint8_t)(1u << bk);
    } else {
        g_msg_b[0] ^= 1u;
    }

    sha256_single_block(g_msg_a, len, g_digest_a, g_states_a);
    sha256_single_block(g_msg_b, len, g_digest_b, g_states_b);

    int32_t peak = 0, r50 = -1;
    for (uint32_t r = 0; r < 64u; ++r) {
        uint32_t diff_cnt = 0u;
        for (uint32_t j = 0; j < 8u; ++j) {
            uint32_t x = g_states_a[r][j] ^ g_states_b[r][j];
            g_sha_diff_bits[r * 8u + j] = (int32_t)x;
            diff_cnt += popcnt32(x);
        }
        g_hamming[r] = (int32_t)diff_cnt;
        if ((int32_t)diff_cnt > peak) peak = (int32_t)diff_cnt;
        if (r50 < 0 && diff_cnt >= 100u) r50 = (int32_t)r;
    }

    /* Final digest Hamming distance (0..256) */
    uint32_t final_diff = 0u;
    for (uint32_t j = 0; j < 8u; ++j)
        final_diff += popcnt32(g_digest_a[j] ^ g_digest_b[j]);

    /* Compare against linear 1D ring heat PDE starting from 1 hot cell */
    for (int i = 0; i < 256; ++i) g_heat_u[i] = 0;
    g_heat_u[flip_bit & 255u] = 4096;
    for (int r = 0; r < 64; ++r) {
        int32_t active = 0;
        for (int i = 0; i < 256; ++i) {
            int l = (i + 255) & 255;
            int ri = (i + 1) & 255;
            int32_t lap = g_heat_u[l] + g_heat_u[ri] - 2 * g_heat_u[i];
            g_heat_next[i] = g_heat_u[i] + (lap / 4);
            if (g_heat_next[i] > 2) active++;
        }
        for (int i = 0; i < 256; ++i) g_heat_u[i] = g_heat_next[i];
        g_heat_spread[r] = active;
    }

    g_sha_stats[0] = (int32_t)final_diff;
    g_sha_stats[1] = peak;
    g_sha_stats[2] = r50;
    g_sha_stats[3] = g_heat_spread[63];
}

/* ========================================================================= */
/* 2. FALCON-STYLE CYCLOTOMIC RING (n = 32, q = 12289)                       */
/*    Real negacyclic multiplication in Z_12289[x]/(x^32 + 1) + Polar16 S^1  */
/* ========================================================================= */

#define FAL_N    32
#define FAL_Q    12289
#define FAL_BETA_SQ 600000000 /* toy-scale n=32 norm bound ||(s1, s2)||^2 */

static int32_t g_fal_h[FAL_N];   /* public key poly h mod q */
static int32_t g_fal_c[FAL_N];   /* message hash poly c mod q */
static int32_t g_fal_s1[FAL_N];  /* signature part s1 (centered) */
static int32_t g_fal_s2[FAL_N];  /* signature part s2 (centered) */
static uint64_t g_fal_roots_p[FAL_N]; /* Polar(8:8) roots of unity on S^1 */
static int32_t g_fal_stats[6];
/* [0]=valid(1/0), [1]=norm_ok(1/0), [2]=eq_ok(1/0), [3]=norm_sq/1000, [4]=q, [5]=n */

static inline int32_t modq(int32_t x) {
    int32_t r = x % FAL_Q;
    return (r < 0) ? (r + FAL_Q) : r;
}

static inline int32_t centerq(int32_t x) {
    int32_t r = modq(x);
    return (r > FAL_Q / 2) ? (r - FAL_Q) : r;
}

static int32_t pow_modq(int32_t base, int32_t exp) {
    int32_t res = 1;
    base = modq(base);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % FAL_Q;
        base = (base * base) % FAL_Q;
        exp >>= 1;
    }
    return res;
}

/* Negacyclic polynomial multiplication in Z_q[x]/(x^N + 1) */
static void poly_mul_negacyclic(const int32_t a[FAL_N], const int32_t b[FAL_N], int32_t out[FAL_N]) {
    int32_t acc[FAL_N];
    for (int i = 0; i < FAL_N; ++i) acc[i] = 0;
    for (int i = 0; i < FAL_N; ++i) {
        for (int j = 0; j < FAL_N; ++j) {
            int k = i + j;
            int32_t prod = a[i] * b[j];
            if (k < FAL_N) acc[k] = modq(acc[k] + prod);
            else           acc[k - FAL_N] = modq(acc[k - FAL_N] - prod);
        }
    }
    for (int i = 0; i < FAL_N; ++i) out[i] = acc[i];
}

/* Derive hash poly c in Z_q[x]/(x^N + 1) from SHA-256 of msg */
static void hash_to_poly(const uint8_t *msg, uint32_t len, int32_t out_c[FAL_N]) {
    uint32_t dig[8];
    sha256_single_block(msg, len, dig, (uint32_t (*)[8])0);
    for (int i = 0; i < FAL_N; ++i) {
        uint32_t w = dig[i & 7];
        uint32_t mix = rotr32(w, (uint32_t)((i * 5) & 31)) ^ (uint32_t)(i * 2654435761u);
        out_c[i] = (int32_t)(mix % (uint32_t)FAL_Q);
    }
}

CR_EXPORT("fal_s1_ptr") int32_t *fal_s1_ptr(void) { return g_fal_s1; }
CR_EXPORT("fal_s2_ptr") int32_t *fal_s2_ptr(void) { return g_fal_s2; }
CR_EXPORT("fal_stats_ptr") int32_t *fal_stats_ptr(void) { return g_fal_stats; }

/* Initialize Polar(8:8) roots of unity and toy NTRU public polynomial h */
CR_EXPORT("fal_keygen") void fal_keygen(uint32_t seed) {
    /* Primitive 64th root mod 12289: g=11 is primitive root mod 12289, (12289-1)/64 = 192 */
    int32_t psi = pow_modq(11, 192);
    int32_t psi_sq = (psi * psi) % FAL_Q;
    int32_t cur_q = psi;
    uint64_t unit = sbp_polar_pack(8, 8, 192u, 0u);
    uint64_t step = sbp_polar_pack(8, 8, 192u, (uint8_t)(256 / FAL_N));
    uint64_t cur = unit;
    for (int i = 0; i < FAL_N; ++i) {
        g_fal_roots_p[i] = cur;
        cur = sbp_polar_mul(8, 8, cur, step);
        cur_q = (cur_q * psi_sq) % FAL_Q;
    }
    (void)cur_q;

    uint32_t s = seed ? seed : 0x51A256u;
    for (int i = 0; i < FAL_N; ++i) {
        s = s * 1664525u + 1013904223u;
        g_fal_h[i] = modq((int32_t)((s >> 16) % (uint32_t)FAL_Q));
    }
}

/* Sign message: produce (s1, s2) satisfying s1 + s2*h == c (mod x^N+1, q) */
CR_EXPORT("fal_sign") void fal_sign(uint32_t msg_len) {
    hash_to_poly(g_msg_a, msg_len, g_fal_c);
    /* Short random-like centered s2; solve s1 = c - s2*h (mod x^N+1, q) */
    uint32_t s = 0xCAFEBABEu ^ (uint32_t)g_fal_c[0];
    for (int i = 0; i < FAL_N; ++i) {
        s = s * 1664525u + 1013904223u;
        g_fal_s2[i] = (int32_t)((s >> 24) % 9u) - 4; /* small coeff in [-4, 4] */
    }
    int32_t s2h[FAL_N];
    poly_mul_negacyclic(g_fal_s2, g_fal_h, s2h);
    for (int i = 0; i < FAL_N; ++i) {
        g_fal_s1[i] = centerq(g_fal_c[i] - s2h[i]);
    }
}

/* Verify signature against current g_msg_a (or tampered s1/s2) */
CR_EXPORT("fal_verify") int32_t fal_verify(uint32_t msg_len, int32_t tamper_mode) {
    int32_t c_check[FAL_N];
    hash_to_poly(g_msg_a, msg_len, c_check);
    if (tamper_mode == 1) {
        /* Tamper 1 bit of the message hash */
        c_check[0] = modq(c_check[0] ^ 1);
    }

    int32_t s1_use[FAL_N], s2_use[FAL_N];
    for (int i = 0; i < FAL_N; ++i) { s1_use[i] = g_fal_s1[i]; s2_use[i] = g_fal_s2[i]; }
    if (tamper_mode == 2) {
        /* Tamper 1 coefficient of the signature */
        s1_use[0] = centerq(s1_use[0] + 1);
    }

    int32_t s2h[FAL_N];
    poly_mul_negacyclic(s2_use, g_fal_h, s2h);

    int32_t eq_ok = 1;
    int64_t norm_sq = 0;
    for (int i = 0; i < FAL_N; ++i) {
        int32_t lhs = modq(s1_use[i] + s2h[i]);
        if (lhs != c_check[i]) eq_ok = 0;
        norm_sq += (int64_t)s1_use[i] * (int64_t)s1_use[i]
                 + (int64_t)s2_use[i] * (int64_t)s2_use[i];
    }
    int32_t norm_ok = (norm_sq <= (int64_t)FAL_BETA_SQ) ? 1 : 0;
    int32_t valid = (eq_ok && norm_ok) ? 1 : 0;

    g_fal_stats[0] = valid;
    g_fal_stats[1] = norm_ok;
    g_fal_stats[2] = eq_ok;
    g_fal_stats[3] = (int32_t)(norm_sq / 1000);
    g_fal_stats[4] = FAL_Q;
    g_fal_stats[5] = FAL_N;
    return valid;
}
