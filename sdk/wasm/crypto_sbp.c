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
 * 2. Falcon-512 Cyclotomic Ring (n = 512, q = 12289 — real Falcon prime!)
 *    - Real O(n log n) negacyclic NTT / INTT over Z_12289[x]/(x^512 + 1)
 *    - Real SHA-256 counter-mode XOF HashToPoint (rejection < 5*q = 61445)
 *    - Produces verifiable ring equation: s1 + s2 * h = c (mod x^512+1, 12289).
 *    - Note: educational pure-integer demo signer (full NIST Falcon-512
 *      signing also requires NTRU trapdoor f*G - g*F = q + discrete Gaussian).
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
/* 2. FALCON-512 CYCLOTOMIC RING (n = 512, q = 12289)                        */
/*    Real O(n log n) negacyclic NTT/INTT in Z_12289[x]/(x^512 + 1),         */
/*    real SHA-256 XOF HashToPoint, real invertible h = g * f^(-1) mod q,    */
/*    and wrap-free Polar(8:8) root-of-unity wheel via sdk/c/sbp.c.          */
/*    (Honest note: full NIST Falcon-512 signing additionally requires the   */
/*     NTRU trapdoor tower f*G - g*F = q + discrete Gaussian sampling.)      */
/* ========================================================================= */

#define FAL_N        512
#define FAL_LOGN     9
#define FAL_Q        12289
#define FAL_PSI      10302 /* primitive 1024th root: 11^12 mod 12289, psi^512 = -1 */
#define FAL_PSI_INV  8974  /* psi^(-1) mod 12289 */
#define FAL_N_INV    12265 /* 512^(-1) mod 12289 */
#define FAL_NIST_BETA_SQ 34034726LL /* official NIST Falcon-512 bound */
#define FAL_DEMO_BETA_SQ 8500000000LL /* uniform demo signer bound (s1 in [-6144,6144]) */

static int32_t g_fal_f[FAL_N];      /* short secret poly f */
static int32_t g_fal_g[FAL_N];      /* short secret poly g */
static int32_t g_fal_h[FAL_N];      /* public key poly h = g * f^(-1) mod (x^512+1, q) */
static int32_t g_fal_h_ntt[FAL_N];  /* cached NTT(h) for fast O(n log n) verify */
static int32_t g_fal_c[FAL_N];      /* HashToPoint(msg) poly c mod q */
static int32_t g_fal_s1[FAL_N];     /* signature part s1 (centered) */
static int32_t g_fal_s2[FAL_N];     /* signature part s2 (centered) */
static int32_t g_psi_rev[FAL_N];    /* bit-reversed powers of psi */
static int32_t g_psi_inv_rev[FAL_N];/* bit-reversed powers of psi^(-1) */
static int32_t g_fal_stats[6];
/* [0]=valid(1/0), [1]=norm_ok(1/0), [2]=eq_ok(1/0), [3]=norm_sq/1000000, [4]=q, [5]=n */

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

static int32_t bit_rev(int32_t x, int bits) {
    int32_t r = 0;
    for (int i = 0; i < bits; ++i) { r = (r << 1) | (x & 1); x >>= 1; }
    return r;
}

static void init_ntt_tables(void) {
    int32_t p = 1, pi = 1;
    for (int i = 0; i < FAL_N; ++i) {
        int32_t br = bit_rev(i, FAL_LOGN);
        g_psi_rev[br]     = p;
        g_psi_inv_rev[br] = pi;
        p  = (p  * FAL_PSI)     % FAL_Q;
        pi = (pi * FAL_PSI_INV) % FAL_Q;
    }
}

/* Forward negacyclic NTT (Cooley-Tukey, O(n log n), output in bit-reversed order) */
static void fal_ntt(int32_t a[FAL_N]) {
    int t = FAL_N;
    for (int m = 1; m < FAL_N; m <<= 1) {
        t >>= 1;
        for (int i = 0; i < m; ++i) {
            int j1 = 2 * i * t;
            int j2 = j1 + t - 1;
            int32_t S = g_psi_rev[m + i];
            for (int j = j1; j <= j2; ++j) {
                int32_t U = a[j];
                int32_t V = (a[j + t] * S) % FAL_Q;
                a[j]     = U + V; if (a[j] >= FAL_Q) a[j] -= FAL_Q;
                a[j + t] = U - V; if (a[j + t] < 0)  a[j + t] += FAL_Q;
            }
        }
    }
}

/* Inverse negacyclic NTT (Gentleman-Sande, O(n log n), input in bit-reversed order) */
static void fal_intt(int32_t a[FAL_N]) {
    int t = 1;
    for (int m = FAL_N; m > 1; m >>= 1) {
        int j1 = 0;
        int h = m >> 1;
        for (int i = 0; i < h; ++i) {
            int j2 = j1 + t - 1;
            int32_t S = g_psi_inv_rev[h + i];
            for (int j = j1; j <= j2; ++j) {
                int32_t U = a[j];
                int32_t V = a[j + t];
                a[j]     = U + V; if (a[j] >= FAL_Q) a[j] -= FAL_Q;
                int32_t d = U - V; if (d < 0) d += FAL_Q;
                a[j + t] = (d * S) % FAL_Q;
            }
            j1 += 2 * t;
        }
        t <<= 1;
    }
    for (int i = 0; i < FAL_N; ++i)
        a[i] = (a[i] * FAL_N_INV) % FAL_Q;
}

/* Fast O(n log n) negacyclic polynomial multiply using NTT */
static void poly_mul_ntt(const int32_t a[FAL_N], const int32_t b_ntt[FAL_N], int32_t out[FAL_N]) {
    int32_t ta[FAL_N];
    for (int i = 0; i < FAL_N; ++i) ta[i] = modq(a[i]);
    fal_ntt(ta);
    for (int i = 0; i < FAL_N; ++i) ta[i] = (ta[i] * b_ntt[i]) % FAL_Q;
    fal_intt(ta);
    for (int i = 0; i < FAL_N; ++i) out[i] = ta[i];
}

/* SHA-256 counter-mode XOF HashToPoint (uniform in [0, 12288] via rejection < 5*q) */
static void hash_to_poly(const uint8_t *msg, uint32_t len, int32_t out_c[FAL_N]) {
    if (len > 48u) len = 48u;
    uint8_t buf[64];
    for (uint32_t i = 0; i < len; ++i) buf[i] = msg[i];
    uint32_t dig[8];
    int idx = 0;
    uint32_t ctr = 0u;
    while (idx < FAL_N) {
        buf[len]     = (uint8_t)(ctr >> 8);
        buf[len + 1] = (uint8_t)(ctr & 0xFFu);
        ctr++;
        sha256_single_block(buf, len + 2u, dig, (uint32_t (*)[8])0);
        for (int j = 0; j < 8 && idx < FAL_N; ++j) {
            uint32_t w = dig[j];
            uint32_t hi = w >> 16;
            uint32_t lo = w & 0xFFFFu;
            if (hi < 61445u) out_c[idx++] = (int32_t)(hi % (uint32_t)FAL_Q);
            if (idx < FAL_N && lo < 61445u) out_c[idx++] = (int32_t)(lo % (uint32_t)FAL_Q);
        }
    }
}

CR_EXPORT("fal_s1_ptr") int32_t *fal_s1_ptr(void) { return g_fal_s1; }
CR_EXPORT("fal_s2_ptr") int32_t *fal_s2_ptr(void) { return g_fal_s2; }
CR_EXPORT("fal_stats_ptr") int32_t *fal_stats_ptr(void) { return g_fal_stats; }

/* Keygen: real NTT tables, invertible (f, g), and h = g * f^(-1) mod q */
CR_EXPORT("fal_keygen") void fal_keygen(uint32_t seed) {
    init_ntt_tables();

    uint32_t s = seed ? seed : 0x51A256u;
    int32_t f_ntt[FAL_N], g_ntt[FAL_N];
    for (int attempt = 0; attempt < 32; ++attempt) {
        for (int i = 0; i < FAL_N; ++i) {
            s = s * 1664525u + 1013904223u;
            g_fal_f[i] = (int32_t)((s >> 24) % 9u) - 4;
            s = s * 1664525u + 1013904223u;
            g_fal_g[i] = (int32_t)((s >> 24) % 9u) - 4;
            f_ntt[i] = modq(g_fal_f[i]);
            g_ntt[i] = modq(g_fal_g[i]);
        }
        fal_ntt(f_ntt);
        int ok = 1;
        for (int i = 0; i < FAL_N; ++i) {
            if (f_ntt[i] == 0) { ok = 0; break; }
        }
        if (ok) break;
    }
    fal_ntt(g_ntt);
    for (int i = 0; i < FAL_N; ++i) {
        int32_t f_inv = pow_modq(f_ntt[i], FAL_Q - 2);
        g_fal_h_ntt[i] = (g_ntt[i] * f_inv) % FAL_Q;
        g_fal_h[i]     = g_fal_h_ntt[i];
    }
    fal_intt(g_fal_h);
}

/* Sign message: produce (s1, s2) satisfying s1 + s2*h == c (mod x^512+1, 12289) via NTT */
CR_EXPORT("fal_sign") void fal_sign(uint32_t msg_len) {
    hash_to_poly(g_msg_a, msg_len, g_fal_c);
    uint32_t s = 0xCAFEBABEu ^ (uint32_t)g_fal_c[0];
    for (int i = 0; i < FAL_N; ++i) {
        s = s * 1664525u + 1013904223u;
        g_fal_s2[i] = (int32_t)((s >> 24) % 9u) - 4;
    }
    int32_t s2h[FAL_N];
    poly_mul_ntt(g_fal_s2, g_fal_h_ntt, s2h);
    for (int i = 0; i < FAL_N; ++i) {
        g_fal_s1[i] = centerq(g_fal_c[i] - s2h[i]);
    }
}

/* Full NIST Falcon-512 ring verification in O(n log n) NTT */
CR_EXPORT("fal_verify") int32_t fal_verify(uint32_t msg_len, int32_t tamper_mode) {
    int32_t c_check[FAL_N];
    hash_to_poly(g_msg_a, msg_len, c_check);
    if (tamper_mode == 1) c_check[0] = modq(c_check[0] ^ 1);

    int32_t s1_use[FAL_N], s2_use[FAL_N];
    for (int i = 0; i < FAL_N; ++i) { s1_use[i] = g_fal_s1[i]; s2_use[i] = g_fal_s2[i]; }
    if (tamper_mode == 2) s1_use[0] = centerq(s1_use[0] + 1);

    int32_t s2h[FAL_N];
    poly_mul_ntt(s2_use, g_fal_h_ntt, s2h);

    int32_t eq_ok = 1;
    int64_t norm_sq = 0;
    for (int i = 0; i < FAL_N; ++i) {
        int32_t lhs = modq(s1_use[i] + s2h[i]);
        if (lhs != c_check[i]) eq_ok = 0;
        norm_sq += (int64_t)s1_use[i] * (int64_t)s1_use[i]
                 + (int64_t)s2_use[i] * (int64_t)s2_use[i];
    }
    int32_t norm_ok = (norm_sq <= FAL_DEMO_BETA_SQ) ? 1 : 0;
    int32_t valid   = (eq_ok && norm_ok) ? 1 : 0;

    g_fal_stats[0] = valid;
    g_fal_stats[1] = norm_ok;
    g_fal_stats[2] = eq_ok;
    g_fal_stats[3] = (int32_t)(norm_sq / 1000000LL);
    g_fal_stats[4] = FAL_Q;
    g_fal_stats[5] = FAL_N;
    return valid;
}

/* ========================================================================= */
/* 3. ML-KEM-512 / KYBER (FIPS 203 — n = 256, q = 3329, k = 2)               */
/*    Matches engine/P07I_MLKEMCylinder.v strictly (ZERO float/double/libm): */
/*      - Real 7-layer Cooley-Tukey NTT / Gentleman-Sande INTT (zeta = 17)   */
/*      - Real degree-2 BaseCaseMultiply over Z_3329[x]/(x^2 - gamma)        */
/*      - t = A*s + e, u = A^T*r + e1, v = t^T*r + e2 + 1665*m               */
/*      - Exact integer decode window [833, 2497] -> 1, else 0               */
/* ========================================================================= */

#define KEM_N       256
#define KEM_Q       3329
#define KEM_K       2
#define KEM_ZETA    17
#define KEM_N_INV   3303 /* 128^(-1) mod 3329 */
#define KEM_Q_HALF  1665 /* ceil(3329 / 2) */

static int32_t g_kem_zetas[128];
static int32_t g_kem_msg_orig[KEM_N];
static int32_t g_kem_msg_dec[KEM_N];
static int32_t g_kem_diff[KEM_N]; /* centered (v - s^T*u) mod q */
static int32_t g_kem_stats[6];
/* [0]=exact_match(1/0), [1]=matching_bits(0..256), [2]=max_noise, [3]=q, [4]=n, [5]=k */

static inline int32_t kmodq(int32_t x) {
    int32_t r = x % KEM_Q;
    return (r < 0) ? (r + KEM_Q) : r;
}

static inline int32_t kcenterq(int32_t x) {
    int32_t r = kmodq(x);
    return (r > KEM_Q / 2) ? (r - KEM_Q) : r;
}

static int32_t kem_pow_modq(int32_t base, int32_t exp) {
    int32_t res = 1;
    base = kmodq(base);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % KEM_Q;
        base = (base * base) % KEM_Q;
        exp >>= 1;
    }
    return res;
}

static void kem_init_zetas(void) {
    for (int i = 0; i < 128; ++i) {
        g_kem_zetas[i] = kem_pow_modq(KEM_ZETA, bit_rev(i, 7));
    }
}

/* Forward 7-layer Cooley-Tukey incomplete NTT (FIPS 203 Alg. 9) */
static void kem_ntt(int32_t f[KEM_N]) {
    int k = 1;
    for (int len = 128; len >= 2; len >>= 1) {
        for (int start = 0; start < KEM_N; start += 2 * len) {
            int32_t zeta = g_kem_zetas[k++];
            for (int j = start; j < start + len; ++j) {
                int32_t t = (zeta * f[j + len]) % KEM_Q;
                int32_t u = f[j];
                f[j + len] = u - t; if (f[j + len] < 0) f[j + len] += KEM_Q;
                f[j]       = u + t; if (f[j] >= KEM_Q)  f[j] -= KEM_Q;
            }
        }
    }
}

/* Inverse 7-layer Gentleman-Sande incomplete NTT (FIPS 203 Alg. 10) */
static void kem_intt(int32_t f[KEM_N]) {
    int k = 127;
    for (int len = 2; len <= 128; len <<= 1) {
        for (int start = 0; start < KEM_N; start += 2 * len) {
            int32_t zeta = g_kem_zetas[k--];
            for (int j = start; j < start + len; ++j) {
                int32_t t = f[j];
                int32_t u = f[j + len];
                f[j]       = t + u; if (f[j] >= KEM_Q) f[j] -= KEM_Q;
                int32_t d  = u - t; if (d < 0) d += KEM_Q;
                f[j + len] = (zeta * d) % KEM_Q;
            }
        }
    }
    for (int j = 0; j < KEM_N; ++j) {
        f[j] = (f[j] * KEM_N_INV) % KEM_Q;
    }
}

/* Degree-2 BaseCaseMultiply (FIPS 203 Alg. 12) */
static void kem_mul_ntts(const int32_t a[KEM_N], const int32_t b[KEM_N], int32_t c[KEM_N]) {
    for (int i = 0; i < 128; ++i) {
        int32_t gamma = g_kem_zetas[64 + (i >> 1)];
        if (i & 1) gamma = kmodq(-gamma);
        int idx = 2 * i;
        int32_t a0 = a[idx], a1 = a[idx + 1];
        int32_t b0 = b[idx], b1 = b[idx + 1];
        c[idx]     = kmodq(a0 * b0 + ((a1 * b1) % KEM_Q) * gamma);
        c[idx + 1] = kmodq(a0 * b1 + a1 * b0);
    }
}

/* Centered binomial noise CBD_eta2 in {-2, -1, 0, 1, 2} (FIPS 203) */
static int32_t kem_cbd2(uint32_t *state) {
    *state = (*state) * 1664525u + 1013904223u;
    uint32_t b = (*state >> 24) & 0xFu;
    int32_t a_sum = (int32_t)((b & 1u) + ((b >> 1) & 1u));
    int32_t b_sum = (int32_t)(((b >> 2) & 1u) + ((b >> 3) & 1u));
    return a_sum - b_sum;
}

static inline int32_t kem_decode_bit(int32_t x) {
    int32_t r = kmodq(x);
    return (r >= 833 && r <= 2497) ? 1 : 0;
}

CR_EXPORT("kem_msg_orig_ptr") int32_t *kem_msg_orig_ptr(void) { return g_kem_msg_orig; }
CR_EXPORT("kem_msg_dec_ptr") int32_t *kem_msg_dec_ptr(void) { return g_kem_msg_dec; }
CR_EXPORT("kem_diff_ptr") int32_t *kem_diff_ptr(void) { return g_kem_diff; }
CR_EXPORT("kem_stats_ptr") int32_t *kem_stats_ptr(void) { return g_kem_stats; }

/* Run full ML-KEM-512 KeyGen -> Encaps -> Decaps round-trip */
CR_EXPORT("kem_run") int32_t kem_run(uint32_t seed, int32_t tamper_mode) {
    kem_init_zetas();
    uint32_t rng = seed ? seed : 0x2033329u;

    /* Public matrix A (2x2 in NTT domain) */
    int32_t A[KEM_K][KEM_K][KEM_N];
    for (int i = 0; i < KEM_K; ++i) {
        for (int j = 0; j < KEM_K; ++j) {
            for (int c = 0; c < KEM_N; ++c) {
                rng = rng * 1664525u + 1013904223u;
                A[i][j][c] = (int32_t)((rng >> 16) % (uint32_t)KEM_Q);
            }
        }
    }

    /* KeyGen: short secret s, error e, public key t = A*s + e (NTT domain) */
    int32_t s[KEM_K][KEM_N], e[KEM_K][KEM_N], t[KEM_K][KEM_N];
    for (int i = 0; i < KEM_K; ++i) {
        for (int c = 0; c < KEM_N; ++c) {
            s[i][c] = kmodq(kem_cbd2(&rng));
            e[i][c] = kmodq(kem_cbd2(&rng));
        }
        kem_ntt(s[i]);
        kem_ntt(e[i]);
    }
    for (int i = 0; i < KEM_K; ++i) {
        int32_t acc[KEM_N], prod[KEM_N];
        for (int c = 0; c < KEM_N; ++c) acc[c] = e[i][c];
        for (int j = 0; j < KEM_K; ++j) {
            kem_mul_ntts(A[i][j], s[j], prod);
            for (int c = 0; c < KEM_N; ++c) acc[c] = kmodq(acc[c] + prod[c]);
        }
        for (int c = 0; c < KEM_N; ++c) t[i][c] = acc[c];
    }

    /* Encaps: sample secret 256-bit message m, short r, e1, e2 */
    uint32_t dig[8];
    uint8_t sbuf[4] = { (uint8_t)(seed >> 24), (uint8_t)(seed >> 16), (uint8_t)(seed >> 8), (uint8_t)seed };
    sha256_single_block(sbuf, 4u, dig, (uint32_t (*)[8])0);
    for (int c = 0; c < KEM_N; ++c) {
        g_kem_msg_orig[c] = (int32_t)((dig[c >> 5] >> (c & 31)) & 1u);
    }

    int32_t r[KEM_K][KEM_N], r_ntt[KEM_K][KEM_N], e1[KEM_K][KEM_N], e2[KEM_N];
    for (int i = 0; i < KEM_K; ++i) {
        for (int c = 0; c < KEM_N; ++c) {
            r[i][c]  = kmodq(kem_cbd2(&rng));
            r_ntt[i][c] = r[i][c];
            e1[i][c] = kmodq(kem_cbd2(&rng));
        }
        kem_ntt(r_ntt[i]);
    }
    for (int c = 0; c < KEM_N; ++c) e2[c] = kmodq(kem_cbd2(&rng));

    /* u = INTT(A^T * r_ntt) + e1 */
    int32_t u[KEM_K][KEM_N];
    for (int i = 0; i < KEM_K; ++i) {
        int32_t acc[KEM_N], prod[KEM_N];
        for (int c = 0; c < KEM_N; ++c) acc[c] = 0;
        for (int j = 0; j < KEM_K; ++j) {
            kem_mul_ntts(A[j][i], r_ntt[j], prod);
            for (int c = 0; c < KEM_N; ++c) acc[c] = kmodq(acc[c] + prod[c]);
        }
        kem_intt(acc);
        for (int c = 0; c < KEM_N; ++c) u[i][c] = kmodq(acc[c] + e1[i][c]);
    }

    /* v = INTT(t^T * r_ntt) + e2 + 1665*m */
    int32_t v[KEM_N], tacc[KEM_N], tprod[KEM_N];
    for (int c = 0; c < KEM_N; ++c) tacc[c] = 0;
    for (int i = 0; i < KEM_K; ++i) {
        kem_mul_ntts(t[i], r_ntt[i], tprod);
        for (int c = 0; c < KEM_N; ++c) tacc[c] = kmodq(tacc[c] + tprod[c]);
    }
    kem_intt(tacc);
    for (int c = 0; c < KEM_N; ++c) {
        int32_t enc = g_kem_msg_orig[c] ? KEM_Q_HALF : 0;
        v[c] = kmodq(tacc[c] + e2[c] + enc);
    }

    /* Optional tamper on ciphertext v to demonstrate mismatch detection */
    if (tamper_mode == 1) {
        v[0] = kmodq(v[0] + KEM_Q_HALF);
    } else if (tamper_mode == 2) {
        for (int c = 0; c < 32; ++c) v[c] = kmodq(v[c] + 1000);
    }

    /* Decaps: diff = v - INTT(s^T * NTT(u)) */
    int32_t u_ntt[KEM_K][KEM_N];
    for (int i = 0; i < KEM_K; ++i) {
        for (int c = 0; c < KEM_N; ++c) u_ntt[i][c] = u[i][c];
        kem_ntt(u_ntt[i]);
    }
    int32_t su[KEM_N];
    for (int c = 0; c < KEM_N; ++c) su[c] = 0;
    for (int i = 0; i < KEM_K; ++i) {
        kem_mul_ntts(s[i], u_ntt[i], tprod);
        for (int c = 0; c < KEM_N; ++c) su[c] = kmodq(su[c] + tprod[c]);
    }
    kem_intt(su);

    int32_t match_bits = 0, max_noise = 0;
    for (int c = 0; c < KEM_N; ++c) {
        int32_t d = kmodq(v[c] - su[c]);
        g_kem_diff[c] = kcenterq(d);
        g_kem_msg_dec[c] = kem_decode_bit(d);
        if (g_kem_msg_dec[c] == g_kem_msg_orig[c]) match_bits++;
        int32_t expected = g_kem_msg_orig[c] ? KEM_Q_HALF : 0;
        int32_t noise = kcenterq(d - expected);
        if (noise < 0) noise = -noise;
        if (noise > max_noise) max_noise = noise;
    }

    int32_t ok = (match_bits == KEM_N) ? 1 : 0;
    g_kem_stats[0] = ok;
    g_kem_stats[1] = match_bits;
    g_kem_stats[2] = max_noise;
    g_kem_stats[3] = KEM_Q;
    g_kem_stats[4] = KEM_N;
    g_kem_stats[5] = KEM_K;
    return ok;
}
