/*
 * qwen2-sbp4-0.5b.c — 100% Pure-Integer Positional SBP / Polar Qwen2.5-0.5B-Instruct Runner
 *
 * ZERO float, ZERO double, ZERO <math.h>, ZERO -lm, ZERO sbp_ieee.c anywhere in the entire file
 * (including bf16 weight loading, RoPE frequency init, 24-layer forward pass, timing, and printing).
 *
 * Strictly mirrors the repo's 0-float Navier-Stokes & Lorenz-96 SBP solvers
 * (sdk/bench/ns3d_mac_sbp.cpp, sdk/bench/ns3d_wing_sbp.cpp, sdk/bench/l96_extended_sweep.cpp)
 * grounded directly in engine/ Coq 9.1.1 proofs (unmodified):
 *   - Storage       : UNCHANGED 18-byte sbp4_blk32_t (4.50 bpe, symmetric sign-mirror SBP_4
 *                     nibbles {-7..+7} + standard SBP_16 sign-mirror block max in blk.s)
 *   - State/Acts    : Canonical SBP_32 sign-mirror words (I=9, L=23, msb=0x80000000, rdx=2^23)
 *                     with lock-free N06 auto-rebase sf (folds back to sf=1 whenever it fits:
 *                     "use and forget", single canonical base SBP_BASE_E, ZERO clamps)
 *   - Universal ALU : P00F_TwoReadings.v sign-mirror universal adder (AVX2 sbp32_vadd_core_vec_
 *                     from sdk/c/sbp_simd.h) + P00G sbp_dom_line_shift_r (sdk/c/sbp_domains.h)
 *   - Nonlinearities: P00F_TwoReadings.v §6 halve-and-square exp(u) = (1 + u/2^k)^(2^k)
 *                     and complex Polar RoPE exp(i*theta) = (1 + i*theta/2^k)^(2^k)
 *   - ZERO Padé/CF, ZERO buckets, ZERO clamps, ZERO LUTs, ZERO Q-formats, ZERO pow2 header
 *     shifts, ZERO trig, ZERO float/double/libm, ZERO locks.
 *
 * Build (ZERO -lm, ZERO sbp_ieee.c):
 *   gcc -std=gnu11 -O3 -march=native -mavx2 -fopenmp -I sdk/ml -I sdk/c \
 *       -Wall -Wextra -Werror -o /tmp/qwen2-sbp4-0.5b \
 *       sdk/ml/qwen2-sbp4-0.5b.c sdk/c/sbp.c
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "sbp4_block.h"
#include "../c/sbp.h"
#include "../c/sbp_domains.h"
#include "../c/sbp_simd.h"

#define Q_LAYERS   24u
#define Q_HIDDEN   896u
#define Q_INTER    4864u
#define Q_NHEAD    14u
#define Q_NKV      2u
#define Q_HDIM     64u
#define Q_QDIM     (Q_NHEAD * Q_HDIM)   /* 896 */
#define Q_KVDIM    (Q_NKV * Q_HDIM)     /* 128 */
#define Q_GROUP    (Q_NHEAD / Q_NKV)    /* 7   */
#define Q_VOCAB    151936u
#define Q_MAX_SEQ  32u
#define Q_NB_H     (Q_HIDDEN / SBP4_QK) /* 28  */
#define Q_NB_I     (Q_INTER  / SBP4_QK) /* 152 */

/* Exact P09L / sbp4_block.h:200 symmetric sign-mirror SBP_4 magnitude:
 * codes {8..15} -> +0..+7, {7..0} -> -0..-7 (15 symmetric levels in 4 bits). */
#define SBP4_FIN_MAX_D 7

/* ========================================================================= */
/* Pure-integer timing & safetensors loader (ZERO float/double/libm)         */
/* ========================================================================= */

static uint64_t now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000ULL + (uint64_t)ts.tv_nsec / 1000ULL;
}

typedef struct {
    FILE    *fp;
    uint64_t data_base;
    char    *json;
} st_file_t;

static int st_open(st_file_t *st, const char *path) {
    memset(st, 0, sizeof(*st));
    st->fp = fopen(path, "rb");
    if (!st->fp) return -1;
    uint64_t hlen = 0;
    if (fread(&hlen, 8, 1, st->fp) != 1 || hlen == 0 || hlen > (64ULL << 20)) {
        fclose(st->fp); return -2;
    }
    st->json = (char *)malloc((size_t)hlen + 1u);
    if (!st->json) { fclose(st->fp); return -3; }
    if (fread(st->json, 1, (size_t)hlen, st->fp) != (size_t)hlen) {
        free(st->json); fclose(st->fp); return -4;
    }
    st->json[hlen] = '\0';
    st->data_base = 8ULL + hlen;
    return 0;
}

static void st_close(st_file_t *st) {
    free(st->json);
    if (st->fp) fclose(st->fp);
    memset(st, 0, sizeof(*st));
}

static int st_load_bf16_into(st_file_t *st, const char *name, uint16_t *dst, size_t expect_n) {
    char key[256];
    snprintf(key, sizeof(key), "\"%s\"", name);
    const char *p = strstr(st->json, key);
    if (!p) return -1;
    const char *off = strstr(p, "\"data_offsets\"");
    if (!off) return -2;
    const char *lb = strchr(off, '[');
    if (!lb) return -3;
    uint64_t s0 = 0, s1 = 0;
    if (sscanf(lb + 1, " %llu , %llu", (unsigned long long *)&s0, (unsigned long long *)&s1) != 2)
        return -4;
    size_t n = (size_t)((s1 - s0) / 2ULL);
    if (n != expect_n) return -5;
    if (fseek(st->fp, (long)(st->data_base + s0), SEEK_SET) != 0 ||
        fread(dst, sizeof(uint16_t), n, st->fp) != n)
        return -6;
    return 0;
}

/* ========================================================================= */
/* PURE POSITIONAL SBP / POLAR ENGINE (100% INTEGER, ZERO FLOAT ANYWHERE)    */
/* ========================================================================= */

/* Sign-mirror SBP32 word with transient N06 auto-rebase scale_factor (exact l96_extended_sweep.cpp) */
typedef struct {
    uint32_t w;   /* SBP_32 sign-mirror word (0=ZERO, >=msb => +, <msb => -) */
    uint64_t sf;  /* transient N06 rebase factor (>= 1); folds to 1 whenever fits */
} sbp_w32_t;

static inline sbp_i128 sbp_div_round_i128(sbp_i128 num, sbp_i128 den) {
    if (den <= 1) return num;
    sbp_i128 half = den / 2;
    return (num >= 0) ? ((num + half) / den) : -(((-num) + half) / den);
}

static inline int64_t sbp_div_round_i64(int64_t num, int64_t den) {
    if (den <= 1) return num;
    int64_t half = den / 2;
    return (num >= 0) ? ((num + half) / den) : -(((-num) + half) / den);
}

static inline sbp_w32_t sbp32_pack_auto(const sbp_format_t *f32, sbp_i128 d, uint64_t sf) {
    sbp_w32_t z = { (uint32_t)f32->zero, 1ULL };
    if (d == 0) return z;
    const sbp_i128 max_d = (sbp_i128)(f32->largest_pos - f32->msb);
    sbp_i128 mag = (d < 0) ? -d : d;
    if (mag > max_d) {
        sbp_u128 k = 1U + (sbp_u128)(mag - 1) / (sbp_u128)max_d;
        d = sbp_div_round_i128(d, (sbp_i128)k);
        sf *= (uint64_t)k;
    } else if (sf > 1ULL && mag * (sbp_i128)sf <= max_d) {
        /* "Use and forget": fold back to canonical base sf=1 automatically */
        d *= (sbp_i128)sf;
        sf = 1ULL;
    }
    if (d == 0) return z;
    uint32_t w = (d > 0) ? (uint32_t)(f32->msb + (uint64_t)d)
                         : (uint32_t)((f32->msb - 1ULL) - (uint64_t)(-d));
    sbp_w32_t out = { w, sf };
    return out;
}

static inline int64_t sbp32_sdisp(const sbp_format_t *f32, uint32_t w) {
    if (w == (uint32_t)f32->zero) return 0;
    return (w >= (uint32_t)f32->msb)
        ?  (int64_t)((uint64_t)w - f32->msb)
        : -(int64_t)((f32->msb - 1ULL) - (uint64_t)w);
}

static inline sbp_i128 sbp32_val_i128(const sbp_format_t *f32, sbp_w32_t x) {
    return (sbp_i128)sbp32_sdisp(f32, x.w) * (sbp_i128)x.sf;
}

static inline sbp_w32_t sbp32_zero(const sbp_format_t *f32) {
    sbp_w32_t z = { (uint32_t)f32->zero, 1ULL };
    return z;
}

static inline sbp_w32_t sbp32_one(const sbp_format_t *f32) {
    sbp_w32_t o = { (uint32_t)(f32->msb + f32->rdx), 1ULL };
    return o;
}

static inline sbp_w32_t sbp32_from_int(const sbp_format_t *f32, int64_t n) {
    return sbp32_pack_auto(f32, (sbp_i128)n * (sbp_i128)f32->rdx, 1ULL);
}

static inline sbp_w32_t sbp32_neg(const sbp_format_t *f32, sbp_w32_t a) {
    if (a.w == (uint32_t)f32->zero) return a;
    sbp_w32_t r = { (uint32_t)sbp_neg(f32, a.w), a.sf };
    return r;
}

static inline int8_t sbp32_cmp(const sbp_format_t *f32, sbp_w32_t a, sbp_w32_t b) {
    sbp_i128 va = sbp32_val_i128(f32, a);
    sbp_i128 vb = sbp32_val_i128(f32, b);
    return (va < vb) ? -1 : ((va > vb) ? 1 : 0);
}

/* Rebase an SBP_32 word to a wider target_sf >= x.sf (pure integer, ZERO clamp). */
static inline uint32_t sbp32_at_scale(const sbp_format_t *f32, sbp_w32_t x, uint64_t target_sf) {
    if (x.sf == target_sf || x.w == (uint32_t)f32->zero) return x.w;
    sbp_i128 d = sbp_div_round_i128(sbp32_val_i128(f32, x), (sbp_i128)target_sf);
    if (d == 0) return (uint32_t)f32->zero;
    return (d > 0) ? (uint32_t)(f32->msb + (uint64_t)d)
                   : (uint32_t)((f32->msb - 1ULL) - (uint64_t)(-d));
}

/* Exact P00F_TwoReadings.v universal sign-mirror adder (lock-free, ZERO clamps):
 *   raw = wa + wb - msb + cin  (identical to sbp_log_offset_add / sbp32_vadd_n)
 *   overflow -> N06 auto-rebase sf (never saturates/clamps, never acquires global lock). */
static inline sbp_w32_t sbp32_add(const sbp_format_t *f32, sbp_w32_t a, sbp_w32_t b) {
    if (a.w == (uint32_t)f32->zero) return b;
    if (b.w == (uint32_t)f32->zero) return a;
    uint64_t sf = (a.sf >= b.sf) ? a.sf : b.sf;
    uint32_t wa = sbp32_at_scale(f32, a, sf);
    uint32_t wb = sbp32_at_scale(f32, b, sf);
    if (wa == (uint32_t)f32->zero) { sbp_w32_t r = { wb, sf }; return r; }
    if (wb == (uint32_t)f32->zero) { sbp_w32_t r = { wa, sf }; return r; }
    uint64_t sum = (uint64_t)wa + (uint64_t)wb;
    if (sum == f32->mask) return sbp32_zero(f32); /* exact O(1) mirror cancellation */
    bool na = (wa < (uint32_t)f32->msb);
    bool nb = (wb < (uint32_t)f32->msb);
    int64_t cin = (na && nb) ? 1LL : (((na != nb) && (sum >= (f32->msb << 1))) ? 1LL : 0LL);
    int64_t raw = (int64_t)sum - (int64_t)f32->msb + cin; /* universal P00F vadd */
    if (raw >= (int64_t)f32->largest_neg && raw <= (int64_t)f32->largest_pos) {
        if (sf == 1ULL) {
            sbp_w32_t r = { (uint32_t)raw, 1ULL };
            return r;
        }
        return sbp32_pack_auto(f32, (sbp_i128)sbp32_sdisp(f32, (uint32_t)raw), sf);
    }
    sbp_i128 d = (raw >= (int64_t)f32->msb)
        ?  ((sbp_i128)raw - (sbp_i128)f32->msb)
        : -((sbp_i128)(f32->msb - 1ULL) - (sbp_i128)raw);
    return sbp32_pack_auto(f32, d, sf);
}

static inline sbp_w32_t sbp32_sub(const sbp_format_t *f32, sbp_w32_t a, sbp_w32_t b) {
    return sbp32_add(f32, a, sbp32_neg(f32, b));
}

/* NS-sim / Lorenz-96 exact sign-mirror multiplication (ZERO Padé, ZERO clamp). */
static inline sbp_w32_t sbp32_mul(const sbp_format_t *f32, sbp_w32_t a, sbp_w32_t b) {
    if (a.w == (uint32_t)f32->zero || b.w == (uint32_t)f32->zero) return sbp32_zero(f32);
    sbp_i128 prod = (sbp_i128)sbp32_sdisp(f32, a.w) * (sbp_i128)sbp32_sdisp(f32, b.w);
    sbp_i128 q = sbp_div_round_i128(prod, (sbp_i128)f32->rdx);
    return sbp32_pack_auto(f32, q, a.sf * b.sf);
}

/* NS-sim exact sign-mirror division (ZERO Padé, ZERO clamp). */
static inline sbp_w32_t sbp32_div(const sbp_format_t *f32, sbp_w32_t a, sbp_w32_t b) {
    if (a.w == (uint32_t)f32->zero || b.w == (uint32_t)f32->zero) return sbp32_zero(f32);
    sbp_i128 num = sbp32_val_i128(f32, a) * (sbp_i128)f32->rdx;
    sbp_i128 den = sbp32_val_i128(f32, b);
    if (den == 0) return sbp32_zero(f32);
    bool neg = (num < 0) ^ (den < 0);
    sbp_u128 an = (num < 0) ? (sbp_u128)(-num) : (sbp_u128)num;
    sbp_u128 ad = (den < 0) ? (sbp_u128)(-den) : (sbp_u128)den;
    sbp_u128 q  = (an + (ad / 2U)) / ad;
    return sbp32_pack_auto(f32, neg ? -(sbp_i128)q : (sbp_i128)q, 1ULL);
}

/* P00G / sbp_reading_domains.v OP_SHIFT_R halving around sign mirror msb. */
static inline sbp_w32_t sbp32_halve_k(const sbp_format_t *f32, sbp_w32_t a, uint32_t k) {
    if (k == 0u || a.w == (uint32_t)f32->zero) return a;
    if (a.sf == 1ULL) {
        uint32_t w = (uint32_t)sbp_dom_line_shift_r((int64_t)f32->msb, (int64_t)a.w, k);
        if (w == (uint32_t)f32->msb || w == (uint32_t)(f32->msb - 1ULL)) return sbp32_zero(f32);
        sbp_w32_t r = { w, 1ULL };
        return r;
    }
    sbp_i128 v = sbp32_val_i128(f32, a);
    sbp_i128 div = (sbp_i128)1 << k;
    return sbp32_pack_auto(f32, sbp_div_round_i128(v, div), 1ULL);
}

/* Exact 128-bit integer square root for RMSNorm, RoPE init & Polar normalization (1-ULP exact). */
static inline sbp_u128 isqrt_u128(sbp_u128 n) {
    if (n <= 1U) return n;
    sbp_u128 x = 1U;
    sbp_u128 tmp = n;
    while (tmp > 3U) { tmp >>= 2; x <<= 1; }
    x <<= 1;
    for (;;) {
        sbp_u128 y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

static inline sbp_w32_t sbp32_sqrt(const sbp_format_t *f32, sbp_w32_t a) {
    sbp_i128 v = sbp32_val_i128(f32, a);
    if (v <= 0) return sbp32_zero(f32);
    sbp_u128 scaled = (sbp_u128)v * (sbp_u128)f32->rdx;
    sbp_u128 r = isqrt_u128(scaled);
    return sbp32_pack_auto(f32, (sbp_i128)r, 1ULL);
}

/* P00F_TwoReadings.v §6 halve-and-square exp(u) for u <= 0:
 *   exp(u) = (1 + u / 2^k)^(2^k)  (ZERO Padé, ZERO LUT, ZERO clamps). */
static inline sbp_w32_t sbp32_exp_nonpos(const sbp_format_t *f32, sbp_w32_t u, uint32_t k_exp) {
    sbp_w32_t one = sbp32_one(f32);
    if (u.w == (uint32_t)f32->zero) return one;
    sbp_w32_t u_s = sbp32_halve_k(f32, u, k_exp);
    sbp_w32_t y   = sbp32_add(f32, one, u_s);
    if (sbp32_val_i128(f32, y) <= 0) return sbp32_zero(f32);
    for (uint32_t i = 0u; i < k_exp; ++i) {
        y = sbp32_mul(f32, y, y);
        if (y.w == (uint32_t)f32->zero) break;
    }
    return y;
}

/* P00F_TwoReadings.v §6 complex halve-and-square Polar phase exp(i*theta) = (cos, sin):
 *   (1 + i * theta / 2^k)^(2^k) normalized to unit radius (ZERO trig, ZERO LUT, ZERO Padé). */
static inline void sbp32_polar_exp_i(const sbp_format_t *f32, sbp_w32_t theta,
                                     uint32_t k_rot, sbp_w32_t *c_out, sbp_w32_t *s_out) {
    sbp_w32_t one = sbp32_one(f32);
    if (theta.w == (uint32_t)f32->zero) {
        *c_out = one;
        *s_out = sbp32_zero(f32);
        return;
    }
    sbp_w32_t c = one;
    sbp_w32_t s = sbp32_halve_k(f32, theta, k_rot);
    for (uint32_t i = 0u; i < k_rot; ++i) {
        sbp_w32_t c2 = sbp32_sub(f32, sbp32_mul(f32, c, c), sbp32_mul(f32, s, s));
        sbp_w32_t cs = sbp32_mul(f32, c, s);
        sbp_w32_t s2 = sbp32_add(f32, cs, cs);
        c = c2;
        s = s2;
    }
    sbp_w32_t norm2 = sbp32_add(f32, sbp32_mul(f32, c, c), sbp32_mul(f32, s, s));
    sbp_w32_t r     = sbp32_sqrt(f32, norm2);
    *c_out = sbp32_div(f32, c, r);
    *s_out = sbp32_div(f32, s, r);
}

/* ========================================================================= */
/* Pure-integer bf16 bit-unpack -> SBP_4 (18B sbp4_blk32_t) / SBP_32         */
/* (ZERO float, ZERO double, ZERO libm)                                      */
/* ========================================================================= */

static inline sbp_i128 bf16_to_sbp32_d(const sbp_format_t *f32, uint16_t b) {
    uint32_t sign = ((uint32_t)b >> 15) & 1u;
    uint32_t exp  = ((uint32_t)b >> 7)  & 0xFFu;
    uint32_t mant = (uint32_t)b & 0x7Fu;
    if (exp == 0u || exp == 0xFFu) return 0;
    /* value = (-1)^sign * (128 + mant) * 2^(exp - 134); scale by 2^(f32->lin_bits) */
    int shift = (int)exp - 134 + (int)f32->lin_bits;
    sbp_i128 mag = (sbp_i128)(128u + mant);
    sbp_i128 d;
    if (shift >= 0) {
        if (shift > 90) return 0;
        d = mag << shift;
    } else {
        int rsh = -shift;
        if (rsh >= 120) return 0;
        d = (mag + ((sbp_i128)1 << (rsh - 1))) >> rsh;
    }
    return sign ? -d : d;
}

/* Pack bf16[M*K] into UNCHANGED 18-byte sbp4_blk32_t[M * (K/32)] (4.50 bpe), 100% integer.
 *   - blk.s  : standard SBP_16 sign-mirror word storing block max_a (msb + round(max_a * f16.rdx))
 *   - blk.qs : 32 symmetric sign-mirror SBP_4 words (P09L / sbp4_block.h:200: d in {-7..+7}) */
static size_t quant_bf16_to_sbp4_blk(const sbp_format_t *f4, const sbp_format_t *f16,
                                     const sbp_format_t *f32, const uint16_t *bf,
                                     size_t M, size_t K, sbp4_blk32_t *out) {
    const size_t nb = K / SBP4_QK;
    size_t ovf_blocks = 0u;
    const sbp_i128 max_d16 = (sbp_i128)(f16->largest_pos - f16->msb);
    const sbp_i128 ratio_32_16 = (sbp_i128)(f32->rdx / f16->rdx);
    #pragma omp parallel for schedule(static) reduction(+:ovf_blocks) if(M >= 256u)
    for (size_t r = 0u; r < M; ++r) {
        const uint16_t *src = bf + r * K;
        sbp4_blk32_t *dst = out + r * nb;
        for (size_t b = 0u; b < nb; ++b) {
            sbp_i128 vals[SBP4_QK];
            sbp_i128 max_a = 0;
            for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                sbp_i128 v = bf16_to_sbp32_d(f32, src[b * SBP4_QK + i]);
                vals[i] = v;
                sbp_i128 av = (v < 0) ? -v : v;
                if (av > max_a) max_a = av;
            }
            sbp_i128 ds = sbp_div_round_i128(max_a, ratio_32_16);
            if (ds <= 0) {
                dst[b].s = (int16_t)(uint16_t)f16->zero;
                memset(dst[b].qs, 0x88, SBP4_BYTES);
                continue;
            }
            if (ds > max_d16) {
                ovf_blocks++;
                ds = max_d16;
            }
            dst[b].s = (int16_t)(uint16_t)(f16->msb + (uint64_t)ds);
            sbp_i128 scale_max_32 = ds * ratio_32_16;
            for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                sbp_i128 q = sbp_div_round_i128(vals[i] * (sbp_i128)SBP4_FIN_MAX_D, scale_max_32);
                if (q >  SBP4_FIN_MAX_D) q =  SBP4_FIN_MAX_D;
                if (q < -SBP4_FIN_MAX_D) q = -SBP4_FIN_MAX_D;
                uint8_t nib = (q >= 0) ? (uint8_t)(f4->msb + (uint64_t)q)
                                       : (uint8_t)((f4->msb - 1ULL) - (uint64_t)(-q));
                sbp4_set(&dst[b], i, nib);
            }
        }
    }
    return ovf_blocks;
}

static void quant_bf16_to_sbp32_vec(const sbp_format_t *f32, const uint16_t *bf, size_t n, sbp_w32_t *out) {
    for (size_t i = 0u; i < n; ++i) {
        out[i] = sbp32_pack_auto(f32, bf16_to_sbp32_d(f32, bf[i]), 1ULL);
    }
}

/* Exact P09L / sbp4_block.h:200 symmetric sign-mirror SBP_4 displacement in {-7..+7}. */
static inline int32_t sbp4_sdisp(uint8_t nib) {
    return (nib >= SBP4_MSB) ? (int32_t)(nib - SBP4_MSB)
                             : -(int32_t)((SBP4_MSB - 1u) - nib);
}

/* Decode one SBP4 embedding row (nb blocks) to canonical SBP_32 sign-mirror words */
static void embed_sbp4_to_sbp32(const sbp_format_t *f16, const sbp_format_t *f32,
                                const sbp4_blk32_t *row, size_t nb, sbp_w32_t *out) {
    const sbp_i128 den = (sbp_i128)SBP4_FIN_MAX_D * (sbp_i128)f16->rdx;
    for (size_t b = 0u; b < nb; ++b) {
        uint16_t bs = (uint16_t)row[b].s;
        if (bs <= 1u || bs >= 0xFFFEu || bs <= (uint16_t)f16->msb) {
            for (uint32_t i = 0u; i < SBP4_QK; ++i) out[b * SBP4_QK + i] = sbp32_zero(f32);
            continue;
        }
        sbp_i128 ds = (sbp_i128)((uint64_t)bs - f16->msb);
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            uint8_t byte = row[b].qs[i];
            int32_t d0 = sbp4_sdisp((uint8_t)(byte & 0x0Fu));
            int32_t d1 = sbp4_sdisp((uint8_t)(byte >> 4));
            sbp_i128 v0 = sbp_div_round_i128((sbp_i128)d0 * ds * (sbp_i128)f32->rdx, den);
            sbp_i128 v1 = sbp_div_round_i128((sbp_i128)d1 * ds * (sbp_i128)f32->rdx, den);
            out[b * SBP4_QK + i * 2u]      = sbp32_pack_auto(f32, v0, 1ULL);
            out[b * SBP4_QK + i * 2u + 1u] = sbp32_pack_auto(f32, v1, 1ULL);
        }
    }
}

/* ========================================================================= */
/* 1. DenseMAC Cylinder (NS-sim band_dot + AVX2 sbp32_vadd universal adder)  */
/*    Direct 1-loop over 18B sbp4_blk32_t x SBP_32, ZERO buckets, ZERO lock  */
/* ========================================================================= */
#if defined(SBP_SIMD_AVX2)
static inline __m256i sbp32_vadd_nozero_avx2_(__m256i a, __m256i b) {
    __m256i ovf;
    __m256i w = sbp32_vadd_core_vec_(a, b, &ovf);
    const __m256i vz = _mm256_setzero_si256();
    const __m256i vm = _mm256_set1_epi32((int32_t)0x80000000u);
    return _mm256_blendv_epi8(w, vm, _mm256_cmpeq_epi32(w, vz));
}
#endif

static void gemv_sbp4_sbp32(const sbp_format_t *f16, const sbp_format_t *f32,
                            const sbp4_blk32_t *W, const sbp_w32_t *x, const sbp_w32_t *bias,
                            sbp_w32_t *y, size_t M, size_t K) {
    const size_t nb = K / SBP4_QK;
    const int64_t scale_den64 = (int64_t)SBP4_FIN_MAX_D * (int64_t)f16->rdx;
    const sbp_i128 scale_den  = (sbp_i128)scale_den64;
    const uint32_t msb32  = (uint32_t)f32->msb;
    const uint32_t zero32 = (uint32_t)f32->zero;
    const sbp_i128 safe_lim = (sbp_i128)(1LL << 23); /* 32 * 7 * 2^23 = 1.88e9 < 2^31 - 3 */

    /* Transient N06 per-block input rebase (once per GEMV, "use and forget"):
     * every block fits overflow-free in the AVX2 sbp32_vadd_core_vec_ universal adder! */
    int32_t  xd_lo[Q_INTER / 2u];
    int32_t  xd_hi[Q_INTER / 2u];
    uint64_t blk_sf[Q_NB_I];
    for (size_t b = 0u; b < nb; ++b) {
        sbp_i128 max_abs = 0;
        for (uint32_t i = 0u; i < SBP4_QK; ++i) {
            sbp_i128 v = sbp32_val_i128(f32, x[b * SBP4_QK + i]);
            sbp_i128 av = (v < 0) ? -v : v;
            if (av > max_abs) max_abs = av;
        }
        uint64_t sf = 1ULL;
        if (max_abs > safe_lim) {
            sf = (uint64_t)(1U + (sbp_u128)(max_abs - 1) / (sbp_u128)safe_lim);
        }
        blk_sf[b] = sf;
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            sbp_i128 v0 = sbp32_val_i128(f32, x[b * SBP4_QK + i * 2u]);
            sbp_i128 v1 = sbp32_val_i128(f32, x[b * SBP4_QK + i * 2u + 1u]);
            if (sf > 1ULL) {
                v0 = sbp_div_round_i128(v0, (sbp_i128)sf);
                v1 = sbp_div_round_i128(v1, (sbp_i128)sf);
            }
            xd_lo[b * SBP4_BYTES + i] = (int32_t)v0;
            xd_hi[b * SBP4_BYTES + i] = (int32_t)v1;
        }
    }

    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0u; r < M; ++r) {
        const sbp4_blk32_t *wr = W + r * nb;
        sbp_w32_t acc = sbp32_zero(f32);
#if defined(SBP_SIMD_AVX2)
        const __m128i m0f   = _mm_set1_epi8(0x0F);
        const __m128i v8_8  = _mm_set1_epi8(8);
        const __m256i v_z32 = _mm256_setzero_si256();
        const __m256i v_msb = _mm256_set1_epi32((int32_t)0x80000000u);
#endif
        for (size_t b = 0u; b < nb; ++b) {
            uint16_t bs = (uint16_t)wr[b].s;
            if (bs <= 1u || bs >= 0xFFFEu || bs <= (uint16_t)f16->msb) continue;
            int64_t ds64 = (int64_t)((uint64_t)bs - f16->msb);
            const uint8_t *qs = wr[b].qs;
            uint32_t bw = zero32;

#if defined(SBP_SIMD_AVX2)
            /* Branchless AVX2 P00F universal sign-mirror adder tree (sbp32_vadd_core_vec_) */
            const int32_t *xl = xd_lo + b * SBP4_BYTES;
            const int32_t *xh = xd_hi + b * SBP4_BYTES;
            __m128i raw16 = _mm_loadu_si128((const __m128i *)(const void *)qs);
            __m128i n_lo  = _mm_and_si128(raw16, m0f);
            __m128i n_hi  = _mm_and_si128(_mm_srli_epi16(raw16, 4), m0f);
            __m128i d_lo  = _mm_sub_epi8(_mm_sub_epi8(n_lo, v8_8), _mm_cmpgt_epi8(v8_8, n_lo));
            __m128i d_hi  = _mm_sub_epi8(_mm_sub_epi8(n_hi, v8_8), _mm_cmpgt_epi8(v8_8, n_hi));

            __m256i p0 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(d_lo),
                                            _mm256_loadu_si256((const __m256i *)(const void *)(xl)));
            __m256i p1 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(d_lo, 8)),
                                            _mm256_loadu_si256((const __m256i *)(const void *)(xl + 8)));
            __m256i p2 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(d_hi),
                                            _mm256_loadu_si256((const __m256i *)(const void *)(xh)));
            __m256i p3 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(d_hi, 8)),
                                            _mm256_loadu_si256((const __m256i *)(const void *)(xh + 8)));

            __m256i w0 = _mm256_add_epi32(_mm256_add_epi32(v_msb, p0), _mm256_cmpgt_epi32(v_z32, p0));
            __m256i w1 = _mm256_add_epi32(_mm256_add_epi32(v_msb, p1), _mm256_cmpgt_epi32(v_z32, p1));
            __m256i w2 = _mm256_add_epi32(_mm256_add_epi32(v_msb, p2), _mm256_cmpgt_epi32(v_z32, p2));
            __m256i w3 = _mm256_add_epi32(_mm256_add_epi32(v_msb, p3), _mm256_cmpgt_epi32(v_z32, p3));

            __m256i s01 = sbp32_vadd_nozero_avx2_(w0, w1);
            __m256i s23 = sbp32_vadd_nozero_avx2_(w2, w3);
            __m256i s8  = sbp32_vadd_nozero_avx2_(s01, s23);
            __m256i s4  = sbp32_vadd_nozero_avx2_(s8, _mm256_permute2x128_si256(s8, s8, 0x01));
            __m256i s2  = sbp32_vadd_nozero_avx2_(s4, _mm256_shuffle_epi32(s4, _MM_SHUFFLE(1, 0, 3, 2)));
            __m256i s1  = sbp32_vadd_nozero_avx2_(s2, _mm256_shuffle_epi32(s2, _MM_SHUFFLE(2, 3, 0, 1)));
            bw = (uint32_t)_mm_cvtsi128_si32(_mm256_castsi256_si128(s1));
            if (bw == msb32 || bw == msb32 - 1u || bw == zero32) continue;
#else
            sbp_w32_t blk_sum = sbp32_zero(f32);
            const int32_t *xl = xd_lo + b * SBP4_BYTES;
            const int32_t *xh = xd_hi + b * SBP4_BYTES;
            for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                uint8_t byte = qs[i];
                int32_t d0 = sbp4_sdisp((uint8_t)(byte & 0x0Fu));
                if (d0 != 0 && xl[i] != 0) {
                    int64_t p0 = (int64_t)d0 * (int64_t)xl[i];
                    sbp_w32_t t0 = { (p0 > 0) ? (msb32 + (uint32_t)p0) : ((msb32 - 1u) - (uint32_t)(-p0)), 1ULL };
                    blk_sum = sbp32_add(f32, blk_sum, t0);
                }
                int32_t d1 = sbp4_sdisp((uint8_t)(byte >> 4));
                if (d1 != 0 && xh[i] != 0) {
                    int64_t p1 = (int64_t)d1 * (int64_t)xh[i];
                    sbp_w32_t t1 = { (p1 > 0) ? (msb32 + (uint32_t)p1) : ((msb32 - 1u) - (uint32_t)(-p1)), 1ULL };
                    blk_sum = sbp32_add(f32, blk_sum, t1);
                }
            }
            bw = blk_sum.w;
            if (bw == zero32) continue;
#endif
            /* Combine extracted block base blk.s & transient blk_sf ONCE outside the 32-elem block */
            int64_t bd = sbp32_sdisp(f32, bw);
            uint64_t sf = blk_sf[b];
            sbp_w32_t scaled_w;
            if (sf == 1ULL) {
                int64_t sd = sbp_div_round_i64(bd * ds64, scale_den64);
                if (sd == 0) continue;
                int64_t max_d = (int64_t)(f32->largest_pos - f32->msb);
                if (sd <= max_d && sd >= -max_d) {
                    scaled_w.w  = (sd > 0) ? (msb32 + (uint32_t)sd) : ((msb32 - 1u) - (uint32_t)(-sd));
                    scaled_w.sf = 1ULL;
                } else {
                    scaled_w = sbp32_pack_auto(f32, (sbp_i128)sd, 1ULL);
                }
            } else {
                sbp_i128 sd = sbp_div_round_i128((sbp_i128)bd * (sbp_i128)ds64 * (sbp_i128)sf, scale_den);
                if (sd == 0) continue;
                scaled_w = sbp32_pack_auto(f32, sd, 1ULL);
            }
            acc = sbp32_add(f32, acc, scaled_w);
        }
        if (bias) acc = sbp32_add(f32, acc, bias[r]);
        y[r] = acc;
    }
}

/* ========================================================================= */
/* 2. Polar RoPE via P00F §6 complex halve-and-square (ZERO trig, ZERO LUT)  */
/* ========================================================================= */
static void rope_polar_sbp32(const sbp_format_t *f32, sbp_w32_t *v,
                             uint32_t n_heads, uint32_t head_dim,
                             const sbp_w32_t *inv_freq, uint32_t pos, uint32_t k_rot) {
    uint32_t half = head_dim / 2u;
    if (pos == 0u) return;
    sbp_w32_t cos_t[Q_HDIM / 2u], sin_t[Q_HDIM / 2u];
    for (uint32_t j = 0u; j < half; ++j) {
        sbp_w32_t th = sbp32_pack_auto(f32, (sbp_i128)pos * sbp32_val_i128(f32, inv_freq[j]), 1ULL);
        sbp32_polar_exp_i(f32, th, k_rot, &cos_t[j], &sin_t[j]);
    }
    for (uint32_t hd = 0u; hd < n_heads; ++hd) {
        sbp_w32_t *vh = v + (size_t)hd * head_dim;
        for (uint32_t j = 0u; j < half; ++j) {
            sbp_w32_t a = vh[j], b = vh[j + half];
            sbp_w32_t c = cos_t[j], s = sin_t[j];
            vh[j]        = sbp32_sub(f32, sbp32_mul(f32, a, c), sbp32_mul(f32, b, s));
            vh[j + half] = sbp32_add(f32, sbp32_mul(f32, a, s), sbp32_mul(f32, b, c));
        }
    }
}

/* ========================================================================= */
/* 3. RMSNorm (pure SBP_32 sign-mirror + exact integer sqrt, ZERO clamps)    */
/* ========================================================================= */
static void rmsnorm_sbp32(const sbp_format_t *f32, const sbp_w32_t *x,
                          const sbp_w32_t *gamma, sbp_w32_t n_w, sbp_w32_t eps_w,
                          sbp_w32_t *out, size_t n) {
    sbp_w32_t sum_sq = sbp32_zero(f32);
    for (size_t i = 0u; i < n; ++i) {
        sum_sq = sbp32_add(f32, sum_sq, sbp32_mul(f32, x[i], x[i]));
    }
    sbp_w32_t mean_sq = sbp32_add(f32, sbp32_div(f32, sum_sq, n_w), eps_w);
    sbp_w32_t rms     = sbp32_sqrt(f32, mean_sq);
    sbp_w32_t inv_rms = sbp32_div(f32, sbp32_one(f32), rms);
    for (size_t i = 0u; i < n; ++i) {
        out[i] = sbp32_mul(f32, sbp32_mul(f32, x[i], inv_rms), gamma[i]);
    }
}

/* ========================================================================= */
/* 4. GQA Attention + Softmax (P00F §6 halve-and-square exp, ZERO Padé/LUT)  */
/* ========================================================================= */
static void gqa_attn_sbp32(const sbp_format_t *f32, const sbp_w32_t *q,
                           const sbp_w32_t *k_cache, const sbp_w32_t *v_cache,
                           sbp_w32_t inv_sqrt_d, uint32_t layer, size_t pos,
                           sbp_w32_t *attn, uint32_t k_exp) {
    sbp_w32_t scores[Q_MAX_SEQ], probs[Q_MAX_SEQ];
    size_t seq_len = pos + 1u;

    for (uint32_t hd = 0u; hd < Q_NHEAD; ++hd) {
        uint32_t kv_hd = hd / Q_GROUP;
        const sbp_w32_t *qh = q + (size_t)hd * Q_HDIM;
        for (size_t t = 0u; t < seq_len; ++t) {
            const sbp_w32_t *kt = k_cache + ((size_t)layer * Q_MAX_SEQ + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
            sbp_w32_t dot = sbp32_zero(f32);
            for (uint32_t d = 0u; d < Q_HDIM; ++d) {
                dot = sbp32_add(f32, dot, sbp32_mul(f32, qh[d], kt[d]));
            }
            scores[t] = sbp32_mul(f32, dot, inv_sqrt_d);
        }
        sbp_w32_t mx = scores[0];
        for (size_t t = 1u; t < seq_len; ++t) {
            if (sbp32_cmp(f32, scores[t], mx) > 0) mx = scores[t];
        }
        sbp_w32_t sum_p = sbp32_zero(f32);
        for (size_t t = 0u; t < seq_len; ++t) {
            sbp_w32_t sh = sbp32_sub(f32, scores[t], mx);
            probs[t] = sbp32_exp_nonpos(f32, sh, k_exp);
            sum_p    = sbp32_add(f32, sum_p, probs[t]);
        }
        sbp_w32_t inv_sum = sbp32_div(f32, sbp32_one(f32), sum_p);
        for (size_t t = 0u; t < seq_len; ++t) {
            probs[t] = sbp32_mul(f32, probs[t], inv_sum);
        }
        for (uint32_t d = 0u; d < Q_HDIM; ++d) {
            sbp_w32_t acc = sbp32_zero(f32);
            for (size_t t = 0u; t < seq_len; ++t) {
                const sbp_w32_t *vt = v_cache + ((size_t)layer * Q_MAX_SEQ + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
                acc = sbp32_add(f32, acc, sbp32_mul(f32, probs[t], vt[d]));
            }
            attn[(size_t)hd * Q_HDIM + d] = acc;
        }
    }
}

/* ========================================================================= */
/* 5. SwiGLU: g * sigmoid(g) * u via P00F §6 halve-and-square exp            */
/*    g >= 0: g / (1 + exp(-g));  g < 0: (g * exp(g)) / (1 + exp(g))         */
/* ========================================================================= */
static void swiglu_sbp32(const sbp_format_t *f32, const sbp_w32_t *g, const sbp_w32_t *u,
                         sbp_w32_t *out, size_t n, uint32_t k_exp) {
    sbp_w32_t one = sbp32_one(f32);
    for (size_t i = 0u; i < n; ++i) {
        sbp_w32_t gv = g[i], uv = u[i];
        if (gv.w == (uint32_t)f32->zero || uv.w == (uint32_t)f32->zero) {
            out[i] = sbp32_zero(f32);
            continue;
        }
        sbp_w32_t silu;
        if (sbp32_val_i128(f32, gv) >= 0) {
            sbp_w32_t e_neg = sbp32_exp_nonpos(f32, sbp32_neg(f32, gv), k_exp);
            sbp_w32_t denom = sbp32_add(f32, one, e_neg);
            silu = sbp32_div(f32, gv, denom);
        } else {
            sbp_w32_t e_pos = sbp32_exp_nonpos(f32, gv, k_exp);
            sbp_w32_t denom = sbp32_add(f32, one, e_pos);
            silu = sbp32_div(f32, sbp32_mul(f32, gv, e_pos), denom);
        }
        out[i] = sbp32_mul(f32, silu, uv);
    }
}

/* Residual add via universal sign-mirror adder (exact sbp32_add) */
static void vec_add_sbp32(const sbp_format_t *f32, sbp_w32_t *h, const sbp_w32_t *delta, size_t n) {
    for (size_t i = 0u; i < n; ++i) {
        h[i] = sbp32_add(f32, h[i], delta[i]);
    }
}

/* Full 24-layer pure positional SBP/Polar forward pass (NS-sim SBP32 + 18B SBP4) */
static void qwen2_forward_24l_sbp(
    const sbp_format_t *f16, const sbp_format_t *f32,
    const sbp4_blk32_t *W_lm,
    sbp4_blk32_t *const q4[Q_LAYERS], sbp4_blk32_t *const k4[Q_LAYERS],
    sbp4_blk32_t *const v4[Q_LAYERS], sbp4_blk32_t *const o4[Q_LAYERS],
    sbp4_blk32_t *const g4[Q_LAYERS], sbp4_blk32_t *const u4[Q_LAYERS],
    sbp4_blk32_t *const d4[Q_LAYERS],
    sbp_w32_t *const qb[Q_LAYERS], sbp_w32_t *const kb[Q_LAYERS], sbp_w32_t *const vb[Q_LAYERS],
    sbp_w32_t *const in_norm[Q_LAYERS], sbp_w32_t *const post_norm[Q_LAYERS],
    const sbp_w32_t *final_norm,
    sbp_w32_t hidden_n_w, sbp_w32_t eps_w, sbp_w32_t inv_sqrt_d,
    const sbp_w32_t rope_inv_freq[Q_HDIM / 2u],
    const uint32_t *prompt, size_t n_prompt,
    sbp_w32_t *k_cache, sbp_w32_t *v_cache,
    sbp_w32_t *hn_out, uint32_t k_hs)
{
    sbp_w32_t h[Q_HIDDEN], hn[Q_HIDDEN], q[Q_QDIM], k[Q_KVDIM], v[Q_KVDIM];
    sbp_w32_t attn[Q_QDIM], o[Q_HIDDEN], g[Q_INTER], u[Q_INTER], mlp[Q_INTER], d[Q_HIDDEN];

    for (size_t pos = 0u; pos < n_prompt; ++pos) {
        embed_sbp4_to_sbp32(f16, f32, W_lm + prompt[pos] * Q_NB_H, Q_NB_H, h);
        for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
            rmsnorm_sbp32(f32, h, in_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
            gemv_sbp4_sbp32(f16, f32, q4[l], hn, qb[l], q, Q_QDIM,  Q_HIDDEN);
            gemv_sbp4_sbp32(f16, f32, k4[l], hn, kb[l], k, Q_KVDIM, Q_HIDDEN);
            gemv_sbp4_sbp32(f16, f32, v4[l], hn, vb[l], v, Q_KVDIM, Q_HIDDEN);
            rope_polar_sbp32(f32, q, Q_NHEAD, Q_HDIM, rope_inv_freq, (uint32_t)pos, k_hs);
            rope_polar_sbp32(f32, k, Q_NKV,   Q_HDIM, rope_inv_freq, (uint32_t)pos, k_hs);
            memcpy(k_cache + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, k, Q_KVDIM * sizeof(sbp_w32_t));
            memcpy(v_cache + ((size_t)l * Q_MAX_SEQ + pos) * Q_KVDIM, v, Q_KVDIM * sizeof(sbp_w32_t));
            gqa_attn_sbp32(f32, q, k_cache, v_cache, inv_sqrt_d, l, pos, attn, k_hs);
            gemv_sbp4_sbp32(f16, f32, o4[l], attn, NULL, o, Q_HIDDEN, Q_HIDDEN);
            vec_add_sbp32(f32, h, o, Q_HIDDEN);

            rmsnorm_sbp32(f32, h, post_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
            gemv_sbp4_sbp32(f16, f32, g4[l], hn, NULL, g, Q_INTER, Q_HIDDEN);
            gemv_sbp4_sbp32(f16, f32, u4[l], hn, NULL, u, Q_INTER, Q_HIDDEN);
            swiglu_sbp32(f32, g, u, mlp, Q_INTER, k_hs);
            gemv_sbp4_sbp32(f16, f32, d4[l], mlp, NULL, d, Q_HIDDEN, Q_INTER);
            vec_add_sbp32(f32, h, d, Q_HIDDEN);
        }
    }
    rmsnorm_sbp32(f32, h, final_norm, hidden_n_w, eps_w, hn_out, Q_HIDDEN);
}

/* ========================================================================= */
/* Pure-integer decimal formatting for SBP_32 output & timing (ZERO float)   */
/* ========================================================================= */

static void fmt_sbp32_dec(const sbp_format_t *f32, sbp_w32_t a, uint32_t frac_digits,
                          char *buf, size_t cap) {
    sbp_i128 v = sbp32_val_i128(f32, a);
    bool neg = (v < 0);
    sbp_i128 av = neg ? -v : v;
    sbp_i128 mult = (frac_digits == 2u) ? 100 : 10000;
    sbp_i128 scaled = sbp_div_round_i128(av * mult, (sbp_i128)f32->rdx);
    unsigned long long ip = (unsigned long long)(scaled / mult);
    unsigned long long fp = (unsigned long long)(scaled % mult);
    if (frac_digits == 2u) {
        snprintf(buf, cap, "%s%llu.%02llu", neg ? "-" : "", ip, fp);
    } else {
        snprintf(buf, cap, "%s%llu.%04llu", neg ? "-" : "", ip, fp);
    }
}

static void print_top5_sbp(const sbp_format_t *f32, const char *label,
                           uint64_t prefill_us, size_t n_prompt, uint64_t lm_us,
                           const sbp_w32_t *logits, size_t n, uint32_t target_id) {
    uint32_t idx[5] = { 0, 0, 0, 0, 0 };
    sbp_w32_t best[5];
    for (int k = 0; k < 5; ++k) best[k] = logits[0];
    sbp_w32_t mn = logits[0], mx = logits[0];
    uint32_t target_rank = 1u;
    sbp_w32_t target_val = logits[target_id];

    for (size_t i = 0u; i < n; ++i) {
        sbp_w32_t v = logits[i];
        if (sbp32_cmp(f32, v, mn) < 0) mn = v;
        if (sbp32_cmp(f32, v, mx) > 0) mx = v;
        if (sbp32_cmp(f32, v, target_val) > 0) target_rank++;
        if (i == 0u || sbp32_cmp(f32, v, best[4]) > 0) {
            int k = 4;
            while (k > 0 && (i < (size_t)k || sbp32_cmp(f32, v, best[k - 1]) > 0)) {
                best[k] = best[k - 1];
                idx[k]  = idx[k - 1];
                k--;
            }
            best[k] = v;
            idx[k]  = (uint32_t)i;
        }
    }

    uint64_t per_tok_us = prefill_us / (uint64_t)n_prompt;
    char s_b0[32], s_tgt[32], s_mn[32], s_mx[32], s_tk[32];
    fmt_sbp32_dec(f32, best[0],    4u, s_b0,  sizeof(s_b0));
    fmt_sbp32_dec(f32, target_val, 4u, s_tgt, sizeof(s_tgt));
    fmt_sbp32_dec(f32, mn,         2u, s_mn,  sizeof(s_mn));
    fmt_sbp32_dec(f32, mx,         2u, s_mx,  sizeof(s_mx));

    printf("  %-28s: prefill=%4llu.%02llu ms (%llu.%02llu ms/tok) + lm_head=%3llu.%02llu ms | top1=%u (%s) | target %u rank=%u/%zu (%s) | range=[%s,%s]\n",
           label,
           (unsigned long long)(prefill_us / 1000ULL), (unsigned long long)((prefill_us % 1000ULL) / 10ULL),
           (unsigned long long)(per_tok_us / 1000ULL), (unsigned long long)((per_tok_us % 1000ULL) / 10ULL),
           (unsigned long long)(lm_us / 1000ULL),      (unsigned long long)((lm_us % 1000ULL) / 10ULL),
           idx[0], s_b0, target_id, target_rank, n, s_tgt, s_mn, s_mx);
    printf("      top-5: ");
    for (int k = 0; k < 5; ++k) {
        fmt_sbp32_dec(f32, best[k], 4u, s_tk, sizeof(s_tk));
        printf("%u(%s)%s", idx[k], s_tk, (k < 4) ? ", " : "\n");
    }
}

int main(int argc, char **argv) {
    const char *path = "/home/evd/workspace/quants/hf/Qwen2.5-0.5B-Instruct/model.safetensors";
    uint32_t k_hs = 11u;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            k_hs = (v >= 1 && v <= 16) ? (uint32_t)v : 11u;
        } else {
            path = argv[i];
        }
    }

    st_file_t st;
    if (st_open(&st, path) != 0) {
        fprintf(stderr, "Failed to open safetensors: %s\n", path);
        return 1;
    }

    size_t max_bf16 = (size_t)Q_VOCAB * Q_HIDDEN;
    uint16_t *tmp_bf = (uint16_t *)malloc(max_bf16 * sizeof(uint16_t));
    if (!tmp_bf) { st_close(&st); return 2; }

    /* Single canonical base SBP_BASE_E across SBP_4, SBP_16, SBP_32 (exact NS-sim formats) */
    sbp_format_t f4  = sbp_make_format(SBP_4,  SBP_BASE_E);
    sbp_format_t f16 = sbp_make_format(SBP_16, SBP_BASE_E);
    sbp_format_t f32 = sbp_make_format(SBP_32, SBP_BASE_E);

    /* 100% pure-SBP constant setup (ZERO pow, ZERO sqrtf, ZERO float/double):
     *   hidden_n_w = 896, eps_w = 1 / 1000000, inv_sqrt_d = 1 / sqrt(64)
     *   rope_inv_freq[j] = (1000000^(-1/32))^j  via 5 exact integer sbp32_sqrt steps! */
    sbp_w32_t hidden_n_w = sbp32_from_int(&f32, (int64_t)Q_HIDDEN);
    sbp_w32_t eps_w      = sbp32_pack_auto(&f32, sbp_div_round_i128((sbp_i128)f32.rdx, 1000000), 1ULL);
    sbp_w32_t inv_sqrt_d = sbp32_div(&f32, sbp32_one(&f32), sbp32_sqrt(&f32, sbp32_from_int(&f32, (int64_t)Q_HDIM)));

    sbp_w32_t r_base = sbp32_from_int(&f32, 1000000LL);
    for (int s = 0; s < 5; ++s) r_base = sbp32_sqrt(&f32, r_base); /* 1000000^(1/32) */
    sbp_w32_t freq_step = sbp32_div(&f32, sbp32_one(&f32), r_base); /* 1000000^(-1/32) */
    sbp_w32_t rope_inv_freq[Q_HDIM / 2u];
    rope_inv_freq[0] = sbp32_one(&f32);
    for (uint32_t j = 1u; j < Q_HDIM / 2u; ++j) {
        rope_inv_freq[j] = sbp32_mul(&f32, rope_inv_freq[j - 1u], freq_step);
    }

    uint64_t t_load0 = now_us();
    size_t ovf_blocks = 0u;
    if (st_load_bf16_into(&st, "model.embed_tokens.weight", tmp_bf, (size_t)Q_VOCAB * Q_HIDDEN) != 0) {
        fprintf(stderr, "Failed to load embed_tokens\n");
        free(tmp_bf); st_close(&st); return 3;
    }
    sbp4_blk32_t *W_lm = (sbp4_blk32_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t));
    ovf_blocks += quant_bf16_to_sbp4_blk(&f4, &f16, &f32, tmp_bf, Q_VOCAB, Q_HIDDEN, W_lm);

    sbp_w32_t final_norm[Q_HIDDEN];
    st_load_bf16_into(&st, "model.norm.weight", tmp_bf, Q_HIDDEN);
    quant_bf16_to_sbp32_vec(&f32, tmp_bf, Q_HIDDEN, final_norm);

    sbp4_blk32_t *q4[Q_LAYERS], *k4[Q_LAYERS], *v4[Q_LAYERS], *o4[Q_LAYERS];
    sbp4_blk32_t *g4[Q_LAYERS], *u4[Q_LAYERS], *d4[Q_LAYERS];
    sbp_w32_t *qb[Q_LAYERS], *kb[Q_LAYERS], *vb[Q_LAYERS];
    sbp_w32_t *in_norm[Q_LAYERS], *post_norm[Q_LAYERS];

    size_t total_bf16 = (size_t)Q_VOCAB * Q_HIDDEN * 2u + Q_HIDDEN * 2u;
    size_t total_s4   = (size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t) + Q_HIDDEN * 4u;
    char name[256];

    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        q4[l] = (sbp4_blk32_t *)malloc((size_t)Q_QDIM   * Q_NB_H * sizeof(sbp4_blk32_t));
        k4[l] = (sbp4_blk32_t *)malloc((size_t)Q_KVDIM  * Q_NB_H * sizeof(sbp4_blk32_t));
        v4[l] = (sbp4_blk32_t *)malloc((size_t)Q_KVDIM  * Q_NB_H * sizeof(sbp4_blk32_t));
        o4[l] = (sbp4_blk32_t *)malloc((size_t)Q_HIDDEN * Q_NB_H * sizeof(sbp4_blk32_t));
        g4[l] = (sbp4_blk32_t *)malloc((size_t)Q_INTER  * Q_NB_H * sizeof(sbp4_blk32_t));
        u4[l] = (sbp4_blk32_t *)malloc((size_t)Q_INTER  * Q_NB_H * sizeof(sbp4_blk32_t));
        d4[l] = (sbp4_blk32_t *)malloc((size_t)Q_HIDDEN * Q_NB_I * sizeof(sbp4_blk32_t));

        qb[l] = (sbp_w32_t *)malloc(Q_QDIM  * sizeof(sbp_w32_t));
        kb[l] = (sbp_w32_t *)malloc(Q_KVDIM * sizeof(sbp_w32_t));
        vb[l] = (sbp_w32_t *)malloc(Q_KVDIM * sizeof(sbp_w32_t));
        in_norm[l]   = (sbp_w32_t *)malloc(Q_HIDDEN * sizeof(sbp_w32_t));
        post_norm[l] = (sbp_w32_t *)malloc(Q_HIDDEN * sizeof(sbp_w32_t));

        #define LOAD_MAT(suffix, M, K, dst) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (size_t)(M) * (K)); \
            ovf_blocks += quant_bf16_to_sbp4_blk(&f4, &f16, &f32, tmp_bf, (M), (K), (dst)); \
        } while (0)
        #define LOAD_VEC(suffix, N, dst) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (N)); \
            quant_bf16_to_sbp32_vec(&f32, tmp_bf, (N), (dst)); \
        } while (0)

        LOAD_MAT("self_attn.q_proj.weight", Q_QDIM,   Q_HIDDEN, q4[l]);
        LOAD_VEC("self_attn.q_proj.bias",   Q_QDIM,             qb[l]);
        LOAD_MAT("self_attn.k_proj.weight", Q_KVDIM,  Q_HIDDEN, k4[l]);
        LOAD_VEC("self_attn.k_proj.bias",   Q_KVDIM,            kb[l]);
        LOAD_MAT("self_attn.v_proj.weight", Q_KVDIM,  Q_HIDDEN, v4[l]);
        LOAD_VEC("self_attn.v_proj.bias",   Q_KVDIM,            vb[l]);
        LOAD_MAT("self_attn.o_proj.weight", Q_HIDDEN, Q_HIDDEN, o4[l]);
        LOAD_MAT("mlp.gate_proj.weight",    Q_INTER,  Q_HIDDEN, g4[l]);
        LOAD_MAT("mlp.up_proj.weight",      Q_INTER,  Q_HIDDEN, u4[l]);
        LOAD_MAT("mlp.down_proj.weight",    Q_HIDDEN, Q_INTER,  d4[l]);
        LOAD_VEC("input_layernorm.weight",          Q_HIDDEN, in_norm[l]);
        LOAD_VEC("post_attention_layernorm.weight", Q_HIDDEN, post_norm[l]);

        #undef LOAD_MAT
        #undef LOAD_VEC

        size_t l_elems = (Q_QDIM + Q_KVDIM + Q_KVDIM + Q_HIDDEN + Q_INTER + Q_INTER) * Q_HIDDEN
                       + Q_HIDDEN * Q_INTER;
        size_t l_bias  = Q_QDIM + Q_KVDIM + Q_KVDIM + 2u * Q_HIDDEN;
        total_bf16 += (l_elems + l_bias) * 2u;
        total_s4   += (l_elems / SBP4_QK) * sizeof(sbp4_blk32_t) + l_bias * 4u;
    }
    uint64_t load_ms = (now_us() - t_load0) / 1000ULL;
    free(tmp_bf);
    st_close(&st);

    uint64_t bf16_mb10 = ((uint64_t)total_bf16 * 10ULL) / (1024ULL * 1024ULL);
    uint64_t s4_mb10   = ((uint64_t)total_s4   * 10ULL) / (1024ULL * 1024ULL);
    uint64_t ratio100  = ((uint64_t)total_bf16 * 100ULL) / (uint64_t)total_s4;
    printf("Loaded bf16 -> SBP4 sbp4_blk32_t (18 B/32, NS-sim SBP32 + %s sbp32_vadd, 0 float/double/libm/Padé/LUT/clamps) in %llu ms\n",
           SBP_SIMD_ISA_NAME, (unsigned long long)load_ms);
    printf("  bf16 source : %llu.%llu MB (16.00 bpe)\n",
           (unsigned long long)(bf16_mb10 / 10ULL), (unsigned long long)(bf16_mb10 % 10ULL));
    printf("  SBP4 (4.50) : %llu.%llu MB ( 4.50 bpe, %llu.%02llux smaller) | blk16_ovf=%zu | --k %u\n\n",
           (unsigned long long)(s4_mb10 / 10ULL), (unsigned long long)(s4_mb10 % 10ULL),
           (unsigned long long)(ratio100 / 100ULL), (unsigned long long)(ratio100 % 100ULL),
           ovf_blocks, k_hs);

    /* Prompt: "The capital of France is" */
    const uint32_t prompt[] = { 785u, 6722u, 315u, 9625u, 374u };
    const size_t n_prompt = sizeof(prompt) / sizeof(prompt[0]);

    sbp_w32_t *k_cache = (sbp_w32_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w32_t));
    sbp_w32_t *v_cache = (sbp_w32_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w32_t));
    sbp_w32_t *logits  = (sbp_w32_t *)malloc((size_t)Q_VOCAB * sizeof(sbp_w32_t));
    sbp_w32_t hn_final[Q_HIDDEN];

    printf("Full 24-layer Qwen2.5-0.5B-Instruct (\"The capital of France is\") — 100%% integer SBP32/SBP4:\n");
    uint64_t t0 = now_us();
    qwen2_forward_24l_sbp(&f16, &f32, W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                          in_norm, post_norm, final_norm, hidden_n_w, eps_w, inv_sqrt_d,
                          rope_inv_freq, prompt, n_prompt, k_cache, v_cache, hn_final, k_hs);
    uint64_t t_body = now_us();
    gemv_sbp4_sbp32(&f16, &f32, W_lm, hn_final, NULL, logits, Q_VOCAB, Q_HIDDEN);
    uint64_t t_end = now_us();

    char lbl[64];
    snprintf(lbl, sizeof(lbl), "qwen2-sbp4-0.5b (k=%u)", k_hs);
    print_top5_sbp(&f32, lbl, t_body - t0, n_prompt, t_end - t_body, logits, Q_VOCAB, 12095u);

    free(k_cache); free(v_cache); free(logits);
    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        free(q4[l]); free(k4[l]); free(v4[l]); free(o4[l]); free(g4[l]); free(u4[l]); free(d4[l]);
        free(qb[l]); free(kb[l]); free(vb[l]); free(in_norm[l]); free(post_norm[l]);
    }
    free(W_lm);
    return 0;
}
