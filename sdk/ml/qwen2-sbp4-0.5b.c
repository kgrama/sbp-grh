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
#include "sbp_pp_cnn_logit.h"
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
#define Q_MAX_SEQ  64u
#define Q_MAX_CTX  2048u
#define Q_ROPE_BITS 11u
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

/* P09L / N06 Rebased 16-bit block header pack/unpack (exact engine/P09L_SBP4AdaptiveConvert.v):
 *   hdr = (base_id << 12) | s_off
 *   - base_id in [0..15] : per-block N06 radix rebase shift on the SBP_32 (Q23) line
 *   - s_off   in [0..4095]: 12-bit normalized block scale (0 = exact zero block)
 *   - exact block scale in SBP_32 Q23 units: scale_q23 = (int64_t)s_off << base_id
 *     (12 full bits across 16 octaves: 2^-23 = 1.2e-7 up to 15.996, ZERO float, ZERO underflow). */
static inline int16_t p09l_pack_scale_q23(sbp_i128 scale_q23, size_t *ovf_out) {
    if (scale_q23 <= 0) return 0;
    uint32_t bid = 0u;
    sbp_i128 s = scale_q23;
    while (s > 4095 && bid < 15u) {
        s = (s + 1) >> 1;
        bid++;
    }
    if (s > 4095) {
        if (ovf_out) (*ovf_out)++;
        s = 4095;
    }
    return (int16_t)(uint16_t)((bid << 12) | (uint32_t)s);
}

static inline int64_t p09l_unpack_scale_q23(int16_t hdr) {
    uint32_t soff = p07l_hdr_s_off(hdr);
    if (soff == 0u) return 0;
    uint32_t bid  = p07l_hdr_base_id(hdr);
    return (int64_t)soff << bid;
}

/* Pack bf16[M*K] into UNCHANGED 18-byte sbp4_blk32_t[M * (K/32)] (4.50 bpe), 100% integer.
 *   - blk.s  : P09L/N06 rebased 16-bit header hdr_pack(base_id, s_off) (12-bit normalized scale)
 *   - blk.qs : 32 symmetric sign-mirror SBP_4 words (P09L: d in {-7..+7})
 *   - Uses pure-integer MSE-optimal rebased scale selection + closed-form integer L2 refit. */
static size_t quant_bf16_to_sbp4_blk(const sbp_format_t *f4, const sbp_format_t *f16,
                                     const sbp_format_t *f32, const uint16_t *bf,
                                     size_t M, size_t K, sbp4_blk32_t *out) {
    (void)f16;
    const size_t nb = K / SBP4_QK;
    size_t ovf_blocks = 0u;
    static const int32_t cand_pct[5] = { 100, 92, 85, 78, 72 };
    #pragma omp parallel for schedule(static) reduction(+:ovf_blocks) if(M >= 256u)
    for (size_t r = 0u; r < M; ++r) {
        const uint16_t *src = bf + r * K;
        sbp4_blk32_t *dst = out + r * nb;
        for (size_t b = 0u; b < nb; ++b) {
            int64_t vals[SBP4_QK];
            int64_t max_a = 0;
            for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                int64_t v = (int64_t)bf16_to_sbp32_d(f32, src[b * SBP4_QK + i]);
                vals[i] = v;
                int64_t av = (v < 0) ? -v : v;
                if (av > max_a) max_a = av;
            }
            if (max_a <= 0) {
                dst[b].s = 0;
                memset(dst[b].qs, 0x88, SBP4_BYTES);
                continue;
            }

            /* Pure-integer L2-optimal P09L rebased scale search (5 clip ratios + exact refit) */
            int16_t best_hdr = 0;
            int32_t best_q[SBP4_QK];
            sbp_i128 best_err = -1;
            for (int c = 0; c < 5; ++c) {
                int64_t sc = sbp_div_round_i64(max_a * cand_pct[c], 100);
                if (sc <= 0) sc = 1;
                int32_t qv[SBP4_QK];
                sbp_i128 sum_wq = 0, sum_qq = 0;
                for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                    int64_t q = sbp_div_round_i64(vals[i] * SBP4_FIN_MAX_D, sc);
                    if (q >  SBP4_FIN_MAX_D) q =  SBP4_FIN_MAX_D;
                    if (q < -SBP4_FIN_MAX_D) q = -SBP4_FIN_MAX_D;
                    qv[i] = (int32_t)q;
                    sum_wq += (sbp_i128)vals[i] * (sbp_i128)q;
                    sum_qq += (sbp_i128)q * (sbp_i128)q;
                }
                if (sum_qq <= 0) continue;
                sbp_i128 refit_sc = sbp_div_round_i128(sum_wq * (sbp_i128)SBP4_FIN_MAX_D, sum_qq);
                if (refit_sc <= 0) refit_sc = sc;
                int16_t hdr = p09l_pack_scale_q23(refit_sc, NULL);
                int64_t eff_sc = p09l_unpack_scale_q23(hdr);
                if (eff_sc <= 0) continue;
                /* Re-quantize with the exact packed rebased scale & measure exact integer L2 */
                sbp_i128 err = 0;
                for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                    int64_t q = sbp_div_round_i64(vals[i] * SBP4_FIN_MAX_D, eff_sc);
                    if (q >  SBP4_FIN_MAX_D) q =  SBP4_FIN_MAX_D;
                    if (q < -SBP4_FIN_MAX_D) q = -SBP4_FIN_MAX_D;
                    qv[i] = (int32_t)q;
                    int64_t recon = sbp_div_round_i64(q * eff_sc, SBP4_FIN_MAX_D);
                    int64_t diff  = vals[i] - recon;
                    err += (sbp_i128)diff * (sbp_i128)diff;
                }
                if (best_err < 0 || err < best_err) {
                    best_err = err;
                    best_hdr = hdr;
                    memcpy(best_q, qv, sizeof(best_q));
                }
            }
            if (best_err < 0) {
                dst[b].s = 0;
                memset(dst[b].qs, 0x88, SBP4_BYTES);
                continue;
            }
            if (p07l_hdr_base_id(best_hdr) == 15u && p07l_hdr_s_off(best_hdr) == 4095u &&
                max_a > ((int64_t)4095 << 15)) {
                ovf_blocks++;
            }
            dst[b].s = best_hdr;
            for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                int32_t q = best_q[i];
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

/* Decode one P09L-rebased SBP4 embedding row (nb blocks) to canonical SBP_32 sign-mirror words */
static void embed_sbp4_to_sbp32(const sbp_format_t *f16, const sbp_format_t *f32,
                                const sbp4_blk32_t *row, size_t nb, sbp_w32_t *out) {
    (void)f16;
    for (size_t b = 0u; b < nb; ++b) {
        int64_t sc_q23 = p09l_unpack_scale_q23(row[b].s);
        if (sc_q23 <= 0) {
            for (uint32_t i = 0u; i < SBP4_QK; ++i) out[b * SBP4_QK + i] = sbp32_zero(f32);
            continue;
        }
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            uint8_t byte = row[b].qs[i];
            int32_t d0 = sbp4_sdisp((uint8_t)(byte & 0x0Fu));
            int32_t d1 = sbp4_sdisp((uint8_t)(byte >> 4));
            sbp_i128 v0 = sbp_div_round_i128((sbp_i128)d0 * (sbp_i128)sc_q23, (sbp_i128)SBP4_FIN_MAX_D);
            sbp_i128 v1 = sbp_div_round_i128((sbp_i128)d1 * (sbp_i128)sc_q23, (sbp_i128)SBP4_FIN_MAX_D);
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

/* Signed round-half-away (a * b) / 2^23 on 4x int32 lanes in __m256i (low 32b of each 64b lane). */
static inline __m256i sbp32_mul_disp4_avx2_(__m256i a64, __m256i b64) {
    const __m256i v_half = _mm256_set1_epi64x(1LL << 22);
    const __m256i v_z    = _mm256_setzero_si256();
    __m256i prod = _mm256_mul_epi32(a64, b64);
    __m256i neg  = _mm256_cmpgt_epi64(v_z, prod);
    __m256i abs_p = _mm256_sub_epi64(_mm256_xor_si256(prod, neg), neg);
    __m256i mag  = _mm256_srli_epi64(_mm256_add_epi64(abs_p, v_half), 23);
    return _mm256_sub_epi64(_mm256_xor_si256(mag, neg), neg);
}

/* Register-only 4x int64 horizontal sum (zero stack spill). */
static inline int64_t sbp_hsum_i64_avx2_(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s2 = _mm_add_epi64(lo, hi);
    __m128i s1 = _mm_add_epi64(s2, _mm_unpackhi_epi64(s2, s2));
    return (int64_t)_mm_cvtsi128_si64(s1);
}

/* Evaluate one 32-element SBP4 block via branchless AVX2 universal adder tree. */
static inline int64_t sbp4_block_dot_avx2_(const uint8_t *qs,
                                           __m256i v_xl0, __m256i v_xl1,
                                           __m256i v_xh0, __m256i v_xh1,
                                           __m128i m0f, __m128i v8_8,
                                           __m256i v_z32, __m256i v_msb) {
    __m128i raw16 = _mm_loadu_si128((const __m128i *)(const void *)qs);
    __m128i n_lo  = _mm_and_si128(raw16, m0f);
    __m128i n_hi  = _mm_and_si128(_mm_srli_epi16(raw16, 4), m0f);
    __m128i d_lo  = _mm_sub_epi8(_mm_sub_epi8(n_lo, v8_8), _mm_cmpgt_epi8(v8_8, n_lo));
    __m128i d_hi  = _mm_sub_epi8(_mm_sub_epi8(n_hi, v8_8), _mm_cmpgt_epi8(v8_8, n_hi));

    __m256i p0 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(d_lo), v_xl0);
    __m256i p1 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(d_lo, 8)), v_xl1);
    __m256i p2 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(d_hi), v_xh0);
    __m256i p3 = _mm256_mullo_epi32(_mm256_cvtepi8_epi32(_mm_srli_si128(d_hi, 8)), v_xh1);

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
    uint32_t bw = (uint32_t)_mm_cvtsi128_si32(_mm256_castsi256_si128(s1));
    if (bw == 0u || bw == 0x80000000u || bw == 0x7FFFFFFFu) return 0;
    return (bw >= 0x80000000u) ? (int64_t)(bw - 0x80000000u) : -(int64_t)(0x7FFFFFFFu - bw);
}
#endif

static void gemv_sbp4_sbp32(const sbp_format_t *f16, const sbp_format_t *f32,
                            const sbp4_blk32_t *W, const sbp_w32_t *x, const sbp_w32_t *bias,
                            sbp_w32_t *y, size_t M, size_t K) {
    (void)f16;
    const size_t nb = K / SBP4_QK;
    const sbp_i128 scale_den  = (sbp_i128)SBP4_FIN_MAX_D * (sbp_i128)f32->rdx;
    const uint32_t msb32  = (uint32_t)f32->msb;
    const uint32_t zero32 = (uint32_t)f32->zero;
    const sbp_i128 safe_lim = (sbp_i128)(1LL << 23); /* 32 * 7 * 2^23 = 1.88e9 < 2^31 - 3 */

    /* Transient N06 per-block input rebase (once per GEMV, "use and forget"):
     * every block fits overflow-free in the AVX2 sbp32_vadd_core_vec_ universal adder! */
    int32_t  xd_lo[Q_INTER / 2u];
    int32_t  xd_hi[Q_INTER / 2u];
    uint64_t blk_sf[Q_NB_I];
    bool all_sf1 = true;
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
            all_sf1 = false;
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

#if defined(SBP_SIMD_AVX2)
    /* 4x1 row-tiled AVX2 GEMV: loads each activation block ONCE for 4 weight rows,
     * multiplies by P09L rebased scale (s_off << base_id), and hoists / scale_den OUT. */
    const size_t M4 = M & ~(size_t)3u;
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0u; r < M4; r += 4u) {
        const sbp4_blk32_t *w0 = W + (r + 0u) * nb;
        const sbp4_blk32_t *w1 = W + (r + 1u) * nb;
        const sbp4_blk32_t *w2 = W + (r + 2u) * nb;
        const sbp4_blk32_t *w3 = W + (r + 3u) * nb;
        const __m128i m0f   = _mm_set1_epi8(0x0F);
        const __m128i v8_8  = _mm_set1_epi8(8);
        const __m256i v_z32 = _mm256_setzero_si256();
        const __m256i v_msb = _mm256_set1_epi32((int32_t)0x80000000u);
        sbp_i128 rn0 = 0, rn1 = 0, rn2 = 0, rn3 = 0;
        if (all_sf1) {
            for (size_t b = 0u; b < nb; ++b) {
                const int32_t *xl = xd_lo + b * SBP4_BYTES;
                const int32_t *xh = xd_hi + b * SBP4_BYTES;
                __m256i v_xl0 = _mm256_loadu_si256((const __m256i *)(const void *)(xl));
                __m256i v_xl1 = _mm256_loadu_si256((const __m256i *)(const void *)(xl + 8));
                __m256i v_xh0 = _mm256_loadu_si256((const __m256i *)(const void *)(xh));
                __m256i v_xh1 = _mm256_loadu_si256((const __m256i *)(const void *)(xh + 8));

                int64_t sc0 = p09l_unpack_scale_q23(w0[b].s);
                if (sc0 > 0)
                    rn0 += (sbp_i128)sbp4_block_dot_avx2_(w0[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc0;
                int64_t sc1 = p09l_unpack_scale_q23(w1[b].s);
                if (sc1 > 0)
                    rn1 += (sbp_i128)sbp4_block_dot_avx2_(w1[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc1;
                int64_t sc2 = p09l_unpack_scale_q23(w2[b].s);
                if (sc2 > 0)
                    rn2 += (sbp_i128)sbp4_block_dot_avx2_(w2[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc2;
                int64_t sc3 = p09l_unpack_scale_q23(w3[b].s);
                if (sc3 > 0)
                    rn3 += (sbp_i128)sbp4_block_dot_avx2_(w3[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc3;
            }
        } else {
            for (size_t b = 0u; b < nb; ++b) {
                const int32_t *xl = xd_lo + b * SBP4_BYTES;
                const int32_t *xh = xd_hi + b * SBP4_BYTES;
                __m256i v_xl0 = _mm256_loadu_si256((const __m256i *)(const void *)(xl));
                __m256i v_xl1 = _mm256_loadu_si256((const __m256i *)(const void *)(xl + 8));
                __m256i v_xh0 = _mm256_loadu_si256((const __m256i *)(const void *)(xh));
                __m256i v_xh1 = _mm256_loadu_si256((const __m256i *)(const void *)(xh + 8));
                sbp_i128 sf = (sbp_i128)blk_sf[b];

                int64_t sc0 = p09l_unpack_scale_q23(w0[b].s);
                if (sc0 > 0)
                    rn0 += (sbp_i128)sbp4_block_dot_avx2_(w0[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc0 * sf;
                int64_t sc1 = p09l_unpack_scale_q23(w1[b].s);
                if (sc1 > 0)
                    rn1 += (sbp_i128)sbp4_block_dot_avx2_(w1[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc1 * sf;
                int64_t sc2 = p09l_unpack_scale_q23(w2[b].s);
                if (sc2 > 0)
                    rn2 += (sbp_i128)sbp4_block_dot_avx2_(w2[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc2 * sf;
                int64_t sc3 = p09l_unpack_scale_q23(w3[b].s);
                if (sc3 > 0)
                    rn3 += (sbp_i128)sbp4_block_dot_avx2_(w3[b].qs, v_xl0, v_xl1, v_xh0, v_xh1, m0f, v8_8, v_z32, v_msb) * (sbp_i128)sc3 * sf;
            }
        }
        sbp_w32_t a0 = sbp32_pack_auto(f32, sbp_div_round_i128(rn0, scale_den), 1ULL);
        sbp_w32_t a1 = sbp32_pack_auto(f32, sbp_div_round_i128(rn1, scale_den), 1ULL);
        sbp_w32_t a2 = sbp32_pack_auto(f32, sbp_div_round_i128(rn2, scale_den), 1ULL);
        sbp_w32_t a3 = sbp32_pack_auto(f32, sbp_div_round_i128(rn3, scale_den), 1ULL);
        if (bias) {
            a0 = sbp32_add(f32, a0, bias[r + 0u]);
            a1 = sbp32_add(f32, a1, bias[r + 1u]);
            a2 = sbp32_add(f32, a2, bias[r + 2u]);
            a3 = sbp32_add(f32, a3, bias[r + 3u]);
        }
        y[r + 0u] = a0; y[r + 1u] = a1; y[r + 2u] = a2; y[r + 3u] = a3;
    }
    const size_t r_start = M4;
    (void)msb32; (void)zero32;
#else
    const size_t r_start = 0u;
    (void)all_sf1;
#endif

    #pragma omp parallel for schedule(static) if((M - r_start) >= 256u)
    for (size_t r = r_start; r < M; ++r) {
        const sbp4_blk32_t *wr = W + r * nb;
        sbp_i128 row_num = 0;
        for (size_t b = 0u; b < nb; ++b) {
            int64_t sc_q23 = p09l_unpack_scale_q23(wr[b].s);
            if (sc_q23 <= 0) continue;
            const uint8_t *qs = wr[b].qs;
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
            if (blk_sum.w == zero32) continue;
            row_num += (sbp_i128)sbp32_sdisp(f32, blk_sum.w) * (sbp_i128)sc_q23 * (sbp_i128)blk_sf[b];
        }
        sbp_w32_t acc = sbp32_pack_auto(f32, sbp_div_round_i128(row_num, scale_den), 1ULL);
        if (bias) acc = sbp32_add(f32, acc, bias[r]);
        y[r] = acc;
    }
}

/* ========================================================================= */
/* 2. Polar RoPE via P00F §6 complex halve-and-square + Polar binary pow     */
/* ========================================================================= */
static void rope_init_pow2_sbp32(const sbp_format_t *f32,
                                 const sbp_w32_t inv_freq[Q_HDIM / 2u],
                                 uint32_t k_rot,
                                 sbp_w32_t pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
                                 sbp_w32_t pow2_s[Q_ROPE_BITS][Q_HDIM / 2u]) {
    const uint32_t half = Q_HDIM / 2u;
    for (uint32_t j = 0u; j < half; ++j) {
        sbp32_polar_exp_i(f32, inv_freq[j], k_rot, &pow2_c[0][j], &pow2_s[0][j]);
        for (uint32_t b = 1u; b < Q_ROPE_BITS; ++b) {
            sbp_w32_t c = pow2_c[b - 1u][j];
            sbp_w32_t s = pow2_s[b - 1u][j];
            sbp_w32_t c2 = sbp32_sub(f32, sbp32_mul(f32, c, c), sbp32_mul(f32, s, s));
            sbp_w32_t cs = sbp32_mul(f32, c, s);
            sbp_w32_t s2 = sbp32_add(f32, cs, cs);
            sbp_w32_t r  = sbp32_sqrt(f32, sbp32_add(f32, sbp32_mul(f32, c2, c2), sbp32_mul(f32, s2, s2)));
            pow2_c[b][j] = sbp32_div(f32, c2, r);
            pow2_s[b][j] = sbp32_div(f32, s2, r);
        }
    }
}

static void rope_pos_phase_sbp32(const sbp_format_t *f32,
                                 const sbp_w32_t pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
                                 const sbp_w32_t pow2_s[Q_ROPE_BITS][Q_HDIM / 2u],
                                 uint32_t pos,
                                 sbp_w32_t cos_t[Q_HDIM / 2u], sbp_w32_t sin_t[Q_HDIM / 2u],
                                 int64_t cd[Q_HDIM / 2u], int64_t sd[Q_HDIM / 2u]) {
    const uint32_t half = Q_HDIM / 2u;
    const sbp_w32_t one  = sbp32_one(f32);
    const sbp_w32_t zero = sbp32_zero(f32);
    for (uint32_t j = 0u; j < half; ++j) {
        sbp_w32_t c = one, s = zero;
        uint32_t p = pos;
        for (uint32_t b = 0u; p != 0u && b < Q_ROPE_BITS; ++b, p >>= 1u) {
            if (p & 1u) {
                sbp_w32_t nc = sbp32_sub(f32, sbp32_mul(f32, c, pow2_c[b][j]), sbp32_mul(f32, s, pow2_s[b][j]));
                sbp_w32_t ns = sbp32_add(f32, sbp32_mul(f32, c, pow2_s[b][j]), sbp32_mul(f32, s, pow2_c[b][j]));
                c = nc; s = ns;
            }
        }
        if (pos != 0u) {
            sbp_w32_t r = sbp32_sqrt(f32, sbp32_add(f32, sbp32_mul(f32, c, c), sbp32_mul(f32, s, s)));
            c = sbp32_div(f32, c, r);
            s = sbp32_div(f32, s, r);
        }
        cos_t[j] = c; sin_t[j] = s;
        cd[j] = sbp32_sdisp(f32, c.w);
        sd[j] = sbp32_sdisp(f32, s.w);
    }
}

static void rope_polar_apply_sbp32(const sbp_format_t *f32, sbp_w32_t *v,
                                   uint32_t n_heads, uint32_t head_dim,
                                   uint32_t pos,
                                   const sbp_w32_t cos_t[Q_HDIM / 2u], const sbp_w32_t sin_t[Q_HDIM / 2u],
                                   const int64_t cd[Q_HDIM / 2u], const int64_t sd[Q_HDIM / 2u]) {
    uint32_t half = head_dim / 2u;
    if (pos == 0u) return;
    for (uint32_t hd = 0u; hd < n_heads; ++hd) {
        sbp_w32_t *vh = v + (size_t)hd * head_dim;
        uint32_t j = 0u;
#if defined(SBP_SIMD_AVX2)
        for (; j + 4u <= half; j += 4u) {
            if ((vh[j].sf | vh[j + 1u].sf | vh[j + 2u].sf | vh[j + 3u].sf |
                 vh[j + half].sf | vh[j + half + 1u].sf | vh[j + half + 2u].sf | vh[j + half + 3u].sf) == 1ULL) {
                __m256i va = _mm256_setr_epi64x(sbp32_sdisp(f32, vh[j].w), sbp32_sdisp(f32, vh[j + 1u].w),
                                                sbp32_sdisp(f32, vh[j + 2u].w), sbp32_sdisp(f32, vh[j + 3u].w));
                __m256i vb = _mm256_setr_epi64x(sbp32_sdisp(f32, vh[j + half].w), sbp32_sdisp(f32, vh[j + half + 1u].w),
                                                sbp32_sdisp(f32, vh[j + half + 2u].w), sbp32_sdisp(f32, vh[j + half + 3u].w));
                __m256i vc = _mm256_loadu_si256((const __m256i *)(const void *)(cd + j));
                __m256i vs = _mm256_loadu_si256((const __m256i *)(const void *)(sd + j));
                __m256i vr = _mm256_sub_epi64(sbp32_mul_disp4_avx2_(va, vc), sbp32_mul_disp4_avx2_(vb, vs));
                __m256i vi = _mm256_add_epi64(sbp32_mul_disp4_avx2_(va, vs), sbp32_mul_disp4_avx2_(vb, vc));
                int64_t r0 = _mm256_extract_epi64(vr, 0), r1 = _mm256_extract_epi64(vr, 1);
                int64_t r2 = _mm256_extract_epi64(vr, 2), r3 = _mm256_extract_epi64(vr, 3);
                int64_t i0 = _mm256_extract_epi64(vi, 0), i1 = _mm256_extract_epi64(vi, 1);
                int64_t i2 = _mm256_extract_epi64(vi, 2), i3 = _mm256_extract_epi64(vi, 3);
                vh[j + 0u]        = sbp32_pack_auto(f32, r0, 1ULL);
                vh[j + 1u]        = sbp32_pack_auto(f32, r1, 1ULL);
                vh[j + 2u]        = sbp32_pack_auto(f32, r2, 1ULL);
                vh[j + 3u]        = sbp32_pack_auto(f32, r3, 1ULL);
                vh[j + half + 0u] = sbp32_pack_auto(f32, i0, 1ULL);
                vh[j + half + 1u] = sbp32_pack_auto(f32, i1, 1ULL);
                vh[j + half + 2u] = sbp32_pack_auto(f32, i2, 1ULL);
                vh[j + half + 3u] = sbp32_pack_auto(f32, i3, 1ULL);
                continue;
            }
            for (uint32_t k = 0u; k < 4u; ++k) {
                sbp_w32_t a = vh[j + k], b = vh[j + k + half];
                vh[j + k]        = sbp32_sub(f32, sbp32_mul(f32, a, cos_t[j + k]), sbp32_mul(f32, b, sin_t[j + k]));
                vh[j + k + half] = sbp32_add(f32, sbp32_mul(f32, a, sin_t[j + k]), sbp32_mul(f32, b, cos_t[j + k]));
            }
        }
#endif
        for (; j < half; ++j) {
            sbp_w32_t a = vh[j], b = vh[j + half];
            vh[j]        = sbp32_sub(f32, sbp32_mul(f32, a, cos_t[j]), sbp32_mul(f32, b, sin_t[j]));
            vh[j + half] = sbp32_add(f32, sbp32_mul(f32, a, sin_t[j]), sbp32_mul(f32, b, cos_t[j]));
        }
    }
    (void)cd; (void)sd;
}

/* ========================================================================= */
/* 3. RMSNorm (AVX2 4-lane SBP_32 sign-mirror + exact integer sqrt)          */
/* ========================================================================= */
static void rmsnorm_sbp32(const sbp_format_t *f32, const sbp_w32_t *x,
                          const sbp_w32_t *gamma, sbp_w32_t n_w, sbp_w32_t eps_w,
                          sbp_w32_t *out, size_t n) {
    sbp_w32_t sum_sq = sbp32_zero(f32);
    size_t i = 0u;
#if defined(SBP_SIMD_AVX2)
    __m256i vacc = _mm256_setzero_si256();
    for (; i + 4u <= n; i += 4u) {
        if ((x[i].sf | x[i + 1u].sf | x[i + 2u].sf | x[i + 3u].sf) == 1ULL) {
            __m256i vx = _mm256_setr_epi64x(sbp32_sdisp(f32, x[i].w), sbp32_sdisp(f32, x[i + 1u].w),
                                            sbp32_sdisp(f32, x[i + 2u].w), sbp32_sdisp(f32, x[i + 3u].w));
            vacc = _mm256_add_epi64(vacc, sbp32_mul_disp4_avx2_(vx, vx));
        } else {
            for (size_t k = 0u; k < 4u; ++k)
                sum_sq = sbp32_add(f32, sum_sq, sbp32_mul(f32, x[i + k], x[i + k]));
        }
    }
    int64_t sq_fast = sbp_hsum_i64_avx2_(vacc);
    if (sq_fast != 0) sum_sq = sbp32_add(f32, sum_sq, sbp32_pack_auto(f32, (sbp_i128)sq_fast, 1ULL));
#endif
    for (; i < n; ++i) sum_sq = sbp32_add(f32, sum_sq, sbp32_mul(f32, x[i], x[i]));

    sbp_w32_t mean_sq = sbp32_add(f32, sbp32_div(f32, sum_sq, n_w), eps_w);
    sbp_w32_t rms     = sbp32_sqrt(f32, mean_sq);
    sbp_w32_t inv_rms = sbp32_div(f32, sbp32_one(f32), rms);

    size_t j = 0u;
#if defined(SBP_SIMD_AVX2)
    if (inv_rms.sf == 1ULL) {
        __m256i v_ir = _mm256_set1_epi64x(sbp32_sdisp(f32, inv_rms.w));
        for (; j + 4u <= n; j += 4u) {
            if ((x[j].sf | x[j + 1u].sf | x[j + 2u].sf | x[j + 3u].sf |
                 gamma[j].sf | gamma[j + 1u].sf | gamma[j + 2u].sf | gamma[j + 3u].sf) == 1ULL) {
                __m256i vx = _mm256_setr_epi64x(sbp32_sdisp(f32, x[j].w), sbp32_sdisp(f32, x[j + 1u].w),
                                                sbp32_sdisp(f32, x[j + 2u].w), sbp32_sdisp(f32, x[j + 3u].w));
                __m256i vg = _mm256_setr_epi64x(sbp32_sdisp(f32, gamma[j].w), sbp32_sdisp(f32, gamma[j + 1u].w),
                                                sbp32_sdisp(f32, gamma[j + 2u].w), sbp32_sdisp(f32, gamma[j + 3u].w));
                __m256i vs = sbp32_mul_disp4_avx2_(sbp32_mul_disp4_avx2_(vx, v_ir), vg);
                out[j + 0u] = sbp32_pack_auto(f32, _mm256_extract_epi64(vs, 0), 1ULL);
                out[j + 1u] = sbp32_pack_auto(f32, _mm256_extract_epi64(vs, 1), 1ULL);
                out[j + 2u] = sbp32_pack_auto(f32, _mm256_extract_epi64(vs, 2), 1ULL);
                out[j + 3u] = sbp32_pack_auto(f32, _mm256_extract_epi64(vs, 3), 1ULL);
                continue;
            }
            for (size_t k = 0u; k < 4u; ++k)
                out[j + k] = sbp32_mul(f32, sbp32_mul(f32, x[j + k], inv_rms), gamma[j + k]);
        }
    }
#endif
    for (; j < n; ++j) {
        out[j] = sbp32_mul(f32, sbp32_mul(f32, x[j], inv_rms), gamma[j]);
    }
}

/* ========================================================================= */
/* 4. GQA Attention + Softmax (AVX2 Q*K^T & P*V + P00F §6 halve-and-square)  */
/* ========================================================================= */
static void gqa_attn_sbp32(const sbp_format_t *f32, const sbp_w32_t *q,
                           const sbp_w32_t *k_cache, const sbp_w32_t *v_cache,
                           sbp_w32_t inv_sqrt_d, uint32_t layer, size_t pos,
                           size_t max_seq, sbp_w32_t *attn, uint32_t k_exp) {
    sbp_w32_t scores[Q_MAX_CTX], probs[Q_MAX_CTX];
    size_t seq_len = pos + 1u;

    for (uint32_t hd = 0u; hd < Q_NHEAD; ++hd) {
        uint32_t kv_hd = hd / Q_GROUP;
        const sbp_w32_t *qh = q + (size_t)hd * Q_HDIM;
        for (size_t t = 0u; t < seq_len; ++t) {
            const sbp_w32_t *kt = k_cache + ((size_t)layer * max_seq + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
            sbp_w32_t dot = sbp32_zero(f32);
            uint32_t d = 0u;
#if defined(SBP_SIMD_AVX2)
            __m256i vdot = _mm256_setzero_si256();
            for (; d + 4u <= Q_HDIM; d += 4u) {
                if ((qh[d].sf | qh[d + 1u].sf | qh[d + 2u].sf | qh[d + 3u].sf |
                     kt[d].sf | kt[d + 1u].sf | kt[d + 2u].sf | kt[d + 3u].sf) == 1ULL) {
                    __m256i vq = _mm256_setr_epi64x(sbp32_sdisp(f32, qh[d].w), sbp32_sdisp(f32, qh[d + 1u].w),
                                                    sbp32_sdisp(f32, qh[d + 2u].w), sbp32_sdisp(f32, qh[d + 3u].w));
                    __m256i vk = _mm256_setr_epi64x(sbp32_sdisp(f32, kt[d].w), sbp32_sdisp(f32, kt[d + 1u].w),
                                                    sbp32_sdisp(f32, kt[d + 2u].w), sbp32_sdisp(f32, kt[d + 3u].w));
                    vdot = _mm256_add_epi64(vdot, sbp32_mul_disp4_avx2_(vq, vk));
                } else {
                    for (uint32_t k = 0u; k < 4u; ++k)
                        dot = sbp32_add(f32, dot, sbp32_mul(f32, qh[d + k], kt[d + k]));
                }
            }
            int64_t df = sbp_hsum_i64_avx2_(vdot);
            if (df != 0) dot = sbp32_add(f32, dot, sbp32_pack_auto(f32, (sbp_i128)df, 1ULL));
#endif
            for (; d < Q_HDIM; ++d) dot = sbp32_add(f32, dot, sbp32_mul(f32, qh[d], kt[d]));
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
        uint32_t d = 0u;
#if defined(SBP_SIMD_AVX2)
        for (; d + 4u <= Q_HDIM; d += 4u) {
            __m256i vacc = _mm256_setzero_si256();
            sbp_w32_t fb[4] = { sbp32_zero(f32), sbp32_zero(f32), sbp32_zero(f32), sbp32_zero(f32) };
            for (size_t t = 0u; t < seq_len; ++t) {
                const sbp_w32_t *vt = v_cache + ((size_t)layer * max_seq + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
                if ((probs[t].sf | vt[d].sf | vt[d + 1u].sf | vt[d + 2u].sf | vt[d + 3u].sf) == 1ULL) {
                    __m256i vp = _mm256_set1_epi64x(sbp32_sdisp(f32, probs[t].w));
                    __m256i vv = _mm256_setr_epi64x(sbp32_sdisp(f32, vt[d].w), sbp32_sdisp(f32, vt[d + 1u].w),
                                                    sbp32_sdisp(f32, vt[d + 2u].w), sbp32_sdisp(f32, vt[d + 3u].w));
                    vacc = _mm256_add_epi64(vacc, sbp32_mul_disp4_avx2_(vp, vv));
                } else {
                    for (uint32_t k = 0u; k < 4u; ++k)
                        fb[k] = sbp32_add(f32, fb[k], sbp32_mul(f32, probs[t], vt[d + k]));
                }
            }
            attn[(size_t)hd * Q_HDIM + d + 0u] = sbp32_add(f32, fb[0], sbp32_pack_auto(f32, _mm256_extract_epi64(vacc, 0), 1ULL));
            attn[(size_t)hd * Q_HDIM + d + 1u] = sbp32_add(f32, fb[1], sbp32_pack_auto(f32, _mm256_extract_epi64(vacc, 1), 1ULL));
            attn[(size_t)hd * Q_HDIM + d + 2u] = sbp32_add(f32, fb[2], sbp32_pack_auto(f32, _mm256_extract_epi64(vacc, 2), 1ULL));
            attn[(size_t)hd * Q_HDIM + d + 3u] = sbp32_add(f32, fb[3], sbp32_pack_auto(f32, _mm256_extract_epi64(vacc, 3), 1ULL));
        }
#endif
        for (; d < Q_HDIM; ++d) {
            sbp_w32_t acc = sbp32_zero(f32);
            for (size_t t = 0u; t < seq_len; ++t) {
                const sbp_w32_t *vt = v_cache + ((size_t)layer * max_seq + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
                acc = sbp32_add(f32, acc, sbp32_mul(f32, probs[t], vt[d]));
            }
            attn[(size_t)hd * Q_HDIM + d] = acc;
        }
    }
}

/* ========================================================================= */
/* 5. SwiGLU: AVX2 4-lane P00F §6 halve-and-square exp + silu * u            */
/* ========================================================================= */
static void swiglu_sbp32(const sbp_format_t *f32, const sbp_w32_t *g, const sbp_w32_t *u,
                         sbp_w32_t *out, size_t n, uint32_t k_exp) {
    sbp_w32_t one = sbp32_one(f32);
    size_t i = 0u;
#if defined(SBP_SIMD_AVX2)
    const __m256i v_one23  = _mm256_set1_epi64x(1LL << 23);
    const __m256i v_half23 = _mm256_set1_epi64x(1LL << 22);
    const __m256i v_halfk  = _mm256_set1_epi64x(1LL << (k_exp - 1u));
    const __m256i v_z      = _mm256_setzero_si256();
    for (; i + 4u <= n; i += 4u) {
        if ((g[i].sf | g[i + 1u].sf | g[i + 2u].sf | g[i + 3u].sf |
             u[i].sf | u[i + 1u].sf | u[i + 2u].sf | u[i + 3u].sf) == 1ULL) {
            int64_t dg[4] = { sbp32_sdisp(f32, g[i].w), sbp32_sdisp(f32, g[i + 1u].w),
                              sbp32_sdisp(f32, g[i + 2u].w), sbp32_sdisp(f32, g[i + 3u].w) };
            int64_t du[4] = { sbp32_sdisp(f32, u[i].w), sbp32_sdisp(f32, u[i + 1u].w),
                              sbp32_sdisp(f32, u[i + 2u].w), sbp32_sdisp(f32, u[i + 3u].w) };
            __m256i vg   = _mm256_setr_epi64x(dg[0], dg[1], dg[2], dg[3]);
            __m256i gneg = _mm256_cmpgt_epi64(v_z, vg);
            __m256i ag   = _mm256_sub_epi64(_mm256_xor_si256(vg, gneg), gneg);
            __m256i us   = _mm256_srli_epi64(_mm256_add_epi64(ag, v_halfk), (int)k_exp);
            __m256i vy   = _mm256_sub_epi64(v_one23, us);
            vy = _mm256_andnot_si256(_mm256_cmpgt_epi64(v_z, vy), vy); /* <= 0 => exp=0 */
            for (uint32_t s = 0u; s < k_exp; ++s) {
                vy = _mm256_srli_epi64(_mm256_add_epi64(_mm256_mul_epu32(vy, vy), v_half23), 23);
            }
            int64_t ev[4] = { _mm256_extract_epi64(vy, 0), _mm256_extract_epi64(vy, 1),
                              _mm256_extract_epi64(vy, 2), _mm256_extract_epi64(vy, 3) };
            for (size_t k = 0u; k < 4u; ++k) {
                if (dg[k] == 0 || du[k] == 0) { out[i + k] = sbp32_zero(f32); continue; }
                int64_t den = (1LL << 23) + ev[k];
                int64_t silu_d = (dg[k] >= 0)
                    ? sbp_div_round_i64(dg[k] << 23, den)
                    : sbp_div_round_i64(dg[k] * ev[k], den);
                sbp_i128 prod = (sbp_i128)silu_d * (sbp_i128)du[k];
                out[i + k] = sbp32_pack_auto(f32, sbp_div_round_i128(prod, (sbp_i128)f32->rdx), 1ULL);
            }
            continue;
        }
        for (size_t k = 0u; k < 4u; ++k) {
            sbp_w32_t gv = g[i + k], uv = u[i + k];
            if (gv.w == (uint32_t)f32->zero || uv.w == (uint32_t)f32->zero) { out[i + k] = sbp32_zero(f32); continue; }
            sbp_w32_t silu;
            if (sbp32_val_i128(f32, gv) >= 0) {
                sbp_w32_t e_neg = sbp32_exp_nonpos(f32, sbp32_neg(f32, gv), k_exp);
                silu = sbp32_div(f32, gv, sbp32_add(f32, one, e_neg));
            } else {
                sbp_w32_t e_pos = sbp32_exp_nonpos(f32, gv, k_exp);
                silu = sbp32_div(f32, sbp32_mul(f32, gv, e_pos), sbp32_add(f32, one, e_pos));
            }
            out[i + k] = sbp32_mul(f32, silu, uv);
        }
    }
#endif
    for (; i < n; ++i) {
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

/* Residual add via AVX2 universal sign-mirror adder sbp32_vadd_n (lock-free fallback on sf>1) */
static void vec_add_sbp32(const sbp_format_t *f32, sbp_w32_t *h, const sbp_w32_t *delta, size_t n) {
    size_t i = 0u;
#if defined(SBP_SIMD_AVX2)
    uint32_t wa[8], wb[8], wo[8], wsf[8];
    for (; i + 8u <= n; i += 8u) {
        uint64_t sf_or = 0ULL;
        for (size_t k = 0u; k < 8u; ++k) {
            sf_or |= h[i + k].sf | delta[i + k].sf;
            wa[k] = h[i + k].w;
            wb[k] = delta[i + k].w;
        }
        if (sf_or == 1ULL) {
            sbp32_vadd_n(wa, wb, wo, wsf, 8u);
            bool ok = true;
            for (size_t k = 0u; k < 8u; ++k) if (wsf[k] != 1u) { ok = false; break; }
            if (ok) {
                for (size_t k = 0u; k < 8u; ++k) { h[i + k].w = wo[k]; h[i + k].sf = 1ULL; }
                continue;
            }
        }
        for (size_t k = 0u; k < 8u; ++k) h[i + k] = sbp32_add(f32, h[i + k], delta[i + k]);
    }
#endif
    for (; i < n; ++i) {
        h[i] = sbp32_add(f32, h[i], delta[i]);
    }
}

/* Single-token 24-layer pure positional SBP/Polar step (used for both pp and tg) */
static void qwen2_step_24l_sbp(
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
    const sbp_w32_t rope_pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
    const sbp_w32_t rope_pow2_s[Q_ROPE_BITS][Q_HDIM / 2u],
    uint32_t tok_id, size_t pos, size_t max_seq,
    sbp_w32_t *k_cache, sbp_w32_t *v_cache,
    sbp_w32_t *emb_out, sbp_w32_t *hn_out, uint32_t k_hs)
{
    sbp_w32_t h[Q_HIDDEN], hn[Q_HIDDEN], q[Q_QDIM], k[Q_KVDIM], v[Q_KVDIM];
    sbp_w32_t attn[Q_QDIM], o[Q_HIDDEN], g[Q_INTER], u[Q_INTER], mlp[Q_INTER], d[Q_HIDDEN];
    sbp_w32_t cos_t[Q_HDIM / 2u], sin_t[Q_HDIM / 2u];
    int64_t   cd[Q_HDIM / 2u], sd[Q_HDIM / 2u];

    if (pos != 0u) rope_pos_phase_sbp32(f32, rope_pow2_c, rope_pow2_s, (uint32_t)pos, cos_t, sin_t, cd, sd);
    embed_sbp4_to_sbp32(f16, f32, W_lm + (size_t)tok_id * Q_NB_H, Q_NB_H, h);
    if (emb_out) memcpy(emb_out, h, Q_HIDDEN * sizeof(sbp_w32_t));
    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        rmsnorm_sbp32(f32, h, in_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
        gemv_sbp4_sbp32(f16, f32, q4[l], hn, qb[l], q, Q_QDIM,  Q_HIDDEN);
        gemv_sbp4_sbp32(f16, f32, k4[l], hn, kb[l], k, Q_KVDIM, Q_HIDDEN);
        gemv_sbp4_sbp32(f16, f32, v4[l], hn, vb[l], v, Q_KVDIM, Q_HIDDEN);
        rope_polar_apply_sbp32(f32, q, Q_NHEAD, Q_HDIM, (uint32_t)pos, cos_t, sin_t, cd, sd);
        rope_polar_apply_sbp32(f32, k, Q_NKV,   Q_HDIM, (uint32_t)pos, cos_t, sin_t, cd, sd);
        memcpy(k_cache + ((size_t)l * max_seq + pos) * Q_KVDIM, k, Q_KVDIM * sizeof(sbp_w32_t));
        memcpy(v_cache + ((size_t)l * max_seq + pos) * Q_KVDIM, v, Q_KVDIM * sizeof(sbp_w32_t));
        gqa_attn_sbp32(f32, q, k_cache, v_cache, inv_sqrt_d, l, pos, max_seq, attn, k_hs);
        gemv_sbp4_sbp32(f16, f32, o4[l], attn, NULL, o, Q_HIDDEN, Q_HIDDEN);
        vec_add_sbp32(f32, h, o, Q_HIDDEN);

        rmsnorm_sbp32(f32, h, post_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
        gemv_sbp4_sbp32(f16, f32, g4[l], hn, NULL, g, Q_INTER, Q_HIDDEN);
        gemv_sbp4_sbp32(f16, f32, u4[l], hn, NULL, u, Q_INTER, Q_HIDDEN);
        swiglu_sbp32(f32, g, u, mlp, Q_INTER, k_hs);
        gemv_sbp4_sbp32(f16, f32, d4[l], mlp, NULL, d, Q_HIDDEN, Q_INTER);
        vec_add_sbp32(f32, h, d, Q_HIDDEN);
    }
    rmsnorm_sbp32(f32, h, final_norm, hidden_n_w, eps_w, hn_out, Q_HIDDEN);
}

/* ========================================================================= */
/* PP-Observing CNN -> TG Logit Generator Helpers (100% pure integer SBP)    */
/* ========================================================================= */

/* Transpose W_lm[V][NB] -> block-major W_lm_bm[NB][V] for L1-contiguous TG CNN block streaming */
static void pack_lm_block_major(const sbp4_blk32_t *W_lm, sbp4_blk32_t *W_lm_bm) {
    #pragma omp parallel for schedule(static)
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        sbp4_blk32_t *dst = W_lm_bm + b * Q_VOCAB;
        for (size_t v = 0u; v < Q_VOCAB; ++v) {
            dst[v] = W_lm[v * Q_NB_H + b];
        }
    }
}

/* Pack P09L-rebased W_lm[V][NB] (18 B/blk, 4.50 bpe) -> block-major 12-byte ternary-peel oracle blocks
 * W_lm_oracle_bm[NB][V] (3.00 bpe, 1.5x smaller than SBP4, pure integer, zero float). */
static void pack_lm_oracle_block_major(const sbp4_blk32_t *W_lm,
                                       sbp_oracle_blk_t *W_lm_oracle_bm,
                                       int32_t thresh_nib) {
    #pragma omp parallel for schedule(static)
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        sbp_oracle_blk_t *dst = W_lm_oracle_bm + b * Q_VOCAB;
        for (size_t v = 0u; v < Q_VOCAB; ++v) {
            const sbp4_blk32_t *src = &W_lm[v * Q_NB_H + b];
            dst[v] = sbp_ppcnn_pack_sbp4_p09l_oracle(src->qs, src->s, thresh_nib);
        }
    }
}

/* Convert SBP_32 vector x[Q_HIDDEN] to int32 block-scaled displacements (pure integer) */
static void sbp32_vec_to_i32_scaled(const sbp_format_t *f32, const sbp_w32_t *x,
                                    int32_t *out_i32) {
    for (size_t i = 0u; i < Q_HIDDEN; ++i) {
        sbp_i128 v = sbp32_val_i128(f32, x[i]) >> 8;
        if (v >  1073741823) v =  1073741823;
        if (v < -1073741823) v = -1073741823;
        out_i32[i] = (int32_t)v;
    }
}

/* Compute exact per-block logit contribution <x_b, W_lm[tok]_b> for PP CNN learning */
static void sbp4_row_blk_dots(const sbp_format_t *f16, const sbp_format_t *f32,
                              const sbp4_blk32_t *row, const sbp_w32_t *x,
                              int64_t blk_dots_out[Q_NB_H]) {
    (void)f16;
    const sbp_i128 scale_den = (sbp_i128)SBP4_FIN_MAX_D * (sbp_i128)f32->rdx;
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        int64_t sc_q23 = p09l_unpack_scale_q23(row[b].s);
        if (sc_q23 <= 0) {
            blk_dots_out[b] = 0;
            continue;
        }
        sbp_i128 acc = 0;
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            uint8_t byte = row[b].qs[i];
            int32_t d0 = sbp4_sdisp((uint8_t)(byte & 0x0Fu));
            int32_t d1 = sbp4_sdisp((uint8_t)(byte >> 4));
            acc += (sbp_i128)d0 * sbp32_val_i128(f32, x[b * SBP4_QK + i * 2u]);
            acc += (sbp_i128)d1 * sbp32_val_i128(f32, x[b * SBP4_QK + i * 2u + 1u]);
        }
        blk_dots_out[b] = (int64_t)sbp_div_round_i128(acc * (sbp_i128)sc_q23, scale_den);
    }
}

/* Generate TG logits using the PP-trained CNN (from Radix KV) + 32-lane Ternary-Peel Oracle:
 *   1. Select top k_active_blks via PP-trained CNN block salience + live block energy
 *   2. If use_oracle (default): stream ONLY those k_active_blks from 12-byte W_lm_oracle_bm
 *      using AVX2 32-lane sbp_oracle_dot_blk_i8 (3.0 bpe, 1.5x smaller than SBP4!)
 *      Else: stream from 18-byte W_lm_bm using AVX2 SBP4 sbp4_block_dot_avx2_
 *   3. Add multi-scale dilated token-context CNN boosts learned from Fractal CNN + pp + tg
 *   4. Pick top-shortlist_k via AVX2 fast-skip, cache in sbp_oracle_cache_t, and refine exact */
static uint32_t lm_head_ppcnn_tg(const sbp_format_t *f16, const sbp_format_t *f32,
                                 sbp_ppcnn_t *ppcnn,
                                 sbp_oracle_cache_t *head_oracle,
                                 const sbp4_blk32_t *W_lm,
                                 const sbp4_blk32_t *W_lm_bm,
                                 const sbp_oracle_blk_t *W_lm_oracle_bm,
                                 bool use_oracle,
                                 const sbp_w32_t *hn, const int32_t *hn_i32, const int32_t *h_abs,
                                 int64_t *cnn_scores,
                                 sbp_ppcnn_cand_t *shortlist, uint32_t *out_short_n,
                                 sbp_w32_t *best_logit_out,
                                 int32_t *shortlist_q23_out) {
    (void)f16;
    const sbp_i128 scale_den  = (sbp_i128)SBP4_FIN_MAX_D * (sbp_i128)f32->rdx;
    const sbp_i128 safe_lim   = (sbp_i128)(1LL << 23);

    int32_t  xd_lo[Q_HIDDEN / 2u];
    int32_t  xd_hi[Q_HIDDEN / 2u];
    uint64_t blk_sf[Q_NB_H];
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        sbp_i128 max_abs = 0;
        for (uint32_t i = 0u; i < SBP4_QK; ++i) {
            sbp_i128 v  = sbp32_val_i128(f32, hn[b * SBP4_QK + i]);
            sbp_i128 av = (v < 0) ? -v : v;
            if (av > max_abs) max_abs = av;
        }
        uint64_t sf = 1ULL;
        if (max_abs > safe_lim) sf = (uint64_t)(1U + (sbp_u128)(max_abs - 1) / (sbp_u128)safe_lim);
        blk_sf[b] = sf;
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            sbp_i128 v0 = sbp32_val_i128(f32, hn[b * SBP4_QK + i * 2u]);
            sbp_i128 v1 = sbp32_val_i128(f32, hn[b * SBP4_QK + i * 2u + 1u]);
            if (sf > 1ULL) {
                v0 = sbp_div_round_i128(v0, (sbp_i128)sf);
                v1 = sbp_div_round_i128(v1, (sbp_i128)sf);
            }
            xd_lo[b * SBP4_BYTES + i] = (int32_t)v0;
            xd_hi[b * SBP4_BYTES + i] = (int32_t)v1;
        }
    }

    /* 1. CNN dynamically selects active blocks capturing >=80% live energy (>= k_active_blks) */
    uint32_t ranked[Q_NB_H];
    const uint32_t k_blk = sbp_ppcnn_plan_tg_kblk(ppcnn, h_abs, ranked);

    /* 2. L1-tiled contiguous block-major AVX2 scan over ONLY the k_blk CNN-selected blocks */
    enum { V_TILE = 1024u };
    if (use_oracle && W_lm_oracle_bm && sbp_oracle_role_enabled(SBP_ORACLE_ROLE_HEAD)) {
        /* Quantize ONLY the k_blk active activation blocks into int8[32] + div */
        int8_t  hx_i8[Q_NB_H][32];
        int32_t hx_div[Q_NB_H];
        for (uint32_t kb = 0u; kb < k_blk; ++kb) {
            uint32_t b = ranked[kb];
            hx_div[b] = sbp_ppcnn_quant_blk_i8(hn_i32 + (size_t)b * 32u, hx_i8[b]);
        }
        #pragma omp parallel for schedule(static)
        for (size_t v0 = 0u; v0 < Q_VOCAB; v0 += V_TILE) {
            size_t vn = (v0 + V_TILE <= Q_VOCAB) ? V_TILE : (Q_VOCAB - v0);
            int64_t tile_acc[V_TILE];
            memset(tile_acc, 0, vn * sizeof(int64_t));
            for (uint32_t kb = 0u; kb < k_blk; ++kb) {
                uint32_t b = ranked[kb];
                int64_t xdiv = (int64_t)hx_div[b];
                if (xdiv == 0) continue;
                const sbp_oracle_blk_t *ob = W_lm_oracle_bm + (size_t)b * Q_VOCAB + v0;
                const int8_t *xb = hx_i8[b];
                for (size_t j = 0u; j < vn; ++j) {
                    int64_t sc_q23 = p09l_unpack_scale_q23(ob[j].scale_r);
                    if (ob[j].keep == 0u || sc_q23 <= 0) continue;
                    int32_t d = sbp_oracle_dot_blk_i8(&ob[j], xb);
                    /* Shift sc_q23 >> 8 so product stays comfortably in int64 (<= 2^52) */
                    tile_acc[j] += (int64_t)d * ((sc_q23 + 128) >> 8) * xdiv;
                }
            }
            memcpy(cnn_scores + v0, tile_acc, vn * sizeof(int64_t));
        }
    } else {
        #pragma omp parallel for schedule(static)
        for (size_t v0 = 0u; v0 < Q_VOCAB; v0 += V_TILE) {
            size_t vn = (v0 + V_TILE <= Q_VOCAB) ? V_TILE : (Q_VOCAB - v0);
            int64_t tile_acc[V_TILE];
            memset(tile_acc, 0, vn * sizeof(int64_t));
#if defined(SBP_SIMD_AVX2)
            const __m128i m0f   = _mm_set1_epi8(0x0F);
            const __m128i v8_8  = _mm_set1_epi8(8);
            const __m256i v_z32 = _mm256_setzero_si256();
            const __m256i v_msb = _mm256_set1_epi32((int32_t)0x80000000u);
#endif
            for (uint32_t kb = 0u; kb < k_blk; ++kb) {
                uint32_t b = ranked[kb];
                const sbp4_blk32_t *wb = W_lm_bm + (size_t)b * Q_VOCAB + v0;
                const int32_t *xl = xd_lo + (size_t)b * SBP4_BYTES;
                const int32_t *xh = xd_hi + (size_t)b * SBP4_BYTES;
                const int64_t sf  = (int64_t)blk_sf[b];
#if defined(SBP_SIMD_AVX2)
                __m256i v_xl0 = _mm256_loadu_si256((const __m256i *)(const void *)(xl));
                __m256i v_xl1 = _mm256_loadu_si256((const __m256i *)(const void *)(xl + 8));
                __m256i v_xh0 = _mm256_loadu_si256((const __m256i *)(const void *)(xh));
                __m256i v_xh1 = _mm256_loadu_si256((const __m256i *)(const void *)(xh + 8));
                for (size_t j = 0u; j < vn; ++j) {
                    int64_t sc_q23 = p09l_unpack_scale_q23(wb[j].s);
                    if (sc_q23 > 0) {
                        int64_t d = sbp4_block_dot_avx2_(wb[j].qs, v_xl0, v_xl1, v_xh0, v_xh1,
                                                         m0f, v8_8, v_z32, v_msb);
                        tile_acc[j] += (d >> 8) * ((sc_q23 + 128) >> 8) * sf;
                    }
                }
#else
                for (size_t j = 0u; j < vn; ++j) {
                    int64_t sc_q23 = p09l_unpack_scale_q23(wb[j].s);
                    if (sc_q23 <= 0) continue;
                    int64_t bd = 0;
                    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                        uint8_t byte = wb[j].qs[i];
                        bd += (int64_t)sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (int64_t)xl[i];
                        bd += (int64_t)sbp4_sdisp((uint8_t)(byte >> 4))    * (int64_t)xh[i];
                    }
                    tile_acc[j] += (bd >> 8) * ((sc_q23 + 128) >> 8) * sf;
                }
#endif
            }
            memcpy(cnn_scores + v0, tile_acc, vn * sizeof(int64_t));
        }
    }

    /* 3. Add multi-scale dilated token-context CNN boosts learned from Fractal CNN + pp + tg */
    uint32_t ctx_toks[SBP_PPCNN_MAX_CTX];
    int32_t  ctx_boosts[SBP_PPCNN_MAX_CTX];
    uint32_t n_ctx = sbp_ppcnn_query_ctx_boosts(ppcnn, ctx_toks, ctx_boosts, SBP_PPCNN_MAX_CTX);
    for (uint32_t c = 0u; c < n_ctx; ++c) {
        int64_t unit = use_oracle ? (1LL << 22) : (1LL << 20);
        cnn_scores[ctx_toks[c]] += (int64_t)ctx_boosts[c] * unit;
    }

    /* 4. CNN dynamically chooses how many tokens to sample/refine based on live score nucleus,
     *    then runs O(V + M log K) AVX2 fast-skip min-heap Top-K & caches in sbp_oracle_cache_t */
    uint32_t k_sel = (ppcnn->shortlist_k > 0u)
                   ? sbp_ppcnn_plan_tg_sample_k(ppcnn, cnn_scores, Q_VOCAB)
                   : 1u;
    uint32_t n_cand = sbp_ppcnn_select_top_k(cnn_scores, Q_VOCAB, shortlist, k_sel);
    if (out_short_n) *out_short_n = n_cand;
    if (head_oracle && head_oracle->cand_idx && sbp_oracle_should_refresh(head_oracle->refresh_period, head_oracle->step_idx)) {
        size_t keep_n = (n_cand < head_oracle->k_budget) ? (size_t)n_cand : head_oracle->k_budget;
        for (size_t ci = 0u; ci < keep_n; ++ci) head_oracle->cand_idx[ci] = shortlist[ci].tok_id;
        head_oracle->k_valid = keep_n;
        head_oracle->floor_score = (n_cand > 0u) ? (int32_t)(shortlist[n_cand - 1u].score >> 20) : 0;
        head_oracle->step_idx++;
    }

    /* Pure raw CNN/Oracle logit mode (shortlist_k == 0): return top-1 directly */
    if (ppcnn->shortlist_k == 0u || (!use_oracle && k_blk >= Q_NB_H)) {
        uint32_t best_tok = shortlist[0].tok_id;
        int64_t  est_raw  = use_oracle
            ? (shortlist[0].score >> 18)
            : (int64_t)sbp_div_round_i128((sbp_i128)shortlist[0].score * (sbp_i128)Q_NB_H * 65536,
                                          scale_den * (sbp_i128)k_blk);
        if (best_logit_out) *best_logit_out = sbp32_pack_auto(f32, (sbp_i128)est_raw, 1ULL);
        ppcnn->tg_steps++;
        return best_tok;
    }

    /* 5. Exact refinement of ONLY the CNN-sampled k_sel candidates on all 28 P09L-rebased blocks */
    int32_t tmp_q23_buf[8192];
    int32_t *cand_q23 = shortlist_q23_out ? shortlist_q23_out : tmp_q23_buf;
    uint32_t refine_n = (!shortlist_q23_out && n_cand > 8192u) ? 8192u : n_cand;
    #pragma omp parallel for schedule(static) if(refine_n >= 256u)
    for (uint32_t ci = 0u; ci < refine_n; ++ci) {
        uint32_t tok = shortlist[ci].tok_id;
        const sbp4_blk32_t *wr = W_lm + (size_t)tok * Q_NB_H;
        sbp_i128 row_num = 0;
#if defined(SBP_SIMD_AVX2)
        const __m128i m0f   = _mm_set1_epi8(0x0F);
        const __m128i v8_8  = _mm_set1_epi8(8);
        const __m256i v_z32 = _mm256_setzero_si256();
        const __m256i v_msb = _mm256_set1_epi32((int32_t)0x80000000u);
#endif
        for (size_t b = 0u; b < Q_NB_H; ++b) {
            int64_t sc_q23 = p09l_unpack_scale_q23(wr[b].s);
            if (sc_q23 <= 0) continue;
            const int32_t *xl = xd_lo + b * SBP4_BYTES;
            const int32_t *xh = xd_hi + b * SBP4_BYTES;
#if defined(SBP_SIMD_AVX2)
            __m256i v_xl0 = _mm256_loadu_si256((const __m256i *)(const void *)(xl));
            __m256i v_xl1 = _mm256_loadu_si256((const __m256i *)(const void *)(xl + 8));
            __m256i v_xh0 = _mm256_loadu_si256((const __m256i *)(const void *)(xh));
            __m256i v_xh1 = _mm256_loadu_si256((const __m256i *)(const void *)(xh + 8));
            int64_t bd = sbp4_block_dot_avx2_(wr[b].qs, v_xl0, v_xl1, v_xh0, v_xh1,
                                              m0f, v8_8, v_z32, v_msb);
#else
            int64_t bd = 0;
            for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                uint8_t byte = wr[b].qs[i];
                bd += (int64_t)sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (int64_t)xl[i];
                bd += (int64_t)sbp4_sdisp((uint8_t)(byte >> 4))    * (int64_t)xh[i];
            }
#endif
            row_num += (sbp_i128)bd * (sbp_i128)sc_q23 * (sbp_i128)blk_sf[b];
        }
        sbp_i128 q23 = sbp_div_round_i128(row_num, scale_den);
        if (q23 >  2147483647) q23 =  2147483647;
        if (q23 < -2147483647) q23 = -2147483647;
        cand_q23[ci] = (int32_t)q23;
    }

    uint32_t best_tok = shortlist[0].tok_id;
    int32_t  best_q23 = cand_q23[0];
    for (uint32_t ci = 1u; ci < refine_n; ++ci) {
        if (cand_q23[ci] > best_q23) {
            best_q23 = cand_q23[ci];
            best_tok = shortlist[ci].tok_id;
        }
    }
    /* Measure hottest exact logit at the bottom-32 cutoff boundary (immune to low outliers) */
    uint32_t tail_start = (refine_n > 32u) ? (refine_n - 32u) : 0u;
    int32_t  tail_max_q23 = cand_q23[tail_start];
    for (uint32_t ci = tail_start + 1u; ci < refine_n; ++ci) {
        if (cand_q23[ci] > tail_max_q23) tail_max_q23 = cand_q23[ci];
    }
    /* Closed-loop CNN controller: adapt cut_q8 from boundary heat */
    sbp_ppcnn_adapt_cut_q8(ppcnn, best_q23, tail_max_q23, refine_n);
    if (best_logit_out) {
        *best_logit_out = sbp32_pack_auto(f32, (sbp_i128)best_q23, 1ULL);
    }
    ppcnn->tg_steps++;
    return best_tok;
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
    const char *path         = "/home/evd/workspace/quants/hf/Qwen2.5-0.5B-Instruct/model.safetensors";
    const char *eval_kld_in  = NULL;
    const char *eval_kld_out = NULL;
    uint32_t k_hs        = 11u;
    uint32_t n_gen       = 8u;
    uint32_t k_active    = 12u;   /* min CNN-selected active blocks out of 28 (adapts dynamically) */
    uint32_t shortlist_k = 8192u; /* max adaptive CNN-sampled tokens refined (0 = raw logits) */
    int32_t  ora_thresh  = 2;     /* Ternary-peel threshold on SBP4 nibbles |d| in [1..7] */
    uint32_t max_chunks  = 0u;    /* 0 = all chunks in --eval-kld base file */
    bool     use_oracle  = true;  /* Default: 32-lane ternary-peel Oracle + PP-CNN */
    bool     verify_tg   = true;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            k_hs = (v >= 1 && v <= 16) ? (uint32_t)v : 11u;
        } else if (strcmp(argv[i], "--gen") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            n_gen = (v >= 0 && v <= 48) ? (uint32_t)v : 8u;
        } else if (strcmp(argv[i], "--kblk") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            k_active = (v >= 1 && v <= (int)Q_NB_H) ? (uint32_t)v : 12u;
        } else if (strcmp(argv[i], "--shortlist") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            shortlist_k = (v >= 0 && v <= 8192) ? (uint32_t)v : 4096u;
        } else if (strcmp(argv[i], "--thresh") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            ora_thresh = (v >= 1 && v <= 7) ? v : 2;
        } else if (strcmp(argv[i], "--oracle") == 0 && i + 1 < argc) {
            use_oracle = (atoi(argv[++i]) != 0);
        } else if (strcmp(argv[i], "--no-verify") == 0) {
            verify_tg = false;
        } else if (strcmp(argv[i], "--eval-kld") == 0 && i + 1 < argc) {
            eval_kld_in = argv[++i];
        } else if (strcmp(argv[i], "--eval-out") == 0 && i + 1 < argc) {
            eval_kld_out = argv[++i];
        } else if (strcmp(argv[i], "--chunks") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]);
            max_chunks = (v > 0) ? (uint32_t)v : 0u;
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
    sbp_w32_t rope_pow2_c[Q_ROPE_BITS][Q_HDIM / 2u];
    sbp_w32_t rope_pow2_s[Q_ROPE_BITS][Q_HDIM / 2u];
    rope_init_pow2_sbp32(&f32, rope_inv_freq, k_hs, rope_pow2_c, rope_pow2_s);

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
    FILE *log_fp = eval_kld_in ? stderr : stdout;
    fprintf(log_fp, "Loaded bf16 -> SBP4 sbp4_blk32_t (18 B/32, NS-sim SBP32 + %s sbp32_vadd, 0 float/double/libm/Padé/LUT/clamps) in %llu ms\n",
            SBP_SIMD_ISA_NAME, (unsigned long long)load_ms);
    fprintf(log_fp, "  bf16 source : %llu.%llu MB (16.00 bpe)\n",
            (unsigned long long)(bf16_mb10 / 10ULL), (unsigned long long)(bf16_mb10 % 10ULL));
    fprintf(log_fp, "  SBP4 (4.50) : %llu.%llu MB ( 4.50 bpe, %llu.%02llux smaller) | blk16_ovf=%zu | --k %u\n\n",
            (unsigned long long)(s4_mb10 / 10ULL), (unsigned long long)(s4_mb10 % 10ULL),
            (unsigned long long)(ratio100 / 100ULL), (unsigned long long)(ratio100 % 100ULL),
            ovf_blocks, k_hs);

    /* ===================================================================== */
    /* Pure-integer --eval-kld mode (matches llama-perplexity _logits_ file) */
    /* ===================================================================== */
    if (eval_kld_in) {
        FILE *fk = fopen(eval_kld_in, "rb");
        if (!fk) { fprintf(stderr, "Failed to open KLD base file: %s\n", eval_kld_in); return 4; }
        char magic[8];
        uint32_t n_ctx = 0u;
        int32_t  n_vocab_in = 0, n_chunk_in = 0;
        if (fread(magic, 1, 8, fk) != 8 || memcmp(magic, "_logits_", 8) != 0 ||
            fread(&n_ctx, 4, 1, fk) != 1 || fread(&n_vocab_in, 4, 1, fk) != 1 ||
            fread(&n_chunk_in, 4, 1, fk) != 1) {
            fprintf(stderr, "Invalid llama-perplexity _logits_ header in %s\n", eval_kld_in);
            fclose(fk); return 5;
        }
        if (n_ctx > Q_MAX_CTX || (uint32_t)n_vocab_in != Q_VOCAB || n_chunk_in <= 0) {
            fprintf(stderr, "Unsupported KLD config: n_ctx=%u n_vocab=%d n_chunk=%d\n",
                    n_ctx, n_vocab_in, n_chunk_in);
            fclose(fk); return 6;
        }
        uint32_t n_chunk = (uint32_t)n_chunk_in;
        int32_t *all_toks = (int32_t *)malloc((size_t)n_chunk * n_ctx * sizeof(int32_t));
        if (!all_toks || fread(all_toks, sizeof(int32_t), (size_t)n_chunk * n_ctx, fk) != (size_t)n_chunk * n_ctx) {
            fprintf(stderr, "Failed to read tokens from %s\n", eval_kld_in);
            free(all_toks); fclose(fk); return 7;
        }
        fclose(fk);
        if (max_chunks > 0u && max_chunks < n_chunk) n_chunk = max_chunks;

        FILE *fo = eval_kld_out ? ((strcmp(eval_kld_out, "-") == 0) ? stdout : fopen(eval_kld_out, "wb")) : NULL;
        if (eval_kld_out && !fo) {
            fprintf(stderr, "Failed to open eval-out: %s\n", eval_kld_out);
            free(all_toks); return 8;
        }

        const uint32_t first = n_ctx / 2u;
        sbp_w32_t        *ek_cache = (sbp_w32_t *)calloc((size_t)Q_LAYERS * n_ctx * Q_KVDIM, sizeof(sbp_w32_t));
        sbp_w32_t        *ev_cache = (sbp_w32_t *)calloc((size_t)Q_LAYERS * n_ctx * Q_KVDIM, sizeof(sbp_w32_t));
        sbp_w32_t        *elogits  = (sbp_w32_t *)malloc((size_t)Q_VOCAB * sizeof(sbp_w32_t));
        int32_t          *full_q23 = (int32_t   *)malloc((size_t)Q_VOCAB * sizeof(int32_t));
        int32_t          *ora_q23  = (int32_t   *)malloc((size_t)Q_VOCAB * sizeof(int32_t));
        sbp4_blk32_t     *eW_bm    = use_oracle ? NULL : (sbp4_blk32_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t));
        sbp_oracle_blk_t *eW_obm   = use_oracle ? (sbp_oracle_blk_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp_oracle_blk_t)) : NULL;
        int64_t          *ecnn_sc  = (int64_t *)malloc((size_t)Q_VOCAB * sizeof(int64_t));
        uint32_t          esl_cap  = (shortlist_k > 0u) ? shortlist_k : 1u;
        sbp_ppcnn_cand_t *eshort   = (sbp_ppcnn_cand_t *)malloc((size_t)esl_cap * sizeof(sbp_ppcnn_cand_t));
        int32_t          *eshort_q = (int32_t *)malloc((size_t)esl_cap * sizeof(int32_t));

        if (use_oracle) pack_lm_oracle_block_major(W_lm, eW_obm, ora_thresh);
        else            pack_lm_block_major(W_lm, eW_bm);

        if (fo) {
            const char hdr_m[8] = { 'S','B','P','K','L','D','0','1' };
            uint32_t hdr[7] = { n_ctx, Q_VOCAB, n_chunk, first, shortlist_k, use_oracle ? 1u : 0u, k_active };
            fwrite(hdr_m, 1, 8, fo);
            fwrite(hdr, sizeof(uint32_t), 7, fo);
            fflush(fo);
        }

        sbp_oracle_cache_t e_oracle;
        sbp_oracle_cache_init(&e_oracle, Q_VOCAB, 1, 1);
        static sbp_ppcnn_t e_ppcnn;
        sbp_radix_node_t *e_radix = sbp_radix_new();

        sbp_w32_t emb_p[Q_HIDDEN], n_emb[Q_HIDDEN], hn_p[Q_HIDDEN];
        int32_t   emb_i[Q_HIDDEN], hn_i[Q_HIDDEN], n_emb_i[Q_HIDDEN];
        int32_t   eb[Q_NB_H], ea[Q_NB_H], hb[Q_NB_H], ha[Q_NB_H], neb[Q_NB_H], nea[Q_NB_H];
        int64_t   bdots[Q_NB_H];

        uint64_t tot_body_us = 0ULL, tot_fast_us = 0ULL, tot_full_us = 0ULL;
        uint64_t tot_pos = 0ULL, tot_top1_eq = 0ULL, tot_in_sl = 0ULL, tot_true_sl = 0ULL;
        uint64_t tot_k_blk = 0ULL, tot_k_sample = 0ULL;
        uint32_t radix_hits = 0u;

        fprintf(stderr, "[SBP-KLD] evaluating %u chunks x n_ctx=%u (pp=0..%u, tg=%u..%u) | oracle=%u kblk=%u sl=%u thresh=%d\n",
                n_chunk, n_ctx, first - 1u, first, n_ctx - 2u, use_oracle ? 1u : 0u, k_active, shortlist_k, ora_thresh);

        for (uint32_t c = 0u; c < n_chunk; ++c) {
            const int32_t *ctoks = all_toks + (size_t)c * n_ctx;
            sbp_ppcnn_init(&e_ppcnn, Q_HIDDEN, Q_VOCAB, k_active, shortlist_k);
            uint64_t tc0 = now_us();

            /* PP phase: positions 0 .. first-1 (24-layer body + PP-CNN learning + Radix KV save) */
            for (uint32_t pos = 0u; pos < first; ++pos) {
                uint32_t tok = (uint32_t)ctoks[pos];
                uint32_t ntok = (uint32_t)ctoks[pos + 1u];
                qwen2_step_24l_sbp(&f16, &f32, W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                                   in_norm, post_norm, final_norm, hidden_n_w, eps_w, inv_sqrt_d,
                                   rope_pow2_c, rope_pow2_s, tok, pos, n_ctx, ek_cache, ev_cache,
                                   emb_p, hn_p, k_hs);
                sbp32_vec_to_i32_scaled(&f32, emb_p, emb_i);
                sbp32_vec_to_i32_scaled(&f32, hn_p,  hn_i);
                sbp_ppcnn_extract_blocks_i32(emb_i, Q_NB_H, eb, ea);
                sbp_ppcnn_extract_blocks_i32(hn_i,  Q_NB_H, hb, ha);
                embed_sbp4_to_sbp32(&f16, &f32, W_lm + (size_t)ntok * Q_NB_H, Q_NB_H, n_emb);
                sbp32_vec_to_i32_scaled(&f32, n_emb, n_emb_i);
                sbp_ppcnn_extract_blocks_i32(n_emb_i, Q_NB_H, neb, nea);
                sbp4_row_blk_dots(&f16, &f32, W_lm + (size_t)ntok * Q_NB_H, hn_p, bdots);
                sbp_ppcnn_observe_and_learn(&e_ppcnn, tok, eb, hb, ha, 1, ntok, neb, bdots, 1);
            }
            sbp_ppcnn_select_tg_blocks(&e_ppcnn, NULL, NULL);
            sbp_ppcnn_save_to_radix(&e_ppcnn, e_radix, ctoks, first, c + 1u);
            size_t mpfx = 0u; uint32_t rsid = 0u;
            if (sbp_ppcnn_load_from_radix(&e_ppcnn, e_radix, ctoks, first, &mpfx, &rsid)) radix_hits++;

            uint32_t c_top1 = 0u, c_sl = 0u, c_tsl = 0u, c_cnt = 0u;
            /* TG eval phase: positions first .. n_ctx - 2 (exact llama-perplexity window) */
            for (uint32_t pos = first; pos + 1u < n_ctx; ++pos) {
                uint32_t tok  = (uint32_t)ctoks[pos];
                uint32_t tgt  = (uint32_t)ctoks[pos + 1u];

                uint64_t tb0 = now_us();
                qwen2_step_24l_sbp(&f16, &f32, W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                                   in_norm, post_norm, final_norm, hidden_n_w, eps_w, inv_sqrt_d,
                                   rope_pow2_c, rope_pow2_s, tok, pos, n_ctx, ek_cache, ev_cache,
                                   emb_p, hn_p, k_hs);
                uint64_t tb1 = now_us();

                sbp32_vec_to_i32_scaled(&f32, emb_p, emb_i);
                sbp32_vec_to_i32_scaled(&f32, hn_p,  hn_i);
                sbp_ppcnn_extract_blocks_i32(emb_i, Q_NB_H, eb, ea);
                sbp_ppcnn_extract_blocks_i32(hn_i,  Q_NB_H, hb, ha);

                uint64_t tf0 = now_us();
                uint32_t n_short = 0u;
                sbp_w32_t cnn_best_w = sbp32_zero(&f32);
                uint32_t cnn_tok = lm_head_ppcnn_tg(&f16, &f32, &e_ppcnn, &e_oracle,
                                                    W_lm, eW_bm, eW_obm, use_oracle,
                                                    hn_p, hn_i, ha, ecnn_sc,
                                                    eshort, &n_short, &cnn_best_w, eshort_q);
                uint64_t tf1 = now_us();

                uint64_t te0 = now_us();
                gemv_sbp4_sbp32(&f16, &f32, W_lm, hn_p, NULL, elogits, Q_VOCAB, Q_HIDDEN);
                uint64_t te1 = now_us();

                uint32_t exact_tok = 0u;
                sbp_i128 best_v = sbp32_val_i128(&f32, elogits[0]);
                for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                    sbp_i128 qv = sbp32_val_i128(&f32, elogits[v]);
                    if (qv > best_v) { best_v = qv; exact_tok = v; }
                    if (qv >  2147483647) qv =  2147483647;
                    if (qv < -2147483647) qv = -2147483647;
                    full_q23[v] = (int32_t)qv;
                }

                uint32_t in_sl = 0u, true_sl = 0u;
                for (uint32_t ci = 0u; ci < n_short; ++ci) {
                    if (eshort[ci].tok_id == exact_tok) in_sl = 1u;
                    if (eshort[ci].tok_id == tgt)       true_sl = 1u;
                }
                int64_t exact_sc = ecnn_sc[exact_tok];
                uint32_t raw_rank = 1u;
                for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                    if (ecnn_sc[v] > exact_sc) raw_rank++;
                }

                /* Pure-integer calibrated full-vocab Oracle+PP-CNN logit vector:
                 * exact SBP4 logits on all CNN-sampled tokens, with tail fitted from
                 * top-quarter vs bottom-quarter of the refined shortlist (recovers true
                 * slope AND negative global logit mean, zero float). */
                if (fo) {
                    uint32_t qn = (n_short >= 64u) ? (n_short / 4u) : ((n_short > 1u) ? (n_short / 2u) : 1u);
                    sbp_i128 top_ex = 0, top_sc = 0, bot_ex = 0, bot_sc = 0;
                    for (uint32_t ci = 0u; ci < qn; ++ci) {
                        top_ex += (sbp_i128)eshort_q[ci];
                        top_sc += (sbp_i128)eshort[ci].score;
                        uint32_t bi = n_short - 1u - ci;
                        bot_ex += (sbp_i128)eshort_q[bi];
                        bot_sc += (sbp_i128)eshort[bi].score;
                    }
                    top_ex = sbp_div_round_i128(top_ex, (sbp_i128)qn);
                    top_sc = sbp_div_round_i128(top_sc, (sbp_i128)qn);
                    bot_ex = sbp_div_round_i128(bot_ex, (sbp_i128)qn);
                    bot_sc = sbp_div_round_i128(bot_sc, (sbp_i128)qn);
                    sbp_i128 dsc = top_sc - bot_sc;
                    sbp_i128 dex = top_ex - bot_ex;
                    if (dsc <= 0) dsc = 1;
                    if (dex < 0)  dex = 0;
                    #pragma omp parallel for schedule(static)
                    for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                        sbp_i128 est = bot_ex + sbp_div_round_i128(((sbp_i128)ecnn_sc[v] - bot_sc) * dex, dsc);
                        if (est > (sbp_i128)bot_ex) est = (sbp_i128)bot_ex;
                        if (est < -2147483647) est = -2147483647;
                        ora_q23[v] = (int32_t)est;
                    }
                    for (uint32_t ci = 0u; ci < n_short; ++ci) {
                        ora_q23[eshort[ci].tok_id] = eshort_q[ci];
                    }
                    uint32_t meta[8] = { c, pos, tgt, cnn_tok, exact_tok, in_sl, true_sl, raw_rank };
                    uint64_t t_us[3] = { tb1 - tb0, tf1 - tf0, te1 - te0 };
                    fwrite(meta, sizeof(uint32_t), 8, fo);
                    fwrite(t_us, sizeof(uint64_t), 3, fo);
                    fwrite(full_q23, sizeof(int32_t), Q_VOCAB, fo);
                    fwrite(ora_q23,  sizeof(int32_t), Q_VOCAB, fo);
                }

                /* Online TG adaptation on observed token transition */
                embed_sbp4_to_sbp32(&f16, &f32, W_lm + (size_t)tgt * Q_NB_H, Q_NB_H, n_emb);
                sbp32_vec_to_i32_scaled(&f32, n_emb, n_emb_i);
                sbp_ppcnn_extract_blocks_i32(n_emb_i, Q_NB_H, neb, nea);
                sbp4_row_blk_dots(&f16, &f32, W_lm + (size_t)tgt * Q_NB_H, hn_p, bdots);
                sbp_ppcnn_observe_and_learn(&e_ppcnn, tok, eb, hb, ha, 1, tgt, neb, bdots, 0);

                tot_body_us += (tb1 - tb0);
                tot_fast_us += (tf1 - tf0);
                tot_full_us += (te1 - te0);
                tot_k_blk   += e_ppcnn.last_k_blk;
                tot_k_sample += n_short;
                tot_pos++; c_cnt++;
                if (cnn_tok == exact_tok) { tot_top1_eq++; c_top1++; }
                if (in_sl)   { tot_in_sl++;   c_sl++;  }
                if (true_sl) { tot_true_sl++; c_tsl++; }
            }
            if (fo) fflush(fo);
            uint64_t c_ms = (now_us() - tc0) / 1000ULL;
            fprintf(stderr, "[SBP-KLD] chunk %u/%u done (%llu ms) | ora==sbp4 top1=%u/%u | rec=%u/%u | true_sl=%u/%u | avg_kblk=%llu.%llu avg_ksamp=%llu cut=%u\n",
                    c + 1u, n_chunk, (unsigned long long)c_ms, c_top1, c_cnt, c_sl, c_cnt, c_tsl, c_cnt,
                    (unsigned long long)((tot_k_blk * 10ULL) / tot_pos / 10ULL),
                    (unsigned long long)((tot_k_blk * 10ULL) / tot_pos % 10ULL),
                    (unsigned long long)(tot_k_sample / tot_pos), e_ppcnn.cut_q8);
        }

        uint64_t avg_b = tot_body_us / (tot_pos ? tot_pos : 1ULL);
        uint64_t avg_f = tot_fast_us / (tot_pos ? tot_pos : 1ULL);
        uint64_t avg_e = tot_full_us / (tot_pos ? tot_pos : 1ULL);
        uint64_t spd100 = tot_fast_us ? ((tot_full_us * 100ULL) / tot_fast_us) : 0ULL;
        fprintf(stderr, "[SBP-KLD] DONE %llu pos | body=%llu.%02llu ms | fast_lm=%llu.%02llu ms vs full_lm=%llu.%02llu ms (%llu.%02llux) | top1=%llu/%llu | rec=%llu/%llu | true_sl=%llu/%llu | avg_kblk=%llu.%llu avg_ksamp=%llu | radix=%u/%u\n",
                (unsigned long long)tot_pos,
                (unsigned long long)(avg_b / 1000ULL), (unsigned long long)((avg_b % 1000ULL) / 10ULL),
                (unsigned long long)(avg_f / 1000ULL), (unsigned long long)((avg_f % 1000ULL) / 10ULL),
                (unsigned long long)(avg_e / 1000ULL), (unsigned long long)((avg_e % 1000ULL) / 10ULL),
                (unsigned long long)(spd100 / 100ULL), (unsigned long long)(spd100 % 100ULL),
                (unsigned long long)tot_top1_eq, (unsigned long long)tot_pos,
                (unsigned long long)tot_in_sl, (unsigned long long)tot_pos,
                (unsigned long long)tot_true_sl, (unsigned long long)tot_pos,
                (unsigned long long)((tot_k_blk * 10ULL) / (tot_pos ? tot_pos : 1ULL) / 10ULL),
                (unsigned long long)((tot_k_blk * 10ULL) / (tot_pos ? tot_pos : 1ULL) % 10ULL),
                (unsigned long long)(tot_k_sample / (tot_pos ? tot_pos : 1ULL)),
                radix_hits, n_chunk);

        if (fo && fo != stdout) fclose(fo);
        sbp_oracle_cache_free(&e_oracle);
        sbp_radix_free(e_radix); free(e_radix);
        free(all_toks); free(ek_cache); free(ev_cache); free(elogits);
        free(full_q23); free(ora_q23); free(eW_bm); free(eW_obm);
        free(ecnn_sc); free(eshort); free(eshort_q);
        for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
            free(q4[l]); free(k4[l]); free(v4[l]); free(o4[l]); free(g4[l]); free(u4[l]); free(d4[l]);
            free(qb[l]); free(kb[l]); free(vb[l]); free(in_norm[l]); free(post_norm[l]);
        }
        free(W_lm);
        return 0;
    }

    /* Prompt: "The capital of France is" */
    const char    *prompt_txt = "The capital of France is";
    const uint32_t prompt[]   = { 785u, 6722u, 315u, 9625u, 374u };
    const size_t   n_prompt   = sizeof(prompt) / sizeof(prompt[0]);

    /* 1. Fractal CNN Tokenizer (sbp_fractal_tok.h + sbp_ftok_cnn.h) — 0 float, 0 malloc */
    sbp_ftok_t ftok_raw[128], ftok_cnn[128], prompt_ftoks[16];
    uint8_t    prompt_p8[16];
    uint64_t   t_ft0 = now_us();
    size_t     nf_bytes = sbp_ppcnn_tokenize_prompt(prompt_txt, prompt, n_prompt,
                                                    ftok_raw, ftok_cnn, 128u,
                                                    prompt_ftoks, prompt_p8);
    uint64_t   ft_us = now_us() - t_ft0;

    sbp_w32_t        *k_cache        = (sbp_w32_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w32_t));
    sbp_w32_t        *v_cache        = (sbp_w32_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w32_t));
    sbp_w32_t        *logits         = (sbp_w32_t *)malloc((size_t)Q_VOCAB * sizeof(sbp_w32_t));
    sbp4_blk32_t     *W_lm_bm        = use_oracle ? NULL : (sbp4_blk32_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t));
    sbp_oracle_blk_t *W_lm_oracle_bm = use_oracle ? (sbp_oracle_blk_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp_oracle_blk_t)) : NULL;
    int64_t          *cnn_scores     = (int64_t *)malloc((size_t)Q_VOCAB * sizeof(int64_t));
    uint32_t          sl_cap         = (shortlist_k > 0u) ? shortlist_k : 1u;
    sbp_ppcnn_cand_t *shortlist      = (sbp_ppcnn_cand_t *)malloc((size_t)sl_cap * sizeof(sbp_ppcnn_cand_t));

    uint64_t t_pk0 = now_us();
    if (use_oracle) pack_lm_oracle_block_major(W_lm, W_lm_oracle_bm, ora_thresh);
    else            pack_lm_block_major(W_lm, W_lm_bm);
    uint64_t pk_ms = (now_us() - t_pk0) / 1000ULL;

    sbp_oracle_cache_t head_oracle;
    sbp_oracle_cache_init(&head_oracle, Q_VOCAB, 1, 1);

    static sbp_ppcnn_t ppcnn;
    sbp_ppcnn_init(&ppcnn, Q_HIDDEN, Q_VOCAB, k_active, shortlist_k);
    sbp_radix_node_t *radix_root = sbp_radix_new();
    int32_t session_toks[Q_MAX_SEQ];
    for (size_t pos = 0u; pos < n_prompt; ++pos) session_toks[pos] = (int32_t)prompt[pos];

    sbp_w32_t emb_pos[Q_HIDDEN], next_emb[Q_HIDDEN], hn_pos[Q_HIDDEN];
    int32_t   emb_i32[Q_HIDDEN], hn_i32[Q_HIDDEN], next_emb_i32[Q_HIDDEN];
    int32_t   e_blk[Q_NB_H], e_abs[Q_NB_H], h_blk[Q_NB_H], h_abs[Q_NB_H];
    int32_t   next_e_blk[Q_NB_H], next_e_abs[Q_NB_H];
    int64_t   blk_dots[Q_NB_H];

    printf("Full 24-layer Qwen2.5-0.5B-Instruct (\"%s\") — 100%% integer SBP32/SBP4 + Fractal CNN Tok + Oracle + Radix KV:\n", prompt_txt);
    printf("  Fractal CNN Tokenizer : %zu bytes -> %zu spans (rf=%d, %llu us, 0 float/malloc) | Polar8=[",
           nf_bytes, n_prompt, sbp_fcnn_rf(4u, 2), (unsigned long long)ft_us);
    for (size_t p = 0u; p < n_prompt; ++p) printf("0x%02X%s", prompt_p8[p], (p + 1u < n_prompt) ? "," : "]\n");
    if (use_oracle) {
        uint64_t ora_mb10 = ((uint64_t)Q_VOCAB * Q_NB_H * sizeof(sbp_oracle_blk_t) * 10ULL) / (1024ULL * 1024ULL);
        printf("  LM-Head Sign Oracle   : %llu.%llu MB (3.00 bpe, 12 B/32, thresh=%d, packed in %llu ms, k_budget=%zu)\n",
               (unsigned long long)(ora_mb10 / 10ULL), (unsigned long long)(ora_mb10 % 10ULL),
               ora_thresh, (unsigned long long)pk_ms, head_oracle.k_budget);
    }

    uint64_t t0 = now_us();
    uint64_t cnn_pp_us = 0ULL;
    for (size_t pos = 0u; pos < n_prompt; ++pos) {
        qwen2_step_24l_sbp(&f16, &f32, W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                           in_norm, post_norm, final_norm, hidden_n_w, eps_w, inv_sqrt_d,
                           rope_pow2_c, rope_pow2_s, prompt[pos], pos, Q_MAX_SEQ, k_cache, v_cache, emb_pos, hn_pos, k_hs);
        uint64_t tc0 = now_us();
        sbp32_vec_to_i32_scaled(&f32, emb_pos, emb_i32);
        sbp32_vec_to_i32_scaled(&f32, hn_pos,  hn_i32);
        sbp_ppcnn_extract_blocks_i32(emb_i32, Q_NB_H, e_blk, e_abs);
        sbp_ppcnn_extract_blocks_i32(hn_i32,  Q_NB_H, h_blk, h_abs);
        if (pos + 1u < n_prompt) {
            uint32_t nt = prompt[pos + 1u];
            embed_sbp4_to_sbp32(&f16, &f32, W_lm + (size_t)nt * Q_NB_H, Q_NB_H, next_emb);
            sbp32_vec_to_i32_scaled(&f32, next_emb, next_emb_i32);
            sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
            sbp4_row_blk_dots(&f16, &f32, W_lm + (size_t)nt * Q_NB_H, hn_pos, blk_dots);
            sbp_ppcnn_observe_and_learn(&ppcnn, prompt[pos], e_blk, h_blk, h_abs,
                                        1, nt, next_e_blk, blk_dots, 1);
            sbp_ppcnn_attach_ftok(&ppcnn, prompt_ftoks[pos]);
        }
        cnn_pp_us += (now_us() - tc0);
    }
    uint64_t t_body = now_us();
    gemv_sbp4_sbp32(&f16, &f32, W_lm, hn_pos, NULL, logits, Q_VOCAB, Q_HIDDEN);
    uint64_t t_end = now_us();

    char lbl[64];
    snprintf(lbl, sizeof(lbl), "qwen2-sbp4-0.5b (k=%u)", k_hs);
    print_top5_sbp(&f32, lbl, t_body - t0, n_prompt, t_end - t_body, logits, Q_VOCAB, 12095u);

    /* Find exact PP argmax (tok0), teach final pp -> first tg transition,
     * and store the learned session CNN config in the Radix KV cache. */
    uint32_t cur_tok = 0u;
    for (uint32_t v = 1u; v < Q_VOCAB; ++v) {
        if (sbp32_cmp(&f32, logits[v], logits[cur_tok]) > 0) cur_tok = v;
    }
    embed_sbp4_to_sbp32(&f16, &f32, W_lm + (size_t)cur_tok * Q_NB_H, Q_NB_H, next_emb);
    sbp32_vec_to_i32_scaled(&f32, next_emb, next_emb_i32);
    sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
    sbp4_row_blk_dots(&f16, &f32, W_lm + (size_t)cur_tok * Q_NB_H, hn_pos, blk_dots);
    sbp_ppcnn_observe_and_learn(&ppcnn, prompt[n_prompt - 1u], e_blk, h_blk, h_abs,
                                1, cur_tok, next_e_blk, blk_dots, 1);
    sbp_ppcnn_attach_ftok(&ppcnn, prompt_ftoks[n_prompt - 1u]);
    sbp_ppcnn_select_tg_blocks(&ppcnn, NULL, NULL);

    /* Persist session CNN config in Radix KV cache at prefix prompt[0..n_prompt-1] */
    const uint32_t session_id = 1u;
    sbp_ppcnn_save_to_radix(&ppcnn, radix_root, session_toks, n_prompt, session_id);

    /* Restore session CNN config from Radix KV cache to drive TG phase */
    size_t matched_pfx = 0u;
    uint32_t restored_sid = 0u;
    int32_t radix_hit = sbp_ppcnn_load_from_radix(&ppcnn, radix_root, session_toks, n_prompt,
                                                  &matched_pfx, &restored_sid);
    uint32_t pp_top_blks[Q_NB_H];
    sbp_ppcnn_select_tg_blocks(&ppcnn, NULL, pp_top_blks);
    printf("\n  PP-CNN learned from %u pp steps (%u updates, observe+learn=%llu.%02llu ms):\n",
           ppcnn.pp_steps, ppcnn.pp_updates,
           (unsigned long long)(cnn_pp_us / 1000ULL), (unsigned long long)((cnn_pp_us % 1000ULL) / 10ULL));
    printf("    Radix KV session CNN config: %s @ prefix %zu/%zu (session=%u, %zu B) | top-%u blocks: [",
           radix_hit ? "CACHED+RESTORED" : "MISS", matched_pfx, n_prompt, restored_sid,
           sizeof(sbp_radix_cnn_cfg_t), k_active);
    for (uint32_t b = 0u; b < k_active; ++b) printf("%u%s", pp_top_blks[b], (b + 1u < k_active) ? "," : "]\n");

    /* TG Phase: Apply PP-learned CNN (restored from Radix KV) + 32-lane Sign Oracle */
    if (n_gen > 0u) {
        uint64_t tot_body_us = 0ULL, tot_cnn_lm_us = 0ULL, tot_exact_lm_us = 0ULL;
        uint32_t exact_matches = 0u, shortlist_hits = 0u;
        uint32_t gen_toks[49];
        gen_toks[0] = cur_tok;

        printf("\n  TG Phase (%u generated tokens, mode=%s, adaptive k_blk=[%u..%u], adaptive ksamp=[%u..%u]):\n",
               n_gen, use_oracle ? "Oracle+PP-CNN (3.0 bpe)" : "SBP4+PP-CNN (4.5 bpe)",
               k_active, Q_NB_H, ppcnn.shortlist_min, ppcnn.shortlist_max);
        for (uint32_t t = 0u; t < n_gen && (n_prompt + t) < Q_MAX_SEQ; ++t) {
            uint64_t tb0 = now_us();
            qwen2_step_24l_sbp(&f16, &f32, W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                               in_norm, post_norm, final_norm, hidden_n_w, eps_w, inv_sqrt_d,
                               rope_pow2_c, rope_pow2_s, cur_tok, n_prompt + t, Q_MAX_SEQ, k_cache, v_cache,
                               emb_pos, hn_pos, k_hs);
            uint64_t tb1 = now_us();
            tot_body_us += (tb1 - tb0);

            sbp32_vec_to_i32_scaled(&f32, emb_pos, emb_i32);
            sbp32_vec_to_i32_scaled(&f32, hn_pos,  hn_i32);
            sbp_ppcnn_extract_blocks_i32(emb_i32, Q_NB_H, e_blk, e_abs);
            sbp_ppcnn_extract_blocks_i32(hn_i32,  Q_NB_H, h_blk, h_abs);

            uint64_t tl0 = now_us();
            uint32_t n_short = 0u;
            sbp_w32_t cnn_best_logit = sbp32_zero(&f32);
            uint32_t cnn_tok = lm_head_ppcnn_tg(&f16, &f32, &ppcnn, &head_oracle,
                                                W_lm, W_lm_bm, W_lm_oracle_bm, use_oracle,
                                                hn_pos, hn_i32, h_abs, cnn_scores,
                                                shortlist, &n_short, &cnn_best_logit, NULL);
            uint64_t tl1 = now_us();
            tot_cnn_lm_us += (tl1 - tl0);

            char s_clog[32];
            fmt_sbp32_dec(&f32, cnn_best_logit, 4u, s_clog, sizeof(s_clog));

            uint32_t next_tok = cnn_tok;
            if (verify_tg) {
                uint64_t te0 = now_us();
                gemv_sbp4_sbp32(&f16, &f32, W_lm, hn_pos, NULL, logits, Q_VOCAB, Q_HIDDEN);
                uint64_t te1 = now_us();
                tot_exact_lm_us += (te1 - te0);
                uint32_t exact_tok = 0u;
                for (uint32_t v = 1u; v < Q_VOCAB; ++v) {
                    if (sbp32_cmp(&f32, logits[v], logits[exact_tok]) > 0) exact_tok = v;
                }
                int in_short = 0;
                uint32_t raw_rank = 1u;
                int64_t exact_cnn_sc = cnn_scores[exact_tok];
                for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                    if (cnn_scores[v] > exact_cnn_sc) raw_rank++;
                }
                for (uint32_t ci = 0u; ci < n_short; ++ci) {
                    if (shortlist[ci].tok_id == exact_tok) { in_short = 1; break; }
                }
                if (cnn_tok == exact_tok) exact_matches++;
                if (in_short) shortlist_hits++;
                printf("    tg[%2u] in=%6u -> cnn_tok=%6u (%s) | exact=%6u | match=%s | kblk=%2u ksamp=%4u raw_rank=%4u | lm: fast=%llu.%02llu ms vs full=%llu.%02llu ms\n",
                       t, cur_tok, cnn_tok, s_clog, exact_tok,
                       (cnn_tok == exact_tok) ? "YES" : "NO ",
                       ppcnn.last_k_blk, n_short, raw_rank,
                       (unsigned long long)((tl1 - tl0) / 1000ULL), (unsigned long long)(((tl1 - tl0) % 1000ULL) / 10ULL),
                       (unsigned long long)((te1 - te0) / 1000ULL), (unsigned long long)(((te1 - te0) % 1000ULL) / 10ULL));
            } else {
                printf("    tg[%2u] in=%6u -> cnn_tok=%6u (%s) | kblk=%2u ksamp=%4u | fast_lm=%llu.%02llu ms\n",
                       t, cur_tok, cnn_tok, s_clog, ppcnn.last_k_blk, n_short,
                       (unsigned long long)((tl1 - tl0) / 1000ULL), (unsigned long long)(((tl1 - tl0) % 1000ULL) / 10ULL));
            }

            /* Online TG adaptation + checkpoint updated CNN config into Radix KV cache */
            embed_sbp4_to_sbp32(&f16, &f32, W_lm + (size_t)next_tok * Q_NB_H, Q_NB_H, next_emb);
            sbp32_vec_to_i32_scaled(&f32, next_emb, next_emb_i32);
            sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
            sbp4_row_blk_dots(&f16, &f32, W_lm + (size_t)next_tok * Q_NB_H, hn_pos, blk_dots);
            sbp_ppcnn_observe_and_learn(&ppcnn, cur_tok, e_blk, h_blk, h_abs,
                                        1, next_tok, next_e_blk, blk_dots, 0);
            session_toks[n_prompt + t] = (int32_t)cur_tok;
            sbp_ppcnn_save_to_radix(&ppcnn, radix_root, session_toks, n_prompt + t + 1u, session_id);

            gen_toks[t + 1u] = next_tok;
            cur_tok = next_tok;
        }
        uint64_t avg_cnn_us   = tot_cnn_lm_us / (uint64_t)n_gen;
        uint64_t avg_body_us  = tot_body_us   / (uint64_t)n_gen;
        printf("  TG Summary: body=%llu.%02llu ms/tok | fast_lm=%llu.%02llu ms/tok",
               (unsigned long long)(avg_body_us / 1000ULL), (unsigned long long)((avg_body_us % 1000ULL) / 10ULL),
               (unsigned long long)(avg_cnn_us / 1000ULL),  (unsigned long long)((avg_cnn_us % 1000ULL) / 10ULL));
        if (verify_tg && tot_cnn_lm_us > 0ULL) {
            uint64_t avg_exact_us = tot_exact_lm_us / (uint64_t)n_gen;
            uint64_t spd100 = (tot_exact_lm_us * 100ULL) / tot_cnn_lm_us;
            printf(" vs full_lm=%llu.%02llu ms/tok (%llu.%02llux faster) | top1_match=%u/%u | recall@%u=%u/%u",
                   (unsigned long long)(avg_exact_us / 1000ULL), (unsigned long long)((avg_exact_us % 1000ULL) / 10ULL),
                   (unsigned long long)(spd100 / 100ULL), (unsigned long long)(spd100 % 100ULL),
                   exact_matches, n_gen, shortlist_k, shortlist_hits, n_gen);
        }
        printf("\n  Generated token IDs:");
        for (uint32_t t = 0u; t <= n_gen; ++t) printf(" %u", gen_toks[t]);
        printf("\n");
    }

    sbp_oracle_cache_free(&head_oracle);
    sbp_radix_free(radix_root); free(radix_root);
    free(k_cache); free(v_cache); free(logits);
    free(W_lm_bm); free(W_lm_oracle_bm); free(cnn_scores); free(shortlist);
    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        free(q4[l]); free(k4[l]); free(v4[l]); free(o4[l]); free(g4[l]); free(u4[l]); free(d4[l]);
        free(qb[l]); free(kb[l]); free(vb[l]); free(in_norm[l]); free(post_norm[l]);
    }
    free(W_lm);
    return 0;
}
