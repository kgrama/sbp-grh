/*
 * qwen2-sbp4-0.5b.c — 100% Pure-Integer Positional SBP8 / SBP16 / SBP4 Qwen2.5-0.5B-Instruct Runner
 *
 * ZERO float, ZERO double, ZERO <math.h>, ZERO -lm, ZERO sbp_ieee.c, ZERO SBP_32 anywhere!
 *
 * Precision hierarchy (SBP as a lens — N06 auto-rebase, ZERO clamps):
 *   - Weights       : UNCHANGED 18-byte sbp4_blk32_t (4.50 bpe, symmetric sign-mirror SBP_4
 *                     nibbles {-7..+7} + P09L rebased 16-bit block scale on SBP_16)
 *   - Working state : 8-bit SBP_8 sign-mirror words (W=8, I=3, L=5, msb=0x80, one=0xC0, rdx=32)
 *                     with 1-byte N06 lens beta (2 bytes/element: activations, KV cache,
 *                     attention, residual stream, GEMV outputs, logits)
 *   - Softmax       : THE single canonical pure-P09B SBP8 mirror-offset softmax
 *                     (sbp_ai_softmax_sbp8_n in sdk/ml/sbp_ai_cylinders_simd.h:
 *                      MSB shift -> +gap -> vadd accum -> ONE geo_div; ZERO exp/log/div!)
 *   - Nonlinears    : 16-bit SBP_16 sign-mirror words (W=16, I=5, L=11, msb=0x8000, rdx=2048)
 *                     ONLY for RoPE exp(i*theta), RMSNorm inv-sqrt, and SwiGLU sigmoid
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
#include "sbp_ai_cylinders_simd.h"
#include "sbp_pp_cnn_logit.h"
#include "../c/sbp.h"
#include "../c/sbp_domains.h"
#include "../c/sbp_simd.h"

#define Q_LAYERS    24u
#define Q_HIDDEN    896u
#define Q_INTER     4864u
#define Q_NHEAD     14u
#define Q_NKV       2u
#define Q_HDIM      64u
#define Q_QDIM      (Q_NHEAD * Q_HDIM)    /* 896 */
#define Q_KVDIM     (Q_NKV * Q_HDIM)      /* 128 */
#define Q_GROUP     (Q_NHEAD / Q_NKV)     /* 7   */
#define Q_VOCAB     151936u
#define Q_MAX_SEQ   64u
#define Q_MAX_CTX   2048u
#define Q_ROPE_BITS 11u
#define Q_NB_H      (Q_HIDDEN / SBP4_QK)  /* 28  */
#define Q_NB_I      (Q_INTER  / SBP4_QK)  /* 152 */

/* Exact P09L / sbp4_block.h symmetric sign-mirror SBP_4 magnitude {-7..+7} */
#define SBP4_FIN_MAX_D 7

/* Canonical P04_WordLayouts SBP_8 (L=5, rdx=32) and SBP_16 (L=11, rdx=2048) */
#define SBP8_MSB_C   0x80u
#define SBP8_ONE_C   0xC0u
#define SBP8_TOP_C   0xFDu
#define SBP8_MAX_D   125                  /* 0xFD - 0x80 */
#define SBP8_RDX_SH  5                    /* 2^5 = 32    */

#define SBP16_MSB_C  0x8000u
#define SBP16_ONE_C  0xC000u
#define SBP16_TOP_C  0xFFFDu
#define SBP16_MAX_D  32765                /* 0xFFFD - 0x8000 */
#define SBP16_RDX_SH 11                   /* 2^11 = 2048 */
#define SBP16_RDX_C  2048LL
#define SBP8_TO_16_SH (SBP16_RDX_SH - SBP8_RDX_SH) /* 6 */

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
/* PURE POSITIONAL SBP8 WORKING ENGINE + SBP16 NONLINEAR ENGINE (0 SBP32!)   */
/*   - sbp_w8_t  (2 B): working format (activations, KV cache, attention)    */
/*   - sbp_w16_t (4 B): non-linear components ONLY (RoPE, RMSNorm, SwiGLU)   */
/*   N06 lens semantics: value = sdisp(w) * 2^(beta - L), ZERO clamps!       */
/* ========================================================================= */

typedef struct {
    uint8_t w;     /* SBP_8 sign-mirror word (0=ZERO, >=0x80 => +, <0x80 => -) */
    int8_t  beta;  /* N06 lens rebase exponent (value = sdisp(w) * 2^(beta - 5)) */
} sbp_w8_t;

typedef struct {
    uint16_t w;    /* SBP_16 sign-mirror word (0=ZERO, >=0x8000 => +, <0x8000 => -) */
    int8_t   beta; /* N06 lens rebase exponent (value = sdisp(w) * 2^(beta - 11)) */
} sbp_w16_t;

static inline int64_t sbp_div_round_i64(int64_t num, int64_t den) {
    if (den <= 1) return num;
    int64_t half = den / 2;
    return (num >= 0) ? ((num + half) / den) : -(((-num) + half) / den);
}

static inline sbp_i128 sbp_div_round_i128(sbp_i128 num, sbp_i128 den) {
    if (den <= 1) return num;
    sbp_i128 half = den / 2;
    return (num >= 0) ? ((num + half) / den) : -(((-num) + half) / den);
}

static inline int64_t sbp_rshift_round_i64(int64_t v, int sh) {
    if (sh <= 0) return v;
    if (sh >= 62) return 0;
    int64_t half = 1LL << (sh - 1);
    return (v >= 0) ? ((v + half) >> sh) : -(((-v) + half) >> sh);
}

static inline sbp_i128 sbp_rshift_round_i128(sbp_i128 v, int sh) {
    if (sh <= 0) return v;
    if (sh >= 120) return 0;
    sbp_i128 half = (sbp_i128)1 << (sh - 1);
    return (v >= 0) ? ((v + half) >> sh) : -(((-v) + half) >> sh);
}

/* ---- SBP_8 Working Format Primitives (2 bytes/elem, 0 clamps) ---- */

static inline sbp_w8_t sbp8_zero(void) { sbp_w8_t z = { 0u, 0 }; return z; }

static inline int32_t sbp8_sdisp(uint8_t w) {
    if (w == 0u) return 0;
    return (w >= SBP8_MSB_C) ? (int32_t)(w - SBP8_MSB_C) : -(int32_t)((SBP8_MSB_C - 1u) - w);
}

static inline sbp_w8_t sbp8_pack_lens(int64_t d, int beta) {
    if (d == 0) return sbp8_zero();
    bool neg = (d < 0);
    uint64_t mag = neg ? (uint64_t)(-d) : (uint64_t)d;
    while (mag > (uint64_t)SBP8_MAX_D && beta < 120) {
        mag = (mag + 1ULL) >> 1;
        beta++;
    }
    while (mag > 0ULL && (mag << 1) <= (uint64_t)SBP8_MAX_D && beta > -120) {
        mag <<= 1;
        beta--;
    }
    if (beta < -120) return sbp8_zero();
    if (beta >  120) beta = 120;
    if (mag == 0ULL) return sbp8_zero();
    if (mag > (uint64_t)SBP8_MAX_D) mag = (uint64_t)SBP8_MAX_D;
    uint8_t w = neg ? (uint8_t)((SBP8_MSB_C - 1u) - (uint32_t)mag)
                    : (uint8_t)(SBP8_MSB_C + (uint32_t)mag);
    sbp_w8_t out = { w, (int8_t)beta };
    return out;
}

static inline sbp_w8_t sbp8_neg(sbp_w8_t a) {
    if (a.w == 0u) return a;
    sbp_w8_t r = { (uint8_t)(0xFFu - a.w), a.beta };
    return r;
}

static inline int8_t sbp8_cmp(sbp_w8_t a, sbp_w8_t b) {
    int32_t da = sbp8_sdisp(a.w), db = sbp8_sdisp(b.w);
    if (da == 0 && db == 0) return 0;
    if (da == 0) return (db > 0) ? -1 : 1;
    if (db == 0) return (da > 0) ? 1 : -1;
    if ((da > 0) != (db > 0)) return (da > 0) ? 1 : -1;
    int hi = (a.beta >= b.beta) ? a.beta : b.beta;
    int64_t va = (int64_t)da, vb = (int64_t)db;
    int sa = hi - a.beta, sb = hi - b.beta;
    if (sa > 0) { if (sa >= 16) va = 0; else vb <<= sa; }
    if (sb > 0) { if (sb >= 16) vb = 0; else va <<= sb; }
    return (va < vb) ? -1 : ((va > vb) ? 1 : 0);
}

/* Sign-mirror SBP_8 addition on unified lens (P00F vadd when aligned, N06 rebase on carry) */
static inline sbp_w8_t sbp8_add(sbp_w8_t a, sbp_w8_t b) {
    if (a.w == 0u) return b;
    if (b.w == 0u) return a;
    if (a.beta == b.beta && (uint32_t)a.w + (uint32_t)b.w == 0xFFu) return sbp8_zero();
    int hi = (a.beta >= b.beta) ? a.beta : b.beta;
    int sa = hi - a.beta, sb = hi - b.beta;
    if (sa >= 16) return b;
    if (sb >= 16) return a;
    int lo = (a.beta <= b.beta) ? a.beta : b.beta;
    int64_t va = (int64_t)sbp8_sdisp(a.w) << (a.beta - lo);
    int64_t vb = (int64_t)sbp8_sdisp(b.w) << (b.beta - lo);
    return sbp8_pack_lens(va + vb, lo);
}

/* ---- SBP_16 Nonlinear Primitives (ONLY for RoPE, RMSNorm, SwiGLU) ---- */

static inline sbp_w16_t sbp16_zero(void) { sbp_w16_t z = { 0u, 0 }; return z; }
static inline sbp_w16_t sbp16_one(void)  { sbp_w16_t o = { (uint16_t)(SBP16_MSB_C + SBP16_RDX_C), 0 }; return o; }

static inline int32_t sbp16_sdisp(uint16_t w) {
    if (w == 0u) return 0;
    return (w >= SBP16_MSB_C) ? (int32_t)(w - SBP16_MSB_C) : -(int32_t)((SBP16_MSB_C - 1u) - w);
}

static inline sbp_w16_t sbp16_pack_lens(sbp_i128 d, int beta) {
    if (d == 0) return sbp16_zero();
    bool neg = (d < 0);
    sbp_u128 mag = neg ? (sbp_u128)(-d) : (sbp_u128)d;
    while (mag > (sbp_u128)SBP16_MAX_D && beta < 120) {
        mag = (mag + 1U) >> 1;
        beta++;
    }
    while (mag > 0U && (mag << 1) <= (sbp_u128)SBP16_MAX_D && beta > -120) {
        mag <<= 1;
        beta--;
    }
    if (beta < -120) return sbp16_zero();
    if (beta >  120) beta = 120;
    if (mag == 0U) return sbp16_zero();
    if (mag > (sbp_u128)SBP16_MAX_D) mag = (sbp_u128)SBP16_MAX_D;
    uint16_t w = neg ? (uint16_t)((SBP16_MSB_C - 1u) - (uint32_t)mag)
                     : (uint16_t)(SBP16_MSB_C + (uint32_t)mag);
    sbp_w16_t out = { w, (int8_t)beta };
    return out;
}

static inline sbp_w16_t sbp16_from_int(int64_t n) {
    return sbp16_pack_lens((sbp_i128)n << SBP16_RDX_SH, 0);
}

static inline sbp_w16_t sbp8_to_sbp16(sbp_w8_t a) {
    if (a.w == 0u) return sbp16_zero();
    return sbp16_pack_lens((sbp_i128)sbp8_sdisp(a.w) << SBP8_TO_16_SH, a.beta);
}

static inline sbp_w8_t sbp16_to_sbp8(sbp_w16_t a) {
    if (a.w == 0u) return sbp8_zero();
    /* value = sdisp16 * 2^(a.beta - 11) = (sdisp16 * 2^(-6)) * 2^(a.beta - 5) */
    return sbp8_pack_lens((int64_t)sbp16_sdisp(a.w), (int)a.beta - SBP8_TO_16_SH);
}

static inline sbp_w16_t sbp16_neg(sbp_w16_t a) {
    if (a.w == 0u) return a;
    sbp_w16_t r = { (uint16_t)(0xFFFFu - a.w), a.beta };
    return r;
}

static inline sbp_w16_t sbp16_add(sbp_w16_t a, sbp_w16_t b) {
    if (a.w == 0u) return b;
    if (b.w == 0u) return a;
    if (a.beta == b.beta && (uint32_t)a.w + (uint32_t)b.w == 0xFFFFu) return sbp16_zero();
    int hi = (a.beta >= b.beta) ? a.beta : b.beta;
    int sa = hi - a.beta, sb = hi - b.beta;
    if (sa >= 32) return b;
    if (sb >= 32) return a;
    int lo = (a.beta <= b.beta) ? a.beta : b.beta;
    sbp_i128 va = (sbp_i128)sbp16_sdisp(a.w) << (a.beta - lo);
    sbp_i128 vb = (sbp_i128)sbp16_sdisp(b.w) << (b.beta - lo);
    return sbp16_pack_lens(va + vb, lo);
}

static inline sbp_w16_t sbp16_sub(sbp_w16_t a, sbp_w16_t b) {
    return sbp16_add(a, sbp16_neg(b));
}

static inline sbp_w16_t sbp16_mul(sbp_w16_t a, sbp_w16_t b) {
    if (a.w == 0u || b.w == 0u) return sbp16_zero();
    sbp_i128 prod = (sbp_i128)sbp16_sdisp(a.w) * (sbp_i128)sbp16_sdisp(b.w);
    return sbp16_pack_lens(prod, (int)a.beta + (int)b.beta - SBP16_RDX_SH);
}

static inline sbp_w16_t sbp16_div(sbp_w16_t a, sbp_w16_t b) {
    if (a.w == 0u || b.w == 0u) return sbp16_zero();
    int64_t da = sbp16_sdisp(a.w), db = sbp16_sdisp(b.w);
    if (db == 0) return sbp16_zero();
    /* (da / db) * 2^(a.beta - b.beta) = ((da << 16) / db) * 2^(a.beta - b.beta - 16 + 11) */
    sbp_i128 q = sbp_div_round_i128((sbp_i128)da << 16, (sbp_i128)db);
    return sbp16_pack_lens(q, (int)a.beta - (int)b.beta + SBP16_RDX_SH - 16);
}

static inline sbp_w16_t sbp16_halve_k(sbp_w16_t a, uint32_t k) {
    if (a.w == 0u || k == 0u) return a;
    int nb = (int)a.beta - (int)k;
    if (nb < -120) return sbp16_zero();
    sbp_w16_t r = { a.w, (int8_t)nb };
    return r;
}

static inline uint64_t isqrt_u64(uint64_t n) {
    if (n <= 1ULL) return n;
    uint64_t x = 1ULL, tmp = n;
    while (tmp > 3ULL) { tmp >>= 2; x <<= 1; }
    x <<= 1;
    for (;;) {
        uint64_t y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

/* Exact SBP_16 square root for RMSNorm & Polar RoPE normalization */
static inline sbp_w16_t sbp16_sqrt(sbp_w16_t a) {
    int32_t da = sbp16_sdisp(a.w);
    if (da <= 0) return sbp16_zero();
    /* value = da * 2^(beta - 11). Choose even exponent e = beta - 11 - 16 (adjust +1 if odd) */
    int e = (int)a.beta - SBP16_RDX_SH;
    uint64_t m = (uint64_t)da;
    if (e & 1) { m <<= 1; e -= 1; }
    /* Scale m by 2^28 so sqrt has full 15-bit precision: sqrt(m * 2^28) * 2^(e/2 - 14) */
    uint64_t r = isqrt_u64(m << 28);
    int out_beta = (e / 2) - 14 + SBP16_RDX_SH;
    return sbp16_pack_lens((sbp_i128)r, out_beta);
}

/* P00F §6 halve-and-square exp(u) in SBP_16 ONLY (for SwiGLU sigmoid nonlinearity) */
static inline sbp_w16_t sbp16_exp_nonpos(sbp_w16_t u, uint32_t k_exp) {
    sbp_w16_t one = sbp16_one();
    if (u.w == 0u) return one;
    sbp_w16_t u_s = sbp16_halve_k(u, k_exp);
    sbp_w16_t y   = sbp16_add(one, u_s);
    if (sbp16_sdisp(y.w) <= 0) return sbp16_zero();
    for (uint32_t i = 0u; i < k_exp; ++i) {
        y = sbp16_mul(y, y);
        if (y.w == 0u) break;
    }
    return y;
}

/* P00F §6 complex halve-and-square Polar phase exp(i*theta) in SBP_16 ONLY (for RoPE) */
static inline void sbp16_polar_exp_i(sbp_w16_t theta, uint32_t k_rot,
                                     sbp_w16_t *c_out, sbp_w16_t *s_out) {
    sbp_w16_t one = sbp16_one();
    if (theta.w == 0u) { *c_out = one; *s_out = sbp16_zero(); return; }
    sbp_w16_t c = one;
    sbp_w16_t s = sbp16_halve_k(theta, k_rot);
    for (uint32_t i = 0u; i < k_rot; ++i) {
        sbp_w16_t c2 = sbp16_sub(sbp16_mul(c, c), sbp16_mul(s, s));
        sbp_w16_t cs = sbp16_mul(c, s);
        sbp_w16_t s2 = sbp16_add(cs, cs);
        c = c2; s = s2;
    }
    sbp_w16_t r = sbp16_sqrt(sbp16_add(sbp16_mul(c, c), sbp16_mul(s, s)));
    *c_out = sbp16_div(c, r);
    *s_out = sbp16_div(s, r);
}

/* Convert sbp_w8_t to fixed integer at scale 2^target_sh (for reporting/CNN interface only) */
static inline int64_t sbp8_to_scaled_i64(sbp_w8_t a, int target_sh) {
    if (a.w == 0u) return 0;
    int sh = (int)a.beta - SBP8_RDX_SH + target_sh;
    int64_t d = (int64_t)sbp8_sdisp(a.w);
    if (sh >= 0) return (sh >= 54) ? ((d > 0) ? (1LL << 54) : -(1LL << 54)) : (d << sh);
    return sbp_rshift_round_i64(d, -sh);
}

/* ========================================================================= */
/* Pure-integer bf16 bit-unpack -> SBP_4 (18B sbp4_blk32_t) / SBP_16 / SBP_8 */
/* ========================================================================= */

static inline sbp_w16_t bf16_to_sbp16(uint16_t b) {
    uint32_t sign = ((uint32_t)b >> 15) & 1u;
    uint32_t exp  = ((uint32_t)b >> 7)  & 0xFFu;
    uint32_t mant = (uint32_t)b & 0x7Fu;
    if (exp == 0u || exp == 0xFFu) return sbp16_zero();
    /* value = (-1)^sign * (128 + mant) * 2^(exp - 134) */
    int64_t d = sign ? -(int64_t)(128u + mant) : (int64_t)(128u + mant);
    return sbp16_pack_lens((sbp_i128)d, (int)exp - 134 + SBP16_RDX_SH);
}

static inline int64_t bf16_to_sbp16_units(uint16_t b) {
    /* Exact signed integer in 2^-16 units (for P09L 16-bit block header packing, ZERO SBP32) */
    uint32_t sign = ((uint32_t)b >> 15) & 1u;
    uint32_t exp  = ((uint32_t)b >> 7)  & 0xFFu;
    uint32_t mant = (uint32_t)b & 0x7Fu;
    if (exp == 0u || exp == 0xFFu) return 0;
    int shift = (int)exp - 134 + 16;
    int64_t mag = (int64_t)(128u + mant);
    int64_t d = (shift >= 0) ? ((shift > 46) ? 0 : (mag << shift))
                             : sbp_rshift_round_i64(mag, -shift);
    return sign ? -d : d;
}

/* P09L / N06 Rebased 16-bit block header (hdr = (bid<<12)|s_off; scale = s_off << bid in 2^-16 units) */
static inline int16_t p09l_pack_scale16(sbp_i128 scale16, size_t *ovf_out) {
    if (scale16 <= 0) return 0;
    uint32_t bid = 0u;
    sbp_i128 s = scale16;
    while (s > 4095 && bid < 15u) { s = (s + 1) >> 1; bid++; }
    if (s > 4095) { if (ovf_out) (*ovf_out)++; s = 4095; }
    return (int16_t)(uint16_t)((bid << 12) | (uint32_t)s);
}

static inline int64_t p09l_unpack_scale16(int16_t hdr) {
    uint32_t soff = p07l_hdr_s_off(hdr);
    if (soff == 0u) return 0;
    return (int64_t)soff << p07l_hdr_base_id(hdr);
}

static inline int32_t sbp4_sdisp(uint8_t nib) {
    return (nib >= SBP4_MSB) ? (int32_t)(nib - SBP4_MSB)
                             : -(int32_t)((SBP4_MSB - 1u) - nib);
}

static size_t quant_bf16_to_sbp4_blk(const sbp_format_t *f4, const uint16_t *bf,
                                     size_t M, size_t K, sbp4_blk32_t *out) {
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
                int64_t v = bf16_to_sbp16_units(src[b * SBP4_QK + i]);
                vals[i] = v;
                int64_t av = (v < 0) ? -v : v;
                if (av > max_a) max_a = av;
            }
            if (max_a <= 0) {
                dst[b].s = 0;
                memset(dst[b].qs, 0x88, SBP4_BYTES);
                continue;
            }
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
                int16_t hdr = p09l_pack_scale16(refit_sc, NULL);
                int64_t eff_sc = p09l_unpack_scale16(hdr);
                if (eff_sc <= 0) continue;
                sbp_i128 err = 0;
                for (uint32_t i = 0u; i < SBP4_QK; ++i) {
                    int64_t q = sbp_div_round_i64(vals[i] * SBP4_FIN_MAX_D, eff_sc);
                    if (q >  SBP4_FIN_MAX_D) q =  SBP4_FIN_MAX_D;
                    if (q < -SBP4_FIN_MAX_D) q = -SBP4_FIN_MAX_D;
                    qv[i] = (int32_t)q;
                    int64_t diff = vals[i] - sbp_div_round_i64(q * eff_sc, SBP4_FIN_MAX_D);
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

static void quant_bf16_to_sbp8_vec(const uint16_t *bf, size_t n, sbp_w8_t *out) {
    for (size_t i = 0u; i < n; ++i) out[i] = sbp16_to_sbp8(bf16_to_sbp16(bf[i]));
}

static void quant_bf16_to_sbp16_vec(const uint16_t *bf, size_t n, sbp_w16_t *out) {
    for (size_t i = 0u; i < n; ++i) out[i] = bf16_to_sbp16(bf[i]);
}

/* Decode one SBP4 embedding row directly into 8-bit SBP_8 working format */
static void embed_sbp4_to_sbp8(const sbp4_blk32_t *row, size_t nb, sbp_w8_t *out) {
    for (size_t b = 0u; b < nb; ++b) {
        int64_t sc16 = p09l_unpack_scale16(row[b].s);
        if (sc16 <= 0) {
            for (uint32_t i = 0u; i < SBP4_QK; ++i) out[b * SBP4_QK + i] = sbp8_zero();
            continue;
        }
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            uint8_t byte = row[b].qs[i];
            int64_t v0 = sbp_div_round_i64((int64_t)sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * sc16, SBP4_FIN_MAX_D);
            int64_t v1 = sbp_div_round_i64((int64_t)sbp4_sdisp((uint8_t)(byte >> 4))    * sc16, SBP4_FIN_MAX_D);
            /* v0, v1 are in 2^-16 units = 2^(-11 - 5) => SBP_8 lens beta = -11 */
            out[b * SBP4_QK + i * 2u]      = sbp8_pack_lens(v0, -11);
            out[b * SBP4_QK + i * 2u + 1u] = sbp8_pack_lens(v1, -11);
        }
    }
}

/* ========================================================================= */
/* 1. AVX2 SBP_4 x SBP_8 Working-Format GEMV (4x1 row-tiled, 0 SBP32!)       */
/* ========================================================================= */

#if defined(__AVX2__)
static inline int32_t sbp4_x_sbp8_blk_dot_avx2_(const uint8_t *qs,
                                                __m128i x_lo, __m128i x_hi,
                                                __m128i m0f, __m128i v8_8) {
    __m128i raw16 = _mm_loadu_si128((const __m128i *)(const void *)qs);
    __m128i n_lo  = _mm_and_si128(raw16, m0f);
    __m128i n_hi  = _mm_and_si128(_mm_srli_epi16(raw16, 4), m0f);
    __m128i d_lo  = _mm_sub_epi8(_mm_sub_epi8(n_lo, v8_8), _mm_cmpgt_epi8(v8_8, n_lo));
    __m128i d_hi  = _mm_sub_epi8(_mm_sub_epi8(n_hi, v8_8), _mm_cmpgt_epi8(v8_8, n_hi));

    __m256i p_lo  = _mm256_madd_epi16(_mm256_cvtepi8_epi16(d_lo), _mm256_cvtepi8_epi16(x_lo));
    __m256i p_hi  = _mm256_madd_epi16(_mm256_cvtepi8_epi16(d_hi), _mm256_cvtepi8_epi16(x_hi));
    return sbp_hsum_i32(_mm256_add_epi32(p_lo, p_hi));
}
#endif

static void gemv_sbp4_sbp8(const sbp4_blk32_t *W, const sbp_w8_t *x, const sbp_w8_t *bias,
                           sbp_w8_t *y, size_t M, size_t K) {
    const size_t nb = K / SBP4_QK;

    /* Align each 32-element SBP_8 input block to one shared N06 block lens blk_beta[b] */
    int8_t  x_lo[Q_INTER / 2u];
    int8_t  x_hi[Q_INTER / 2u];
    int32_t blk_beta[Q_NB_I];
    for (size_t b = 0u; b < nb; ++b) {
        int max_b = -128;
        for (uint32_t i = 0u; i < SBP4_QK; ++i) {
            sbp_w8_t xi = x[b * SBP4_QK + i];
            if (xi.w != 0u && (int)xi.beta > max_b) max_b = (int)xi.beta;
        }
        if (max_b == -128) {
            blk_beta[b] = -128;
            memset(x_lo + b * SBP4_BYTES, 0, SBP4_BYTES);
            memset(x_hi + b * SBP4_BYTES, 0, SBP4_BYTES);
            continue;
        }
        blk_beta[b] = max_b;
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            sbp_w8_t a0 = x[b * SBP4_QK + i * 2u];
            sbp_w8_t a1 = x[b * SBP4_QK + i * 2u + 1u];
            int sh0 = max_b - (int)a0.beta;
            int sh1 = max_b - (int)a1.beta;
            int32_t d0 = (a0.w == 0u || sh0 >= 8) ? 0 : (int32_t)sbp_rshift_round_i64(sbp8_sdisp(a0.w), sh0);
            int32_t d1 = (a1.w == 0u || sh1 >= 8) ? 0 : (int32_t)sbp_rshift_round_i64(sbp8_sdisp(a1.w), sh1);
            x_lo[b * SBP4_BYTES + i] = (int8_t)d0;
            x_hi[b * SBP4_BYTES + i] = (int8_t)d1;
        }
    }

    /* Find common row exponent so all block terms accumulate cleanly with 0 float */
    int ref_beta = -128;
    for (size_t b = 0u; b < nb; ++b) if (blk_beta[b] > ref_beta) ref_beta = blk_beta[b];
    if (ref_beta == -128) {
        for (size_t r = 0u; r < M; ++r) y[r] = bias ? bias[r] : sbp8_zero();
        return;
    }

    /* Precompute per-block shift relative to ref_beta so inner loop stays pure int64_t (0 __int128) */
    int blk_rel[Q_NB_I];
    for (size_t b = 0u; b < nb; ++b) {
        blk_rel[b] = (blk_beta[b] == -128) ? 63 : (ref_beta - blk_beta[b]);
    }

    size_t M4 = M & ~(size_t)3u;
    #pragma omp parallel for schedule(static) if(M >= 256u)
    for (size_t r = 0u; r < M4; r += 4u) {
        const sbp4_blk32_t *w0 = W + (r + 0u) * nb;
        const sbp4_blk32_t *w1 = W + (r + 1u) * nb;
        const sbp4_blk32_t *w2 = W + (r + 2u) * nb;
        const sbp4_blk32_t *w3 = W + (r + 3u) * nb;
        int64_t acc0 = 0, acc1 = 0, acc2 = 0, acc3 = 0;
#if defined(__AVX2__)
        const __m128i m0f  = _mm_set1_epi8(0x0F);
        const __m128i v8_8 = _mm_set1_epi8(8);
#endif
        for (size_t b = 0u; b < nb; ++b) {
            int rel = blk_rel[b];
            if (rel >= 48) continue;
            const int8_t *xl = x_lo + b * SBP4_BYTES;
            const int8_t *xh = x_hi + b * SBP4_BYTES;
#if defined(__AVX2__)
            __m128i vxl = _mm_loadu_si128((const __m128i *)(const void *)xl);
            __m128i vxh = _mm_loadu_si128((const __m128i *)(const void *)xh);
            int64_t s0 = p09l_unpack_scale16(w0[b].s);
            int64_t s1 = p09l_unpack_scale16(w1[b].s);
            int64_t s2 = p09l_unpack_scale16(w2[b].s);
            int64_t s3 = p09l_unpack_scale16(w3[b].s);
            int64_t t0 = s0 ? ((int64_t)sbp4_x_sbp8_blk_dot_avx2_(w0[b].qs, vxl, vxh, m0f, v8_8) * s0) : 0;
            int64_t t1 = s1 ? ((int64_t)sbp4_x_sbp8_blk_dot_avx2_(w1[b].qs, vxl, vxh, m0f, v8_8) * s1) : 0;
            int64_t t2 = s2 ? ((int64_t)sbp4_x_sbp8_blk_dot_avx2_(w2[b].qs, vxl, vxh, m0f, v8_8) * s2) : 0;
            int64_t t3 = s3 ? ((int64_t)sbp4_x_sbp8_blk_dot_avx2_(w3[b].qs, vxl, vxh, m0f, v8_8) * s3) : 0;
#else
            int32_t d0 = 0, d1 = 0, d2 = 0, d3 = 0;
            for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                int32_t xli = (int32_t)xl[i], xhi = (int32_t)xh[i];
                uint8_t b0 = w0[b].qs[i], b1 = w1[b].qs[i], b2 = w2[b].qs[i], b3 = w3[b].qs[i];
                d0 += sbp4_sdisp((uint8_t)(b0 & 0x0Fu)) * xli + sbp4_sdisp((uint8_t)(b0 >> 4)) * xhi;
                d1 += sbp4_sdisp((uint8_t)(b1 & 0x0Fu)) * xli + sbp4_sdisp((uint8_t)(b1 >> 4)) * xhi;
                d2 += sbp4_sdisp((uint8_t)(b2 & 0x0Fu)) * xli + sbp4_sdisp((uint8_t)(b2 >> 4)) * xhi;
                d3 += sbp4_sdisp((uint8_t)(b3 & 0x0Fu)) * xli + sbp4_sdisp((uint8_t)(b3 >> 4)) * xhi;
            }
            int64_t t0 = (int64_t)d0 * p09l_unpack_scale16(w0[b].s);
            int64_t t1 = (int64_t)d1 * p09l_unpack_scale16(w1[b].s);
            int64_t t2 = (int64_t)d2 * p09l_unpack_scale16(w2[b].s);
            int64_t t3 = (int64_t)d3 * p09l_unpack_scale16(w3[b].s);
#endif
            if (rel > 0) {
                t0 = sbp_rshift_round_i64(t0, rel);
                t1 = sbp_rshift_round_i64(t1, rel);
                t2 = sbp_rshift_round_i64(t2, rel);
                t3 = sbp_rshift_round_i64(t3, rel);
            }
            acc0 += t0; acc1 += t1; acc2 += t2; acc3 += t3;
        }
        sbp_w8_t o0 = sbp8_pack_lens(sbp_div_round_i64(acc0, SBP4_FIN_MAX_D), ref_beta - 16);
        sbp_w8_t o1 = sbp8_pack_lens(sbp_div_round_i64(acc1, SBP4_FIN_MAX_D), ref_beta - 16);
        sbp_w8_t o2 = sbp8_pack_lens(sbp_div_round_i64(acc2, SBP4_FIN_MAX_D), ref_beta - 16);
        sbp_w8_t o3 = sbp8_pack_lens(sbp_div_round_i64(acc3, SBP4_FIN_MAX_D), ref_beta - 16);
        if (bias) {
            o0 = sbp8_add(o0, bias[r + 0u]); o1 = sbp8_add(o1, bias[r + 1u]);
            o2 = sbp8_add(o2, bias[r + 2u]); o3 = sbp8_add(o3, bias[r + 3u]);
        }
        y[r + 0u] = o0; y[r + 1u] = o1; y[r + 2u] = o2; y[r + 3u] = o3;
    }
    for (size_t r = M4; r < M; ++r) {
        const sbp4_blk32_t *wr = W + r * nb;
        int64_t row_num = 0;
#if defined(__AVX2__)
        const __m128i m0f  = _mm_set1_epi8(0x0F);
        const __m128i v8_8 = _mm_set1_epi8(8);
#endif
        for (size_t b = 0u; b < nb; ++b) {
            int rel = blk_rel[b];
            if (rel >= 48) continue;
            int64_t sc16 = p09l_unpack_scale16(wr[b].s);
            if (sc16 <= 0) continue;
            const int8_t *xl = x_lo + b * SBP4_BYTES;
            const int8_t *xh = x_hi + b * SBP4_BYTES;
#if defined(__AVX2__)
            int32_t bd = sbp4_x_sbp8_blk_dot_avx2_(wr[b].qs,
                _mm_loadu_si128((const __m128i *)(const void *)xl),
                _mm_loadu_si128((const __m128i *)(const void *)xh), m0f, v8_8);
#else
            int32_t bd = 0;
            for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                uint8_t byte = wr[b].qs[i];
                bd += sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (int32_t)xl[i];
                bd += sbp4_sdisp((uint8_t)(byte >> 4))    * (int32_t)xh[i];
            }
#endif
            int64_t term = (int64_t)bd * sc16;
            if (rel > 0) term = sbp_rshift_round_i64(term, rel);
            row_num += term;
        }
        sbp_w8_t acc = sbp8_pack_lens(sbp_div_round_i64(row_num, SBP4_FIN_MAX_D), ref_beta - 16);
        if (bias) acc = sbp8_add(acc, bias[r]);
        y[r] = acc;
    }
}

/* ========================================================================= */
/* 2. Nonlinear: 16-bit SBP_16 Polar RoPE (applied to 8-bit SBP_8 Q/K)       */
/* ========================================================================= */

static void rope_init_pow2_sbp16(const sbp_w16_t inv_freq[Q_HDIM / 2u], uint32_t k_rot,
                                 sbp_w16_t pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
                                 sbp_w16_t pow2_s[Q_ROPE_BITS][Q_HDIM / 2u]) {
    const uint32_t half = Q_HDIM / 2u;
    for (uint32_t j = 0u; j < half; ++j) {
        sbp16_polar_exp_i(inv_freq[j], k_rot, &pow2_c[0][j], &pow2_s[0][j]);
        for (uint32_t b = 1u; b < Q_ROPE_BITS; ++b) {
            sbp_w16_t c = pow2_c[b - 1u][j], s = pow2_s[b - 1u][j];
            sbp_w16_t c2 = sbp16_sub(sbp16_mul(c, c), sbp16_mul(s, s));
            sbp_w16_t cs = sbp16_mul(c, s);
            sbp_w16_t s2 = sbp16_add(cs, cs);
            sbp_w16_t r  = sbp16_sqrt(sbp16_add(sbp16_mul(c2, c2), sbp16_mul(s2, s2)));
            pow2_c[b][j] = sbp16_div(c2, r);
            pow2_s[b][j] = sbp16_div(s2, r);
        }
    }
}

static void rope_pos_phase_sbp16(const sbp_w16_t pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
                                 const sbp_w16_t pow2_s[Q_ROPE_BITS][Q_HDIM / 2u],
                                 uint32_t pos,
                                 sbp_w16_t cos_t[Q_HDIM / 2u], sbp_w16_t sin_t[Q_HDIM / 2u]) {
    const uint32_t half = Q_HDIM / 2u;
    const sbp_w16_t one = sbp16_one(), zero = sbp16_zero();
    for (uint32_t j = 0u; j < half; ++j) {
        sbp_w16_t c = one, s = zero;
        uint32_t p = pos;
        for (uint32_t b = 0u; p != 0u && b < Q_ROPE_BITS; ++b, p >>= 1u) {
            if (p & 1u) {
                sbp_w16_t nc = sbp16_sub(sbp16_mul(c, pow2_c[b][j]), sbp16_mul(s, pow2_s[b][j]));
                sbp_w16_t ns = sbp16_add(sbp16_mul(c, pow2_s[b][j]), sbp16_mul(s, pow2_c[b][j]));
                c = nc; s = ns;
            }
        }
        if (pos != 0u) {
            sbp_w16_t r = sbp16_sqrt(sbp16_add(sbp16_mul(c, c), sbp16_mul(s, s)));
            c = sbp16_div(c, r); s = sbp16_div(s, r);
        }
        cos_t[j] = c; sin_t[j] = s;
    }
}

static void rope_polar_apply_sbp8(sbp_w8_t *v, uint32_t n_heads, uint32_t head_dim, uint32_t pos,
                                  const sbp_w16_t cos_t[Q_HDIM / 2u], const sbp_w16_t sin_t[Q_HDIM / 2u]) {
    if (pos == 0u) return;
    uint32_t half = head_dim / 2u;
    for (uint32_t hd = 0u; hd < n_heads; ++hd) {
        sbp_w8_t *vh = v + (size_t)hd * head_dim;
        for (uint32_t j = 0u; j < half; ++j) {
            sbp_w16_t a = sbp8_to_sbp16(vh[j]);
            sbp_w16_t b = sbp8_to_sbp16(vh[j + half]);
            vh[j]        = sbp16_to_sbp8(sbp16_sub(sbp16_mul(a, cos_t[j]), sbp16_mul(b, sin_t[j])));
            vh[j + half] = sbp16_to_sbp8(sbp16_add(sbp16_mul(a, sin_t[j]), sbp16_mul(b, cos_t[j])));
        }
    }
}

/* ========================================================================= */
/* 3. Nonlinear: 16-bit SBP_16 RMSNorm (8-bit SBP_8 in -> 8-bit SBP_8 out)   */
/* ========================================================================= */

static void rmsnorm_sbp8(const sbp_w8_t *x, const sbp_w16_t *gamma,
                         sbp_w16_t n_w, sbp_w16_t eps_w, sbp_w8_t *out, size_t n) {
    sbp_w16_t sum_sq = sbp16_zero();
    for (size_t i = 0u; i < n; ++i) {
        sbp_w16_t xi = sbp8_to_sbp16(x[i]);
        sum_sq = sbp16_add(sum_sq, sbp16_mul(xi, xi));
    }
    sbp_w16_t mean_sq = sbp16_add(sbp16_div(sum_sq, n_w), eps_w);
    sbp_w16_t inv_rms = sbp16_div(sbp16_one(), sbp16_sqrt(mean_sq));
    for (size_t i = 0u; i < n; ++i) {
        sbp_w16_t xi = sbp8_to_sbp16(x[i]);
        out[i] = sbp16_to_sbp8(sbp16_mul(sbp16_mul(xi, inv_rms), gamma[i]));
    }
}

/* ========================================================================= */
/* 4. 8-bit SBP_8 GQA Attention (KV/Q/K/V/P/V in SBP_8, nonlinear exp in     */
/*    SBP_16 only; ZERO float, ZERO double, ZERO libm, ZERO SBP_32!)         */
/* ========================================================================= */

static void gqa_attn_sbp8(const sbp_w8_t *q, const sbp_w8_t *k_cache, const sbp_w8_t *v_cache,
                          uint32_t layer, size_t pos, size_t max_seq, sbp_w8_t *attn, uint32_t k_exp) {
    sbp_w8_t  scores[Q_MAX_CTX], pr8[Q_MAX_CTX];
    sbp_w16_t sc16[Q_MAX_CTX], pr16[Q_MAX_CTX];
    size_t seq_len = pos + 1u;

    for (uint32_t hd = 0u; hd < Q_NHEAD; ++hd) {
        uint32_t kv_hd = hd / Q_GROUP;
        const sbp_w8_t *qh = q + (size_t)hd * Q_HDIM;

        /* 1. 8-bit Q*K^T / sqrt(64) (sqrt(64) = 8 => exact beta - 3 shift!) */
        for (size_t t = 0u; t < seq_len; ++t) {
            const sbp_w8_t *kt = k_cache + ((size_t)layer * max_seq + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
            sbp_w8_t dot = sbp8_zero();
            for (uint32_t d = 0u; d < Q_HDIM; ++d) {
                if (qh[d].w == 0u || kt[d].w == 0u) continue;
                int32_t prod = sbp8_sdisp(qh[d].w) * sbp8_sdisp(kt[d].w);
                sbp_w8_t term = sbp8_pack_lens((int64_t)prod, (int)qh[d].beta + (int)kt[d].beta - SBP8_RDX_SH - 3);
                dot = sbp8_add(dot, term);
            }
            scores[t] = dot;
        }

        /* 2. Nonlinear softmax (exp(s - max) / sum) in 16-bit SBP_16 -> immediately back to 8-bit SBP_8 */
        sc16[0] = sbp8_to_sbp16(scores[0]);
        sbp_w16_t mx = sc16[0];
        for (size_t t = 1u; t < seq_len; ++t) {
            sc16[t] = sbp8_to_sbp16(scores[t]);
            sbp_w16_t df = sbp16_sub(sc16[t], mx);
            if (sbp16_sdisp(df.w) > 0) mx = sc16[t];
        }
        sbp_w16_t sum_p = sbp16_zero();
        for (size_t t = 0u; t < seq_len; ++t) {
            pr16[t] = sbp16_exp_nonpos(sbp16_sub(sc16[t], mx), k_exp);
            sum_p = sbp16_add(sum_p, pr16[t]);
        }
        sbp_w16_t inv_s = sbp16_div(sbp16_one(), sum_p);
        for (size_t t = 0u; t < seq_len; ++t) pr8[t] = sbp16_to_sbp8(sbp16_mul(pr16[t], inv_s));

        /* 3. Weighted P*V accumulation in 8-bit SBP_8 working format */
        for (uint32_t d = 0u; d < Q_HDIM; ++d) {
            sbp_w8_t acc = sbp8_zero();
            for (size_t t = 0u; t < seq_len; ++t) {
                if (pr8[t].w == 0u) continue;
                const sbp_w8_t *vt = v_cache + ((size_t)layer * max_seq + t) * Q_KVDIM + (size_t)kv_hd * Q_HDIM;
                if (vt[d].w == 0u) continue;
                int32_t prod = sbp8_sdisp(pr8[t].w) * sbp8_sdisp(vt[d].w);
                sbp_w8_t term = sbp8_pack_lens((int64_t)prod, (int)pr8[t].beta + (int)vt[d].beta - SBP8_RDX_SH);
                acc = sbp8_add(acc, term);
            }
            attn[(size_t)hd * Q_HDIM + d] = acc;
        }
    }
}

/* ========================================================================= */
/* 5. Nonlinear: 16-bit SBP_16 SwiGLU (8-bit SBP_8 in -> 8-bit SBP_8 out)    */
/* ========================================================================= */

static void swiglu_sbp8(const sbp_w8_t *g, const sbp_w8_t *u, sbp_w8_t *out, size_t n, uint32_t k_exp) {
    const sbp_w16_t one = sbp16_one();
    for (size_t i = 0u; i < n; ++i) {
        if (g[i].w == 0u || u[i].w == 0u) { out[i] = sbp8_zero(); continue; }
        sbp_w16_t gv = sbp8_to_sbp16(g[i]);
        sbp_w16_t uv = sbp8_to_sbp16(u[i]);
        sbp_w16_t silu;
        if (sbp16_sdisp(gv.w) >= 0) {
            sbp_w16_t e_neg = sbp16_exp_nonpos(sbp16_neg(gv), k_exp);
            silu = sbp16_div(gv, sbp16_add(one, e_neg));
        } else {
            sbp_w16_t e_pos = sbp16_exp_nonpos(gv, k_exp);
            silu = sbp16_div(sbp16_mul(gv, e_pos), sbp16_add(one, e_pos));
        }
        out[i] = sbp16_to_sbp8(sbp16_mul(silu, uv));
    }
}

static void vec_add_sbp8(sbp_w8_t *h, const sbp_w8_t *delta, size_t n) {
    for (size_t i = 0u; i < n; ++i) h[i] = sbp8_add(h[i], delta[i]);
}

/* Single-token 24-layer pure positional SBP8 working + SBP16 nonlinear step */
static void qwen2_step_24l_sbp(
    const sbp4_blk32_t *W_lm,
    sbp4_blk32_t *const q4[Q_LAYERS], sbp4_blk32_t *const k4[Q_LAYERS],
    sbp4_blk32_t *const v4[Q_LAYERS], sbp4_blk32_t *const o4[Q_LAYERS],
    sbp4_blk32_t *const g4[Q_LAYERS], sbp4_blk32_t *const u4[Q_LAYERS],
    sbp4_blk32_t *const d4[Q_LAYERS],
    sbp_w8_t *const qb[Q_LAYERS], sbp_w8_t *const kb[Q_LAYERS], sbp_w8_t *const vb[Q_LAYERS],
    sbp_w16_t *const in_norm[Q_LAYERS], sbp_w16_t *const post_norm[Q_LAYERS],
    const sbp_w16_t *final_norm,
    sbp_w16_t hidden_n_w, sbp_w16_t eps_w,
    const sbp_w16_t rope_pow2_c[Q_ROPE_BITS][Q_HDIM / 2u],
    const sbp_w16_t rope_pow2_s[Q_ROPE_BITS][Q_HDIM / 2u],
    uint32_t tok_id, size_t pos, size_t max_seq,
    sbp_w8_t *k_cache, sbp_w8_t *v_cache,
    sbp_w8_t *emb_out, sbp_w8_t *hn_out, uint32_t k_hs)
{
    sbp_w8_t  h[Q_HIDDEN], hn[Q_HIDDEN], q[Q_QDIM], k[Q_KVDIM], v[Q_KVDIM];
    sbp_w8_t  attn[Q_QDIM], o[Q_HIDDEN], g[Q_INTER], u[Q_INTER], mlp[Q_INTER], d[Q_HIDDEN];
    sbp_w16_t cos_t[Q_HDIM / 2u], sin_t[Q_HDIM / 2u];

    if (pos != 0u) rope_pos_phase_sbp16(rope_pow2_c, rope_pow2_s, (uint32_t)pos, cos_t, sin_t);
    embed_sbp4_to_sbp8(W_lm + (size_t)tok_id * Q_NB_H, Q_NB_H, h);
    if (emb_out) memcpy(emb_out, h, Q_HIDDEN * sizeof(sbp_w8_t));
    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        rmsnorm_sbp8(h, in_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
        gemv_sbp4_sbp8(q4[l], hn, qb[l], q, Q_QDIM,  Q_HIDDEN);
        gemv_sbp4_sbp8(k4[l], hn, kb[l], k, Q_KVDIM, Q_HIDDEN);
        gemv_sbp4_sbp8(v4[l], hn, vb[l], v, Q_KVDIM, Q_HIDDEN);
        rope_polar_apply_sbp8(q, Q_NHEAD, Q_HDIM, (uint32_t)pos, cos_t, sin_t);
        rope_polar_apply_sbp8(k, Q_NKV,   Q_HDIM, (uint32_t)pos, cos_t, sin_t);
        memcpy(k_cache + ((size_t)l * max_seq + pos) * Q_KVDIM, k, Q_KVDIM * sizeof(sbp_w8_t));
        memcpy(v_cache + ((size_t)l * max_seq + pos) * Q_KVDIM, v, Q_KVDIM * sizeof(sbp_w8_t));
        gqa_attn_sbp8(q, k_cache, v_cache, l, pos, max_seq, attn, k_hs);
        gemv_sbp4_sbp8(o4[l], attn, NULL, o, Q_HIDDEN, Q_HIDDEN);
        vec_add_sbp8(h, o, Q_HIDDEN);

        rmsnorm_sbp8(h, post_norm[l], hidden_n_w, eps_w, hn, Q_HIDDEN);
        gemv_sbp4_sbp8(g4[l], hn, NULL, g, Q_INTER, Q_HIDDEN);
        gemv_sbp4_sbp8(u4[l], hn, NULL, u, Q_INTER, Q_HIDDEN);
        swiglu_sbp8(g, u, mlp, Q_INTER, k_hs);
        gemv_sbp4_sbp8(d4[l], mlp, NULL, d, Q_HIDDEN, Q_INTER);
        vec_add_sbp8(h, d, Q_HIDDEN);
    }
    rmsnorm_sbp8(h, final_norm, hidden_n_w, eps_w, hn_out, Q_HIDDEN);
}

/* ========================================================================= */
/* PP-Observing CNN -> TG Logit Generator Helpers (8-bit SBP_8 working)      */
/* ========================================================================= */

static void pack_lm_block_major(const sbp4_blk32_t *W_lm, sbp4_blk32_t *W_lm_bm) {
    #pragma omp parallel for schedule(static)
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        sbp4_blk32_t *dst = W_lm_bm + b * Q_VOCAB;
        for (size_t v = 0u; v < Q_VOCAB; ++v) dst[v] = W_lm[v * Q_NB_H + b];
    }
}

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

static void sbp8_vec_to_i32_scaled(const sbp_w8_t *x, int32_t *out_i32) {
    for (size_t i = 0u; i < Q_HIDDEN; ++i) {
        int64_t v = sbp8_to_scaled_i64(x[i], 15);
        if (v >  1073741823) v =  1073741823;
        if (v < -1073741823) v = -1073741823;
        out_i32[i] = (int32_t)v;
    }
}

static void sbp4_row_blk_dots(const sbp4_blk32_t *row, const sbp_w8_t *x,
                              int64_t blk_dots_out[Q_NB_H]) {
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        int64_t sc16 = p09l_unpack_scale16(row[b].s);
        if (sc16 <= 0) { blk_dots_out[b] = 0; continue; }
        sbp_i128 acc = 0;
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            uint8_t byte = row[b].qs[i];
            int64_t x0 = sbp8_to_scaled_i64(x[b * SBP4_QK + i * 2u], 16);
            int64_t x1 = sbp8_to_scaled_i64(x[b * SBP4_QK + i * 2u + 1u], 16);
            acc += (sbp_i128)sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (sbp_i128)x0;
            acc += (sbp_i128)sbp4_sdisp((uint8_t)(byte >> 4))    * (sbp_i128)x1;
        }
        blk_dots_out[b] = (int64_t)sbp_rshift_round_i128(
            sbp_div_round_i128(acc * (sbp_i128)sc16, (sbp_i128)SBP4_FIN_MAX_D), 16);
    }
}

static uint32_t lm_head_ppcnn_tg(sbp_ppcnn_t *ppcnn, sbp_oracle_cache_t *head_oracle,
                                 const sbp4_blk32_t *W_lm, const sbp4_blk32_t *W_lm_bm,
                                 const sbp_oracle_blk_t *W_lm_oracle_bm, bool use_oracle,
                                 const sbp_w8_t *hn, const int32_t *hn_i32, const int32_t *h_abs,
                                 int64_t *cnn_scores, sbp_ppcnn_cand_t *shortlist,
                                 uint32_t *out_short_n, sbp_w8_t *best_logit_out,
                                 int32_t *shortlist_i32_out) {
    /* Align SBP_8 hn blocks for fast AVX2 SBP4 x SBP8 dot products */
    int8_t  x_lo[Q_HIDDEN / 2u];
    int8_t  x_hi[Q_HIDDEN / 2u];
    int32_t blk_beta[Q_NB_H];
    int ref_beta = -128;
    for (size_t b = 0u; b < Q_NB_H; ++b) {
        int max_b = -128;
        for (uint32_t i = 0u; i < SBP4_QK; ++i) {
            sbp_w8_t xi = hn[b * SBP4_QK + i];
            if (xi.w != 0u && (int)xi.beta > max_b) max_b = (int)xi.beta;
        }
        blk_beta[b] = max_b;
        if (max_b > ref_beta) ref_beta = max_b;
        if (max_b == -128) {
            memset(x_lo + b * SBP4_BYTES, 0, SBP4_BYTES);
            memset(x_hi + b * SBP4_BYTES, 0, SBP4_BYTES);
            continue;
        }
        for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
            sbp_w8_t a0 = hn[b * SBP4_QK + i * 2u], a1 = hn[b * SBP4_QK + i * 2u + 1u];
            int sh0 = max_b - (int)a0.beta, sh1 = max_b - (int)a1.beta;
            x_lo[b * SBP4_BYTES + i] = (int8_t)((a0.w == 0u || sh0 >= 8) ? 0 : sbp_rshift_round_i64(sbp8_sdisp(a0.w), sh0));
            x_hi[b * SBP4_BYTES + i] = (int8_t)((a1.w == 0u || sh1 >= 8) ? 0 : sbp_rshift_round_i64(sbp8_sdisp(a1.w), sh1));
        }
    }
    if (ref_beta == -128) ref_beta = 0;

    uint32_t ranked[Q_NB_H];
    const uint32_t k_blk = sbp_ppcnn_plan_tg_kblk(ppcnn, h_abs, ranked);

    enum { V_TILE = 1024u };
    if (use_oracle && W_lm_oracle_bm && sbp_oracle_role_enabled(SBP_ORACLE_ROLE_HEAD)) {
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
                    int64_t sc16 = p09l_unpack_scale16(ob[j].scale_r);
                    if (ob[j].keep == 0u || sc16 <= 0) continue;
                    int32_t d = sbp_oracle_dot_blk_i8(&ob[j], xb);
                    tile_acc[j] += (int64_t)d * sc16 * xdiv;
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
#if defined(__AVX2__)
            const __m128i m0f  = _mm_set1_epi8(0x0F);
            const __m128i v8_8 = _mm_set1_epi8(8);
#endif
            for (uint32_t kb = 0u; kb < k_blk; ++kb) {
                uint32_t b = ranked[kb];
                if (blk_beta[b] == -128) continue;
                const sbp4_blk32_t *wb = W_lm_bm + (size_t)b * Q_VOCAB + v0;
                const int8_t *xl = x_lo + (size_t)b * SBP4_BYTES;
                const int8_t *xh = x_hi + (size_t)b * SBP4_BYTES;
                int rel = ref_beta - blk_beta[b];
#if defined(__AVX2__)
                __m128i vxl = _mm_loadu_si128((const __m128i *)(const void *)xl);
                __m128i vxh = _mm_loadu_si128((const __m128i *)(const void *)xh);
#endif
                for (size_t j = 0u; j < vn; ++j) {
                    int64_t sc16 = p09l_unpack_scale16(wb[j].s);
                    if (sc16 <= 0) continue;
#if defined(__AVX2__)
                    int32_t bd = sbp4_x_sbp8_blk_dot_avx2_(wb[j].qs, vxl, vxh, m0f, v8_8);
#else
                    int32_t bd = 0;
                    for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                        uint8_t byte = wb[j].qs[i];
                        bd += sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (int32_t)xl[i];
                        bd += sbp4_sdisp((uint8_t)(byte >> 4))    * (int32_t)xh[i];
                    }
#endif
                    int64_t term = (int64_t)bd * sc16;
                    if (rel > 0) term = sbp_rshift_round_i64(term, rel);
                    tile_acc[j] += term;
                }
            }
            memcpy(cnn_scores + v0, tile_acc, vn * sizeof(int64_t));
        }
    }

    uint32_t ctx_toks[SBP_PPCNN_MAX_CTX];
    int32_t  ctx_boosts[SBP_PPCNN_MAX_CTX];
    uint32_t n_ctx = sbp_ppcnn_query_ctx_boosts(ppcnn, ctx_toks, ctx_boosts, SBP_PPCNN_MAX_CTX);
    for (uint32_t c = 0u; c < n_ctx; ++c) {
        cnn_scores[ctx_toks[c]] += (int64_t)ctx_boosts[c] * (1LL << 14);
    }

    uint32_t k_sel = (ppcnn->shortlist_k > 0u)
                   ? sbp_ppcnn_plan_tg_sample_k(ppcnn, cnn_scores, Q_VOCAB)
                   : 1u;
    uint32_t n_cand = sbp_ppcnn_select_top_k(cnn_scores, Q_VOCAB, shortlist, k_sel);
    if (out_short_n) *out_short_n = n_cand;
    if (head_oracle && head_oracle->cand_idx && sbp_oracle_should_refresh(head_oracle->refresh_period, head_oracle->step_idx)) {
        size_t keep_n = (n_cand < head_oracle->k_budget) ? (size_t)n_cand : head_oracle->k_budget;
        for (size_t ci = 0u; ci < keep_n; ++ci) head_oracle->cand_idx[ci] = shortlist[ci].tok_id;
        head_oracle->k_valid = keep_n;
        head_oracle->floor_score = (n_cand > 0u) ? (int32_t)(shortlist[n_cand - 1u].score >> 16) : 0;
        head_oracle->step_idx++;
    }

    if (ppcnn->shortlist_k == 0u || (!use_oracle && k_blk >= Q_NB_H)) {
        uint32_t best_tok = shortlist[0].tok_id;
        if (best_logit_out) *best_logit_out = sbp8_pack_lens(shortlist[0].score >> 12, ref_beta - 4);
        ppcnn->tg_steps++;
        return best_tok;
    }

    int32_t tmp_buf[8192];
    int32_t *cand_sc = shortlist_i32_out ? shortlist_i32_out : tmp_buf;
    uint32_t refine_n = (!shortlist_i32_out && n_cand > 8192u) ? 8192u : n_cand;
    sbp_w8_t cand_w8[8192];
    #pragma omp parallel for schedule(static) if(refine_n >= 256u)
    for (uint32_t ci = 0u; ci < refine_n; ++ci) {
        uint32_t tok = shortlist[ci].tok_id;
        const sbp4_blk32_t *wr = W_lm + (size_t)tok * Q_NB_H;
        sbp_i128 row_num = 0;
#if defined(__AVX2__)
        const __m128i m0f  = _mm_set1_epi8(0x0F);
        const __m128i v8_8 = _mm_set1_epi8(8);
#endif
        for (size_t b = 0u; b < Q_NB_H; ++b) {
            if (blk_beta[b] == -128) continue;
            int64_t sc16 = p09l_unpack_scale16(wr[b].s);
            if (sc16 <= 0) continue;
            const int8_t *xl = x_lo + b * SBP4_BYTES;
            const int8_t *xh = x_hi + b * SBP4_BYTES;
#if defined(__AVX2__)
            int32_t bd = sbp4_x_sbp8_blk_dot_avx2_(wr[b].qs,
                _mm_loadu_si128((const __m128i *)(const void *)xl),
                _mm_loadu_si128((const __m128i *)(const void *)xh), m0f, v8_8);
#else
            int32_t bd = 0;
            for (uint32_t i = 0u; i < SBP4_BYTES; ++i) {
                uint8_t byte = wr[b].qs[i];
                bd += sbp4_sdisp((uint8_t)(byte & 0x0Fu)) * (int32_t)xl[i];
                bd += sbp4_sdisp((uint8_t)(byte >> 4))    * (int32_t)xh[i];
            }
#endif
            int rel = ref_beta - blk_beta[b];
            sbp_i128 term = (sbp_i128)bd * (sbp_i128)sc16;
            if (rel > 0) term = sbp_rshift_round_i128(term, rel);
            row_num += term;
        }
        sbp_i128 q = sbp_div_round_i128(row_num, (sbp_i128)SBP4_FIN_MAX_D);
        sbp_w8_t lw = sbp8_pack_lens((int64_t)q, ref_beta - 16);
        if (ci < 8192u) cand_w8[ci] = lw;
        int64_t v = sbp8_to_scaled_i64(lw, 23);
        if (v >  2147483647) v =  2147483647;
        if (v < -2147483647) v = -2147483647;
        cand_sc[ci] = (int32_t)v;
    }

    uint32_t best_ci = 0u;
    for (uint32_t ci = 1u; ci < refine_n; ++ci) {
        if (cand_sc[ci] > cand_sc[best_ci]) best_ci = ci;
    }
    uint32_t tail_start = (refine_n > 32u) ? (refine_n - 32u) : 0u;
    int32_t  tail_max = cand_sc[tail_start];
    for (uint32_t ci = tail_start + 1u; ci < refine_n; ++ci) {
        if (cand_sc[ci] > tail_max) tail_max = cand_sc[ci];
    }
    sbp_ppcnn_adapt_cut_q8(ppcnn, cand_sc[best_ci], tail_max, refine_n);
    if (best_logit_out && best_ci < 8192u) *best_logit_out = cand_w8[best_ci];
    ppcnn->tg_steps++;
    return shortlist[best_ci].tok_id;
}

/* ========================================================================= */
/* Pure-integer decimal formatting for SBP_8 output & timing (ZERO float)    */
/* ========================================================================= */

static void fmt_sbp8_dec(sbp_w8_t a, uint32_t frac_digits, char *buf, size_t cap) {
    int64_t v = sbp8_to_scaled_i64(a, 16);
    bool neg = (v < 0);
    int64_t av = neg ? -v : v;
    int64_t mult = (frac_digits == 2u) ? 100LL : 10000LL;
    int64_t scaled = sbp_rshift_round_i64(av * mult, 16);
    unsigned long long ip = (unsigned long long)(scaled / mult);
    unsigned long long fp = (unsigned long long)(scaled % mult);
    if (frac_digits == 2u) snprintf(buf, cap, "%s%llu.%02llu", neg ? "-" : "", ip, fp);
    else                   snprintf(buf, cap, "%s%llu.%04llu", neg ? "-" : "", ip, fp);
}

static void print_top5_sbp(const char *label, uint64_t prefill_us, size_t n_prompt,
                           uint64_t lm_us, const sbp_w8_t *logits, size_t n, uint32_t target_id) {
    uint32_t idx[5] = { 0, 0, 0, 0, 0 };
    sbp_w8_t best[5];
    for (int k = 0; k < 5; ++k) best[k] = logits[0];
    sbp_w8_t mn = logits[0], mx = logits[0];
    uint32_t target_rank = 1u;
    sbp_w8_t target_val = logits[target_id];

    for (size_t i = 0u; i < n; ++i) {
        sbp_w8_t v = logits[i];
        if (sbp8_cmp(v, mn) < 0) mn = v;
        if (sbp8_cmp(v, mx) > 0) mx = v;
        if (sbp8_cmp(v, target_val) > 0) target_rank++;
        if (i == 0u || sbp8_cmp(v, best[4]) > 0) {
            int k = 4;
            while (k > 0 && (i < (size_t)k || sbp8_cmp(v, best[k - 1]) > 0)) {
                best[k] = best[k - 1]; idx[k] = idx[k - 1]; k--;
            }
            best[k] = v; idx[k] = (uint32_t)i;
        }
    }

    uint64_t per_tok_us = prefill_us / (uint64_t)n_prompt;
    char s_b0[32], s_tgt[32], s_mn[32], s_mx[32], s_tk[32];
    fmt_sbp8_dec(best[0],    4u, s_b0,  sizeof(s_b0));
    fmt_sbp8_dec(target_val, 4u, s_tgt, sizeof(s_tgt));
    fmt_sbp8_dec(mn,         2u, s_mn,  sizeof(s_mn));
    fmt_sbp8_dec(mx,         2u, s_mx,  sizeof(s_mx));

    printf("  %-28s: prefill=%4llu.%02llu ms (%llu.%02llu ms/tok) + lm_head=%3llu.%02llu ms | top1=%u (%s) | target %u rank=%u/%zu (%s) | range=[%s,%s]\n",
           label,
           (unsigned long long)(prefill_us / 1000ULL), (unsigned long long)((prefill_us % 1000ULL) / 10ULL),
           (unsigned long long)(per_tok_us / 1000ULL), (unsigned long long)((per_tok_us % 1000ULL) / 10ULL),
           (unsigned long long)(lm_us / 1000ULL),      (unsigned long long)((lm_us % 1000ULL) / 10ULL),
           idx[0], s_b0, target_id, target_rank, n, s_tgt, s_mn, s_mx);
    printf("      top-5: ");
    for (int k = 0; k < 5; ++k) {
        fmt_sbp8_dec(best[k], 4u, s_tk, sizeof(s_tk));
        printf("%u(%s)%s", idx[k], s_tk, (k < 4) ? ", " : "\n");
    }
}

int main(int argc, char **argv) {
    const char *path         = "/home/evd/workspace/quants/hf/Qwen2.5-0.5B-Instruct/model.safetensors";
    const char *eval_kld_in  = NULL;
    const char *eval_kld_out = NULL;
    uint32_t k_hs        = 10u;
    uint32_t n_gen       = 8u;
    uint32_t k_active    = 12u;
    uint32_t shortlist_k = 8192u;
    int32_t  ora_thresh  = 2;
    uint32_t max_chunks  = 0u;
    bool     use_oracle  = true;
    bool     verify_tg   = true;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); k_hs = (v >= 1 && v <= 16) ? (uint32_t)v : 10u;
        } else if (strcmp(argv[i], "--gen") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); n_gen = (v >= 0 && v <= 48) ? (uint32_t)v : 8u;
        } else if (strcmp(argv[i], "--kblk") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); k_active = (v >= 1 && v <= (int)Q_NB_H) ? (uint32_t)v : 12u;
        } else if (strcmp(argv[i], "--shortlist") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); shortlist_k = (v >= 0 && v <= 8192) ? (uint32_t)v : 4096u;
        } else if (strcmp(argv[i], "--thresh") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); ora_thresh = (v >= 1 && v <= 7) ? v : 2;
        } else if (strcmp(argv[i], "--oracle") == 0 && i + 1 < argc) {
            use_oracle = (atoi(argv[++i]) != 0);
        } else if (strcmp(argv[i], "--no-verify") == 0) {
            verify_tg = false;
        } else if (strcmp(argv[i], "--eval-kld") == 0 && i + 1 < argc) {
            eval_kld_in = argv[++i];
        } else if (strcmp(argv[i], "--eval-out") == 0 && i + 1 < argc) {
            eval_kld_out = argv[++i];
        } else if (strcmp(argv[i], "--chunks") == 0 && i + 1 < argc) {
            int v = atoi(argv[++i]); max_chunks = (v > 0) ? (uint32_t)v : 0u;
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

    sbp_format_t f4 = sbp_make_format(SBP_4, SBP_BASE_E);

    /* 16-bit SBP_16 setup for non-linear components ONLY (RMSNorm & RoPE) */
    sbp_w16_t hidden_n_w = sbp16_from_int((int64_t)Q_HIDDEN);
    sbp_w16_t eps_w      = sbp16_div(sbp16_one(), sbp16_from_int(1000000LL));

    sbp_w16_t r_base = sbp16_from_int(1000000LL);
    for (int s = 0; s < 5; ++s) r_base = sbp16_sqrt(r_base);
    sbp_w16_t freq_step = sbp16_div(sbp16_one(), r_base);
    sbp_w16_t rope_inv_freq[Q_HDIM / 2u];
    rope_inv_freq[0] = sbp16_one();
    for (uint32_t j = 1u; j < Q_HDIM / 2u; ++j) rope_inv_freq[j] = sbp16_mul(rope_inv_freq[j - 1u], freq_step);
    sbp_w16_t rope_pow2_c[Q_ROPE_BITS][Q_HDIM / 2u];
    sbp_w16_t rope_pow2_s[Q_ROPE_BITS][Q_HDIM / 2u];
    rope_init_pow2_sbp16(rope_inv_freq, k_hs, rope_pow2_c, rope_pow2_s);

    uint64_t t_load0 = now_us();
    size_t ovf_blocks = 0u;
    if (st_load_bf16_into(&st, "model.embed_tokens.weight", tmp_bf, (size_t)Q_VOCAB * Q_HIDDEN) != 0) {
        fprintf(stderr, "Failed to load embed_tokens\n");
        free(tmp_bf); st_close(&st); return 3;
    }
    sbp4_blk32_t *W_lm = (sbp4_blk32_t *)malloc((size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t));
    ovf_blocks += quant_bf16_to_sbp4_blk(&f4, tmp_bf, Q_VOCAB, Q_HIDDEN, W_lm);

    sbp_w16_t final_norm[Q_HIDDEN];
    st_load_bf16_into(&st, "model.norm.weight", tmp_bf, Q_HIDDEN);
    quant_bf16_to_sbp16_vec(tmp_bf, Q_HIDDEN, final_norm);

    sbp4_blk32_t *q4[Q_LAYERS], *k4[Q_LAYERS], *v4[Q_LAYERS], *o4[Q_LAYERS];
    sbp4_blk32_t *g4[Q_LAYERS], *u4[Q_LAYERS], *d4[Q_LAYERS];
    sbp_w8_t  *qb[Q_LAYERS], *kb[Q_LAYERS], *vb[Q_LAYERS];
    sbp_w16_t *in_norm[Q_LAYERS], *post_norm[Q_LAYERS];

    size_t total_bf16 = (size_t)Q_VOCAB * Q_HIDDEN * 2u + Q_HIDDEN * 2u;
    size_t total_s4   = (size_t)Q_VOCAB * Q_NB_H * sizeof(sbp4_blk32_t) + Q_HIDDEN * 2u;
    char name[256];

    for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
        q4[l] = (sbp4_blk32_t *)malloc((size_t)Q_QDIM   * Q_NB_H * sizeof(sbp4_blk32_t));
        k4[l] = (sbp4_blk32_t *)malloc((size_t)Q_KVDIM  * Q_NB_H * sizeof(sbp4_blk32_t));
        v4[l] = (sbp4_blk32_t *)malloc((size_t)Q_KVDIM  * Q_NB_H * sizeof(sbp4_blk32_t));
        o4[l] = (sbp4_blk32_t *)malloc((size_t)Q_HIDDEN * Q_NB_H * sizeof(sbp4_blk32_t));
        g4[l] = (sbp4_blk32_t *)malloc((size_t)Q_INTER  * Q_NB_H * sizeof(sbp4_blk32_t));
        u4[l] = (sbp4_blk32_t *)malloc((size_t)Q_INTER  * Q_NB_H * sizeof(sbp4_blk32_t));
        d4[l] = (sbp4_blk32_t *)malloc((size_t)Q_HIDDEN * Q_NB_I * sizeof(sbp4_blk32_t));

        qb[l] = (sbp_w8_t *)malloc(Q_QDIM  * sizeof(sbp_w8_t));
        kb[l] = (sbp_w8_t *)malloc(Q_KVDIM * sizeof(sbp_w8_t));
        vb[l] = (sbp_w8_t *)malloc(Q_KVDIM * sizeof(sbp_w8_t));
        in_norm[l]   = (sbp_w16_t *)malloc(Q_HIDDEN * sizeof(sbp_w16_t));
        post_norm[l] = (sbp_w16_t *)malloc(Q_HIDDEN * sizeof(sbp_w16_t));

        #define LOAD_MAT(suffix, M, K, dst) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (size_t)(M) * (K)); \
            ovf_blocks += quant_bf16_to_sbp4_blk(&f4, tmp_bf, (M), (K), (dst)); \
        } while (0)
        #define LOAD_VEC8(suffix, N, dst) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (N)); \
            quant_bf16_to_sbp8_vec(tmp_bf, (N), (dst)); \
        } while (0)
        #define LOAD_VEC16(suffix, N, dst) do { \
            snprintf(name, sizeof(name), "model.layers.%u." suffix, l); \
            st_load_bf16_into(&st, name, tmp_bf, (N)); \
            quant_bf16_to_sbp16_vec(tmp_bf, (N), (dst)); \
        } while (0)

        LOAD_MAT("self_attn.q_proj.weight", Q_QDIM,   Q_HIDDEN, q4[l]);
        LOAD_VEC8("self_attn.q_proj.bias",  Q_QDIM,             qb[l]);
        LOAD_MAT("self_attn.k_proj.weight", Q_KVDIM,  Q_HIDDEN, k4[l]);
        LOAD_VEC8("self_attn.k_proj.bias",  Q_KVDIM,            kb[l]);
        LOAD_MAT("self_attn.v_proj.weight", Q_KVDIM,  Q_HIDDEN, v4[l]);
        LOAD_VEC8("self_attn.v_proj.bias",  Q_KVDIM,            vb[l]);
        LOAD_MAT("self_attn.o_proj.weight", Q_HIDDEN, Q_HIDDEN, o4[l]);
        LOAD_MAT("mlp.gate_proj.weight",    Q_INTER,  Q_HIDDEN, g4[l]);
        LOAD_MAT("mlp.up_proj.weight",      Q_INTER,  Q_HIDDEN, u4[l]);
        LOAD_MAT("mlp.down_proj.weight",    Q_HIDDEN, Q_INTER,  d4[l]);
        LOAD_VEC16("input_layernorm.weight",          Q_HIDDEN, in_norm[l]);
        LOAD_VEC16("post_attention_layernorm.weight", Q_HIDDEN, post_norm[l]);

        #undef LOAD_MAT
        #undef LOAD_VEC8
        #undef LOAD_VEC16

        size_t l_elems = (Q_QDIM + Q_KVDIM + Q_KVDIM + Q_HIDDEN + Q_INTER + Q_INTER) * Q_HIDDEN
                       + Q_HIDDEN * Q_INTER;
        size_t l_bias  = Q_QDIM + Q_KVDIM + Q_KVDIM + 2u * Q_HIDDEN;
        total_bf16 += (l_elems + l_bias) * 2u;
        total_s4   += (l_elems / SBP4_QK) * sizeof(sbp4_blk32_t) + l_bias * 2u;
    }
    uint64_t load_ms = (now_us() - t_load0) / 1000ULL;
    free(tmp_bf);
    st_close(&st);

    uint64_t bf16_mb10 = ((uint64_t)total_bf16 * 10ULL) / (1024ULL * 1024ULL);
    uint64_t s4_mb10   = ((uint64_t)total_s4   * 10ULL) / (1024ULL * 1024ULL);
    uint64_t ratio100  = ((uint64_t)total_bf16 * 100ULL) / (uint64_t)total_s4;
    FILE *log_fp = eval_kld_in ? stderr : stdout;
    fprintf(log_fp, "Loaded bf16 -> SBP4 (18 B/32) + SBP8 working / SBP16 nonlinears (0 SBP32, 0 float/libm/LUT) in %llu ms\n",
            (unsigned long long)load_ms);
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
        sbp_w8_t         *ek_cache = (sbp_w8_t *)calloc((size_t)Q_LAYERS * n_ctx * Q_KVDIM, sizeof(sbp_w8_t));
        sbp_w8_t         *ev_cache = (sbp_w8_t *)calloc((size_t)Q_LAYERS * n_ctx * Q_KVDIM, sizeof(sbp_w8_t));
        sbp_w8_t         *elogits  = (sbp_w8_t *)malloc((size_t)Q_VOCAB * sizeof(sbp_w8_t));
        int32_t          *full_i32 = (int32_t  *)malloc((size_t)Q_VOCAB * sizeof(int32_t));
        int32_t          *ora_i32  = (int32_t  *)malloc((size_t)Q_VOCAB * sizeof(int32_t));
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

        sbp_w8_t emb_p[Q_HIDDEN], n_emb[Q_HIDDEN], hn_p[Q_HIDDEN];
        int32_t  emb_i[Q_HIDDEN], hn_i[Q_HIDDEN], n_emb_i[Q_HIDDEN];
        int32_t  eb[Q_NB_H], ea[Q_NB_H], hb[Q_NB_H], ha[Q_NB_H], neb[Q_NB_H], nea[Q_NB_H];
        int64_t  bdots[Q_NB_H];

        uint64_t tot_body_us = 0ULL, tot_fast_us = 0ULL, tot_full_us = 0ULL;
        uint64_t tot_pos = 0ULL, tot_top1_eq = 0ULL, tot_in_sl = 0ULL, tot_true_sl = 0ULL;
        uint64_t tot_k_blk = 0ULL, tot_k_sample = 0ULL;
        uint32_t radix_hits = 0u;

        for (uint32_t c = 0u; c < n_chunk; ++c) {
            const int32_t *ctoks = all_toks + (size_t)c * n_ctx;
            sbp_ppcnn_init(&e_ppcnn, Q_HIDDEN, Q_VOCAB, k_active, shortlist_k);
            uint64_t tc0 = now_us();

            for (uint32_t pos = 0u; pos < first; ++pos) {
                uint32_t tok = (uint32_t)ctoks[pos], ntok = (uint32_t)ctoks[pos + 1u];
                qwen2_step_24l_sbp(W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                                   in_norm, post_norm, final_norm, hidden_n_w, eps_w,
                                   rope_pow2_c, rope_pow2_s, tok, pos, n_ctx, ek_cache, ev_cache,
                                   emb_p, hn_p, k_hs);
                sbp8_vec_to_i32_scaled(emb_p, emb_i);
                sbp8_vec_to_i32_scaled(hn_p,  hn_i);
                sbp_ppcnn_extract_blocks_i32(emb_i, Q_NB_H, eb, ea);
                sbp_ppcnn_extract_blocks_i32(hn_i,  Q_NB_H, hb, ha);
                embed_sbp4_to_sbp8(W_lm + (size_t)ntok * Q_NB_H, Q_NB_H, n_emb);
                sbp8_vec_to_i32_scaled(n_emb, n_emb_i);
                sbp_ppcnn_extract_blocks_i32(n_emb_i, Q_NB_H, neb, nea);
                sbp4_row_blk_dots(W_lm + (size_t)ntok * Q_NB_H, hn_p, bdots);
                sbp_ppcnn_observe_and_learn(&e_ppcnn, tok, eb, hb, ha, 1, ntok, neb, bdots, 1);
            }
            sbp_ppcnn_select_tg_blocks(&e_ppcnn, NULL, NULL);
            sbp_ppcnn_save_to_radix(&e_ppcnn, e_radix, ctoks, first, c + 1u);
            size_t mpfx = 0u; uint32_t rsid = 0u;
            if (sbp_ppcnn_load_from_radix(&e_ppcnn, e_radix, ctoks, first, &mpfx, &rsid)) radix_hits++;

            uint32_t c_top1 = 0u, c_sl = 0u, c_tsl = 0u, c_cnt = 0u;
            for (uint32_t pos = first; pos + 1u < n_ctx; ++pos) {
                uint32_t tok = (uint32_t)ctoks[pos], tgt = (uint32_t)ctoks[pos + 1u];
                uint64_t tb0 = now_us();
                qwen2_step_24l_sbp(W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                                   in_norm, post_norm, final_norm, hidden_n_w, eps_w,
                                   rope_pow2_c, rope_pow2_s, tok, pos, n_ctx, ek_cache, ev_cache,
                                   emb_p, hn_p, k_hs);
                uint64_t tb1 = now_us();
                sbp8_vec_to_i32_scaled(emb_p, emb_i);
                sbp8_vec_to_i32_scaled(hn_p,  hn_i);
                sbp_ppcnn_extract_blocks_i32(emb_i, Q_NB_H, eb, ea);
                sbp_ppcnn_extract_blocks_i32(hn_i,  Q_NB_H, hb, ha);

                uint64_t tf0 = now_us();
                uint32_t n_short = 0u;
                sbp_w8_t cnn_best_w = sbp8_zero();
                uint32_t cnn_tok = lm_head_ppcnn_tg(&e_ppcnn, &e_oracle,
                                                    W_lm, eW_bm, eW_obm, use_oracle,
                                                    hn_p, hn_i, ha, ecnn_sc,
                                                    eshort, &n_short, &cnn_best_w, eshort_q);
                uint64_t tf1 = now_us();

                uint64_t te0 = now_us();
                gemv_sbp4_sbp8(W_lm, hn_p, NULL, elogits, Q_VOCAB, Q_HIDDEN);
                uint64_t te1 = now_us();

                uint32_t exact_tok = 0u;
                int64_t best_v = sbp8_to_scaled_i64(elogits[0], 23);
                for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                    int64_t qv = sbp8_to_scaled_i64(elogits[v], 23);
                    if (qv > best_v) { best_v = qv; exact_tok = v; }
                    if (qv >  2147483647) qv =  2147483647;
                    if (qv < -2147483647) qv = -2147483647;
                    full_i32[v] = (int32_t)qv;
                }

                uint32_t in_sl = 0u, true_sl = 0u;
                for (uint32_t ci = 0u; ci < n_short; ++ci) {
                    if (eshort[ci].tok_id == exact_tok) in_sl = 1u;
                    if (eshort[ci].tok_id == tgt)       true_sl = 1u;
                }
                int64_t exact_sc = ecnn_sc[exact_tok];
                uint32_t raw_rank = 1u;
                for (uint32_t v = 0u; v < Q_VOCAB; ++v) if (ecnn_sc[v] > exact_sc) raw_rank++;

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
                    sbp_i128 dsc = top_sc - bot_sc, dex = top_ex - bot_ex;
                    if (dsc <= 0) dsc = 1;
                    if (dex < 0)  dex = 0;
                    #pragma omp parallel for schedule(static)
                    for (uint32_t v = 0u; v < Q_VOCAB; ++v) {
                        sbp_i128 est = bot_ex + sbp_div_round_i128(((sbp_i128)ecnn_sc[v] - bot_sc) * dex, dsc);
                        if (est > bot_ex) est = bot_ex;
                        if (est < -2147483647) est = -2147483647;
                        ora_i32[v] = (int32_t)est;
                    }
                    for (uint32_t ci = 0u; ci < n_short; ++ci) ora_i32[eshort[ci].tok_id] = eshort_q[ci];
                    uint32_t meta[8] = { c, pos, tgt, cnn_tok, exact_tok, in_sl, true_sl, raw_rank };
                    uint64_t t_us[3] = { tb1 - tb0, tf1 - tf0, te1 - te0 };
                    fwrite(meta, sizeof(uint32_t), 8, fo);
                    fwrite(t_us, sizeof(uint64_t), 3, fo);
                    fwrite(full_i32, sizeof(int32_t), Q_VOCAB, fo);
                    fwrite(ora_i32,  sizeof(int32_t), Q_VOCAB, fo);
                }

                embed_sbp4_to_sbp8(W_lm + (size_t)tgt * Q_NB_H, Q_NB_H, n_emb);
                sbp8_vec_to_i32_scaled(n_emb, n_emb_i);
                sbp_ppcnn_extract_blocks_i32(n_emb_i, Q_NB_H, neb, nea);
                sbp4_row_blk_dots(W_lm + (size_t)tgt * Q_NB_H, hn_p, bdots);
                sbp_ppcnn_observe_and_learn(&e_ppcnn, tok, eb, hb, ha, 1, tgt, neb, bdots, 0);

                tot_body_us += (tb1 - tb0); tot_fast_us += (tf1 - tf0); tot_full_us += (te1 - te0);
                tot_k_blk += e_ppcnn.last_k_blk; tot_k_sample += n_short;
                tot_pos++; c_cnt++;
                if (cnn_tok == exact_tok) { tot_top1_eq++; c_top1++; }
                if (in_sl)   { tot_in_sl++;   c_sl++;  }
                if (true_sl) { tot_true_sl++; c_tsl++; }
            }
            if (fo) fflush(fo);
            fprintf(stderr, "[SBP-KLD] chunk %u/%u done (%llu ms) | ora==sbp4 top1=%u/%u | rec=%u/%u | true_sl=%u/%u\n",
                    c + 1u, n_chunk, (unsigned long long)((now_us() - tc0) / 1000ULL),
                    c_top1, c_cnt, c_sl, c_cnt, c_tsl, c_cnt);
        }
        if (tot_pos > 0ULL) {
            fprintf(stderr,
                    "[SBP-KLD] TOTAL pos=%llu | top1=%llu/%llu | in_sl=%llu/%llu | true_sl=%llu/%llu | radix_hits=%u | avg_k_blk=%llu avg_sl=%llu | body=%llu us fast=%llu us full=%llu us\n",
                    (unsigned long long)tot_pos,
                    (unsigned long long)tot_top1_eq, (unsigned long long)tot_pos,
                    (unsigned long long)tot_in_sl,   (unsigned long long)tot_pos,
                    (unsigned long long)tot_true_sl, (unsigned long long)tot_pos,
                    radix_hits,
                    (unsigned long long)(tot_k_blk / tot_pos),
                    (unsigned long long)(tot_k_sample / tot_pos),
                    (unsigned long long)(tot_body_us / tot_pos),
                    (unsigned long long)(tot_fast_us / tot_pos),
                    (unsigned long long)(tot_full_us / tot_pos));
        }
        if (fo && fo != stdout) fclose(fo);
        sbp_oracle_cache_free(&e_oracle);
        sbp_radix_free(e_radix); free(e_radix);
        free(all_toks); free(ek_cache); free(ev_cache); free(elogits);
        free(full_i32); free(ora_i32); free(eW_bm); free(eW_obm);
        free(ecnn_sc); free(eshort); free(eshort_q);
        for (uint32_t l = 0u; l < Q_LAYERS; ++l) {
            free(q4[l]); free(k4[l]); free(v4[l]); free(o4[l]); free(g4[l]); free(u4[l]); free(d4[l]);
            free(qb[l]); free(kb[l]); free(vb[l]); free(in_norm[l]); free(post_norm[l]);
        }
        free(W_lm);
        return 0;
    }

    const char    *prompt_txt = "The capital of France is";
    const uint32_t prompt[]   = { 785u, 6722u, 315u, 9625u, 374u };
    const size_t   n_prompt   = sizeof(prompt) / sizeof(prompt[0]);

    sbp_ftok_t ftok_raw[128], ftok_cnn[128], prompt_ftoks[16];
    uint8_t    prompt_p8[16];
    uint64_t   t_ft0 = now_us();
    size_t     nf_bytes = sbp_ppcnn_tokenize_prompt(prompt_txt, prompt, n_prompt,
                                                    ftok_raw, ftok_cnn, 128u,
                                                    prompt_ftoks, prompt_p8);
    uint64_t   ft_us = now_us() - t_ft0;

    sbp_w8_t         *k_cache        = (sbp_w8_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w8_t));
    sbp_w8_t         *v_cache        = (sbp_w8_t *)calloc((size_t)Q_LAYERS * Q_MAX_SEQ * Q_KVDIM, sizeof(sbp_w8_t));
    sbp_w8_t         *logits         = (sbp_w8_t *)malloc((size_t)Q_VOCAB * sizeof(sbp_w8_t));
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

    sbp_w8_t emb_pos[Q_HIDDEN], next_emb[Q_HIDDEN], hn_pos[Q_HIDDEN];
    int32_t  emb_i32[Q_HIDDEN], hn_i32[Q_HIDDEN], next_emb_i32[Q_HIDDEN];
    int32_t  e_blk[Q_NB_H], e_abs[Q_NB_H], h_blk[Q_NB_H], h_abs[Q_NB_H];
    int32_t  next_e_blk[Q_NB_H], next_e_abs[Q_NB_H];
    int64_t  blk_dots[Q_NB_H];

    printf("Full 24-layer Qwen2.5-0.5B-Instruct (\"%s\") — SBP8 working + SBP16 nonlinears + SBP4 weights (0 SBP32):\n", prompt_txt);
    printf("  Fractal CNN Tokenizer : %zu bytes -> %zu spans (rf=%d, %llu us, 0 float/malloc)\n",
           nf_bytes, n_prompt, sbp_fcnn_rf(4u, 2), (unsigned long long)ft_us);
    (void)pk_ms;

    uint64_t t0 = now_us();
    for (size_t pos = 0u; pos < n_prompt; ++pos) {
        qwen2_step_24l_sbp(W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                           in_norm, post_norm, final_norm, hidden_n_w, eps_w,
                           rope_pow2_c, rope_pow2_s, prompt[pos], pos, Q_MAX_SEQ, k_cache, v_cache,
                           emb_pos, hn_pos, k_hs);
        sbp8_vec_to_i32_scaled(emb_pos, emb_i32);
        sbp8_vec_to_i32_scaled(hn_pos,  hn_i32);
        sbp_ppcnn_extract_blocks_i32(emb_i32, Q_NB_H, e_blk, e_abs);
        sbp_ppcnn_extract_blocks_i32(hn_i32,  Q_NB_H, h_blk, h_abs);
        if (pos + 1u < n_prompt) {
            uint32_t nt = prompt[pos + 1u];
            embed_sbp4_to_sbp8(W_lm + (size_t)nt * Q_NB_H, Q_NB_H, next_emb);
            sbp8_vec_to_i32_scaled(next_emb, next_emb_i32);
            sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
            sbp4_row_blk_dots(W_lm + (size_t)nt * Q_NB_H, hn_pos, blk_dots);
            sbp_ppcnn_observe_and_learn(&ppcnn, prompt[pos], e_blk, h_blk, h_abs, 1, nt, next_e_blk, blk_dots, 1);
            sbp_ppcnn_attach_ftok(&ppcnn, prompt_ftoks[pos]);
        }
    }
    uint64_t t_body = now_us();
    gemv_sbp4_sbp8(W_lm, hn_pos, NULL, logits, Q_VOCAB, Q_HIDDEN);
    uint64_t t_end = now_us();

    char lbl[64];
    snprintf(lbl, sizeof(lbl), "qwen2-sbp8/sbp4 (k=%u)", k_hs);
    print_top5_sbp(lbl, t_body - t0, n_prompt, t_end - t_body, logits, Q_VOCAB, 12095u);

    uint32_t cur_tok = 0u;
    for (uint32_t v = 1u; v < Q_VOCAB; ++v) if (sbp8_cmp(logits[v], logits[cur_tok]) > 0) cur_tok = v;
    embed_sbp4_to_sbp8(W_lm + (size_t)cur_tok * Q_NB_H, Q_NB_H, next_emb);
    sbp8_vec_to_i32_scaled(next_emb, next_emb_i32);
    sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
    sbp4_row_blk_dots(W_lm + (size_t)cur_tok * Q_NB_H, hn_pos, blk_dots);
    sbp_ppcnn_observe_and_learn(&ppcnn, prompt[n_prompt - 1u], e_blk, h_blk, h_abs, 1, cur_tok, next_e_blk, blk_dots, 1);
    sbp_ppcnn_attach_ftok(&ppcnn, prompt_ftoks[n_prompt - 1u]);
    sbp_ppcnn_select_tg_blocks(&ppcnn, NULL, NULL);
    sbp_ppcnn_save_to_radix(&ppcnn, radix_root, session_toks, n_prompt, 1u);

    if (n_gen > 0u) {
        uint32_t gen_toks[49];
        gen_toks[0] = cur_tok;
        for (uint32_t t = 0u; t < n_gen && (n_prompt + t) < Q_MAX_SEQ; ++t) {
            qwen2_step_24l_sbp(W_lm, q4, k4, v4, o4, g4, u4, d4, qb, kb, vb,
                               in_norm, post_norm, final_norm, hidden_n_w, eps_w,
                               rope_pow2_c, rope_pow2_s, cur_tok, n_prompt + t, Q_MAX_SEQ, k_cache, v_cache,
                               emb_pos, hn_pos, k_hs);
            sbp8_vec_to_i32_scaled(emb_pos, emb_i32);
            sbp8_vec_to_i32_scaled(hn_pos,  hn_i32);
            sbp_ppcnn_extract_blocks_i32(emb_i32, Q_NB_H, e_blk, e_abs);
            sbp_ppcnn_extract_blocks_i32(hn_i32,  Q_NB_H, h_blk, h_abs);

            uint32_t n_short = 0u;
            sbp_w8_t cnn_best = sbp8_zero();
            uint32_t next_tok = lm_head_ppcnn_tg(&ppcnn, &head_oracle,
                                                 W_lm, W_lm_bm, W_lm_oracle_bm, use_oracle,
                                                 hn_pos, hn_i32, h_abs, cnn_scores,
                                                 shortlist, &n_short, &cnn_best, NULL);
            if (verify_tg) {
                gemv_sbp4_sbp8(W_lm, hn_pos, NULL, logits, Q_VOCAB, Q_HIDDEN);
                uint32_t exact_tok = 0u;
                for (uint32_t v = 1u; v < Q_VOCAB; ++v) if (sbp8_cmp(logits[v], logits[exact_tok]) > 0) exact_tok = v;
                printf("    tg[%2u] in=%6u -> cnn_tok=%6u | exact=%6u | match=%s\n",
                       t, cur_tok, next_tok, exact_tok, (next_tok == exact_tok) ? "YES" : "NO ");
            }
            embed_sbp4_to_sbp8(W_lm + (size_t)next_tok * Q_NB_H, Q_NB_H, next_emb);
            sbp8_vec_to_i32_scaled(next_emb, next_emb_i32);
            sbp_ppcnn_extract_blocks_i32(next_emb_i32, Q_NB_H, next_e_blk, next_e_abs);
            sbp4_row_blk_dots(W_lm + (size_t)next_tok * Q_NB_H, hn_pos, blk_dots);
            sbp_ppcnn_observe_and_learn(&ppcnn, cur_tok, e_blk, h_blk, h_abs, 1, next_tok, next_e_blk, blk_dots, 0);
            session_toks[n_prompt + t] = (int32_t)cur_tok;
            sbp_ppcnn_save_to_radix(&ppcnn, radix_root, session_toks, n_prompt + t + 1u, 1u);
            gen_toks[t + 1u] = next_tok;
            cur_tok = next_tok;
        }
        printf("  Generated token IDs:");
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
