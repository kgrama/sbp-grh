/*
 * SBP 4-to-64-bit Number System SDK (C11)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e, P06, P85, P88), derived from the Rocq/Coq 9.1.1 engine.
 *
 * Zero external dependencies (standard C11 + libm -lm). Uses uint64_t words and __int128 intermediates.
 */
#ifndef SBP_H
#define SBP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
#define SBP_RESTRICT __restrict
#else
#define SBP_RESTRICT restrict
#endif

#ifdef __cplusplus
extern "C" {
#endif

__extension__ typedef __int128 sbp_i128;
__extension__ typedef unsigned __int128 sbp_u128;

typedef sbp_i128 (*sbp_remap_fn)(sbp_i128 d, void *ctx);

typedef enum {
    SBP_4 = 0,
    SBP_6,
    SBP_8,
    SBP_16,
    SBP_32,
    SBP_48,
    SBP_64
} sbp_preset_t;

typedef enum {
    SBP_CLS_ZERO = 0,
    SBP_CLS_NEG_INF,
    SBP_CLS_FINITE_NEG,
    SBP_CLS_FINITE_POS,
    SBP_CLS_POS_INF,
    SBP_CLS_NAN
} sbp_class_t;

typedef struct {
    const char *name;
    sbp_i128 scale_num;
    sbp_i128 scale_den;
    double ln_base;
} sbp_base_t;

#ifdef __cplusplus
#define SBP_MAKE_BASE(nm, num, den, lnb) sbp_base_t{ (nm), (sbp_i128)(num), (sbp_i128)(den), (lnb) }
#else
#define SBP_MAKE_BASE(nm, num, den, lnb) ((sbp_base_t){ (nm), (sbp_i128)(num), (sbp_i128)(den), (lnb) })
#endif

#define SBP_BASE_E          SBP_MAKE_BASE("e",          1LL,                 1LL,                 1.0)
#define SBP_BASE_2          SBP_MAKE_BASE("2",          693147180559945LL,   1000000000000000LL,  0.6931471805599453)
#define SBP_BASE_10         SBP_MAKE_BASE("10",         2302585092994046LL,  1000000000000000LL,  2.302585092994046)
#define SBP_BASE_PI         SBP_MAKE_BASE("pi",         1144729885849400LL,  1000000000000000LL,  1.1447298858494002)
#define SBP_BASE_PHI        SBP_MAKE_BASE("phi",        481211825059603LL,   1000000000000000LL,  0.48121182505960347)
#define SBP_BASE_SQRT2      SBP_MAKE_BASE("sqrt2",      346573590279973LL,   1000000000000000LL,  0.34657359027997264)
#define SBP_BASE_SILVER     SBP_MAKE_BASE("silver",     881373587019543LL,   1000000000000000LL,  0.881373587019543)
#define SBP_BASE_PLASTIC    SBP_MAKE_BASE("plastic",    281199574322962LL,   1000000000000000LL,  0.28119957432296185)
#define SBP_BASE_TRIBONACCI SBP_MAKE_BASE("tribonacci", 609377863435976LL,   1000000000000000LL,  0.6093778634359762)
#define SBP_BASE_LIGHT_MS   SBP_MAKE_BASE("light_ms",   1261084567063196LL,  100000000000000LL,   12.610845670631964)
#define SBP_BASE_AVOGADRO   SBP_MAKE_BASE("avogadro",   5475479100511505LL,  100000000000000LL,   54.75479100511505)
#define SBP_BASE_INV_ALPHA  SBP_MAKE_BASE("inv_alpha",  4920243658572688LL,  1000000000000000LL,  4.920243658572688)
#define SBP_BASE_ALPHA      SBP_MAKE_BASE("alpha",     -4920243658572688LL,  1000000000000000LL, -4.920243658572688)

typedef struct {
    sbp_preset_t preset;
    const char *name;
    uint8_t width;
    uint8_t idx_bits;
    uint8_t lin_bits;
    uint64_t rdx;
    uint64_t half;
    uint64_t quarter;
    uint64_t mask;
    uint64_t msb;
    uint64_t zero;
    uint64_t neg_inf;
    uint64_t largest_neg;
    uint64_t smallest_neg;
    uint64_t smallest_pos;
    uint64_t largest_pos;
    uint64_t pos_inf;
    uint64_t nan;
    uint64_t one;
    uint64_t neg_one;
    sbp_base_t base;
} sbp_format_t;

typedef struct {
    sbp_format_t fmt;
    sbp_base_t base;
    uint64_t word;
    uint64_t scale_factor;
    bool rebased;
} sbp_op_result_t;

typedef sbp_op_result_t sbp_recover_t;

typedef struct { sbp_i128 first; sbp_i128 second; } sbp_het_pair_t;
typedef struct { uint64_t rho; uint64_t theta; } sbp_polar_t;
typedef struct { uint64_t rho; uint64_t theta; uint64_t beta; } sbp_rcyl_t;
typedef struct { sbp_i128 gcd; sbp_i128 x; sbp_i128 y; } sbp_kuttaka_t;
typedef struct { int64_t trace; int64_t det; } sbp_frob_t;
typedef struct { sbp_i128 pos; sbp_i128 mirror; sbp_i128 sum; } sbp_hyp_pair_t;
typedef struct { sbp_i128 trace; sbp_i128 det; sbp_i128 trace_free_diag_diff; sbp_i128 off_diag; } sbp_tensor2_t;

/* 1. Format & Word Structure (P74, P00, P00A, P06) */
/* On scale_den == 0, sbp_normalize_base canonically falls back to SBP_BASE_E ("e", 1/1, ln_base=1.0). */
sbp_base_t   sbp_normalize_base(sbp_base_t base);
/* Scales base to B^k for k > 1 and emits "<name>^<k>" (no-op for k <= 1). */
sbp_base_t   sbp_scale_base(sbp_base_t base, uint64_t k);
sbp_format_t sbp_make_format(sbp_preset_t preset, sbp_base_t base);
sbp_format_t sbp_scale_format(const sbp_format_t *fmt, uint64_t k);
uint64_t     sbp_pack_word(const sbp_format_t *fmt, uint64_t idx, uint64_t lin);
uint64_t     sbp_word_idx(const sbp_format_t *fmt, uint64_t w);
uint64_t     sbp_word_lin(const sbp_format_t *fmt, uint64_t w);
sbp_class_t  sbp_classify(const sbp_format_t *fmt, uint64_t w);
bool         sbp_is_sentinel(const sbp_format_t *fmt, uint64_t w);
bool         sbp_sign_by_position(const sbp_format_t *fmt, uint64_t w);
static inline uint64_t sbp_neg(const sbp_format_t *fmt, uint64_t w) {
    uint64_t c = w & fmt->mask;
    return (c == fmt->zero || c == fmt->nan) ? c : (fmt->mask ^ c);
}

sbp_i128     sbp_floor_div(sbp_i128 num, sbp_i128 den);
sbp_i128     sbp_round_half_away(sbp_i128 num, sbp_i128 den);

/* 2. Core Unit-Offset Primitives (P00E & P00F) */
sbp_i128       sbp_line_add(sbp_i128 M, sbp_i128 p, sbp_i128 q);
sbp_i128       sbp_line_sub(sbp_i128 M, sbp_i128 p, sbp_i128 q);
sbp_i128       sbp_line_reflect(sbp_i128 M, sbp_i128 p);
sbp_i128       sbp_line_scale(sbp_i128 M, uint64_t n, sbp_i128 p);
sbp_i128       sbp_line_remap(sbp_i128 M, sbp_remap_fn f, void *ctx, sbp_i128 p);
sbp_i128       sbp_line_integrate(sbp_i128 p, sbp_i128 k);
sbp_i128       sbp_line_sum(const int64_t *ds, size_t len);
sbp_het_pair_t sbp_het_prod(sbp_i128 Ma, sbp_i128 Mb, sbp_i128 a1, sbp_i128 b1, sbp_i128 a2, sbp_i128 b2);
sbp_i128       sbp_het_sum(sbp_i128 M, sbp_remap_fn remap, void *ctx, sbp_i128 a, sbp_i128 b);
uint64_t       sbp_mod_euc(sbp_i128 a, sbp_u128 N);
uint64_t       sbp_line_add_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q);
uint64_t       sbp_line_sub_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q);
uint64_t       sbp_line_reflect_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p);

/* Width-tiered raw modular ring kernels (auto-vectorisable add/sub/mask) */
static inline uint32_t sbp32_line_add(uint32_t M, uint32_t mask, uint32_t p, uint32_t q) { return (p + q - M) & mask; }
static inline uint32_t sbp32_line_sub(uint32_t M, uint32_t mask, uint32_t p, uint32_t q) { return (p - q + M) & mask; }
static inline uint32_t sbp32_line_reflect(uint32_t M, uint32_t mask, uint32_t p)         { return (2u * M - p) & mask; }
static inline uint64_t sbp64_line_add(uint64_t M, uint64_t mask, uint64_t p, uint64_t q) { return (p + q - M) & mask; }
static inline uint64_t sbp64_line_sub(uint64_t M, uint64_t mask, uint64_t p, uint64_t q) { return (p - q + M) & mask; }
static inline uint64_t sbp64_line_reflect(uint64_t M, uint64_t mask, uint64_t p)         { return (2ULL * M - p) & mask; }

static inline uint64_t sbp_wline_add(uint8_t bits, uint64_t M, uint64_t a, uint64_t b) {
    if (bits < 32) return sbp32_line_add((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a, (uint32_t)b);
    if (bits < 64) return sbp64_line_add(M, (1ULL << bits) - 1ULL, a, b);
    return a + b - M;
}
static inline uint64_t sbp_wline_sub(uint8_t bits, uint64_t M, uint64_t a, uint64_t b) {
    if (bits < 32) return sbp32_line_sub((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a, (uint32_t)b);
    if (bits < 64) return sbp64_line_sub(M, (1ULL << bits) - 1ULL, a, b);
    return a - b + M;
}
static inline uint64_t sbp_wline_reflect(uint8_t bits, uint64_t M, uint64_t a) {
    if (bits < 32) return sbp32_line_reflect((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a);
    if (bits < 64) return sbp64_line_reflect(M, (1ULL << bits) - 1ULL, a);
    return 2ULL * M - a;
}
static inline uint64_t sbp_mirror_add(const sbp_format_t *fmt, uint64_t M, uint64_t a, uint64_t b) { return sbp_wline_add(fmt->width, M, a, b); }
static inline uint64_t sbp_mirror_sub(const sbp_format_t *fmt, uint64_t M, uint64_t a, uint64_t b) { return sbp_wline_sub(fmt->width, M, a, b); }
static inline uint64_t sbp_mirror_reflect(const sbp_format_t *fmt, uint64_t M, uint64_t a)         { return sbp_wline_reflect(fmt->width, M, a); }

static inline void sbp32_line_add_n(const sbp_format_t *fmt, uint32_t M, const uint32_t *SBP_RESTRICT a, const uint32_t *SBP_RESTRICT b, uint32_t *SBP_RESTRICT out, size_t n) {
    const uint32_t mask = (uint32_t)fmt->mask;
    for (size_t i = 0; i < n; i++) out[i] = sbp32_line_add(M, mask, a[i], b[i]);
}
static inline void sbp32_line_sub_n(const sbp_format_t *fmt, uint32_t M, const uint32_t *SBP_RESTRICT a, const uint32_t *SBP_RESTRICT b, uint32_t *SBP_RESTRICT out, size_t n) {
    const uint32_t mask = (uint32_t)fmt->mask;
    for (size_t i = 0; i < n; i++) out[i] = sbp32_line_sub(M, mask, a[i], b[i]);
}
static inline void sbp64_line_add_n(const sbp_format_t *fmt, uint64_t M, const uint64_t *SBP_RESTRICT a, const uint64_t *SBP_RESTRICT b, uint64_t *SBP_RESTRICT out, size_t n) {
    const uint64_t mask = fmt->mask;
    for (size_t i = 0; i < n; i++) out[i] = sbp64_line_add(M, mask, a[i], b[i]);
}
static inline void sbp64_line_sub_n(const sbp_format_t *fmt, uint64_t M, const uint64_t *SBP_RESTRICT a, const uint64_t *SBP_RESTRICT b, uint64_t *SBP_RESTRICT out, size_t n) {
    const uint64_t mask = fmt->mask;
    for (size_t i = 0; i < n; i++) out[i] = sbp64_line_sub(M, mask, a[i], b[i]);
}

/* Internal slow paths (sentinels & auto-rebase overflow) implemented in sbp.c */
sbp_op_result_t sbp_unit_mul_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);
sbp_op_result_t sbp_unit_div_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);
uint64_t        sbp_unit_mul_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);
uint64_t        sbp_unit_div_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);
sbp_op_result_t sbp_log_offset_add_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);
uint64_t        sbp_log_offset_add_sat_slow_(const sbp_format_t *fmt, uint64_t a, uint64_t b);

static inline sbp_op_result_t sbp_make_op_res_inline_(const sbp_format_t *fmt, uint64_t word, uint64_t sf) {
    sbp_op_result_t r;
    r.fmt          = *fmt;
    r.base         = fmt->base;
    r.word         = word & fmt->mask;
    r.scale_factor = sf;
    r.rebased      = sf > 1ULL;
    return r;
}

static inline bool sbp_unit_finite_pair_(const sbp_format_t *fmt, uint64_t a, uint64_t b,
                                         int64_t *da_out, int64_t *db_out, bool *res_neg_out) {
    const uint64_t mask = fmt->mask;
    const uint64_t A = a & mask, B = b & mask;
    if ((uint64_t)(A - 2ULL) <= (uint64_t)(mask - 4ULL) &&
        (uint64_t)(B - 2ULL) <= (uint64_t)(mask - 4ULL)) {
        const uint64_t msb = fmt->msb;
        const uint64_t one = fmt->one;
        const bool neg_a = A < msb, neg_b = B < msb;
        *res_neg_out = neg_a != neg_b;
        const uint64_t pos_a = neg_a ? (mask ^ A) : A;
        const uint64_t pos_b = neg_b ? (mask ^ B) : B;
        *da_out = (int64_t)(pos_a - one);
        *db_out = (int64_t)(pos_b - one);
        return true;
    }
    return false;
}

static inline bool sbp_unit_disp_in_range_(const sbp_format_t *fmt, int64_t disp, bool res_neg, uint64_t *out) {
    const int64_t min_d = -(int64_t)(fmt->one - fmt->msb);
    const int64_t max_d =  (int64_t)(fmt->largest_pos - fmt->one);
    if (disp >= min_d && disp <= max_d) {
        const uint64_t pos_w = fmt->one + (uint64_t)disp;
        *out = res_neg ? (fmt->mask ^ pos_w) : pos_w;
        return true;
    }
    return false;
}

static inline bool sbp_unit_mul_fast_(const sbp_format_t *fmt, uint64_t a, uint64_t b, uint64_t *out) {
    int64_t da = 0, db = 0;
    bool res_neg = false;
    return sbp_unit_finite_pair_(fmt, a, b, &da, &db, &res_neg) &&
           sbp_unit_disp_in_range_(fmt, (int64_t)((uint64_t)da + (uint64_t)db), res_neg, out);
}

static inline bool sbp_unit_div_fast_(const sbp_format_t *fmt, uint64_t a, uint64_t b, uint64_t *out) {
    int64_t da = 0, db = 0;
    bool res_neg = false;
    return sbp_unit_finite_pair_(fmt, a, b, &da, &db, &res_neg) &&
           sbp_unit_disp_in_range_(fmt, (int64_t)((uint64_t)da - (uint64_t)db), res_neg, out);
}

/* Exact Coq P00F.vadd: vadd(A, B, cin) = A + B - msb + (same_sign ^ carry) */
static inline bool sbp_vadd_fast_(const sbp_format_t *fmt, uint64_t a, uint64_t b, uint64_t *out) {
    const uint64_t mask = fmt->mask;
    const uint64_t A = a & mask, B = b & mask;
    if ((uint64_t)(A - 2ULL) <= (uint64_t)(mask - 4ULL) &&
        (uint64_t)(B - 2ULL) <= (uint64_t)(mask - 4ULL)) {
        const uint64_t msb = fmt->msb;
        const uint64_t sum = A + B;
        const bool carry = (sum < A) || (sum > mask);
        if (!carry && sum == mask) {
            *out = fmt->zero;
            return true;
        }
        const bool same_sign = ((A ^ B) & msb) == 0ULL;
        const uint64_t w = (sum - msb + (uint64_t)(same_sign ^ carry)) & mask;
        if (!same_sign) {
            *out = w;
            return true;
        }
        const bool res_neg = A < msb;
        if (res_neg ? (w >= 2ULL && w < msb) : (w >= msb && w <= fmt->largest_pos)) {
            *out = w;
            return true;
        }
    }
    return false;
}

/* Signed, sentinel-aware, auto-rebasing & saturating geometric ops (mirror = 1.0) */
static inline sbp_op_result_t sbp_unit_mul(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_unit_mul_fast_(fmt, a, b, &w)) return sbp_make_op_res_inline_(fmt, w, 1ULL);
    return sbp_unit_mul_slow_(fmt, a, b);
}
static inline sbp_op_result_t sbp_unit_div(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_unit_div_fast_(fmt, a, b, &w)) return sbp_make_op_res_inline_(fmt, w, 1ULL);
    return sbp_unit_div_slow_(fmt, a, b);
}
static inline sbp_op_result_t sbp_unit_recip(const sbp_format_t *fmt, uint64_t a) {
    return sbp_unit_div(fmt, fmt->one, a);
}
static inline uint64_t sbp_unit_mul_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_unit_mul_fast_(fmt, a, b, &w)) return w;
    return sbp_unit_mul_sat_slow_(fmt, a, b);
}
static inline uint64_t sbp_unit_div_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_unit_div_fast_(fmt, a, b, &w)) return w;
    return sbp_unit_div_sat_slow_(fmt, a, b);
}
static inline uint64_t sbp_unit_recip_sat(const sbp_format_t *fmt, uint64_t a) {
    return sbp_unit_div_sat(fmt, fmt->one, a);
}

/* P00F Virtual sign-mirror offset sum/diff (vadd across mp_pos=MSB, mp_neg=MSB-1) */
static inline sbp_op_result_t sbp_log_offset_add(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_vadd_fast_(fmt, a, b, &w)) return sbp_make_op_res_inline_(fmt, w, 1ULL);
    return sbp_log_offset_add_slow_(fmt, a, b);
}
static inline sbp_op_result_t sbp_log_offset_sub(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_log_offset_add(fmt, a, sbp_neg(fmt, b));
}
static inline uint64_t sbp_log_offset_add_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    uint64_t w;
    if (sbp_vadd_fast_(fmt, a, b, &w)) return w;
    return sbp_log_offset_add_sat_slow_(fmt, a, b);
}
static inline uint64_t sbp_log_offset_sub_sat(const sbp_format_t *fmt, uint64_t a, uint64_t b) {
    return sbp_log_offset_add_sat(fmt, a, sbp_neg(fmt, b));
}
static inline uint64_t sbp_log_offset_neg(const sbp_format_t *fmt, uint64_t a) {
    return sbp_neg(fmt, a);
}

/* Rebase & Overflow Recovery */
sbp_i128        sbp_rebase_word(sbp_i128 M, sbp_i128 p, sbp_base_t from_base, sbp_base_t to_base);
sbp_recover_t   sbp_overflow_recover_op(const sbp_format_t *fmt, sbp_i128 M, sbp_i128 raw, sbp_i128 lo, sbp_i128 hi);
sbp_recover_t   sbp_overflow_recover_add(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b);
sbp_recover_t   sbp_overflow_recover_sub(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b);

/* 3. Layer 1: Polar, Gray, Rebase & Complex Cylinders (N01-N08, P00C-P00M, P01) */
uint64_t    sbp_gray_encode(uint64_t x);
uint64_t    sbp_gray_decode(uint64_t g);
uint64_t    sbp_gray_line_add(uint64_t M, uint64_t ga, uint64_t gb);
uint64_t    sbp_gray_line_sub(uint64_t M, uint64_t ga, uint64_t gb);
uint64_t    sbp_klein_mirror(const sbp_format_t *fmt, uint64_t w, bool flip_sign, bool flip_unit);

uint64_t    sbp_polar_pack(uint8_t wr, uint8_t wt, uint64_t rho, uint64_t theta);
sbp_polar_t sbp_polar_unpack(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_polar_mul(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t    sbp_polar_div(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t    sbp_polar_add(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t    sbp_polar_sub(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t    sbp_polar_conj(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_polar_recip(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_polar_neg(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_polar_rot90(uint8_t wr, uint8_t wt, uint64_t w);

/* N07 / P00J 0-carry single-word bitwise complex symmetry group (Z2)^3 */
uint64_t    sbp_cx_recip(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_cx_conj(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_cx_rad(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_cx_neg(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_cx_imag(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t    sbp_cx_rot90(uint8_t wr, uint8_t wt, uint64_t w);

uint64_t    sbp_convert_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w);
uint64_t    sbp_convert_offset_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w);
double      sbp_log10(const sbp_format_t *fmt, uint64_t w, double ln_base);
double      sbp_linear_offset(const sbp_format_t *fmt, uint64_t w, double ln_base);
double      sbp_to_double(const sbp_format_t *fmt, uint64_t w, double ln_base);
uint64_t    sbp_from_double(const sbp_format_t *fmt, double x, double ln_base);
float       sbp_to_float(const sbp_format_t *fmt, uint64_t w, double ln_base);
uint64_t    sbp_from_float(const sbp_format_t *fmt, float x, double ln_base);
uint64_t    sbp_rcyl_pack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t rho, uint64_t theta, uint64_t beta);
sbp_rcyl_t  sbp_rcyl_unpack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t q);
uint8_t     sbp_sentinel2_neg(uint8_t s);

/* 4. Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (N09-N26, P02) */
sbp_polar_t   sbp_decay_osc_step(sbp_i128 m_rho, sbp_u128 n_rho, sbp_u128 n_theta, uint64_t rho, uint64_t theta, uint64_t d_rho, uint64_t d_theta);
sbp_i128      sbp_gauss_radial_defect(sbp_i128 M, sbp_i128 x);
int64_t       sbp_zpow_mod(int64_t a, uint64_t k, int64_t p);
int8_t        sbp_qleg(int64_t p, int64_t n);
sbp_kuttaka_t sbp_kuttaka_gcd(int64_t a, int64_t b);
int64_t       sbp_divisor_conv_qleg(int64_t p, int64_t n);
int64_t       sbp_von_mangoldt_base(int64_t n);
int64_t       sbp_radical(int64_t n);
sbp_i128      sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d);
bool          sbp_mod_inverse(int64_t a, int64_t m, int64_t *out);
sbp_i128      sbp_affine_cocycle(sbp_i128 M, sbp_i128 shift, sbp_i128 p);
sbp_i128      sbp_eisenstein_norm(int64_t a, int64_t b);
void          sbp_fwht_inplace(int64_t *a, size_t n);
sbp_i128      sbp_idele_norm_offset(sbp_i128 M, const int64_t *vals, size_t len);

/* 5. Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (N27-N33, P03e) */
sbp_i128       sbp_rebase_integral(sbp_i128 p0, const int64_t *drives, size_t len);
sbp_hyp_pair_t sbp_hyperbolic_pair(sbp_i128 M, sbp_i128 p);
sbp_i128       sbp_elliptic_discriminant(int64_t a, int64_t b);
sbp_frob_t     sbp_shtuka_frob_char(int64_t p, int64_t a, int64_t b, int64_t c, int64_t d);
sbp_i128       sbp_dual_reading_step(sbp_i128 M, sbp_i128 state, sbp_i128 target, sbp_i128 *residual_out);
sbp_tensor2_t  sbp_tensor2x2_invariants(int64_t g11, int64_t g12, int64_t g22);
sbp_i128       sbp_halfspace_defect(const int64_t *coeffs, const int64_t *x, size_t dim, int64_t rhs);
bool           sbp_polyhedron_ok(const int64_t *coeffs_flat, const int64_t *rhs, size_t num_hs, size_t dim, const int64_t *x);

/* 6. Pure-SBP N01-N33 1D Lines (ZERO IEEE floats, base-independent) */
#include "sbp_lines.h"

#ifdef __cplusplus
}
#endif

#endif /* SBP_H */
