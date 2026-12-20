/*
 * SBP 4-to-64-bit Number System SDK (C11)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Base-agnostic & format-agnostic pure unit-offset arithmetic across all 33 N-series axes (N01-N33)
 * and cylinder layers (P00-P03e), derived from the Rocq/Coq 9.1.1 formal proof engine.
 *
 * Zero external dependencies. Uses uint64_t words and __int128 intermediates for exact 64-bit ops.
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

typedef __int128 sbp_i128;
typedef unsigned __int128 sbp_u128;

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
    int64_t scale_num;
    int64_t scale_den;
    double ln_base;
} sbp_base_t;

#define SBP_BASE_E     ((sbp_base_t){ "e",     1,       1,       1.0 })
#define SBP_BASE_2     ((sbp_base_t){ "2",     693147,  1000000, 0.6931471805599453 })
#define SBP_BASE_10    ((sbp_base_t){ "10",    2302585, 1000000, 2.302585092994046 })
#define SBP_BASE_PI    ((sbp_base_t){ "pi",    1144730, 1000000, 1.1447298858494002 })
#define SBP_BASE_PHI       ((sbp_base_t){ "phi",       481212,   1000000, 0.48121182505960347 })
#define SBP_BASE_SQRT2     ((sbp_base_t){ "sqrt2",     346574,   1000000, 0.34657359027997264 })
#define SBP_BASE_AVOGADRO  ((sbp_base_t){ "avogadro",  54754791, 1000000, 54.754791093593524 })
#define SBP_BASE_INV_ALPHA ((sbp_base_t){ "inv_alpha", 4920244,  1000000, 4.920243647022479 })
#define SBP_BASE_ALPHA     ((sbp_base_t){ "alpha",    -4920244,  1000000, -4.920243647022479 })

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

typedef struct { uint64_t rho; uint64_t theta; } sbp_polar_t;
typedef struct { uint64_t rho; uint64_t theta; uint64_t beta; } sbp_rcyl_t;
typedef struct { int64_t gcd; int64_t x; int64_t y; } sbp_kuttaka_t;
typedef struct { int64_t trace; int64_t det; } sbp_frob_t;
typedef struct { int64_t trace; int64_t det; int64_t trace_free_diag_diff; int64_t off_diag; } sbp_tensor2_t;

/* 1. Format & Word Structure (P74, P00, P00A) */
sbp_format_t sbp_make_format(sbp_preset_t preset, sbp_base_t base);
uint64_t     sbp_pack_word(const sbp_format_t *fmt, uint64_t idx, uint64_t lin);
uint64_t     sbp_word_idx(const sbp_format_t *fmt, uint64_t w);
uint64_t     sbp_word_lin(const sbp_format_t *fmt, uint64_t w);
sbp_class_t  sbp_classify(const sbp_format_t *fmt, uint64_t w);
bool         sbp_is_sentinel(const sbp_format_t *fmt, uint64_t w);
bool         sbp_sign_by_position(const sbp_format_t *fmt, uint64_t w);
uint64_t     sbp_neg(const sbp_format_t *fmt, uint64_t w);

/* 2. Core Unit-Offset Primitives (P00E & P00F) */
sbp_i128 sbp_line_add(sbp_i128 M, sbp_i128 p, sbp_i128 q);
sbp_i128 sbp_line_sub(sbp_i128 M, sbp_i128 p, sbp_i128 q);
sbp_i128 sbp_line_reflect(sbp_i128 M, sbp_i128 p);
sbp_i128 sbp_line_scale(sbp_i128 M, uint64_t n, sbp_i128 p);
sbp_i128 sbp_line_integrate(sbp_i128 p, sbp_i128 k);
sbp_i128 sbp_line_sum(const int64_t *ds, size_t len);
uint64_t sbp_mod_euc(sbp_i128 a, sbp_u128 N);
uint64_t sbp_line_add_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q);
uint64_t sbp_line_sub_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p, sbp_i128 q);
uint64_t sbp_line_reflect_mod(sbp_i128 M, sbp_u128 N, sbp_i128 p);

/* Format-level unit-offset geometric ops (mirror = one) & log-format offset sum/diff (mirror = msb) */
/* Width-tiered kernels for the two mirror reads (unit mirror = 1.0, sign mirror = MSB).
 *   width < 32      : uint32_t arithmetic
 *   width 32 or 48  : uint64_t arithmetic
 *   width 64        : 128-bit intermediates (sbp_line_*_mod)
 * The reduction mod 2^width is a mask, so the narrow tiers are plain add/sub/and and
 * auto-vectorise. Results are identical to the 128-bit sbp_line_*_mod path. */
static inline uint32_t sbp32_line_add(uint32_t M, uint32_t mask, uint32_t p, uint32_t q) { return (p + q - M) & mask; }
static inline uint32_t sbp32_line_sub(uint32_t M, uint32_t mask, uint32_t p, uint32_t q) { return (p - q + M) & mask; }
static inline uint32_t sbp32_line_reflect(uint32_t M, uint32_t mask, uint32_t p)         { return (2u * M - p) & mask; }
static inline uint64_t sbp64_line_add(uint64_t M, uint64_t mask, uint64_t p, uint64_t q) { return (p + q - M) & mask; }
static inline uint64_t sbp64_line_sub(uint64_t M, uint64_t mask, uint64_t p, uint64_t q) { return (p - q + M) & mask; }
static inline uint64_t sbp64_line_reflect(uint64_t M, uint64_t mask, uint64_t p)         { return (2ULL * M - p) & mask; }

/* Tier dispatch on a field width in bits (1..64); used by the word, polar and cylinder ops. */
static inline uint64_t sbp_wline_add(uint8_t bits, uint64_t M, uint64_t a, uint64_t b) {
    if (bits < 32) return sbp32_line_add((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a, (uint32_t)b);
    if (bits < 64) return sbp64_line_add(M, (1ULL << bits) - 1ULL, a, b);
    return sbp_line_add_mod((sbp_i128)M, ((sbp_u128)1) << 64, (sbp_i128)a, (sbp_i128)b);
}
static inline uint64_t sbp_wline_sub(uint8_t bits, uint64_t M, uint64_t a, uint64_t b) {
    if (bits < 32) return sbp32_line_sub((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a, (uint32_t)b);
    if (bits < 64) return sbp64_line_sub(M, (1ULL << bits) - 1ULL, a, b);
    return sbp_line_sub_mod((sbp_i128)M, ((sbp_u128)1) << 64, (sbp_i128)a, (sbp_i128)b);
}
static inline uint64_t sbp_wline_reflect(uint8_t bits, uint64_t M, uint64_t a) {
    if (bits < 32) return sbp32_line_reflect((uint32_t)M, (uint32_t)((1u << bits) - 1u), (uint32_t)a);
    if (bits < 64) return sbp64_line_reflect(M, (1ULL << bits) - 1ULL, a);
    return sbp_line_reflect_mod((sbp_i128)M, ((sbp_u128)1) << 64, (sbp_i128)a);
}
static inline uint64_t sbp_mirror_add(const sbp_format_t *fmt, uint64_t M, uint64_t a, uint64_t b) { return sbp_wline_add(fmt->width, M, a, b); }
static inline uint64_t sbp_mirror_sub(const sbp_format_t *fmt, uint64_t M, uint64_t a, uint64_t b) { return sbp_wline_sub(fmt->width, M, a, b); }
static inline uint64_t sbp_mirror_reflect(const sbp_format_t *fmt, uint64_t M, uint64_t a)         { return sbp_wline_reflect(fmt->width, M, a); }

static inline uint64_t sbp_unit_mul(const sbp_format_t *fmt, uint64_t a, uint64_t b)       { return sbp_mirror_add(fmt, fmt->one, a, b); }
static inline uint64_t sbp_unit_div(const sbp_format_t *fmt, uint64_t a, uint64_t b)       { return sbp_mirror_sub(fmt, fmt->one, a, b); }
static inline uint64_t sbp_unit_recip(const sbp_format_t *fmt, uint64_t a)                 { return sbp_mirror_reflect(fmt, fmt->one, a); }
static inline uint64_t sbp_log_offset_add(const sbp_format_t *fmt, uint64_t a, uint64_t b) { return sbp_mirror_add(fmt, fmt->msb, a, b); }
static inline uint64_t sbp_log_offset_sub(const sbp_format_t *fmt, uint64_t a, uint64_t b) { return sbp_mirror_sub(fmt, fmt->msb, a, b); }
static inline uint64_t sbp_log_offset_neg(const sbp_format_t *fmt, uint64_t a)             { return sbp_mirror_reflect(fmt, fmt->msb, a); }

/* Array forms. uint32_t words for width < 32 (SBP4/6/8/16), uint64_t words for width 32/48.
 * M is fmt->one for multiply/divide and fmt->msb for offset add/subtract. */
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

sbp_i128 sbp_rebase_word(sbp_i128 M, sbp_i128 p, sbp_base_t from_base, sbp_base_t to_base);

typedef struct {
    uint64_t word;
    sbp_base_t base;
    uint64_t scale_factor;
    bool rebased;
} sbp_recover_t;

sbp_recover_t sbp_overflow_recover_add(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b);
sbp_recover_t sbp_overflow_recover_sub(const sbp_format_t *fmt, sbp_i128 M, uint64_t a, uint64_t b);

/* 3. Layer 1: Polar, Gray, Rebase & Complex Cylinders (N01-N08, P00C-P00M, P01) */
uint64_t   sbp_gray_encode(uint64_t x);
uint64_t   sbp_gray_decode(uint64_t g);
uint64_t   sbp_gray_line_add(uint64_t M, uint64_t ga, uint64_t gb);
uint64_t   sbp_gray_line_sub(uint64_t M, uint64_t ga, uint64_t gb);
uint64_t   sbp_klein_mirror(const sbp_format_t *fmt, uint64_t w, bool flip_sign, bool flip_unit);
uint64_t   sbp_polar_pack(uint8_t wr, uint8_t wt, uint64_t rho, uint64_t theta);
sbp_polar_t sbp_polar_unpack(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t   sbp_polar_mul(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t   sbp_polar_div(uint8_t wr, uint8_t wt, uint64_t w1, uint64_t w2);
uint64_t   sbp_polar_conj(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t   sbp_polar_recip(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t   sbp_polar_neg(uint8_t wr, uint8_t wt, uint64_t w);
uint64_t   sbp_convert_format(const sbp_format_t *from_fmt, const sbp_format_t *to_fmt, uint64_t w);
double     sbp_to_double(const sbp_format_t *fmt, uint64_t w, double ln_base);
uint64_t   sbp_from_double(const sbp_format_t *fmt, double x, double ln_base);
float      sbp_to_float(const sbp_format_t *fmt, uint64_t w, double ln_base);
uint64_t   sbp_from_float(const sbp_format_t *fmt, float x, double ln_base);
uint64_t   sbp_rcyl_pack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t rho, uint64_t theta, uint64_t beta);
sbp_rcyl_t sbp_rcyl_unpack(uint8_t wr, uint8_t wt, uint8_t wb, uint64_t q);
uint8_t    sbp_sentinel2_neg(uint8_t s);

/* 4. Layer 2: Analytic, Arithmetic & Kuttaka Master Cylinder (N09-N26, P02) */
sbp_polar_t   sbp_decay_osc_step(sbp_i128 m_rho, sbp_u128 n_rho, sbp_u128 n_theta, uint64_t rho, uint64_t theta, uint64_t d_rho, uint64_t d_theta);
sbp_i128      sbp_gauss_radial_defect(sbp_i128 M, sbp_i128 x);
int64_t       sbp_zpow_mod(int64_t a, uint64_t k, int64_t p);
int8_t        sbp_qleg(int64_t p, int64_t n);
sbp_kuttaka_t sbp_kuttaka_gcd(int64_t a, int64_t b);
int64_t       sbp_divisor_conv_qleg(int64_t p, int64_t n);
int64_t       sbp_von_mangoldt_base(int64_t n);
int64_t       sbp_radical(int64_t n);
int64_t       sbp_lattice_covolume2(int64_t a, int64_t b, int64_t c, int64_t d);
bool          sbp_mod_inverse(int64_t a, int64_t m, int64_t *out);
sbp_i128      sbp_affine_cocycle(sbp_i128 M, sbp_i128 shift, sbp_i128 p);
int64_t       sbp_eisenstein_norm(int64_t a, int64_t b);
void          sbp_fwht_inplace(int64_t *a, size_t n);
sbp_i128      sbp_idele_norm_offset(sbp_i128 M, const int64_t *vals, size_t len);

/* 5. Layer 3: Geometry, Solvers, Tensor & Polyhedron Cylinders (N27-N33, P03e) */
sbp_i128      sbp_rebase_integral(sbp_i128 p0, const int64_t *drives, size_t len);
int64_t       sbp_elliptic_discriminant(int64_t a, int64_t b);
sbp_frob_t    sbp_shtuka_frob_char(int64_t p, int64_t a, int64_t b, int64_t c, int64_t d);
sbp_i128      sbp_dual_reading_step(sbp_i128 M, sbp_i128 state, sbp_i128 target, sbp_i128 *residual_out);
sbp_tensor2_t sbp_tensor2x2_invariants(int64_t g11, int64_t g12, int64_t g22);
int64_t       sbp_halfspace_defect(const int64_t *coeffs, const int64_t *x, size_t dim, int64_t rhs);

#ifdef __cplusplus
}
#endif

#endif /* SBP_H */
