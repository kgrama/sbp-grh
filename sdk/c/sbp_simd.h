/*
 * SBP Pure-Integer SIMD Vectorized Kernels (sbp_simd.h)
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * ZERO floating-point types, ZERO math library, ZERO lookup tables inside SBP boundary.
 * Exact Coq P00F.vadd (virtual sign-mirror adder) and unit-mirror displacement ops
 * vectorized across AVX2 (256-bit), SSE2 (128-bit), and portable C11 scalar fallback.
 *
 * Override ISA selection for testing/builds via:
 *   -DSBP_SIMD_SSE2_ONLY    force 128-bit SSE2 path
 *   -DSBP_SIMD_SCALAR_ONLY  force portable scalar C11 path
 */
#ifndef SBP_SIMD_H
#define SBP_SIMD_H

#include "sbp.h"

#if defined(__AVX2__) && !defined(SBP_SIMD_SCALAR_ONLY) && !defined(SBP_SIMD_SSE2_ONLY)
  #include <immintrin.h>
  #define SBP_SIMD_AVX2 1
  #define SBP_SIMD_ISA_NAME "AVX2"
#elif defined(__SSE2__) && !defined(SBP_SIMD_SCALAR_ONLY)
  #include <emmintrin.h>
  #define SBP_SIMD_SSE2 1
  #define SBP_SIMD_ISA_NAME "SSE2"
#else
  #define SBP_SIMD_SCALAR 1
  #define SBP_SIMD_ISA_NAME "SCALAR"
#endif

#if defined(__GNUC__) || defined(__clang__)
  #define SBP_UNLIKELY(x) __builtin_expect(!!(x), 0)
#else
  #define SBP_UNLIKELY(x) (x)
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* Portable Scalar Tail / Fixup Helpers (pure integer, zero floats)          */
/* ========================================================================= */

static inline sbp_format_t sbp_simd_fmt_(sbp_preset_t p, bool inv_base) {
    return sbp_make_format(p, inv_base ? SBP_BASE_ALPHA : SBP_BASE_E);
}

#define SBP_DEFINE_SCALAR_OPS_(W, T, PRESET) \
static inline void sbp##W##_neg_scalar_(const T *a, T *out, size_t n) { \
    const T all1 = (T)~(T)0; \
    for (size_t i = 0; i < n; ++i) { T x = a[i]; out[i] = (x == (T)0 || x == all1) ? x : (T)(x ^ all1); } \
} \
static inline void sbp##W##_vadd_sat_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, size_t n) { \
    for (size_t i = 0; i < n; ++i) out[i] = (T)sbp_log_offset_add_sat(f, a[i], b[i]); \
} \
static inline void sbp##W##_vsub_sat_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, size_t n) { \
    for (size_t i = 0; i < n; ++i) out[i] = (T)sbp_log_offset_sub_sat(f, a[i], b[i]); \
} \
static inline void sbp##W##_vadd_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, T *sf, size_t n) { \
    for (size_t i = 0; i < n; ++i) { sbp_op_result_t r = sbp_log_offset_add(f, a[i], b[i]); out[i] = (T)r.word; sf[i] = (T)r.scale_factor; } \
} \
static inline void sbp##W##_vsub_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, T *sf, size_t n) { \
    for (size_t i = 0; i < n; ++i) { sbp_op_result_t r = sbp_log_offset_sub(f, a[i], b[i]); out[i] = (T)r.word; sf[i] = (T)r.scale_factor; } \
} \
static inline void sbp##W##_unit_mul_sat_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, size_t n) { \
    for (size_t i = 0; i < n; ++i) out[i] = (T)sbp_unit_mul_sat(f, a[i], b[i]); \
} \
static inline void sbp##W##_unit_div_sat_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, size_t n) { \
    for (size_t i = 0; i < n; ++i) out[i] = (T)sbp_unit_div_sat(f, a[i], b[i]); \
} \
static inline void sbp##W##_unit_mul_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, T *sf, size_t n) { \
    for (size_t i = 0; i < n; ++i) { sbp_op_result_t r = sbp_unit_mul(f, a[i], b[i]); out[i] = (T)r.word; sf[i] = (T)r.scale_factor; } \
} \
static inline void sbp##W##_unit_div_scalar_(const sbp_format_t *f, const T *a, const T *b, T *out, T *sf, size_t n) { \
    for (size_t i = 0; i < n; ++i) { sbp_op_result_t r = sbp_unit_div(f, a[i], b[i]); out[i] = (T)r.word; sf[i] = (T)r.scale_factor; } \
}

SBP_DEFINE_SCALAR_OPS_(8,  uint8_t,  SBP_8)
SBP_DEFINE_SCALAR_OPS_(16, uint16_t, SBP_16)
SBP_DEFINE_SCALAR_OPS_(32, uint32_t, SBP_32)
SBP_DEFINE_SCALAR_OPS_(64, uint64_t, SBP_64)

/* ========================================================================= */
/* ISA Vector Primitives & Macro Kernel Generators                           */
/* ========================================================================= */

#if defined(SBP_SIMD_AVX2) || defined(SBP_SIMD_SSE2)

#if defined(SBP_SIMD_AVX2)
  typedef __m256i sbp_vec_t;
  #define SBP_VEC_BYTES 32
  #define SBP_LOAD(p) _mm256_loadu_si256((const __m256i *)(p))
  #define SBP_STORE(p, v) _mm256_storeu_si256((__m256i *)(p), (v))
  #define SBP_ZERO() _mm256_setzero_si256()
  #define SBP_AND(a, b) _mm256_and_si256((a), (b))
  #define SBP_ANDNOT(a, b) _mm256_andnot_si256((a), (b))
  #define SBP_OR(a, b) _mm256_or_si256((a), (b))
  #define SBP_XOR(a, b) _mm256_xor_si256((a), (b))
  #define SBP_TESTZ(a) _mm256_testz_si256((a), (a))
  #define SBP_SET1_8(x) _mm256_set1_epi8((char)(x))
  #define SBP_SET1_16(x) _mm256_set1_epi16((short)(x))
  #define SBP_SET1_32(x) _mm256_set1_epi32((int)(x))
  #define SBP_SET1_64(x) _mm256_set1_epi64x((long long)(x))
  #define SBP_ADD_8(a, b) _mm256_add_epi8((a), (b))
  #define SBP_SUB_8(a, b) _mm256_sub_epi8((a), (b))
  #define SBP_CMPEQ_8(a, b) _mm256_cmpeq_epi8((a), (b))
  #define SBP_CMPGT_8(a, b) _mm256_cmpgt_epi8((a), (b))
  #define SBP_ADD_16(a, b) _mm256_add_epi16((a), (b))
  #define SBP_SUB_16(a, b) _mm256_sub_epi16((a), (b))
  #define SBP_CMPEQ_16(a, b) _mm256_cmpeq_epi16((a), (b))
  #define SBP_CMPGT_16(a, b) _mm256_cmpgt_epi16((a), (b))
  #define SBP_ADD_32(a, b) _mm256_add_epi32((a), (b))
  #define SBP_SUB_32(a, b) _mm256_sub_epi32((a), (b))
  #define SBP_CMPEQ_32(a, b) _mm256_cmpeq_epi32((a), (b))
  #define SBP_CMPGT_32(a, b) _mm256_cmpgt_epi32((a), (b))
  #define SBP_ADD_64(a, b) _mm256_add_epi64((a), (b))
  #define SBP_SUB_64(a, b) _mm256_sub_epi64((a), (b))
  #define SBP_CMPEQ_64(a, b) _mm256_cmpeq_epi64((a), (b))
  #define SBP_CMPGT_64(a, b) _mm256_cmpgt_epi64((a), (b))
  #define SBP_SRLI_32(a, k) _mm256_srli_epi32((a), (k))
#else
  typedef __m128i sbp_vec_t;
  #define SBP_VEC_BYTES 16
  #define SBP_LOAD(p) _mm_loadu_si128((const __m128i *)(p))
  #define SBP_STORE(p, v) _mm_storeu_si128((__m128i *)(p), (v))
  #define SBP_ZERO() _mm_setzero_si128()
  #define SBP_AND(a, b) _mm_and_si128((a), (b))
  #define SBP_ANDNOT(a, b) _mm_andnot_si128((a), (b))
  #define SBP_OR(a, b) _mm_or_si128((a), (b))
  #define SBP_XOR(a, b) _mm_xor_si128((a), (b))
  #define SBP_TESTZ(a) (_mm_movemask_epi8(a) == 0)
  #define SBP_SET1_8(x) _mm_set1_epi8((char)(x))
  #define SBP_SET1_16(x) _mm_set1_epi16((short)(x))
  #define SBP_SET1_32(x) _mm_set1_epi32((int)(x))
  #define SBP_SET1_64(x) _mm_set1_epi64x((long long)(x))
  #define SBP_ADD_8(a, b) _mm_add_epi8((a), (b))
  #define SBP_SUB_8(a, b) _mm_sub_epi8((a), (b))
  #define SBP_CMPEQ_8(a, b) _mm_cmpeq_epi8((a), (b))
  #define SBP_CMPGT_8(a, b) _mm_cmpgt_epi8((a), (b))
  #define SBP_ADD_16(a, b) _mm_add_epi16((a), (b))
  #define SBP_SUB_16(a, b) _mm_sub_epi16((a), (b))
  #define SBP_CMPEQ_16(a, b) _mm_cmpeq_epi16((a), (b))
  #define SBP_CMPGT_16(a, b) _mm_cmpgt_epi16((a), (b))
  #define SBP_ADD_32(a, b) _mm_add_epi32((a), (b))
  #define SBP_SUB_32(a, b) _mm_sub_epi32((a), (b))
  #define SBP_CMPEQ_32(a, b) _mm_cmpeq_epi32((a), (b))
  #define SBP_CMPGT_32(a, b) _mm_cmpgt_epi32((a), (b))
  #define SBP_SRLI_32(a, k) _mm_srli_epi32((a), (k))
#endif

#define SBP_BLEND(a, b, m) SBP_OR(SBP_AND((m), (b)), SBP_ANDNOT((m), (a)))

/*
 * Generate branchless SIMD kernels for width W (8, 16, 32, or 64 on AVX2).
 *   sent(x)  := ((x - 2) ^ msb) > ((msb - 1) - 4)  (signed compare)
 *   vadd(a,b):= sum_s - (diff_sign == carry)        (exact Coq P00F.vadd)
 *   geo(a,b) := (one + (pos_a - one +/- (pos_b - one))) ^ res_neg
 */
#define SBP_DEFINE_SIMD_WIDTH_(W, T, PRESET, MSB_U, ONE_U, QTR_U, ALL1_U) \
static inline void sbp##W##_neg_n(const T *SBP_RESTRICT a, T *SBP_RESTRICT out, size_t n) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t z = SBP_ZERO(), all1 = SBP_SET1_##W(ALL1_U); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i); \
        sbp_vec_t keep = SBP_OR(SBP_CMPEQ_##W(va, z), SBP_CMPEQ_##W(va, all1)); \
        SBP_STORE(out + i, SBP_XOR(va, SBP_ANDNOT(keep, all1))); \
    } \
    if (i < n) sbp##W##_neg_scalar_(a + i, out + i, n - i); \
} \
static inline sbp_vec_t sbp##W##_sent_mask_(sbp_vec_t v) { \
    const sbp_vec_t two = SBP_SET1_##W(2), msb = SBP_SET1_##W(MSB_U); \
    const sbp_vec_t thr = SBP_SET1_##W((MSB_U) - 5); \
    return SBP_CMPGT_##W(SBP_XOR(SBP_SUB_##W(v, two), msb), thr); \
} \
static inline sbp_vec_t sbp##W##_vadd_core_vec_(sbp_vec_t va, sbp_vec_t vb, sbp_vec_t *ovf_out) { \
    const sbp_vec_t z = SBP_ZERO(), all1 = SBP_SET1_##W(ALL1_U), msb = SBP_SET1_##W(MSB_U); \
    sbp_vec_t sum = SBP_ADD_##W(va, vb); \
    sbp_vec_t sum_s = SBP_XOR(sum, msb); \
    sbp_vec_t carry = SBP_CMPGT_##W(SBP_XOR(va, msb), sum_s); \
    sbp_vec_t diff_sign = SBP_CMPGT_##W(z, SBP_XOR(va, vb)); \
    sbp_vec_t cin_mask = SBP_CMPEQ_##W(diff_sign, carry); \
    sbp_vec_t w = SBP_SUB_##W(sum_s, cin_mask); \
    sbp_vec_t is_cancel = SBP_ANDNOT(carry, SBP_CMPEQ_##W(sum, all1)); \
    w = SBP_ANDNOT(is_cancel, w); \
    sbp_vec_t sign_flip = SBP_CMPGT_##W(z, SBP_XOR(w, va)); \
    *ovf_out = SBP_ANDNOT(diff_sign, SBP_OR(sign_flip, sbp##W##_sent_mask_(w))); \
    return w; \
} \
static inline void sbp##W##_vadd_sat_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, size_t n) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t z = SBP_ZERO(), one_v = SBP_SET1_##W(1), pinf = SBP_SET1_##W((ALL1_U) - 1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t ovf, w = sbp##W##_vadd_core_vec_(va, vb, &ovf); \
        sbp_vec_t sat = SBP_BLEND(one_v, pinf, SBP_CMPGT_##W(z, va)); \
        SBP_STORE(out + i, SBP_BLEND(w, sat, ovf)); \
        if (SBP_UNLIKELY(!SBP_TESTZ(SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb))))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
            sbp##W##_vadd_sat_scalar_(&f, a + i, b + i, out + i, lanes); \
        } \
    } \
    if (i < n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vadd_sat_scalar_(&f, a + i, b + i, out + i, n - i); } \
} \
static inline void sbp##W##_vsub_sat_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, size_t n) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t z = SBP_ZERO(), all1 = SBP_SET1_##W(ALL1_U), one_v = SBP_SET1_##W(1), pinf = SBP_SET1_##W((ALL1_U) - 1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t ovf, w = sbp##W##_vadd_core_vec_(va, SBP_XOR(vb, all1), &ovf); \
        sbp_vec_t sat = SBP_BLEND(one_v, pinf, SBP_CMPGT_##W(z, va)); \
        SBP_STORE(out + i, SBP_BLEND(w, sat, ovf)); \
        if (SBP_UNLIKELY(!SBP_TESTZ(SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb))))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
            sbp##W##_vsub_sat_scalar_(&f, a + i, b + i, out + i, lanes); \
        } \
    } \
    if (i < n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vsub_sat_scalar_(&f, a + i, b + i, out + i, n - i); } \
} \
static inline void sbp##W##_vadd_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, T *SBP_RESTRICT sf_out, size_t n) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t one_v = SBP_SET1_##W(1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t ovf, w = sbp##W##_vadd_core_vec_(va, vb, &ovf); \
        SBP_STORE(out + i, w); SBP_STORE(sf_out + i, one_v); \
        if (SBP_UNLIKELY(!SBP_TESTZ(SBP_OR(ovf, SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb)))))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
            sbp##W##_vadd_scalar_(&f, a + i, b + i, out + i, sf_out + i, lanes); \
        } \
    } \
    if (i < n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vadd_scalar_(&f, a + i, b + i, out + i, sf_out + i, n - i); } \
} \
static inline void sbp##W##_vsub_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, T *SBP_RESTRICT sf_out, size_t n) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t all1 = SBP_SET1_##W(ALL1_U), one_v = SBP_SET1_##W(1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t ovf, w = sbp##W##_vadd_core_vec_(va, SBP_XOR(vb, all1), &ovf); \
        SBP_STORE(out + i, w); SBP_STORE(sf_out + i, one_v); \
        if (SBP_UNLIKELY(!SBP_TESTZ(SBP_OR(ovf, SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb)))))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
            sbp##W##_vsub_scalar_(&f, a + i, b + i, out + i, sf_out + i, lanes); \
        } \
    } \
    if (i < n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vsub_scalar_(&f, a + i, b + i, out + i, sf_out + i, n - i); } \
} \
static inline sbp_vec_t sbp##W##_geo_vec_(sbp_vec_t va, sbp_vec_t vb, bool is_div, sbp_vec_t *res_neg_out, sbp_vec_t *under_out, sbp_vec_t *over_out) { \
    const sbp_vec_t z = SBP_ZERO(), all1 = SBP_SET1_##W(ALL1_U), one = SBP_SET1_##W(ONE_U); \
    const sbp_vec_t min_d = SBP_SET1_##W(0 - (QTR_U)), max_d = SBP_SET1_##W((QTR_U) - 3); \
    sbp_vec_t pos_a_m = SBP_CMPGT_##W(z, va), pos_b_m = SBP_CMPGT_##W(z, vb); \
    sbp_vec_t pos_a = SBP_XOR(va, SBP_ANDNOT(pos_a_m, all1)); \
    sbp_vec_t pos_b = SBP_XOR(vb, SBP_ANDNOT(pos_b_m, all1)); \
    sbp_vec_t res_neg = SBP_XOR(pos_a_m, pos_b_m); \
    sbp_vec_t da = SBP_SUB_##W(pos_a, one), db = SBP_SUB_##W(pos_b, one); \
    sbp_vec_t disp = is_div ? SBP_SUB_##W(da, db) : SBP_ADD_##W(da, db); \
    *res_neg_out = res_neg; \
    *under_out = SBP_CMPGT_##W(min_d, disp); \
    *over_out  = SBP_CMPGT_##W(disp, max_d); \
    return SBP_XOR(SBP_ADD_##W(one, disp), res_neg); \
} \
static inline void sbp##W##_unit_geo_sat_n_(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, size_t n, bool is_div, bool inv_base) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t z = SBP_ZERO(), pinf = SBP_SET1_##W((ALL1_U) - 1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t rn, under, over; \
        sbp_vec_t w = sbp##W##_geo_vec_(va, vb, is_div, &rn, &under, &over); \
        sbp_vec_t inf_s = SBP_XOR(pinf, rn); \
        sbp_vec_t u_val = inv_base ? inf_s : z; \
        sbp_vec_t o_val = inv_base ? z : inf_s; \
        w = SBP_BLEND(w, u_val, under); \
        w = SBP_BLEND(w, o_val, over); \
        SBP_STORE(out + i, w); \
        if (SBP_UNLIKELY(!SBP_TESTZ(SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb))))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, inv_base); \
            if (is_div) sbp##W##_unit_div_sat_scalar_(&f, a + i, b + i, out + i, lanes); \
            else        sbp##W##_unit_mul_sat_scalar_(&f, a + i, b + i, out + i, lanes); \
        } \
    } \
    if (i < n) { \
        sbp_format_t f = sbp_simd_fmt_(PRESET, inv_base); \
        if (is_div) sbp##W##_unit_div_sat_scalar_(&f, a + i, b + i, out + i, n - i); \
        else        sbp##W##_unit_mul_sat_scalar_(&f, a + i, b + i, out + i, n - i); \
    } \
} \
static inline void sbp##W##_unit_mul_sat_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, size_t n, bool inv_base) { \
    sbp##W##_unit_geo_sat_n_(a, b, out, n, false, inv_base); \
} \
static inline void sbp##W##_unit_div_sat_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, size_t n, bool inv_base) { \
    sbp##W##_unit_geo_sat_n_(a, b, out, n, true, inv_base); \
} \
static inline void sbp##W##_unit_geo_n_(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, T *SBP_RESTRICT sf_out, size_t n, bool is_div) { \
    const size_t lanes = SBP_VEC_BYTES / sizeof(T); \
    const sbp_vec_t one_v = SBP_SET1_##W(1); \
    size_t i = 0; \
    for (; i + lanes <= n; i += lanes) { \
        sbp_vec_t va = SBP_LOAD(a + i), vb = SBP_LOAD(b + i); \
        sbp_vec_t rn, under, over; \
        sbp_vec_t w = sbp##W##_geo_vec_(va, vb, is_div, &rn, &under, &over); \
        SBP_STORE(out + i, w); SBP_STORE(sf_out + i, one_v); \
        sbp_vec_t bad = SBP_OR(SBP_OR(under, over), SBP_OR(sbp##W##_sent_mask_(va), sbp##W##_sent_mask_(vb))); \
        if (SBP_UNLIKELY(!SBP_TESTZ(bad))) { \
            sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
            if (is_div) sbp##W##_unit_div_scalar_(&f, a + i, b + i, out + i, sf_out + i, lanes); \
            else        sbp##W##_unit_mul_scalar_(&f, a + i, b + i, out + i, sf_out + i, lanes); \
        } \
    } \
    if (i < n) { \
        sbp_format_t f = sbp_simd_fmt_(PRESET, false); \
        if (is_div) sbp##W##_unit_div_scalar_(&f, a + i, b + i, out + i, sf_out + i, n - i); \
        else        sbp##W##_unit_mul_scalar_(&f, a + i, b + i, out + i, sf_out + i, n - i); \
    } \
} \
static inline void sbp##W##_unit_mul_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, T *SBP_RESTRICT sf_out, size_t n) { \
    sbp##W##_unit_geo_n_(a, b, out, sf_out, n, false); \
} \
static inline void sbp##W##_unit_div_n(const T *SBP_RESTRICT a, const T *SBP_RESTRICT b, T *SBP_RESTRICT out, T *SBP_RESTRICT sf_out, size_t n) { \
    sbp##W##_unit_geo_n_(a, b, out, sf_out, n, true); \
}

SBP_DEFINE_SIMD_WIDTH_(8,  uint8_t,  SBP_8,  0x80u,       0xC0u,       0x40u,       0xFFu)
SBP_DEFINE_SIMD_WIDTH_(16, uint16_t, SBP_16, 0x8000u,     0xC000u,     0x4000u,     0xFFFFu)
SBP_DEFINE_SIMD_WIDTH_(32, uint32_t, SBP_32, 0x80000000u, 0xC0000000u, 0x40000000u, 0xFFFFFFFFu)

#if defined(SBP_SIMD_AVX2)
SBP_DEFINE_SIMD_WIDTH_(64, uint64_t, SBP_64,
    0x8000000000000000ULL, 0xC000000000000000ULL, 0x4000000000000000ULL, 0xFFFFFFFFFFFFFFFFULL)
#else
/* SSE2 lacks _mm_cmpgt_epi64; keep SBP64 portable on pure SSE2. */
static inline void sbp64_neg_n(const uint64_t *a, uint64_t *out, size_t n) { sbp64_neg_scalar_(a, out, n); }
static inline void sbp64_vadd_sat_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n) {
    sbp_format_t f = sbp_simd_fmt_(SBP_64, false); sbp64_vadd_sat_scalar_(&f, a, b, out, n);
}
static inline void sbp64_vsub_sat_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n) {
    sbp_format_t f = sbp_simd_fmt_(SBP_64, false); sbp64_vsub_sat_scalar_(&f, a, b, out, n);
}
static inline void sbp64_unit_mul_sat_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n, bool inv_base) {
    sbp_format_t f = sbp_simd_fmt_(SBP_64, inv_base); sbp64_unit_mul_sat_scalar_(&f, a, b, out, n);
}
static inline void sbp64_unit_div_sat_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n, bool inv_base) {
    sbp_format_t f = sbp_simd_fmt_(SBP_64, inv_base); sbp64_unit_div_sat_scalar_(&f, a, b, out, n);
}
#endif

static inline void sbp32_unit_recip_sat_n(const uint32_t *SBP_RESTRICT a, uint32_t *SBP_RESTRICT out, size_t n, bool inv_base) {
    const size_t lanes = SBP_VEC_BYTES / 4u;
    const sbp_vec_t one_v = SBP_SET1_32(0xC0000000u), z = SBP_ZERO(), pinf = SBP_SET1_32(0xFFFFFFFEu);
    size_t i = 0;
    for (; i + lanes <= n; i += lanes) {
        sbp_vec_t vb = SBP_LOAD(a + i), rn, under, over;
        sbp_vec_t w = sbp32_geo_vec_(one_v, vb, true, &rn, &under, &over);
        sbp_vec_t inf_s = SBP_XOR(pinf, rn);
        w = SBP_BLEND(w, inv_base ? inf_s : z, under);
        w = SBP_BLEND(w, inv_base ? z : inf_s, over);
        SBP_STORE(out + i, w);
        if (SBP_UNLIKELY(!SBP_TESTZ(sbp32_sent_mask_(vb)))) {
            sbp_format_t f = sbp_simd_fmt_(SBP_32, inv_base);
            for (size_t j = 0; j < lanes; ++j) out[i + j] = (uint32_t)sbp_unit_recip_sat(&f, a[i + j]);
        }
    }
    if (i < n) {
        sbp_format_t f = sbp_simd_fmt_(SBP_32, inv_base);
        for (; i < n; ++i) out[i] = (uint32_t)sbp_unit_recip_sat(&f, a[i]);
    }
}

/* Vectorized Polar32 (16:16 packed in uint32_t) & Polar64 (32:32 packed in uint64_t) */
static inline void sbp32_polar_mul_n(const uint32_t *SBP_RESTRICT a, const uint32_t *SBP_RESTRICT b, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u; const sbp_vec_t M = SBP_SET1_32(0x80000000u); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_SUB_16(SBP_ADD_16(SBP_LOAD(a + i), SBP_LOAD(b + i)), M));
    for (; i < n; ++i) out[i] = (uint32_t)sbp_polar_mul(16, 16, a[i], b[i]);
}
static inline void sbp32_polar_div_n(const uint32_t *SBP_RESTRICT a, const uint32_t *SBP_RESTRICT b, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u; const sbp_vec_t M = SBP_SET1_32(0x80000000u); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_ADD_16(SBP_SUB_16(SBP_LOAD(a + i), SBP_LOAD(b + i)), M));
    for (; i < n; ++i) out[i] = (uint32_t)sbp_polar_div(16, 16, a[i], b[i]);
}
static inline void sbp32_polar_recip_n(const uint32_t *SBP_RESTRICT a, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u; const sbp_vec_t z = SBP_ZERO(); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_SUB_16(z, SBP_LOAD(a + i)));
    for (; i < n; ++i) out[i] = (uint32_t)sbp_polar_recip(16, 16, a[i]);
}
static inline void sbp32_polar_rot90_n(const uint32_t *SBP_RESTRICT a, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u; const sbp_vec_t q = SBP_SET1_32(0x00004000u); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_ADD_16(SBP_LOAD(a + i), q));
    for (; i < n; ++i) out[i] = (uint32_t)sbp_polar_rot90(16, 16, a[i]);
}
static inline void sbp64_polar_mul_n(const uint64_t *SBP_RESTRICT a, const uint64_t *SBP_RESTRICT b, uint64_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 8u; const sbp_vec_t M = SBP_SET1_64(0x8000000000000000ULL); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_SUB_32(SBP_ADD_32(SBP_LOAD(a + i), SBP_LOAD(b + i)), M));
    for (; i < n; ++i) out[i] = sbp_polar_mul(32, 32, a[i], b[i]);
}
static inline void sbp64_polar_div_n(const uint64_t *SBP_RESTRICT a, const uint64_t *SBP_RESTRICT b, uint64_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 8u; const sbp_vec_t M = SBP_SET1_64(0x8000000000000000ULL); size_t i = 0;
    for (; i + lanes <= n; i += lanes) SBP_STORE(out + i, SBP_ADD_32(SBP_SUB_32(SBP_LOAD(a + i), SBP_LOAD(b + i)), M));
    for (; i < n; ++i) out[i] = sbp_polar_div(32, 32, a[i], b[i]);
}

/* Vectorized Gray32 encode & decode (0 branches) */
static inline void sbp32_gray_encode_n(const uint32_t *SBP_RESTRICT a, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u;
    size_t i = 0;
    for (; i + lanes <= n; i += lanes) {
        sbp_vec_t v = SBP_LOAD(a + i);
        SBP_STORE(out + i, SBP_XOR(v, SBP_SRLI_32(v, 1)));
    }
    for (; i < n; ++i) out[i] = a[i] ^ (a[i] >> 1);
}
static inline void sbp32_gray_decode_n(const uint32_t *SBP_RESTRICT g, uint32_t *SBP_RESTRICT out, size_t n) {
    const size_t lanes = SBP_VEC_BYTES / 4u;
    size_t i = 0;
    for (; i + lanes <= n; i += lanes) {
        sbp_vec_t v = SBP_LOAD(g + i);
        v = SBP_XOR(v, SBP_SRLI_32(v, 1));
        v = SBP_XOR(v, SBP_SRLI_32(v, 2));
        v = SBP_XOR(v, SBP_SRLI_32(v, 4));
        v = SBP_XOR(v, SBP_SRLI_32(v, 8));
        v = SBP_XOR(v, SBP_SRLI_32(v, 16));
        SBP_STORE(out + i, v);
    }
    for (; i < n; ++i) out[i] = (uint32_t)sbp_gray_decode(g[i]);
}

#else /* SBP_SIMD_SCALAR fallback */

#define SBP_DEFINE_SCALAR_API_(W, T, PRESET) \
static inline void sbp##W##_neg_n(const T *a, T *out, size_t n) { sbp##W##_neg_scalar_(a, out, n); } \
static inline void sbp##W##_vadd_sat_n(const T *a, const T *b, T *out, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vadd_sat_scalar_(&f, a, b, out, n); } \
static inline void sbp##W##_vsub_sat_n(const T *a, const T *b, T *out, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vsub_sat_scalar_(&f, a, b, out, n); } \
static inline void sbp##W##_unit_mul_sat_n(const T *a, const T *b, T *out, size_t n, bool inv) { sbp_format_t f = sbp_simd_fmt_(PRESET, inv); sbp##W##_unit_mul_sat_scalar_(&f, a, b, out, n); } \
static inline void sbp##W##_unit_div_sat_n(const T *a, const T *b, T *out, size_t n, bool inv) { sbp_format_t f = sbp_simd_fmt_(PRESET, inv); sbp##W##_unit_div_sat_scalar_(&f, a, b, out, n); }

#define SBP_DEFINE_SCALAR_AUTO_API_(W, T, PRESET) \
static inline void sbp##W##_vadd_n(const T *a, const T *b, T *out, T *sf, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vadd_scalar_(&f, a, b, out, sf, n); } \
static inline void sbp##W##_vsub_n(const T *a, const T *b, T *out, T *sf, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_vsub_scalar_(&f, a, b, out, sf, n); } \
static inline void sbp##W##_unit_mul_n(const T *a, const T *b, T *out, T *sf, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_unit_mul_scalar_(&f, a, b, out, sf, n); } \
static inline void sbp##W##_unit_div_n(const T *a, const T *b, T *out, T *sf, size_t n) { sbp_format_t f = sbp_simd_fmt_(PRESET, false); sbp##W##_unit_div_scalar_(&f, a, b, out, sf, n); }

SBP_DEFINE_SCALAR_API_(8,  uint8_t,  SBP_8)
SBP_DEFINE_SCALAR_API_(16, uint16_t, SBP_16)
SBP_DEFINE_SCALAR_API_(32, uint32_t, SBP_32)
SBP_DEFINE_SCALAR_API_(64, uint64_t, SBP_64)
SBP_DEFINE_SCALAR_AUTO_API_(8,  uint8_t,  SBP_8)
SBP_DEFINE_SCALAR_AUTO_API_(16, uint16_t, SBP_16)
SBP_DEFINE_SCALAR_AUTO_API_(32, uint32_t, SBP_32)

static inline void sbp32_unit_recip_sat_n(const uint32_t *a, uint32_t *out, size_t n, bool inv) {
    sbp_format_t f = sbp_simd_fmt_(SBP_32, inv);
    for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_unit_recip_sat(&f, a[i]);
}
static inline void sbp32_polar_mul_n(const uint32_t *a, const uint32_t *b, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_polar_mul(16, 16, a[i], b[i]); }
static inline void sbp32_polar_div_n(const uint32_t *a, const uint32_t *b, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_polar_div(16, 16, a[i], b[i]); }
static inline void sbp32_polar_recip_n(const uint32_t *a, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_polar_recip(16, 16, a[i]); }
static inline void sbp32_polar_rot90_n(const uint32_t *a, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_polar_rot90(16, 16, a[i]); }
static inline void sbp64_polar_mul_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = sbp_polar_mul(32, 32, a[i], b[i]); }
static inline void sbp64_polar_div_n(const uint64_t *a, const uint64_t *b, uint64_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = sbp_polar_div(32, 32, a[i], b[i]); }
static inline void sbp32_gray_encode_n(const uint32_t *a, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = a[i] ^ (a[i] >> 1); }
static inline void sbp32_gray_decode_n(const uint32_t *g, uint32_t *out, size_t n) { for (size_t i = 0; i < n; ++i) out[i] = (uint32_t)sbp_gray_decode(g[i]); }

#endif /* ISA selection */

/* ========================================================================= */
/* Exact Pure-Integer Reductions (single final auto-rebase, zero floats)     */
/* ========================================================================= */

static inline sbp_op_result_t sbp32_vsum_reduce(const sbp_format_t *fmt, const uint32_t *a, size_t n) {
    sbp_i128 acc = 0;
    const uint32_t msb = (uint32_t)fmt->msb, mp_neg = msb - 1u;
    size_t i = 0;
    bool has_sentinel = false;
#if defined(SBP_SIMD_AVX2)
    __m256i vacc_lo = _mm256_setzero_si256(), vacc_hi = _mm256_setzero_si256();
    const __m256i vmsb = _mm256_set1_epi32((int)msb), vz = _mm256_setzero_si256(), v1 = _mm256_set1_epi32(1);
    for (; i + 8u <= n; i += 8u) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        if (SBP_UNLIKELY(!SBP_TESTZ(sbp32_sent_mask_(va)))) { has_sentinel = true; break; }
        __m256i pos = _mm256_cmpgt_epi32(vz, va);
        __m256i d32 = _mm256_add_epi32(_mm256_sub_epi32(va, vmsb), _mm256_andnot_si256(pos, v1));
        vacc_lo = _mm256_add_epi64(vacc_lo, _mm256_cvtepi32_epi64(_mm256_castsi256_si128(d32)));
        vacc_hi = _mm256_add_epi64(vacc_hi, _mm256_cvtepi32_epi64(_mm256_extracti128_si256(d32, 1)));
    }
    int64_t tmp[4];
    _mm256_storeu_si256((__m256i *)tmp, _mm256_add_epi64(vacc_lo, vacc_hi));
    acc = (sbp_i128)tmp[0] + (sbp_i128)tmp[1] + (sbp_i128)tmp[2] + (sbp_i128)tmp[3];
#endif
    if (!has_sentinel) {
        for (; i < n; ++i) {
            uint32_t x = a[i];
            if (x == 0u) continue;
            if (SBP_UNLIKELY(x == 1u || x >= 0xFFFFFFFEu)) { has_sentinel = true; break; }
            acc += (x >= msb) ? (sbp_i128)(x - msb) : -(sbp_i128)(mp_neg - x);
        }
    }
    if (SBP_UNLIKELY(has_sentinel)) {
        bool pos_inf = false, neg_inf = false;
        for (size_t j = 0; j < n; ++j) {
            uint32_t x = a[j];
            if (x == 0xFFFFFFFFu) return sbp_make_op_res_inline_(fmt, fmt->nan, 1ULL);
            if (x == 0xFFFFFFFEu) pos_inf = true;
            else if (x == 1u)     neg_inf = true;
        }
        if (pos_inf && neg_inf) return sbp_make_op_res_inline_(fmt, fmt->nan, 1ULL);
        return sbp_make_op_res_inline_(fmt, pos_inf ? fmt->pos_inf : fmt->neg_inf, 1ULL);
    }
    if (acc == 0) return sbp_make_op_res_inline_(fmt, fmt->zero, 1ULL);
    bool res_neg = acc < 0;
    sbp_u128 mag = res_neg ? (sbp_u128)(-acc) : (sbp_u128)acc;
    sbp_u128 max_d = (sbp_u128)(fmt->largest_pos - fmt->msb);
    if (mag <= max_d) {
        uint64_t w = res_neg ? (mp_neg - (uint64_t)mag) : (msb + (uint64_t)mag);
        return sbp_make_op_res_inline_(fmt, w, 1ULL);
    }
    uint64_t k = (uint64_t)((mag + max_d - 1U) / max_d);
    sbp_u128 q = mag / (sbp_u128)k, r = mag % (sbp_u128)k;
    if (r >= (sbp_u128)k - r) q += 1U;
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    uint64_t w = res_neg ? (mp_neg - (uint64_t)q) : (msb + (uint64_t)q);
    return sbp_make_op_res_inline_(&out_fmt, w, k);
}

static inline sbp_op_result_t sbp32_gprod_reduce(const sbp_format_t *fmt, const uint32_t *a, size_t n) {
    sbp_i128 acc = 0;
    bool res_neg = false, has_sentinel = false;
    const uint32_t msb = (uint32_t)fmt->msb, one = (uint32_t)fmt->one;
    size_t i = 0;
#if defined(SBP_SIMD_AVX2)
    __m256i vacc_lo = _mm256_setzero_si256(), vacc_hi = _mm256_setzero_si256();
    const __m256i vz = _mm256_setzero_si256(), all1 = _mm256_set1_epi32((int)0xFFFFFFFFu), vone = _mm256_set1_epi32((int)one);
    for (; i + 8u <= n; i += 8u) {
        __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
        if (SBP_UNLIKELY(!SBP_TESTZ(sbp32_sent_mask_(va)))) { has_sentinel = true; break; }
        __m256i pos_m = _mm256_cmpgt_epi32(vz, va);
        __m256i pos_a = _mm256_xor_si256(va, _mm256_andnot_si256(pos_m, all1));
        uint32_t neg_bytes = (uint32_t)_mm256_movemask_epi8(_mm256_andnot_si256(pos_m, all1));
        res_neg ^= (__builtin_popcount(neg_bytes & 0x11111111u) & 1) != 0;
        __m256i d32 = _mm256_sub_epi32(pos_a, vone);
        vacc_lo = _mm256_add_epi64(vacc_lo, _mm256_cvtepi32_epi64(_mm256_castsi256_si128(d32)));
        vacc_hi = _mm256_add_epi64(vacc_hi, _mm256_cvtepi32_epi64(_mm256_extracti128_si256(d32, 1)));
    }
    int64_t tmp[4];
    _mm256_storeu_si256((__m256i *)tmp, _mm256_add_epi64(vacc_lo, vacc_hi));
    acc = (sbp_i128)tmp[0] + (sbp_i128)tmp[1] + (sbp_i128)tmp[2] + (sbp_i128)tmp[3];
#endif
    if (!has_sentinel) {
        for (; i < n; ++i) {
            uint32_t x = a[i];
            if (SBP_UNLIKELY((uint32_t)(x - 2u) > 0xFFFFFFFBu)) { has_sentinel = true; break; }
            bool nx = x < msb;
            res_neg ^= nx;
            uint32_t px = nx ? (0xFFFFFFFFu ^ x) : x;
            acc += (sbp_i128)(int64_t)(int32_t)(px - one);
        }
    }
    if (SBP_UNLIKELY(has_sentinel)) {
        bool has_zero = false, has_inf = false, sign = false;
        for (size_t j = 0; j < n; ++j) {
            uint32_t x = a[j];
            if (x == 0xFFFFFFFFu) return sbp_make_op_res_inline_(fmt, fmt->nan, 1ULL);
            if (x == 0u) has_zero = true;
            else if (x == 1u || x == 0xFFFFFFFEu) { has_inf = true; sign ^= (x == 1u); }
            else sign ^= (x < msb);
        }
        if (has_zero && has_inf) return sbp_make_op_res_inline_(fmt, fmt->nan, 1ULL);
        if (has_zero) return sbp_make_op_res_inline_(fmt, fmt->zero, 1ULL);
        return sbp_make_op_res_inline_(fmt, sign ? fmt->neg_inf : fmt->pos_inf, 1ULL);
    }
    sbp_i128 raw_pos = (sbp_i128)fmt->one + acc;
    if (raw_pos >= (sbp_i128)fmt->smallest_pos && raw_pos <= (sbp_i128)fmt->largest_pos) {
        uint64_t w = res_neg ? sbp_neg(fmt, (uint64_t)raw_pos) : (uint64_t)raw_pos;
        return sbp_make_op_res_inline_(fmt, w, 1ULL);
    }
    sbp_u128 max_d = acc > 0 ? (sbp_u128)(fmt->largest_pos - fmt->one) : (sbp_u128)(fmt->one - fmt->smallest_pos);
    sbp_u128 mag = acc < 0 ? (sbp_u128)(-acc) : (sbp_u128)acc;
    uint64_t k = (uint64_t)((mag + max_d - 1U) / max_d);
    sbp_i128 d_reb = sbp_round_half_away(acc, (sbp_i128)k);
    sbp_format_t out_fmt = sbp_scale_format(fmt, k);
    uint64_t pw = (uint64_t)((sbp_i128)out_fmt.one + d_reb);
    return sbp_make_op_res_inline_(&out_fmt, res_neg ? sbp_neg(&out_fmt, pw) : pw, k);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_SIMD_H */
