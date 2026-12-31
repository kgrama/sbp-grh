/*
 * sbp_extracted_base.h — Table-Free Dense Matmul with Extracted Complex Bases
 *
 * Exact C11 mirror of engine/P09Z_ExtractedBaseMatmul.v:
 *   - Pure integer complex base ring (sbp_cbase_t: re, im)
 *   - Table-free dense inner dot (sbp_ai_dot_sbp8_n / sbp_ai_dot_sbp4_n)
 *   - Extracted complex base combination outside the dense inner loop
 *   - Tensor row-variability classifier (high variability / 1D / experts ->
 *     SBP8 per-row base; uniform 2D -> per-tensor base)
 *
 * Zero float, zero double, zero libm, zero malloc.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_EXTRACTED_BASE_H
#define SBP_EXTRACTED_BASE_H

#include <stddef.h>
#include <stdint.h>
#include "sbp_ai_cylinders_simd.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    int32_t re;
    int32_t im;
} sbp_cbase_t;

static inline sbp_cbase_t sbp_cb_zero(void) {
    sbp_cbase_t r = { 0, 0 };
    return r;
}

static inline sbp_cbase_t sbp_cb_one(void) {
    sbp_cbase_t r = { 1, 0 };
    return r;
}

static inline sbp_cbase_t sbp_cb_add(sbp_cbase_t a, sbp_cbase_t b) {
    sbp_cbase_t r = { a.re + b.re, a.im + b.im };
    return r;
}

static inline sbp_cbase_t sbp_cb_mul(sbp_cbase_t a, sbp_cbase_t b) {
    sbp_cbase_t r = {
        a.re * b.re - a.im * b.im,
        a.re * b.im + a.im * b.re
    };
    return r;
}

static inline sbp_cbase_t sbp_cb_conj(sbp_cbase_t a) {
    sbp_cbase_t r = { a.re, -a.im };
    return r;
}

static inline sbp_cbase_t sbp_cb_scale(sbp_cbase_t b, int32_t s) {
    sbp_cbase_t r = { b.re * s, b.im * s };
    return r;
}

static inline int32_t sbp_cb_norm_sq(sbp_cbase_t a) {
    return a.re * a.re + a.im * a.im;
}

/* Factored SBP8 / SBP4 dot: pure table-free dense dot inside, complex base outside */
static inline sbp_cbase_t sbp_factored_dot_sbp8(sbp_cbase_t bw, sbp_cbase_t bx,
                                                const uint8_t *w, const uint8_t *x,
                                                size_t k_len) {
    return sbp_cb_scale(sbp_cb_mul(bw, bx), sbp_ai_dot_sbp8_n(w, x, k_len));
}

static inline sbp_cbase_t sbp_factored_dot_sbp4(sbp_cbase_t bw, sbp_cbase_t bx,
                                                const uint8_t *w, const uint8_t *x,
                                                size_t k_len) {
    return sbp_cb_scale(sbp_cb_mul(bw, bx), sbp_ai_dot_sbp4_n(w, x, k_len));
}

static inline void sbp_apply_cbase_rows(const int32_t *dense_y, const sbp_cbase_t *w_bases,
                                        sbp_cbase_t x_base, sbp_cbase_t *y_cb, size_t M) {
    size_t r = 0u;
#if defined(__AVX2__)
    const __m256i v_xre     = _mm256_set1_epi32(x_base.re);
    const __m256i v_xim_alt = _mm256_setr_epi32(-x_base.im, x_base.im, -x_base.im, x_base.im,
                                                -x_base.im, x_base.im, -x_base.im, x_base.im);
    for (; r + 4u <= M; r += 4u) {
        __m256i vw    = _mm256_loadu_si256((const __m256i *)(const void *)(w_bases + r));
        __m256i vw_sw = _mm256_shuffle_epi32(vw, _MM_SHUFFLE(2, 3, 0, 1));
        __m256i vp    = _mm256_add_epi32(_mm256_mullo_epi32(vw, v_xre),
                                         _mm256_mullo_epi32(vw_sw, v_xim_alt));
        __m128i vd4   = _mm_loadu_si128((const __m128i *)(const void *)(dense_y + r));
        __m256i vd    = _mm256_set_m128i(_mm_unpackhi_epi32(vd4, vd4),
                                         _mm_unpacklo_epi32(vd4, vd4));
        _mm256_storeu_si256((__m256i *)(void *)(y_cb + r), _mm256_mullo_epi32(vp, vd));
    }
#endif
    for (; r < M; ++r) {
        y_cb[r] = sbp_cb_scale(sbp_cb_mul(w_bases[r], x_base), dense_y[r]);
    }
}

/* Per-row / per-tensor base extraction & row-variability policy (pure integer) */
typedef struct {
    int32_t     per_row;      /* 1 = high variability / 1D / experts -> SBP8 per-row base */
    int32_t     row_min;
    int32_t     row_max;
    sbp_cbase_t tensor_base;
} sbp_tensor_policy_t;

/* Exact P00C_Integers.v signed_int for SBP8 (HALF=128):
 *   2..127 -> -126..-1, 128..253 -> +1..+126 (virtual sign mirror; never 0). */
static inline int32_t sbp_cbase_sbp8_disp(uint8_t w) {
    return (w < 0x80u) ? ((int32_t)w - 128) : ((int32_t)w - 127);
}

static inline sbp_cbase_t sbp_extract_cbase_sbp8(const uint8_t *w, size_t n) {
    int32_t max_d = 0, sign_bal = 0;
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_sign  = _mm256_set1_epi8((char)0x80);
    const __m256i v_lo    = _mm256_set1_epi8(-127);
    const __m256i v_hi    = _mm256_set1_epi8(126);
    const __m256i v_m1    = _mm256_set1_epi8(-1);
    const __m256i v_one   = _mm256_set1_epi8(1);
    const __m256i v_zero  = _mm256_setzero_si256();
    __m256i vmax = v_zero;
    for (; i + 32u <= n; i += 32u) {
        __m256i vu    = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i vs    = _mm256_xor_si256(vu, v_sign); /* u in [2,253] <=> vs in [-126,125] */
        __m256i valid = _mm256_and_si256(_mm256_cmpgt_epi8(vs, v_lo),
                                         _mm256_cmpgt_epi8(v_hi, vs));
        /* |signed_int(u)|: vs >= 0 -> vs + 1; vs < 0 -> -vs = (~vs) + 1 = (vs ^ neg) + 1 */
        __m256i neg_m = _mm256_cmpgt_epi8(v_zero, vs);
        __m256i va    = _mm256_and_si256(_mm256_add_epi8(_mm256_xor_si256(vs, neg_m), v_one), valid);
        vmax = _mm256_max_epu8(vmax, va);
        /* P00_NumberLine sign_by_position: u >= 128 <=> vs >= 0 <=> vs > -1 */
        __m256i is_pos  = _mm256_and_si256(valid, _mm256_cmpgt_epi8(vs, v_m1));
        int32_t n_valid = __builtin_popcount((uint32_t)_mm256_movemask_epi8(valid));
        int32_t n_pos   = __builtin_popcount((uint32_t)_mm256_movemask_epi8(is_pos));
        sign_bal += 2 * n_pos - n_valid;
    }
    __m128i m = _mm_max_epu8(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 8));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 4));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 2));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 1));
    max_d = _mm_cvtsi128_si32(m) & 0xFF;
#endif
    for (; i < n; ++i) {
        uint8_t u = w[i];
        if (u <= 1u || u >= 0xFEu) continue;
        int32_t d = sbp_cbase_sbp8_disp(u);
        int32_t a = (d < 0) ? -d : d;
        if (a > max_d) max_d = a;
        sign_bal += (d > 0) ? 1 : -1;
    }
    sbp_cbase_t cb = { (max_d > 0) ? max_d : 1, sign_bal };
    return cb;
}

static inline sbp_tensor_policy_t sbp_classify_tensor_sbp8(const uint8_t *W, size_t M, size_t K,
                                                           int is_1d_or_expert,
                                                           sbp_cbase_t *row_bases_out) {
    sbp_tensor_policy_t pol = { 0, 0x7FFFFFFF, 0, { 1, 0 } };
    if (is_1d_or_expert || M == 1u) {
        pol.per_row = 1;
        pol.tensor_base = sbp_extract_cbase_sbp8(W, M * K);
        pol.row_min = pol.tensor_base.re;
        pol.row_max = pol.tensor_base.re;
        if (row_bases_out) row_bases_out[0] = pol.tensor_base;
        return pol;
    }
    int32_t rmin = 0x7FFFFFFF, rmax = 0;
    int32_t im_sum = 0;
    for (size_t r = 0u; r < M; ++r) {
        sbp_cbase_t cb = sbp_extract_cbase_sbp8(W + r * K, K);
        if (row_bases_out) row_bases_out[r] = cb;
        if (cb.re < rmin) rmin = cb.re;
        if (cb.re > rmax) rmax = cb.re;
        im_sum += cb.im;
    }
    pol.row_min = (rmin == 0x7FFFFFFF) ? 0 : rmin;
    pol.row_max = rmax;
    pol.tensor_base.re = (rmax > 0) ? rmax : 1;
    pol.tensor_base.im = im_sum / (int32_t)M;
    pol.per_row = ((pol.row_max - pol.row_min) > 16 || pol.row_max > 2 * pol.row_min) ? 1 : 0;
    return pol;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_EXTRACTED_BASE_H */
