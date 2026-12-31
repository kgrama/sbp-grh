/*
 * sbp_fused_act.h — Standalone fused GLU / Add+RMSNorm / Add+RMSNorm+SiLU (SBP16)
 * Pure 32-bit integer, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_FUSED_ACT_H
#define SBP_FUSED_ACT_H

#include <stdint.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline void sbp_fused_add_rmsnorm_sbp16(const uint16_t *a,
                                               const uint16_t *b,
                                               const uint16_t *w,
                                               uint16_t *out,
                                               uint32_t n,
                                               uint16_t eps,
                                               int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t sum_sq = f.msb;
    uint32_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb    = _mm256_set1_epi32((int32_t)f.msb);
    const __m256i v_one    = _mm256_set1_epi32((int32_t)f.one);
    const __m256i v_gap    = _mm256_set1_epi32((int32_t)f.gap);
    const __m256i v_mask   = _mm256_set1_epi32((int32_t)f.mask);
    const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(f.mask - 1u));
    const __m256i v_top    = _mm256_set1_epi32((int32_t)f.top);
    const __m256i v_lo     = _mm256_set1_epi32(2);
    const __m256i v_mmax   = _mm256_set1_epi32((int32_t)(f.top - f.gap));
    for (; i + 8u <= n; i += 8u) {
        __m256i va   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(a + i)));
        __m256i vb   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(b + i)));
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, va), _mm256_cmpgt_epi32(va, v_top)),
            _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vb), _mm256_cmpgt_epi32(vb, v_top)));
        __m256i vs   = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, va, vb);
        __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vs), _mm256_cmpgt_epi32(vs, v_top));
        if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
            __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(vs), _mm256_extracti128_si256(vs, 1));
            _mm_storeu_si128((__m128i *)(void *)(out + i), p16);
            __m256i sneg = _mm256_cmpgt_epi32(v_msb, vs);
            __m256i smag = _mm256_min_epi32(v_mmax, _mm256_blendv_epi8(vs, _mm256_sub_epi32(v_mask, vs), sneg));
            __m256i sgeo = _mm256_add_epi32(smag, v_gap);
            __m256i sq   = _mm256_sub_epi32(_mm256_add_epi32(sgeo, sgeo), v_one);
            __m256i sqo  = _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, sq), _mm256_cmpgt_epi32(sq, v_top));
            __m256i is_z = _mm256_cmpeq_epi32(vs, v_msb);
            if (_mm256_movemask_epi8(_mm256_andnot_si256(is_z, sqo)) == 0 && sum_sq >= f.msb && sum_sq <= f.top) {
                /* Positive-half vadd accumulation: sq >= one => (sq - gap) >= msb */
                __m256i dterm = _mm256_andnot_si256(is_z, _mm256_sub_epi32(sq, v_one));
                int32_t blk   = sbp_hsum_i32(dterm);
                if (blk >= 0 && sum_sq + (uint32_t)blk <= f.top) { sum_sq += (uint32_t)blk; continue; }
            }
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint32_t s = (uint32_t)out[i + k];
                if (!sbp_ai_is_sentinel(&f, s) && s != f.msb) {
                    uint32_t s_mag = (s < f.msb) ? (f.mask - s) : s;
                    if (s_mag > f.top - f.gap) s_mag = f.top - f.gap;
                    uint32_t s_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)s_mag);
                    sum_sq = sbp_ai_dense_mac(&f, sum_sq, s_geo, s_geo, beta);
                }
            }
        } else {
            for (uint32_t k = 0u; k < 8u; ++k) {
                uint32_t s = sbp_ai_lin_add(&f, (uint32_t)a[i + k], (uint32_t)b[i + k], beta);
                out[i + k] = (uint16_t)s;
                if (!sbp_ai_is_sentinel(&f, s) && s != f.msb) {
                    uint32_t s_mag = (s < f.msb) ? (f.mask - s) : s;
                    if (s_mag > f.top - f.gap) s_mag = f.top - f.gap;
                    uint32_t s_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)s_mag);
                    sum_sq = sbp_ai_dense_mac(&f, sum_sq, s_geo, s_geo, beta);
                }
            }
        }
    }
#endif
    for (; i < n; i++) {
        uint32_t s = sbp_ai_lin_add(&f, (uint32_t)a[i], (uint32_t)b[i], beta);
        out[i] = (uint16_t)s;
        if (!sbp_ai_is_sentinel(&f, s) && s != f.msb) {
            uint32_t s_mag = (s < f.msb) ? (f.mask - s) : s;
            if (s_mag > f.top - f.gap) s_mag = f.top - f.gap;
            uint32_t s_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)s_mag);
            sum_sq = sbp_ai_dense_mac(&f, sum_sq, s_geo, s_geo, beta);
        }
    }
    /* Explicit off->geo switch before halving sqrt & scaling */
    int32_t mean_disp = ((int32_t)sum_sq - (int32_t)f.msb) / (int32_t)n;
    uint32_t mean_off = sbp_ai_lin_add(&f, (uint32_t)((int32_t)f.msb + mean_disp), (uint32_t)eps, beta);
    uint32_t mean_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)mean_off);
    uint32_t rms_geo  = sbp_ai_geo_sqrt(&f, mean_geo);
    uint32_t inv_rms  = sbp_ai_geo_div(&f, f.one, rms_geo, beta);
    for (uint32_t i = 0u; i < n; i++) {
        uint32_t gamma = w ? (uint32_t)w[i] : f.one;
        uint32_t scale_geo = sbp_ai_geo_mul(&f, inv_rms, gamma, beta);
        out[i] = (uint16_t)sbp_k_scale_signed_geo(&f, (uint32_t)out[i], scale_geo, beta);
    }
}

static inline void sbp_fused_add_rms_silu_sbp16(const uint16_t *a,
                                                const uint16_t *b,
                                                const uint16_t *w,
                                                uint16_t *out,
                                                uint32_t n,
                                                uint16_t eps,
                                                int32_t *beta) {
    sbp_fused_add_rmsnorm_sbp16(a, b, w, out, n, eps, beta);
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_silu_sbp16(out[i], beta);
}

static inline void sbp_fused_glu_sbp16(const uint16_t *gate,
                                       const uint16_t *up,
                                       uint16_t *out,
                                       uint32_t n,
                                       int32_t *beta) {
    for (uint32_t i = 0u; i < n; i++) out[i] = sbp_ml_swiglu_sbp16(up[i], gate[i], beta);
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_FUSED_ACT_H */
