/*
 * sbp_attn_ext.h — Attention sinks, clamped SwiGLU, partial RoPE & top-K slots
 * Pure 32-bit int / SBP16, zero float/double, zero uint64_t/int64_t.
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_ATTN_EXT_H
#define SBP_ATTN_EXT_H

#include <stdint.h>
#include "sbp_ml.h"
#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

/* 1. Attention-sink softmax (SBP16, AVX2 vectorized max/shift/accum/norm, 0 exp(), 0 spill) */
static inline void sbp_softmax_sink_sbp16(const uint16_t *scores, uint16_t sink_score,
                                          uint16_t *probs, uint32_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t max_w = (uint32_t)sink_score;
    uint32_t mi = 0u;
#if defined(__AVX2__)
    if (n >= 16u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)scores);
        for (mi = 16u; mi + 16u <= n; mi += 16u)
            vmax = _mm256_max_epu16(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(scores + mi)));
        __m128i r = _mm_max_epu16(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 8));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 4));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 2));
        uint32_t mv = (uint32_t)(uint16_t)_mm_cvtsi128_si32(r);
        if (mv > max_w) max_w = mv;
    }
#endif
    for (; mi < n; mi++) if (scores[mi] > max_w) max_w = scores[mi];
    uint32_t sd = sbp_ai_softmax_shift(&f, (uint32_t)sink_score, max_w);
    uint32_t sg = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sd);
    if (sg < f.msb || sg > f.top) sg = 0u;
    uint32_t sum_off = sbp_ai_softmax_accum(&f, f.msb, sg, beta);
    uint32_t i = 0u;
#if defined(__AVX2__)
    if (!sbp_ai_is_sentinel(&f, max_w)) {
        const __m256i v_msb    = _mm256_set1_epi32((int32_t)f.msb);
        const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(f.mask - 1u));
        const __m256i v_nb     = _mm256_set1_epi32((int32_t)(f.mask - max_w));
        const __m256i v_gap    = _mm256_set1_epi32((int32_t)f.gap);
        const __m256i v_top    = _mm256_set1_epi32((int32_t)f.top);
        const __m256i v_top1   = _mm256_set1_epi32((int32_t)f.top + 1);
        const __m256i v_lo     = _mm256_set1_epi32(2);
        const __m256i v_zero   = _mm256_setzero_si256();
        __m256i vdisp = v_zero;
        for (; i + 8u <= n; i += 8u) {
            __m256i vx   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(scores + i)));
            __m256i sent = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_top));
            __m256i sh_w = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vx, v_nb);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, sh_w), _mm256_cmpgt_epi32(sh_w, v_top));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                __m256i vg  = _mm256_add_epi32(sh_w, v_gap);
                __m256i ok  = _mm256_andnot_si256(_mm256_cmpgt_epi32(v_msb, vg), _mm256_cmpgt_epi32(v_top1, vg));
                vg = _mm256_and_si256(vg, ok);
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(vg), _mm256_extracti128_si256(vg, 1));
                _mm_storeu_si128((__m128i *)(void *)(probs + i), p16);
                __m256i dg  = _mm256_and_si256(_mm256_sub_epi32(vg, v_msb), ok);
                vdisp = _mm256_add_epi32(vdisp, _mm256_and_si256(dg, _mm256_cmpgt_epi32(dg, v_zero)));
            } else {
                for (uint32_t k = 0u; k < 8u; ++k) {
                    uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)scores[i + k], max_w);
                    uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
                    if (g < f.msb || g > f.top) g = 0u;
                    probs[i + k] = (uint16_t)g;
                    sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
                }
            }
        }
        int32_t d_sum = sbp_hsum_i32(vdisp);
        if (d_sum > 0) {
            if (sum_off >= f.msb && sum_off + (uint32_t)d_sum <= f.top) {
                sum_off += (uint32_t)d_sum;
            } else {
                sum_off = sbp_ai_softmax_accum(&f, f.msb, sg, beta);
                for (uint32_t k = 0u; k < i; ++k) sum_off = sbp_ai_softmax_accum(&f, sum_off, (uint32_t)probs[k], beta);
            }
        }
    }
#endif
    for (; i < n; i++) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)scores[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        if (g < f.msb || g > f.top) g = 0u;
        probs[i] = (uint16_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }
    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    uint32_t m = 0u;
#if defined(__AVX2__)
    if (!sbp_ai_is_sentinel(&f, sum_geo) && sum_geo >= f.msb) {
        const __m256i v_sg   = _mm256_set1_epi32((int32_t)sum_geo);
        const __m256i v_one  = _mm256_set1_epi32((int32_t)f.one);
        const __m256i v_msb  = _mm256_set1_epi32((int32_t)f.msb);
        const __m256i v_top  = _mm256_set1_epi32((int32_t)f.top);
        const __m256i v_zero = _mm256_setzero_si256();
        for (; m + 8u <= n; m += 8u) {
            __m256i vp   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(probs + m)));
            __m256i is_z = _mm256_cmpeq_epi32(vp, v_zero);
            __m256i raw  = _mm256_add_epi32(_mm256_sub_epi32(vp, v_sg), v_one);
            __m256i oob  = _mm256_andnot_si256(is_z, _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, raw),
                                                                     _mm256_cmpgt_epi32(raw, v_top)));
            if (_mm256_movemask_epi8(oob) == 0) {
                __m256i res = _mm256_andnot_si256(is_z, raw);
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(res), _mm256_extracti128_si256(res, 1));
                _mm_storeu_si128((__m128i *)(void *)(probs + m), p16);
            } else {
                for (uint32_t k = 0u; k < 8u; ++k)
                    probs[m + k] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m + k], sum_geo, beta);
            }
        }
    }
#endif
    for (; m < n; m++) {
        probs[m] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m], sum_geo, beta);
    }
}

/* 2. Clamped SwiGLU with mirror-safe +1 offset residual gate in SBP16 */
static inline uint16_t sbp_clamp_sbp16(uint16_t x, uint16_t lo, uint16_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}
static inline uint16_t sbp_clamped_swiglu_sbp16(uint16_t x, uint16_t g,
                                                uint16_t g_lo, uint16_t g_hi,
                                                uint16_t x_lo, uint16_t x_hi,
                                                int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint16_t gc = sbp_clamp_sbp16(g, g_lo, g_hi);
    uint16_t xc = sbp_clamp_sbp16(x, x_lo, x_hi);
    uint16_t sg = sbp_ml_silu_sbp16(gc, beta);
    if (sbp_ai_is_sentinel(&f, (uint32_t)sg) || sg == f.msb) return (uint16_t)f.msb;
    uint32_t xp1 = sbp_ai_lin_add(&f, (uint32_t)xc, f.msb + 1u, beta);
    uint32_t sg_mag = (sg < f.msb) ? (f.mask - sg) : sg;
    if (sg_mag > f.top - f.gap) sg_mag = f.top - f.gap;
    uint32_t sg_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sg_mag);
    uint32_t res = sbp_k_scale_signed_geo(&f, xp1, sg_geo, beta);
    if (res == f.msb || sbp_ai_is_sentinel(&f, res)) return (uint16_t)res;
    return (uint16_t)((sg < f.msb) ? (f.mask - res) : res);
}

/* 3. Partial RoPE pairing helpers (split-half NEOX/MROPE vs adjacent NORM) */
static inline int32_t sbp_rope_split_half_partner(int32_t n_rot, int32_t j) {
    return j + (n_rot >> 1);
}
static inline int32_t sbp_rope_is_tail(int32_t n_rot, int32_t idx) {
    return (idx >= n_rot) ? 1 : 0;
}

/* 4. m3 Top-K residual correction slot indexing (K=4 for <=3 bpw, K=1 otherwise) */
static inline int32_t sbp_corr_k_for_bpw(int32_t bpw) { return (bpw <= 3) ? 4 : 1; }
static inline int32_t sbp_corr_slot_idx(int32_t k, int32_t row, int32_t j) { return row * k + j; }

#ifdef __cplusplus
}
#endif
#endif /* SBP_ATTN_EXT_H */
