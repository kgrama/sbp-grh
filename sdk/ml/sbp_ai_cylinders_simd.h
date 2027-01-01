/*
 * sbp_ai_cylinders_simd.h — Batch SIMD kernels for P07B_AICylinders.v
 *
 * Backends (selected automatically at compile time):
 *   - AVX2       : 8x uint32_t lanes (__AVX2__)
 *   - WASM SIMD  : 4x uint32_t lanes (__wasm_simd128__)
 *   - Scalar     : portable fallback
 *
 * Pure 32-bit unsigned integer arithmetic — ZERO float, ZERO double, ZERO uint64_t.
 * Every SIMD lane matches sdk/ml/sbp_ai_cylinders.h bit-for-bit.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_AI_CYLINDERS_SIMD_H
#define SBP_AI_CYLINDERS_SIMD_H

#include <stddef.h>
#include <stdint.h>
#include "sbp_ai_cylinders.h"

#if defined(__AVX2__)
#include <immintrin.h>
#elif defined(__wasm_simd128__)
#include <wasm_simd128.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__AVX2__)
/* Register-only AVX2 horizontal reductions (zero stack spills) */
static inline int32_t sbp_hsum_i32(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi32(lo, hi);
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, _MM_SHUFFLE(1, 0, 3, 2)));
    s = _mm_add_epi32(s, _mm_shuffle_epi32(s, _MM_SHUFFLE(2, 3, 0, 1)));
    return _mm_cvtsi128_si32(s);
}

static inline int32_t sbp_hsum_u64_i32(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i s  = _mm_add_epi64(lo, hi);
    s = _mm_add_epi64(s, _mm_unpackhi_epi64(s, s));
    return (int32_t)_mm_cvtsi128_si64(s);
}

static inline uint32_t sbp_hmax_u32(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i m  = _mm_max_epu32(lo, hi);
    m = _mm_max_epu32(m, _mm_shuffle_epi32(m, _MM_SHUFFLE(1, 0, 3, 2)));
    m = _mm_max_epu32(m, _mm_shuffle_epi32(m, _MM_SHUFFLE(2, 3, 0, 1)));
    return (uint32_t)_mm_cvtsi128_si32(m);
}

/* Exact P00F_TwoReadings.v virtual sign-mirror adder on 8 raw SBP words:
 *   vadd(mp, a, b, cin) = a + b - mp + cin
 *   cin = same_neg | (mixed & (a + b >= 2*mp - 1))
 * Operates directly on raw SBP numberline codes — zero displacement conversion. */
static inline __m256i sbp_vadd_i32_avx2(__m256i v_msb, __m256i v_2mp_m2,
                                        __m256i va, __m256i vb) {
    const __m256i v_zero = _mm256_setzero_si256();
    __m256i sneg  = _mm256_cmpeq_epi32(_mm256_and_si256(_mm256_or_si256(va, vb), v_msb), v_zero);
    __m256i mixed = _mm256_cmpgt_epi32(_mm256_and_si256(_mm256_xor_si256(va, vb), v_msb), v_zero);
    __m256i carry = _mm256_cmpgt_epi32(_mm256_add_epi32(va, vb), v_2mp_m2);
    __m256i cin   = _mm256_srli_epi32(_mm256_or_si256(sneg, _mm256_and_si256(mixed, carry)), 31);
    return _mm256_add_epi32(_mm256_sub_epi32(_mm256_add_epi32(va, vb), v_msb), cin);
}
#elif defined(__wasm_simd128__)
static inline v128_t sbp_vadd_i32_wasm(v128_t v_msb, v128_t v_2mp_m2,
                                       v128_t va, v128_t vb) {
    const v128_t v_zero = wasm_i32x4_splat(0);
    v128_t sneg  = wasm_i32x4_eq(wasm_v128_and(wasm_v128_or(va, vb), v_msb), v_zero);
    v128_t mixed = wasm_i32x4_gt(wasm_v128_and(wasm_v128_xor(va, vb), v_msb), v_zero);
    v128_t carry = wasm_i32x4_gt(wasm_i32x4_add(va, vb), v_2mp_m2);
    v128_t cin   = wasm_u32x4_shr(wasm_v128_or(sneg, wasm_v128_and(mixed, carry)), 31);
    return wasm_i32x4_add(wasm_i32x4_sub(wasm_i32x4_add(va, vb), v_msb), cin);
}
#endif

/* 1. Softmax shift: out[i] = sbp_ai_softmax_shift(f, x[i], x_max) via P00F vadd */
static inline void sbp_ai_softmax_shift_n(const sbp_ai_fmt_t *f,
                                          const uint32_t *x, uint32_t x_max,
                                          uint32_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    if (!sbp_ai_is_sentinel(f, x_max)) {
        const __m256i v_msb    = _mm256_set1_epi32((int32_t)f->msb);
        const __m256i v_2mp_m2 = _mm256_set1_epi32((int32_t)(f->mask - 1u));
        const __m256i v_xm_neg = _mm256_set1_epi32((int32_t)(f->mask - x_max));
        const __m256i v_lo     = _mm256_set1_epi32(2);
        const __m256i v_hi     = _mm256_set1_epi32((int32_t)f->top);
        for (; i + 8 <= n; i += 8) {
            __m256i vx   = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
            __m256i sent = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_hi));
            __m256i raw  = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vx, v_xm_neg);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(raw, v_hi), _mm256_cmpgt_epi32(v_lo, raw));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                _mm256_storeu_si256((__m256i *)(void *)(out + i), raw);
            } else {
                for (size_t k = 0; k < 8; ++k)
                    out[i + k] = sbp_ai_softmax_shift(f, x[i + k], x_max);
            }
        }
    }
#elif defined(__wasm_simd128__)
    if (!sbp_ai_is_sentinel(f, x_max)) {
        const v128_t v_msb    = wasm_i32x4_splat((int32_t)f->msb);
        const v128_t v_2mp_m2 = wasm_i32x4_splat((int32_t)(f->mask - 1u));
        const v128_t v_xm_neg = wasm_i32x4_splat((int32_t)(f->mask - x_max));
        const v128_t v_lo     = wasm_i32x4_splat(2);
        const v128_t v_hi     = wasm_i32x4_splat((int32_t)f->top);
        for (; i + 4 <= n; i += 4) {
            v128_t vx   = wasm_v128_load(x + i);
            v128_t sent = wasm_v128_or(wasm_i32x4_gt(v_lo, vx), wasm_i32x4_gt(vx, v_hi));
            v128_t raw  = sbp_vadd_i32_wasm(v_msb, v_2mp_m2, vx, v_xm_neg);
            v128_t oob  = wasm_v128_or(wasm_i32x4_gt(raw, v_hi), wasm_i32x4_gt(v_lo, raw));
            if (!wasm_v128_any_true(wasm_v128_or(sent, oob))) {
                wasm_v128_store(out + i, raw);
            } else {
                for (size_t k = 0; k < 4; ++k)
                    out[i + k] = sbp_ai_softmax_shift(f, x[i + k], x_max);
            }
        }
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_softmax_shift(f, x[i], x_max);
}

/* 2. Sign-mirror ReLU: out[i] = (x[i] < f->msb) ? f->msb : x[i] */
static inline void sbp_ai_relu_n(const sbp_ai_fmt_t *f,
                                 const uint32_t *x, uint32_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_msb = _mm256_set1_epi32((int32_t)f->msb);
    for (; i + 8 <= n; i += 8) {
        __m256i vx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        __m256i vm = _mm256_max_epu32(vx, v_msb);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), vm);
    }
#elif defined(__wasm_simd128__)
    const v128_t v_msb = wasm_u32x4_splat(f->msb);
    for (; i + 4 <= n; i += 4) {
        v128_t vx = wasm_v128_load(x + i);
        v128_t vm = wasm_u32x4_max(vx, v_msb);
        wasm_v128_store(out + i, vm);
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_relu(f, x[i]);
}

/* 3. Exact log-domain halving sqrt: out[i] = sbp_ai_geo_sqrt(f, a[i]) */
static inline void sbp_ai_geo_sqrt_n(const sbp_ai_fmt_t *f,
                                     const uint32_t *a, uint32_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f->one);
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f->top);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)f->mask);
    for (; i + 8 <= n; i += 8) {
        __m256i va   = _mm256_loadu_si256((const __m256i *)(const void *)(a + i));
        __m256i d    = _mm256_sub_epi32(va, v_one);
        __m256i sq   = _mm256_add_epi32(v_one, _mm256_srai_epi32(d, 1));
        /* bad if a < msb or a > top */
        __m256i bad  = _mm256_or_si256(
                           _mm256_cmpgt_epi32(v_msb, va),
                           _mm256_cmpgt_epi32(va, v_top));
        __m256i res  = _mm256_blendv_epi8(sq, v_mask, bad);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), res);
    }
#elif defined(__wasm_simd128__)
    const v128_t v_one  = wasm_i32x4_splat((int32_t)f->one);
    const v128_t v_msb  = wasm_u32x4_splat(f->msb);
    const v128_t v_top  = wasm_u32x4_splat(f->top);
    const v128_t v_mask = wasm_u32x4_splat(f->mask);
    for (; i + 4 <= n; i += 4) {
        v128_t va  = wasm_v128_load(a + i);
        v128_t d   = wasm_i32x4_sub(va, v_one);
        v128_t sq  = wasm_i32x4_add(v_one, wasm_i32x4_shr(d, 1));
        v128_t bad = wasm_v128_or(wasm_u32x4_lt(va, v_msb), wasm_u32x4_gt(va, v_top));
        v128_t res = wasm_v128_bitselect(v_mask, sq, bad);
        wasm_v128_store(out + i, res);
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_geo_sqrt(f, a[i]);
}

/* 4. Mirror-safe gate complement: out[i] = sbp_ai_gate_comp(f, unit_off, z[i]) */
static inline void sbp_ai_gate_comp_n(const sbp_ai_fmt_t *f, uint32_t unit_off,
                                      const uint32_t *z, uint32_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_u   = _mm256_set1_epi32((int32_t)(f->msb + unit_off));
    const __m256i v_msb = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_lo  = _mm256_set1_epi32(2);
    const __m256i v_hi  = _mm256_set1_epi32((int32_t)f->top);
    for (; i + 8 <= n; i += 8) {
        __m256i vz  = _mm256_loadu_si256((const __m256i *)(const void *)(z + i));
        __m256i s_z = _mm256_cmpgt_epi32(v_msb, vz);
        __m256i v_one_i = _mm256_set1_epi32(1);
        __m256i du  = _mm256_sub_epi32(v_u, v_msb);
        __m256i dz  = _mm256_sub_epi32(_mm256_add_epi32(vz, _mm256_and_si256(s_z, v_one_i)), v_msb);
        __m256i d   = _mm256_sub_epi32(du, dz);
        __m256i neg = _mm256_cmpgt_epi32(_mm256_setzero_si256(), d);
        __m256i raw = _mm256_add_epi32(_mm256_sub_epi32(v_msb, _mm256_and_si256(neg, v_one_i)), d);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(raw, v_hi),
                                      _mm256_cmpgt_epi32(v_lo, raw));
        if (_mm256_movemask_epi8(oob) == 0) {
            _mm256_storeu_si256((__m256i *)(void *)(out + i), raw);
        } else {
            for (size_t k = 0; k < 8; ++k)
                out[i + k] = sbp_ai_gate_comp(f, unit_off, z[i + k]);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_u   = wasm_i32x4_splat((int32_t)(f->msb + unit_off));
    const v128_t v_msb = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_lo  = wasm_i32x4_splat(2);
    const v128_t v_hi  = wasm_i32x4_splat((int32_t)f->top);
    const v128_t v_one_i = wasm_i32x4_splat(1);
    const v128_t v_zero  = wasm_i32x4_splat(0);
    for (; i + 4 <= n; i += 4) {
        v128_t vz  = wasm_v128_load(z + i);
        v128_t s_z = wasm_i32x4_gt(v_msb, vz);
        v128_t du  = wasm_i32x4_sub(v_u, v_msb);
        v128_t dz  = wasm_i32x4_sub(wasm_i32x4_add(vz, wasm_v128_and(s_z, v_one_i)), v_msb);
        v128_t d   = wasm_i32x4_sub(du, dz);
        v128_t neg = wasm_i32x4_gt(v_zero, d);
        v128_t raw = wasm_i32x4_add(wasm_i32x4_sub(v_msb, wasm_v128_and(neg, v_one_i)), d);
        v128_t oob = wasm_v128_or(wasm_i32x4_gt(raw, v_hi), wasm_i32x4_gt(v_lo, raw));
        if (!wasm_v128_any_true(oob)) {
            wasm_v128_store(out + i, raw);
        } else {
            for (size_t k = 0; k < 4; ++k)
                out[i + k] = sbp_ai_gate_comp(f, unit_off, z[i + k]);
        }
    }
#endif
    for (; i < n; ++i)
        out[i] = sbp_ai_gate_comp(f, unit_off, z[i]);
}

/* 5. Polar RoPE turn (SoA: preserves rho[] identically, wraps theta[] mod 2^16) */
static inline void sbp_ai_rope_turn_n(const uint16_t *theta_in, uint16_t dtheta,
                                      uint16_t *theta_out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_dt = _mm256_set1_epi16((int16_t)dtheta);
    for (; i + 16 <= n; i += 16) {
        __m256i vt = _mm256_loadu_si256((const __m256i *)(const void *)(theta_in + i));
        _mm256_storeu_si256((__m256i *)(void *)(theta_out + i), _mm256_add_epi16(vt, v_dt));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_dt = wasm_u16x8_splat(dtheta);
    for (; i + 8 <= n; i += 8) {
        v128_t vt = wasm_v128_load(theta_in + i);
        wasm_v128_store(theta_out + i, wasm_i16x8_add(vt, v_dt));
    }
#endif
    for (; i < n; ++i)
        theta_out[i] = (uint16_t)(theta_in[i] + dtheta);
}

/* 6. Mirror-safe Softmax accumulation (AVX2 / WASM SIMD128 fast path; switches ONE->MSB before sum) */
static inline uint32_t sbp_ai_softmax_accum_n(const sbp_ai_fmt_t *f, uint32_t sum_off,
                                              const uint32_t *g_geo, size_t n,
                                              int32_t *beta) {
    size_t i = 0u;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_gap  = _mm256_set1_epi32((int32_t)f->gap);
    const __m256i v_top1 = _mm256_set1_epi32((int32_t)f->top + 1);
    const __m256i v_zero = _mm256_setzero_si256();
    __m256i vdisp = v_zero;
    for (; i + 8u <= n; i += 8u) {
        __m256i vg  = _mm256_loadu_si256((const __m256i *)(const void *)(g_geo + i));
        __m256i ok  = _mm256_andnot_si256(_mm256_cmpgt_epi32(v_msb, vg),
                                          _mm256_cmpgt_epi32(v_top1, vg));
        __m256i go  = _mm256_sub_epi32(vg, v_gap);
        __m256i d   = _mm256_sub_epi32(go, v_msb);
        __m256i pos = _mm256_and_si256(ok, _mm256_cmpgt_epi32(d, v_zero));
        vdisp = _mm256_add_epi32(vdisp, _mm256_and_si256(d, pos));
    }
    int32_t d_sum = sbp_hsum_i32(vdisp);
    if (d_sum > 0) {
        int32_t cur_d = (sum_off < f->msb) ? ((int32_t)sum_off + 1 - (int32_t)f->msb)
                                           : ((int32_t)sum_off - (int32_t)f->msb);
        int32_t raw   = (cur_d + d_sum < 0) ? ((int32_t)f->msb - 1 + cur_d + d_sum)
                                            : ((int32_t)f->msb + cur_d + d_sum);
        if (!sbp_ai_is_sentinel(f, sum_off) && raw >= 2 && raw <= (int32_t)f->top) {
            sum_off = (uint32_t)raw;
        } else {
            for (size_t k = 0u; k < i; ++k) sum_off = sbp_ai_softmax_accum(f, sum_off, g_geo[k], beta);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_gap  = wasm_i32x4_splat((int32_t)f->gap);
    const v128_t v_top1 = wasm_i32x4_splat((int32_t)f->top + 1);
    const v128_t v_zero = wasm_i32x4_splat(0);
    v128_t vdisp = v_zero;
    for (; i + 4u <= n; i += 4u) {
        v128_t vg  = wasm_v128_load(g_geo + i);
        v128_t ok  = wasm_v128_andnot(wasm_i32x4_gt(v_top1, vg), wasm_i32x4_gt(v_msb, vg));
        v128_t d   = wasm_i32x4_sub(wasm_i32x4_sub(vg, v_gap), v_msb);
        v128_t pos = wasm_v128_and(ok, wasm_i32x4_gt(d, v_zero));
        vdisp = wasm_i32x4_add(vdisp, wasm_v128_and(d, pos));
    }
    int32_t d_sum = wasm_i32x4_extract_lane(vdisp, 0) + wasm_i32x4_extract_lane(vdisp, 1)
                  + wasm_i32x4_extract_lane(vdisp, 2) + wasm_i32x4_extract_lane(vdisp, 3);
    if (d_sum > 0) {
        int32_t cur_d = (sum_off < f->msb) ? ((int32_t)sum_off + 1 - (int32_t)f->msb)
                                           : ((int32_t)sum_off - (int32_t)f->msb);
        int32_t raw   = (cur_d + d_sum < 0) ? ((int32_t)f->msb - 1 + cur_d + d_sum)
                                            : ((int32_t)f->msb + cur_d + d_sum);
        if (!sbp_ai_is_sentinel(f, sum_off) && raw >= 2 && raw <= (int32_t)f->top) {
            sum_off = (uint32_t)raw;
        } else {
            for (size_t k = 0u; k < i; ++k) sum_off = sbp_ai_softmax_accum(f, sum_off, g_geo[k], beta);
        }
    }
#endif
    for (; i < n; ++i)
        sum_off = sbp_ai_softmax_accum(f, sum_off, g_geo[i], beta);
    return sum_off;
}

/* 6b. Canonical Unified P09B Mirror-Offset Softmax (ONE implementation for ALL of sdk/ml/)
 *     Pure P00F/P09B: ai_softmax_shift on MSB -> off->geo (+gap) -> vadd accum on MSB ->
 *     off->geo (+gap) -> ai_geo_div on ONE. Zero exp(), zero log(), zero corr(), zero float! */

/* Canonical SBP8 Softmax (8-bit working format; AVX2 32-lane max + 8-lane shift/accum/norm) */
static inline void sbp_ai_softmax_sbp8_n(const uint8_t *logits, uint8_t *probs,
                                         size_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    uint32_t max_w = (uint32_t)logits[0];
    size_t mi = 1u;
#if defined(__AVX2__)
    if (n >= 32u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (mi = 32u; mi + 32u <= n; mi += 32u)
            vmax = _mm256_max_epu8(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + mi)));
        __m128i m = _mm_max_epu8(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
        m = _mm_max_epu8(m, _mm_srli_si128(m, 8));
        m = _mm_max_epu8(m, _mm_srli_si128(m, 4));
        m = _mm_max_epu8(m, _mm_srli_si128(m, 2));
        m = _mm_max_epu8(m, _mm_srli_si128(m, 1));
        max_w = (uint32_t)(uint8_t)_mm_cvtsi128_si32(m);
    }
#endif
    for (; mi < n; ++mi) if (logits[mi] > max_w) max_w = logits[mi];

    uint32_t sum_off = f.msb;
    size_t i = 0u;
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
            __m256i vx   = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(logits + i)));
            __m256i sent = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vx), _mm256_cmpgt_epi32(vx, v_top));
            __m256i sh_w = sbp_vadd_i32_avx2(v_msb, v_2mp_m2, vx, v_nb);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, sh_w), _mm256_cmpgt_epi32(sh_w, v_top));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                __m256i vg  = _mm256_add_epi32(sh_w, v_gap);
                __m256i ok  = _mm256_andnot_si256(_mm256_cmpgt_epi32(v_msb, vg), _mm256_cmpgt_epi32(v_top1, vg));
                vg = _mm256_and_si256(vg, ok);
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(vg), _mm256_extracti128_si256(vg, 1));
                __m128i p8  = _mm_packus_epi16(p16, p16);
                _mm_storel_epi64((__m128i *)(void *)(probs + i), p8);
                __m256i dg  = _mm256_and_si256(_mm256_sub_epi32(vg, v_msb), ok);
                vdisp = _mm256_add_epi32(vdisp, _mm256_and_si256(dg, _mm256_cmpgt_epi32(dg, v_zero)));
            } else {
                for (size_t k = 0u; k < 8u; ++k) {
                    uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i + k], max_w);
                    uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
                    if (g < f.msb || g > f.top) g = 0u;
                    probs[i + k] = (uint8_t)g;
                    sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
                }
            }
        }
        int32_t d_sum = sbp_hsum_i32(vdisp);
        if (d_sum > 0) {
            if (sum_off >= f.msb && sum_off + (uint32_t)d_sum <= f.top) {
                sum_off += (uint32_t)d_sum;
            } else {
                sum_off = f.msb;
                for (size_t k = 0u; k < i; ++k) sum_off = sbp_ai_softmax_accum(&f, sum_off, (uint32_t)probs[k], beta);
            }
        }
    }
#endif
    for (; i < n; ++i) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        if (g < f.msb || g > f.top) g = 0u;
        probs[i] = (uint8_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }

    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    size_t m = 0u;
#if defined(__AVX2__)
    if (!sbp_ai_is_sentinel(&f, sum_geo) && sum_geo >= f.msb) {
        const __m256i v_sg   = _mm256_set1_epi32((int32_t)sum_geo);
        const __m256i v_one  = _mm256_set1_epi32((int32_t)f.one);
        const __m256i v_msb  = _mm256_set1_epi32((int32_t)f.msb);
        const __m256i v_top  = _mm256_set1_epi32((int32_t)f.top);
        const __m256i v_zero = _mm256_setzero_si256();
        for (; m + 8u <= n; m += 8u) {
            __m256i vp   = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(probs + m)));
            __m256i is_z = _mm256_cmpeq_epi32(vp, v_zero);
            __m256i raw  = _mm256_add_epi32(_mm256_sub_epi32(vp, v_sg), v_one);
            __m256i oob  = _mm256_andnot_si256(is_z, _mm256_or_si256(_mm256_cmpgt_epi32(v_msb, raw),
                                                                     _mm256_cmpgt_epi32(raw, v_top)));
            if (_mm256_movemask_epi8(oob) == 0) {
                __m256i res = _mm256_andnot_si256(is_z, raw);
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(res), _mm256_extracti128_si256(res, 1));
                __m128i p8  = _mm_packus_epi16(p16, p16);
                _mm_storel_epi64((__m128i *)(void *)(probs + m), p8);
            } else {
                for (size_t k = 0u; k < 8u; ++k)
                    probs[m + k] = (uint8_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m + k], sum_geo, beta);
            }
        }
    }
#endif
    for (; m < n; ++m)
        probs[m] = (uint8_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m], sum_geo, beta);
}

/* Canonical SBP16 Softmax (with optional attention sink; same P09B mirror-offset core) */
static inline void sbp_ai_softmax_u16_n(const uint16_t *logits, uint16_t *probs,
                                        size_t n, int has_sink, uint16_t sink_score,
                                        int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp16();
    uint32_t max_w = has_sink ? (uint32_t)sink_score : (uint32_t)logits[0];
    size_t mi = has_sink ? 0u : 1u;
#if defined(__AVX2__)
    if (n >= 16u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (mi = 16u; mi + 16u <= n; mi += 16u)
            vmax = _mm256_max_epu16(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + mi)));
        __m128i r = _mm_max_epu16(_mm256_castsi256_si128(vmax), _mm256_extracti128_si256(vmax, 1));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 8));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 4));
        r = _mm_max_epu16(r, _mm_srli_si128(r, 2));
        uint32_t mv = (uint32_t)(uint16_t)_mm_cvtsi128_si32(r);
        if (mv > max_w) max_w = mv;
    }
#endif
    for (; mi < n; ++mi) if (logits[mi] > max_w) max_w = logits[mi];

    uint32_t sg = 0u;
    uint32_t sum_off = f.msb;
    if (has_sink) {
        uint32_t sd = sbp_ai_softmax_shift(&f, (uint32_t)sink_score, max_w);
        sg = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sd);
        if (sg < f.msb || sg > f.top) sg = 0u;
        sum_off = sbp_ai_softmax_accum(&f, f.msb, sg, beta);
    }

    size_t i = 0u;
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
            __m256i vx   = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(logits + i)));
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
                for (size_t k = 0u; k < 8u; ++k) {
                    uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i + k], max_w);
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
                sum_off = has_sink ? sbp_ai_softmax_accum(&f, f.msb, sg, beta) : f.msb;
                for (size_t k = 0u; k < i; ++k) sum_off = sbp_ai_softmax_accum(&f, sum_off, (uint32_t)probs[k], beta);
            }
        }
    }
#endif
    for (; i < n; ++i) {
        uint32_t d = sbp_ai_softmax_shift(&f, (uint32_t)logits[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        if (g < f.msb || g > f.top) g = 0u;
        probs[i] = (uint16_t)g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }

    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    size_t m = 0u;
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
                for (size_t k = 0u; k < 8u; ++k)
                    probs[m + k] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m + k], sum_geo, beta);
            }
        }
    }
#endif
    for (; m < n; ++m)
        probs[m] = (uint16_t)sbp_ai_softmax_norm(&f, (uint32_t)probs[m], sum_geo, beta);
}

/* Canonical unpacked uint32_t-lane P09B Softmax (SBP8 or SBP16 via sbp_ai_fmt_t) */
static inline void sbp_ai_softmax_n(const sbp_ai_fmt_t *f, const uint32_t *logits,
                                    uint32_t *probs, size_t n, int32_t *beta) {
    if (n == 0u) return;
    uint32_t max_w = logits[0];
    size_t i = 1u;
#if defined(__AVX2__)
    if (n >= 8u) {
        __m256i vmax = _mm256_loadu_si256((const __m256i *)(const void *)logits);
        for (i = 8u; i + 8u <= n; i += 8u)
            vmax = _mm256_max_epu32(vmax, _mm256_loadu_si256((const __m256i *)(const void *)(logits + i)));
        uint32_t vmax_s = sbp_hmax_u32(vmax);
        if (vmax_s > max_w) max_w = vmax_s;
    }
#elif defined(__wasm_simd128__)
    if (n >= 4u) {
        v128_t vmax = wasm_v128_load(logits);
        for (i = 4u; i + 4u <= n; i += 4u)
            vmax = wasm_u32x4_max(vmax, wasm_v128_load(logits + i));
        uint32_t m0 = wasm_u32x4_extract_lane(vmax, 0), m1 = wasm_u32x4_extract_lane(vmax, 1);
        uint32_t m2 = wasm_u32x4_extract_lane(vmax, 2), m3 = wasm_u32x4_extract_lane(vmax, 3);
        if (m0 > max_w) max_w = m0;
        if (m1 > max_w) max_w = m1;
        if (m2 > max_w) max_w = m2;
        if (m3 > max_w) max_w = m3;
    }
#endif
    for (; i < n; ++i) if (logits[i] > max_w) max_w = logits[i];

    sbp_ai_softmax_shift_n(f, logits, max_w, probs, n);

    uint32_t sum_off = f->msb;
    size_t j = 0u;
#if defined(__AVX2__)
    const __m256i v_gap  = _mm256_set1_epi32((int32_t)f->gap);
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f->top);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f->one);
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_top1 = _mm256_add_epi32(v_top, _mm256_set1_epi32(1));
    __m256i vdisp = v_zero;
    for (; j + 8u <= n; j += 8u) {
        __m256i vd = _mm256_loadu_si256((const __m256i *)(const void *)(probs + j));
        __m256i vg = _mm256_add_epi32(vd, v_gap);
        __m256i ok = _mm256_andnot_si256(_mm256_cmpgt_epi32(v_msb, vg), _mm256_cmpgt_epi32(v_top1, vg));
        vg = _mm256_and_si256(vg, ok);
        _mm256_storeu_si256((__m256i *)(void *)(probs + j), vg);
        __m256i dg = _mm256_and_si256(_mm256_sub_epi32(vg, v_msb), ok);
        vdisp = _mm256_add_epi32(vdisp, _mm256_and_si256(dg, _mm256_cmpgt_epi32(dg, v_zero)));
    }
    int32_t disp_acc = sbp_hsum_i32(vdisp);
    if (disp_acc != 0) {
        int32_t sw = (int32_t)f->msb + disp_acc;
        if (sw > (int32_t)f->top) sw = (int32_t)f->top;
        sum_off = sbp_ai_lin_add(f, sum_off, (uint32_t)sw, beta);
    }
#elif defined(__wasm_simd128__)
    const v128_t v_gap  = wasm_i32x4_splat((int32_t)f->gap);
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_top1 = wasm_i32x4_splat((int32_t)f->top + 1);
    const v128_t v_one  = wasm_i32x4_splat((int32_t)f->one);
    const v128_t v_zero = wasm_i32x4_splat(0);
    v128_t vdisp = v_zero;
    for (; j + 4u <= n; j += 4u) {
        v128_t vd = wasm_v128_load(probs + j);
        v128_t vg = wasm_i32x4_add(vd, v_gap);
        v128_t ok = wasm_v128_andnot(wasm_i32x4_gt(v_top1, vg), wasm_i32x4_gt(v_msb, vg));
        vg = wasm_v128_and(vg, ok);
        wasm_v128_store(probs + j, vg);
        v128_t dg = wasm_v128_and(wasm_i32x4_sub(vg, v_msb), ok);
        vdisp = wasm_i32x4_add(vdisp, wasm_v128_and(dg, wasm_i32x4_gt(dg, v_zero)));
    }
    int32_t disp_acc = wasm_i32x4_extract_lane(vdisp, 0) + wasm_i32x4_extract_lane(vdisp, 1)
                     + wasm_i32x4_extract_lane(vdisp, 2) + wasm_i32x4_extract_lane(vdisp, 3);
    if (disp_acc != 0) {
        int32_t sw = (int32_t)f->msb + disp_acc;
        if (sw > (int32_t)f->top) sw = (int32_t)f->top;
        sum_off = sbp_ai_lin_add(f, sum_off, (uint32_t)sw, beta);
    }
#endif
    for (; j < n; ++j) {
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)probs[j]);
        if (g < f->msb || g > f->top) g = 0u;
        probs[j] = g;
        sum_off = sbp_ai_softmax_accum(f, sum_off, g, beta);
    }

    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)sum_off);
    size_t m = 0u;
#if defined(__AVX2__)
    const __m256i v_sg   = _mm256_set1_epi32((int32_t)sum_geo);
    const __m256i v_min2 = _mm256_set1_epi32(2);
    const __m256i v_hi   = _mm256_set1_epi32((int32_t)f->top);
    const __m256i v_msk  = _mm256_set1_epi32((int32_t)f->mask);
    for (; m + 8u <= n; m += 8u) {
        __m256i vp = _mm256_loadu_si256((const __m256i *)(const void *)(probs + m));
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(vp, v_zero), _mm256_cmpeq_epi32(vp, _mm256_set1_epi32(1))),
            _mm256_or_si256(_mm256_cmpeq_epi32(vp, _mm256_set1_epi32((int32_t)(f->mask - 1u))), _mm256_cmpeq_epi32(vp, v_msk)));
        __m256i raw = _mm256_add_epi32(_mm256_sub_epi32(vp, v_sg), v_one);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(v_min2, raw), _mm256_cmpgt_epi32(raw, v_hi));
        if (_mm256_movemask_epi8(_mm256_andnot_si256(sent, oob)) == 0) {
            raw = _mm256_blendv_epi8(raw, vp, sent);
            _mm256_storeu_si256((__m256i *)(void *)(probs + m), raw);
        } else {
            for (size_t k = 0u; k < 8u; ++k) probs[m + k] = sbp_ai_softmax_norm(f, probs[m + k], sum_geo, beta);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_sg   = wasm_i32x4_splat((int32_t)sum_geo);
    const v128_t v_min2 = wasm_i32x4_splat(2);
    const v128_t v_hi   = wasm_i32x4_splat((int32_t)f->top);
    const v128_t v_msk  = wasm_i32x4_splat((int32_t)f->mask);
    for (; m + 4u <= n; m += 4u) {
        v128_t vp = wasm_v128_load(probs + m);
        v128_t sent = wasm_v128_or(
            wasm_v128_or(wasm_i32x4_eq(vp, v_zero), wasm_i32x4_eq(vp, wasm_i32x4_splat(1))),
            wasm_v128_or(wasm_i32x4_eq(vp, wasm_i32x4_splat((int32_t)(f->mask - 1u))), wasm_i32x4_eq(vp, v_msk)));
        v128_t raw = wasm_i32x4_add(wasm_i32x4_sub(vp, v_sg), v_one);
        v128_t oob = wasm_v128_or(wasm_i32x4_gt(v_min2, raw), wasm_i32x4_gt(raw, v_hi));
        if (!wasm_v128_any_true(wasm_v128_andnot(oob, sent))) {
            wasm_v128_store(probs + m, wasm_v128_bitselect(vp, raw, sent));
        } else {
            for (size_t k = 0u; k < 4u; ++k) probs[m + k] = sbp_ai_softmax_norm(f, probs[m + k], sum_geo, beta);
        }
    }
#endif
    for (; m < n; ++m)
        probs[m] = sbp_ai_softmax_norm(f, probs[m], sum_geo, beta);
}

/* 7. DenseMAC dot product (signed geo mul on ONE -> explicit geo_to_off -> MSB sum) */
static inline uint32_t sbp_ai_dot_n(const sbp_ai_fmt_t *f, uint32_t acc,
                                    const uint32_t *w, const uint32_t *x,
                                    size_t k_len, int32_t *beta) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f->one);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)f->mask);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f->top);
    const __m256i v_zero = _mm256_setzero_si256();
    for (; i + 8 <= k_len; i += 8) {
        __m256i vw = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i vx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        /* Branchless 0u zero-sentinel mask; only NaN/INF (1, top+1, mask) triggers scalar fallback */
        __m256i v_1   = _mm256_set1_epi32(1);
        __m256i v_inf = _mm256_set1_epi32((int32_t)(f->mask - 1u));
        __m256i z_any = _mm256_or_si256(_mm256_cmpeq_epi32(vw, v_zero), _mm256_cmpeq_epi32(vx, v_zero));
        __m256i bad_s = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(vw, v_mask), _mm256_cmpeq_epi32(vx, v_mask)),
            _mm256_or_si256(
                _mm256_or_si256(_mm256_cmpeq_epi32(vw, v_1), _mm256_cmpeq_epi32(vx, v_1)),
                _mm256_or_si256(_mm256_cmpeq_epi32(vw, v_inf), _mm256_cmpeq_epi32(vx, v_inf))));
        __m256i sw = _mm256_cmpgt_epi32(v_msb, vw);
        __m256i sx = _mm256_cmpgt_epi32(v_msb, vx);
        __m256i mw = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sw);
        __m256i mx = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sx);
        __m256i rg = _mm256_sub_epi32(_mm256_add_epi32(mw, mx), v_one);
        __m256i oob = _mm256_andnot_si256(z_any,
                          _mm256_or_si256(_mm256_cmpgt_epi32(rg, v_top),
                                          _mm256_cmpgt_epi32(v_msb, rg)));
        if (_mm256_movemask_epi8(_mm256_or_si256(bad_s, oob)) == 0) {
            __m256i neg  = _mm256_xor_si256(sw, sx);
            __m256i dmag = _mm256_sub_epi32(rg, v_one);
            __m256i d    = _mm256_andnot_si256(z_any,
                               _mm256_blendv_epi8(dmag, _mm256_sub_epi32(v_zero, dmag), neg));
            int32_t blk  = sbp_hsum_i32(d);
            int32_t acc_d = (acc < f->msb) ? ((int32_t)acc + 1 - (int32_t)f->msb)
                                           : ((int32_t)acc - (int32_t)f->msb);
            int32_t d_new = acc_d + blk;
            int32_t raw   = (d_new < 0) ? ((int32_t)f->msb - 1 + d_new)
                                        : ((int32_t)f->msb + d_new);
            if (raw >= 2 && raw <= (int32_t)f->top) {
                acc = (uint32_t)raw;
            } else {
                for (size_t lane = 0; lane < 8; ++lane)
                    acc = sbp_ai_dense_mac(f, acc, w[i + lane], x[i + lane], beta);
            }
        } else {
            for (size_t lane = 0; lane < 8; ++lane)
                acc = sbp_ai_dense_mac(f, acc, w[i + lane], x[i + lane], beta);
        }
    }
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_one  = wasm_i32x4_splat((int32_t)f->one);
    const v128_t v_mask = wasm_i32x4_splat((int32_t)f->mask);
    const v128_t v_top  = wasm_i32x4_splat((int32_t)f->top);
    const v128_t v_zero = wasm_i32x4_splat(0);
    for (; i + 4 <= k_len; i += 4) {
        v128_t vw = wasm_v128_load(w + i);
        v128_t vx = wasm_v128_load(x + i);
        v128_t sent = wasm_v128_or(
            wasm_v128_or(wasm_i32x4_eq(vw, v_zero), wasm_i32x4_eq(vw, v_mask)),
            wasm_v128_or(wasm_i32x4_eq(vx, v_zero), wasm_i32x4_eq(vx, v_mask)));
        v128_t sw = wasm_u32x4_lt(vw, v_msb);
        v128_t sx = wasm_u32x4_lt(vx, v_msb);
        v128_t mw = wasm_v128_bitselect(wasm_i32x4_sub(v_mask, vw), vw, sw);
        v128_t mx = wasm_v128_bitselect(wasm_i32x4_sub(v_mask, vx), vx, sx);
        v128_t rg = wasm_i32x4_sub(wasm_i32x4_add(mw, mx), v_one);
        v128_t oob = wasm_v128_or(wasm_u32x4_gt(rg, v_top), wasm_u32x4_lt(rg, v_msb));
        if (!wasm_v128_any_true(wasm_v128_or(sent, oob))) {
            v128_t neg  = wasm_v128_xor(sw, sx);
            v128_t dmag = wasm_i32x4_sub(rg, v_one);
            v128_t d    = wasm_v128_bitselect(wasm_i32x4_sub(v_zero, dmag), dmag, neg);
            int32_t tmp[4];
            wasm_v128_store(tmp, d);
            int32_t blk = tmp[0] + tmp[1] + tmp[2] + tmp[3];
            int32_t acc_d = (acc < f->msb) ? ((int32_t)acc + 1 - (int32_t)f->msb)
                                           : ((int32_t)acc - (int32_t)f->msb);
            int32_t d_new = acc_d + blk;
            int32_t raw   = (d_new < 0) ? ((int32_t)f->msb - 1 + d_new)
                                        : ((int32_t)f->msb + d_new);
            if (raw >= 2 && raw <= (int32_t)f->top) {
                acc = (uint32_t)raw;
            } else {
                for (size_t lane = 0; lane < 4; ++lane)
                    acc = sbp_ai_dense_mac(f, acc, w[i + lane], x[i + lane], beta);
            }
        } else {
            for (size_t lane = 0; lane < 4; ++lane)
                acc = sbp_ai_dense_mac(f, acc, w[i + lane], x[i + lane], beta);
        }
    }
#endif
    for (; i < k_len; ++i)
        acc = sbp_ai_dense_mac(f, acc, w[i], x[i], beta);
    return acc;
}

/* 8. GEMV: y[m] = dot(W[m, 0..K-1], x[0..K-1]) + bias[m] (or msb if bias==NULL) */
static inline void sbp_ai_gemv_n(const sbp_ai_fmt_t *f,
                                 const uint32_t *W, const uint32_t *x,
                                 const uint32_t *bias, uint32_t *y,
                                 size_t M, size_t K, int32_t *beta) {
    for (size_t m = 0; m < M; ++m) {
        uint32_t acc = bias ? bias[m] : f->msb;
        y[m] = sbp_ai_dot_n(f, acc, W + m * K, x, K, beta);
    }
}

/* 9. GEMM (row-major W[M,K] x B_T[N,K] -> Y[M,N], contiguous SIMD rows) */
static inline void sbp_ai_gemm_nt(const sbp_ai_fmt_t *f,
                                  const uint32_t *W, const uint32_t *B_T,
                                  uint32_t *Y, size_t M, size_t K, size_t N,
                                  int32_t *beta) {
    for (size_t m = 0; m < M; ++m) {
        const uint32_t *w_row = W + m * K;
        uint32_t *y_row = Y + m * N;
        for (size_t n = 0; n < N; ++n) {
            y_row[n] = sbp_ai_dot_n(f, f->msb, w_row, B_T + n * K, K, beta);
        }
    }
}

/* 10. Packed SBP8 dot/GEMV/GEMM (uint8_t, msb=0x80, one=0xC0, mask=0xFF) */
static inline int32_t sbp_ai_dot_sbp8_n(const uint8_t *w, const uint8_t *x, size_t k_len) {
    int32_t acc = 0;
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi8((char)0x80u);
    const __m256i v_one  = _mm256_set1_epi8((char)0xC0u);
    const __m256i v_mask = _mm256_set1_epi8((char)0xFFu);
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_o16  = _mm256_set1_epi16(1);
    __m256i vacc = v_zero;
    for (; i + 32 <= k_len; i += 32) {
        __m256i vw = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i vx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        /* Sign bit is MSB (1 = positive, 0 = negative in SBP8) */
        __m256i sw  = _mm256_cmpgt_epi8(v_zero, vw); /* true when bit7==1 (positive) */
        __m256i sx  = _mm256_cmpgt_epi8(v_zero, vx);
        __m256i mw  = _mm256_blendv_epi8(_mm256_xor_si256(vw, v_mask), vw, sw);
        __m256i mx  = _mm256_blendv_epi8(_mm256_xor_si256(vx, v_mask), vx, sx);
        __m256i neg = _mm256_xor_si256(sw, sx);
        /* Unsigned displacement magnitude around one=0xC0 (saturating in 8b lane) */
        __m256i dw  = _mm256_sub_epi8(mw, v_one);
        __m256i dx  = _mm256_sub_epi8(mx, v_one);
        /* Widen to 16-bit before add/negate to prevent INT8_MIN (-128) wrap */
        __m256i dw_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(dw));
        __m256i dx_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(dx));
        __m256i dw_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(dw, 1));
        __m256i dx_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(dx, 1));
        __m256i neg_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(neg));
        __m256i neg_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(neg, 1));
        __m256i dm_lo = _mm256_add_epi16(dw_lo, dx_lo);
        __m256i dm_hi = _mm256_add_epi16(dw_hi, dx_hi);
        dm_lo = _mm256_sub_epi16(_mm256_xor_si256(dm_lo, neg_lo), neg_lo);
        dm_hi = _mm256_sub_epi16(_mm256_xor_si256(dm_hi, neg_hi), neg_hi);
        __m256i sum16 = _mm256_add_epi16(dm_lo, dm_hi);
        vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(sum16, v_o16));
    }
    acc += sbp_hsum_i32(vacc);
    (void)v_msb;
#elif defined(__wasm_simd128__)
    const v128_t v_one  = wasm_i8x16_splat((char)0xC0u);
    const v128_t v_mask = wasm_i8x16_splat((char)0xFFu);
    const v128_t v_zero = wasm_i8x16_splat(0);
    v128_t vacc = wasm_i32x4_splat(0);
    for (; i + 16 <= k_len; i += 16) {
        v128_t vw  = wasm_v128_load(w + i);
        v128_t vx  = wasm_v128_load(x + i);
        v128_t sw  = wasm_i8x16_lt(vw, v_zero);
        v128_t sx  = wasm_i8x16_lt(vx, v_zero);
        v128_t mw  = wasm_v128_bitselect(vw, wasm_v128_xor(vw, v_mask), sw);
        v128_t mx  = wasm_v128_bitselect(vx, wasm_v128_xor(vx, v_mask), sx);
        v128_t neg = wasm_v128_xor(sw, sx);
        v128_t dm  = wasm_i8x16_add(wasm_i8x16_sub(mw, v_one), wasm_i8x16_sub(mx, v_one));
        v128_t sdm = wasm_v128_bitselect(wasm_i8x16_sub(v_zero, dm), dm, neg);
        v128_t s16 = wasm_i16x8_extadd_pairwise_i8x16(sdm);
        vacc = wasm_i32x4_add(vacc, wasm_i32x4_extadd_pairwise_i16x8(s16));
    }
    acc += wasm_i32x4_extract_lane(vacc, 0) + wasm_i32x4_extract_lane(vacc, 1)
         + wasm_i32x4_extract_lane(vacc, 2) + wasm_i32x4_extract_lane(vacc, 3);
#endif
    for (; i < k_len; ++i) {
        uint8_t wi = w[i], xi = x[i];
        int sw = (wi >= 0x80u), sx = (xi >= 0x80u);
        uint8_t mw = sw ? wi : (uint8_t)(0xFFu ^ wi);
        uint8_t mx = sx ? xi : (uint8_t)(0xFFu ^ xi);
        int8_t dm = (int8_t)((uint8_t)(mw - 0xC0u) + (uint8_t)(mx - 0xC0u));
        acc += (sw ^ sx) ? -(int32_t)dm : (int32_t)dm;
    }
    return acc;
}

static inline void sbp_ai_gemv_sbp8_n(const uint8_t *W, const uint8_t *x,
                                      int32_t *y, size_t M, size_t K) {
    for (size_t m = 0; m < M; ++m)
        y[m] = sbp_ai_dot_sbp8_n(W + m * K, x, K);
}

static inline void sbp_ai_gemm_sbp8_nt(const uint8_t *W, const uint8_t *B_T,
                                       int32_t *Y, size_t M, size_t K, size_t N) {
    for (size_t m = 0; m < M; ++m) {
        const uint8_t *wr = W + m * K;
        int32_t *yr = Y + m * N;
        for (size_t n = 0; n < N; ++n)
            yr[n] = sbp_ai_dot_sbp8_n(wr, B_T + n * K, K);
    }
}

/* 10b. Packed SBP4 dot/GEMV/GEMM (2 nibbles/byte: lo=even, hi=odd; msb=0x8, one=0xC, mask=0xF)
 *      Exact sign-mirror semantics matching P09B.ai_dense_mac & sbp_ai_dot_sbp8_n. */
static inline int32_t sbp_ai_dot_sbp4_n(const uint8_t *w, const uint8_t *x, size_t k_len) {
    const size_t kb = k_len >> 1;
    int32_t acc = 0;
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_0f  = _mm256_set1_epi8(0x0F);
    const __m256i v_7   = _mm256_set1_epi8(0x07);
    const __m256i v_one = _mm256_set1_epi8(0x0C);
    const __m256i v_o16 = _mm256_set1_epi16(1);
    __m256i vacc = _mm256_setzero_si256();
    for (; i + 32 <= kb; i += 32) {
        __m256i rw = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i rx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));

        /* Low nibbles (even indices) */
        __m256i wl = _mm256_and_si256(rw, v_0f);
        __m256i xl = _mm256_and_si256(rx, v_0f);
        __m256i swl = _mm256_cmpgt_epi8(wl, v_7);
        __m256i sxl = _mm256_cmpgt_epi8(xl, v_7);
        __m256i mwl = _mm256_blendv_epi8(_mm256_xor_si256(wl, v_0f), wl, swl);
        __m256i mxl = _mm256_blendv_epi8(_mm256_xor_si256(xl, v_0f), xl, sxl);
        __m256i negl = _mm256_xor_si256(swl, sxl);
        __m256i dml = _mm256_add_epi8(_mm256_sub_epi8(mwl, v_one), _mm256_sub_epi8(mxl, v_one));
        __m256i sdml = _mm256_sub_epi8(_mm256_xor_si256(dml, negl), negl);

        /* High nibbles (odd indices) */
        __m256i wh = _mm256_and_si256(_mm256_srli_epi16(rw, 4), v_0f);
        __m256i xh = _mm256_and_si256(_mm256_srli_epi16(rx, 4), v_0f);
        __m256i swh = _mm256_cmpgt_epi8(wh, v_7);
        __m256i sxh = _mm256_cmpgt_epi8(xh, v_7);
        __m256i mwh = _mm256_blendv_epi8(_mm256_xor_si256(wh, v_0f), wh, swh);
        __m256i mxh = _mm256_blendv_epi8(_mm256_xor_si256(xh, v_0f), xh, sxh);
        __m256i negh = _mm256_xor_si256(swh, sxh);
        __m256i dmh = _mm256_add_epi8(_mm256_sub_epi8(mwh, v_one), _mm256_sub_epi8(mxh, v_one));
        __m256i sdmh = _mm256_sub_epi8(_mm256_xor_si256(dmh, negh), negh);

        /* Sum pair in int8 ([-16, +12]), widen to int16, accumulate in vector i32 */
        __m256i sp = _mm256_add_epi8(sdml, sdmh);
        __m256i lo16 = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(sp));
        __m256i hi16 = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(sp, 1));
        vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(_mm256_add_epi16(lo16, hi16), v_o16));
    }
    acc += sbp_hsum_i32(vacc);
#elif defined(__wasm_simd128__)
    const v128_t v_0f  = wasm_i8x16_splat(0x0F);
    const v128_t v_7   = wasm_i8x16_splat(0x07);
    const v128_t v_one = wasm_i8x16_splat(0x0C);
    v128_t vacc = wasm_i32x4_splat(0);
    for (; i + 16 <= kb; i += 16) {
        v128_t rw = wasm_v128_load(w + i);
        v128_t rx = wasm_v128_load(x + i);
        v128_t wl = wasm_v128_and(rw, v_0f), xl = wasm_v128_and(rx, v_0f);
        v128_t swl = wasm_i8x16_gt(wl, v_7), sxl = wasm_i8x16_gt(xl, v_7);
        v128_t mwl = wasm_v128_bitselect(wl, wasm_v128_xor(wl, v_0f), swl);
        v128_t mxl = wasm_v128_bitselect(xl, wasm_v128_xor(xl, v_0f), sxl);
        v128_t negl = wasm_v128_xor(swl, sxl);
        v128_t dml = wasm_i8x16_add(wasm_i8x16_sub(mwl, v_one), wasm_i8x16_sub(mxl, v_one));
        v128_t sdml = wasm_i8x16_sub(wasm_v128_xor(dml, negl), negl);

        v128_t wh = wasm_v128_and(wasm_u16x8_shr(rw, 4), v_0f), xh = wasm_v128_and(wasm_u16x8_shr(rx, 4), v_0f);
        v128_t swh = wasm_i8x16_gt(wh, v_7), sxh = wasm_i8x16_gt(xh, v_7);
        v128_t mwh = wasm_v128_bitselect(wh, wasm_v128_xor(wh, v_0f), swh);
        v128_t mxh = wasm_v128_bitselect(xh, wasm_v128_xor(xh, v_0f), sxh);
        v128_t negh = wasm_v128_xor(swh, sxh);
        v128_t dmh = wasm_i8x16_add(wasm_i8x16_sub(mwh, v_one), wasm_i8x16_sub(mxh, v_one));
        v128_t sdmh = wasm_i8x16_sub(wasm_v128_xor(dmh, negh), negh);

        v128_t sp = wasm_i8x16_add(sdml, sdmh);
        vacc = wasm_i32x4_add(vacc, wasm_i32x4_extadd_pairwise_i16x8(wasm_i16x8_extadd_pairwise_i8x16(sp)));
    }
    acc += wasm_i32x4_extract_lane(vacc, 0) + wasm_i32x4_extract_lane(vacc, 1)
         + wasm_i32x4_extract_lane(vacc, 2) + wasm_i32x4_extract_lane(vacc, 3);
#endif
    for (; i < kb; ++i) {
        uint8_t wb = w[i], xb = x[i];
        uint8_t wl = wb & 0x0Fu, xl = xb & 0x0Fu;
        int swl = (wl >= 0x08u), sxl = (xl >= 0x08u);
        int32_t mwl = (int32_t)(swl ? wl : (0x0Fu ^ wl));
        int32_t mxl = (int32_t)(sxl ? xl : (0x0Fu ^ xl));
        int32_t dml = (mwl - 0x0C) + (mxl - 0x0C);
        acc += (swl ^ sxl) ? -dml : dml;

        uint8_t wh = (uint8_t)(wb >> 4), xh = (uint8_t)(xb >> 4);
        int swh = (wh >= 0x08u), sxh = (xh >= 0x08u);
        int32_t mwh = (int32_t)(swh ? wh : (0x0Fu ^ wh));
        int32_t mxh = (int32_t)(sxh ? xh : (0x0Fu ^ xh));
        int32_t dmh = (mwh - 0x0C) + (mxh - 0x0C);
        acc += (swh ^ sxh) ? -dmh : dmh;
    }
    if (k_len & 1u) {
        uint8_t wl = w[kb] & 0x0Fu, xl = x[kb] & 0x0Fu;
        int swl = (wl >= 0x08u), sxl = (xl >= 0x08u);
        int32_t mwl = (int32_t)(swl ? wl : (0x0Fu ^ wl));
        int32_t mxl = (int32_t)(sxl ? xl : (0x0Fu ^ xl));
        int32_t dml = (mwl - 0x0C) + (mxl - 0x0C);
        acc += (swl ^ sxl) ? -dml : dml;
    }
    return acc;
}

static inline void sbp_ai_gemv_sbp4_n(const uint8_t *W, const uint8_t *x,
                                      int32_t *y, size_t M, size_t K) {
    const size_t kb = K >> 1;
    for (size_t m = 0; m < M; ++m)
        y[m] = sbp_ai_dot_sbp4_n(W + m * kb, x, K);
}

static inline void sbp_ai_gemm_sbp4_nt(const uint8_t *W, const uint8_t *B_T,
                                       int32_t *Y, size_t M, size_t K, size_t N) {
    const size_t kb = K >> 1;
    for (size_t m = 0; m < M; ++m) {
        const uint8_t *wr = W + m * kb;
        int32_t *yr = Y + m * N;
        for (size_t n = 0; n < N; ++n)
            yr[n] = sbp_ai_dot_sbp4_n(wr, B_T + n * kb, K);
    }
}

/* 11. Packed Polar8 (4:4 = high nibble rho[0..15], low nibble theta[0..15])
 *     Exact wrap-free S^1_4 phase turn: theta' = (theta + dtheta) & 0xF */
static inline void sbp_ai_polar8_turn_n(const uint8_t *p_in, uint8_t dtheta4,
                                        uint8_t *p_out, size_t n) {
    const uint8_t dt = (uint8_t)(dtheta4 & 0x0Fu);
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_hi = _mm256_set1_epi8((char)0xF0u);
    const __m256i v_lo = _mm256_set1_epi8((char)0x0Fu);
    const __m256i v_dt = _mm256_set1_epi8((char)dt);
    for (; i + 32 <= n; i += 32) {
        __m256i vp = _mm256_loadu_si256((const __m256i *)(const void *)(p_in + i));
        __m256i rh = _mm256_and_si256(vp, v_hi);
        __m256i th = _mm256_and_si256(_mm256_add_epi8(_mm256_and_si256(vp, v_lo), v_dt), v_lo);
        _mm256_storeu_si256((__m256i *)(void *)(p_out + i), _mm256_or_si256(rh, th));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_hi = wasm_i8x16_splat((char)0xF0u);
    const v128_t v_lo = wasm_i8x16_splat((char)0x0Fu);
    const v128_t v_dt = wasm_i8x16_splat((char)dt);
    for (; i + 16 <= n; i += 16) {
        v128_t vp = wasm_v128_load(p_in + i);
        v128_t rh = wasm_v128_and(vp, v_hi);
        v128_t th = wasm_v128_and(wasm_i8x16_add(wasm_v128_and(vp, v_lo), v_dt), v_lo);
        wasm_v128_store(p_out + i, wasm_v128_or(rh, th));
    }
#endif
    for (; i < n; ++i)
        p_out[i] = (uint8_t)((p_in[i] & 0xF0u) | ((p_in[i] + dt) & 0x0Fu));
}

/* 12. 3-Stage Hoisted Superblock GEMM (engine/P07J_SuperblockScale.v)
 *     Stage 1 (hot loop): multiply on ONE mirror  -> d_prod = (w - ONE) + (x - ONE)
 *     Stage 2 (hot loop): sum on MSB mirror       -> acc_d += d_prod (zero rebase in loop!)
 *     Stage 3 (epilogue): resolve hoisted factor  -> (scale_w + scale_x) * Q once
 *     Exact 0-LSB match with per-op scaled dot product (zero float/double/libm). */
/* ========================================================================= */
/* 13. ONE Unified SBP Microkernel Primitive (matches HW single-ALU design)  */
/*     Every SBP format (SBP16, SBP8, Polar16, Polar8) routes through ONE    */
/*     branchless mirror-relative displacement op parameterized solely by    */
/*     (msb, one, q, is_polar, phase_mask). Zero float/double/FMA.           */
/* ========================================================================= */
typedef struct {
    uint16_t msb;        /* sign mirror (0x8000 for SBP16, 0x0080 for SBP8)   */
    uint16_t one;        /* unit mirror (0xC000 for SBP16, 0x00C0 for SBP8)   */
    uint16_t mask;       /* word mask   (0xFFFF for SBP16, 0x00FF for SBP8)   */
    uint16_t phase_mask; /* phase wrap  (0x0000 for linear, 0xFF/0x0F polar)  */
    uint8_t  signed_op;  /* 1 = sign-mirror XNOR fold, 0 = wrap-free unsigned */
} sbp_uop_cfg_t;

static inline sbp_uop_cfg_t sbp_uop_sbp16(void)   { sbp_uop_cfg_t c = { 0x8000u, 0xC000u, 0xFFFFu, 0x0000u, 1u }; return c; }
static inline sbp_uop_cfg_t sbp_uop_sbp8(void)    { sbp_uop_cfg_t c = { 0x0080u, 0x00C0u, 0x00FFu, 0x0000u, 1u }; return c; }
static inline sbp_uop_cfg_t sbp_uop_sbp4(void)    { sbp_uop_cfg_t c = { 0x0008u, 0x000Cu, 0x000Fu, 0x0000u, 1u }; return c; }
static inline sbp_uop_cfg_t sbp_uop_polar16(void) { sbp_uop_cfg_t c = { 0x8000u, 0x8000u, 0xFFFFu, 0x00FFu, 0u }; return c; }
static inline sbp_uop_cfg_t sbp_uop_polar8(void)  { sbp_uop_cfg_t c = { 0x0080u, 0x0080u, 0x00FFu, 0x000Fu, 0u }; return c; }
static inline sbp_uop_cfg_t sbp_uop_polar4(void)  { sbp_uop_cfg_t c = { 0x0008u, 0x0008u, 0x000Fu, 0x0003u, 0u }; return c; }

/* The ONE scalar primitive (mirrors P00F_TwoReadings + single hardware ALU).
 * For Polar formats, returns the wrap-free radial delta (phase turns use sbp_uop_turn_n). */
/* Direct C mirror of engine/P00F_TwoReadings.v:
 *   vadd a b_eff cin = a + b_eff - mp_pos + cin
 *   cin = same_neg | (mixed & carry_out)  — NO operand bit-mirroring. */
static inline int32_t sbp_vadd(int32_t mp_pos, int32_t a, int32_t b_eff, int32_t cin) {
    return a + b_eff - mp_pos + cin;
}

static inline int32_t sbp_uop_delta(const sbp_uop_cfg_t *c, uint16_t w, uint16_t b) {
    if (c->phase_mask != 0x0000u) {
        /* Polar wrap-free single op: rho delta */
        int32_t r_shift = (c->phase_mask == 0x00FFu) ? 8 :
                          (c->phase_mask == 0x000Fu) ? 4 : 2;
        int32_t r_mid   = (int32_t)(1u << (r_shift - 1));
        int32_t rw = (int32_t)((w >> r_shift) & c->phase_mask) - r_mid;
        int32_t rb = (int32_t)((b >> r_shift) & c->phase_mask) - r_mid;
        return rw + rb;
    }
    const int32_t mp_pos   = (int32_t)c->msb;
    const int32_t a        = (int32_t)(w & c->mask);
    const int32_t bv       = (int32_t)(b & c->mask);
    const int32_t same_neg = (int32_t)((~(a | bv) & mp_pos) != 0);
    const int32_t mixed    = (int32_t)(((a ^ bv) & mp_pos) != 0);
    /* Sign-mirror carry threshold (2*mp); reconciled with complement/unit-mirror
     * threshold (2*mp - 1) in engine/P09A_CommonSBPKernel.v §3b. */
    const int32_t carry    = (int32_t)((a + bv) >= (mp_pos << 1));
    const int32_t cin      = same_neg | (mixed & carry);
    return sbp_vadd(mp_pos, a, bv, cin);
}

/* Single unified 16-bit lane phase/word op (Polar8, Polar16, SBP8, SBP16) */
static inline void sbp_uop_turn_n(const sbp_uop_cfg_t *c, const uint16_t *in,
                                  uint16_t dth, uint16_t *out, size_t n) {
    const uint16_t pm = c->phase_mask;
    const uint16_t rm = (uint16_t)(c->mask ^ pm);
    const uint16_t dt = (uint16_t)(dth & pm);
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_rm = _mm256_set1_epi16((short)rm);
    const __m256i v_pm = _mm256_set1_epi16((short)pm);
    const __m256i v_dt = _mm256_set1_epi16((short)dt);
    for (; i + 16 <= n; i += 16) {
        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(in + i));
        __m256i hi = _mm256_and_si256(v, v_rm);
        __m256i lo = _mm256_and_si256(_mm256_add_epi16(_mm256_and_si256(v, v_pm), v_dt), v_pm);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), _mm256_or_si256(hi, lo));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_rm = wasm_i16x8_splat((int16_t)rm);
    const v128_t v_pm = wasm_i16x8_splat((int16_t)pm);
    const v128_t v_dt = wasm_i16x8_splat((int16_t)dt);
    for (; i + 8 <= n; i += 8) {
        v128_t v  = wasm_v128_load(in + i);
        v128_t hi = wasm_v128_and(v, v_rm);
        v128_t lo = wasm_v128_and(wasm_i16x8_add(wasm_v128_and(v, v_pm), v_dt), v_pm);
        wasm_v128_store(out + i, wasm_v128_or(hi, lo));
    }
#endif
    for (; i < n; ++i) out[i] = (uint16_t)((in[i] & rm) | ((in[i] + dt) & pm));
}

/* sbp_hsum_i32 defined above (register-only AVX2 reduction, zero stack spill) */

/* Unified uint16_t (16-lane AVX2) GEMM / GEMV — zero sign tracking, O(MK + NK). */
static inline int32_t sbp_row_sum_u16(const sbp_uop_cfg_t *c, const uint16_t *row, size_t K) {
    int32_t s = 0;
    size_t k = 0;
    if (c->phase_mask != 0x0000u) {
        int32_t r_shift = (c->phase_mask == 0x00FFu) ? 8 :
                          (c->phase_mask == 0x000Fu) ? 4 : 2;
        int32_t r_mid   = (int32_t)(1u << (r_shift - 1));
#if defined(__AVX2__)
        if (r_shift == 8) {
            const __m256i v_ones = _mm256_set1_epi16(1);
            __m256i vs = _mm256_setzero_si256();
            for (; k + 16 <= K; k += 16) {
                __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(row + k));
                vs = _mm256_add_epi32(vs, _mm256_madd_epi16(_mm256_srli_epi16(v, 8), v_ones));
            }
            s = sbp_hsum_i32(vs);
        }
#endif
        for (; k < K; ++k) s += (int32_t)((row[k] >> r_shift) & c->phase_mask);
        return s - (int32_t)K * r_mid;
    }
    const uint32_t top = (c->mask >= 2u) ? (c->mask - 2u) : c->mask;
#if defined(__AVX2__)
    const __m256i v_msk  = _mm256_set1_epi32((int32_t)c->mask);
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)c->msb);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)c->one);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)top);
    const __m256i v_lo   = _mm256_set1_epi32(2);
    const __m256i v_zero = _mm256_setzero_si256();
    __m256i vacc = v_zero;
    for (; k + 8 <= K; k += 8) {
        __m256i vw  = _mm256_and_si256(_mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(row + k))), v_msk);
        __m256i bad = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw), _mm256_cmpgt_epi32(vw, v_top));
        __m256i neg = _mm256_cmpgt_epi32(v_msb, vw);
        __m256i mag = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_msk, vw), neg);
        __m256i d   = _mm256_sub_epi32(mag, v_one);
        __m256i sd  = _mm256_blendv_epi8(d, _mm256_sub_epi32(v_zero, d), neg);
        vacc = _mm256_add_epi32(vacc, _mm256_andnot_si256(bad, sd));
    }
    s += sbp_hsum_i32(vacc);
#endif
    for (; k < K; ++k) {
        uint32_t w = (uint32_t)(row[k] & c->mask);
        if (w <= 1u || w > top) continue; /* skip sentinels */
        uint32_t mag = (w < c->msb) ? (c->mask - w) : w;
        int32_t d = (int32_t)mag - (int32_t)c->one;
        s += (w < c->msb) ? -d : d;
    }
    return s;
}

static inline void sbp_uop_gemm_nt(const sbp_uop_cfg_t *c,
                                   const uint16_t *W, const uint16_t *B_T,
                                   int32_t *Y, size_t M, size_t K, size_t N) {
    if (c->phase_mask != 0x0000u) {
        int32_t b_sum_buf[256];
        for (size_t n0 = 0; n0 < N; n0 += 256) {
            const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
            for (size_t j = 0; j < nc; ++j)
                b_sum_buf[j] = sbp_row_sum_u16(c, B_T + (n0 + j) * K, K);
            for (size_t m = 0; m < M; ++m) {
                const int32_t ws = sbp_row_sum_u16(c, W + m * K, K);
                int32_t *ym = Y + m * N + n0;
                for (size_t j = 0; j < nc; ++j) ym[j] = ws + b_sum_buf[j];
            }
        }
        return;
    }
    /* SBP16: zero-widening 16-lane native uint16_t P00F vadd:
     *   sum_k vadd(a_k, b_k, cin_k) = sum_k a_k + sum_k b_k - K*mp + sum_k cin_k */
    const int32_t mp = (int32_t)c->msb;
    const int32_t k_mp = (int32_t)K * mp;
#if defined(__AVX2__)
    if (c->msb == 0x8000u && c->mask == 0xFFFFu) {
        const __m256i v_zero = _mm256_setzero_si256();
        const __m256i v_msb  = _mm256_set1_epi16((short)0x8000u);
        const __m256i v_ones = _mm256_set1_epi16(1);
        const size_t K16     = K & ~(size_t)15u;
        int32_t b_raw[256];
        for (size_t n0 = 0; n0 < N; n0 += 256) {
            const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
            for (size_t j = 0; j < nc; ++j) {
                const uint16_t *bn = B_T + (n0 + j) * K;
                __m256i vs = v_zero;
                size_t k = 0;
                for (; k < K16; k += 16) {
                    __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(bn + k));
                    vs = _mm256_add_epi32(vs, _mm256_add_epi32(_mm256_unpacklo_epi16(v, v_zero), _mm256_unpackhi_epi16(v, v_zero)));
                }
                int32_t s = sbp_hsum_i32(vs);
                for (; k < K; ++k) s += (int32_t)bn[k];
                b_raw[j] = s;
            }
            for (size_t m = 0; m < M; ++m) {
                const uint16_t *wm = W + m * K;
                __m256i vws = v_zero;
                size_t kw = 0;
                for (; kw < K16; kw += 16) {
                    __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(wm + kw));
                    vws = _mm256_add_epi32(vws, _mm256_add_epi32(_mm256_unpacklo_epi16(v, v_zero), _mm256_unpackhi_epi16(v, v_zero)));
                }
                int32_t ws = sbp_hsum_i32(vws);
                for (; kw < K; ++kw) ws += (int32_t)wm[kw];
                const int32_t base = ws - k_mp;
                size_t j = 0;
                for (; j + 2 <= nc; j += 2) {
                    const uint16_t *b0p = B_T + (n0 + j + 0) * K, *b1p = B_T + (n0 + j + 1) * K;
                    __m256i c0 = v_zero, c1 = v_zero;
                    for (size_t k = 0; k < K16; k += 16) {
                        __m256i a  = _mm256_loadu_si256((const __m256i *)(const void *)(wm + k));
                        __m256i b0 = _mm256_loadu_si256((const __m256i *)(const void *)(b0p + k));
                        __m256i b1 = _mm256_loadu_si256((const __m256i *)(const void *)(b1p + k));
                        __m256i ab0 = _mm256_add_epi16(a, b0);
                        __m256i ov0 = _mm256_cmpeq_epi16(_mm256_max_epu16(ab0, a), ab0);
                        __m256i sn0 = _mm256_andnot_si256(_mm256_or_si256(a, b0), v_msb);
                        __m256i mx0 = _mm256_and_si256(_mm256_xor_si256(a, b0), v_msb);
                        c0 = _mm256_add_epi16(c0, _mm256_srli_epi16(_mm256_or_si256(sn0, _mm256_andnot_si256(ov0, mx0)), 15));

                        __m256i ab1 = _mm256_add_epi16(a, b1);
                        __m256i ov1 = _mm256_cmpeq_epi16(_mm256_max_epu16(ab1, a), ab1);
                        __m256i sn1 = _mm256_andnot_si256(_mm256_or_si256(a, b1), v_msb);
                        __m256i mx1 = _mm256_and_si256(_mm256_xor_si256(a, b1), v_msb);
                        c1 = _mm256_add_epi16(c1, _mm256_srli_epi16(_mm256_or_si256(sn1, _mm256_andnot_si256(ov1, mx1)), 15));
                    }
                    int32_t s0 = sbp_hsum_i32(_mm256_madd_epi16(c0, v_ones));
                    int32_t s1 = sbp_hsum_i32(_mm256_madd_epi16(c1, v_ones));
                    for (size_t kt = K16; kt < K; ++kt) {
                        int32_t av = (int32_t)wm[kt], bv0 = (int32_t)b0p[kt], bv1 = (int32_t)b1p[kt];
                        s0 += (int32_t)((~(av | bv0) & mp) != 0) | ((int32_t)(((av ^ bv0) & mp) != 0) & (int32_t)((av + bv0) >= (mp << 1)));
                        s1 += (int32_t)((~(av | bv1) & mp) != 0) | ((int32_t)(((av ^ bv1) & mp) != 0) & (int32_t)((av + bv1) >= (mp << 1)));
                    }
                    Y[m * N + n0 + j + 0] = base + b_raw[j + 0] + s0;
                    Y[m * N + n0 + j + 1] = base + b_raw[j + 1] + s1;
                }
                for (; j < nc; ++j) {
                    const uint16_t *bn = B_T + (n0 + j) * K;
                    __m256i c0 = v_zero;
                    for (size_t k = 0; k < K16; k += 16) {
                        __m256i a  = _mm256_loadu_si256((const __m256i *)(const void *)(wm + k));
                        __m256i b  = _mm256_loadu_si256((const __m256i *)(const void *)(bn + k));
                        __m256i ab = _mm256_add_epi16(a, b);
                        __m256i ov = _mm256_cmpeq_epi16(_mm256_max_epu16(ab, a), ab);
                        __m256i sn = _mm256_andnot_si256(_mm256_or_si256(a, b), v_msb);
                        __m256i mx = _mm256_and_si256(_mm256_xor_si256(a, b), v_msb);
                        c0 = _mm256_add_epi16(c0, _mm256_srli_epi16(_mm256_or_si256(sn, _mm256_andnot_si256(ov, mx)), 15));
                    }
                    int32_t s0 = sbp_hsum_i32(_mm256_madd_epi16(c0, v_ones));
                    for (size_t kt = K16; kt < K; ++kt) {
                        int32_t av = (int32_t)wm[kt], bv = (int32_t)bn[kt];
                        s0 += (int32_t)((~(av | bv) & mp) != 0) | ((int32_t)(((av ^ bv) & mp) != 0) & (int32_t)((av + bv) >= (mp << 1)));
                    }
                    Y[m * N + n0 + j] = base + b_raw[j] + s0;
                }
            }
        }
        return;
    }
#endif
    (void)k_mp;
    for (size_t m = 0; m < M; ++m)
        for (size_t n = 0; n < N; ++n) {
            int32_t acc = 0;
            for (size_t k = 0; k < K; ++k) acc += sbp_uop_delta(c, W[m * K + k], B_T[n * K + k]);
            Y[m * N + n] = acc;
        }
}

/* Native uint8_t (32-lane AVX2) path for SBP8 & Polar8 */
static inline void sbp_uop_turn_u8_n(const sbp_uop_cfg_t *c, const uint8_t *in,
                                     uint8_t dth, uint8_t *out, size_t n) {
    const uint8_t pm = (uint8_t)(c->phase_mask & 0xFFu);
    const uint8_t rm = (uint8_t)(0xFFu ^ pm);
    const uint8_t dt = (uint8_t)(dth & pm);
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_rm = _mm256_set1_epi8((char)rm);
    const __m256i v_pm = _mm256_set1_epi8((char)pm);
    const __m256i v_dt = _mm256_set1_epi8((char)dt);
    for (; i + 32 <= n; i += 32) {
        __m256i v  = _mm256_loadu_si256((const __m256i *)(const void *)(in + i));
        __m256i hi = _mm256_and_si256(v, v_rm);
        __m256i lo = _mm256_and_si256(_mm256_add_epi8(_mm256_and_si256(v, v_pm), v_dt), v_pm);
        _mm256_storeu_si256((__m256i *)(void *)(out + i), _mm256_or_si256(hi, lo));
    }
#elif defined(__wasm_simd128__)
    const v128_t v_rm = wasm_i8x16_splat((char)rm);
    const v128_t v_pm = wasm_i8x16_splat((char)pm);
    const v128_t v_dt = wasm_i8x16_splat((char)dt);
    for (; i + 16 <= n; i += 16) {
        v128_t v  = wasm_v128_load(in + i);
        v128_t hi = wasm_v128_and(v, v_rm);
        v128_t lo = wasm_v128_and(wasm_i8x16_add(wasm_v128_and(v, v_pm), v_dt), v_pm);
        wasm_v128_store(out + i, wasm_v128_or(hi, lo));
    }
#endif
    for (; i < n; ++i) out[i] = (uint8_t)((in[i] & rm) | ((in[i] + dt) & pm));
}

#if defined(__AVX2__)
static inline int32_t sbp_polar_row_sum_u8(const uint8_t *row, size_t K, int r_shift, uint8_t mask) {
    int32_t s = 0;
    size_t k = 0;
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_mask = _mm256_set1_epi8((char)mask);
    __m256i vsad = v_zero;
    for (; k + 32 <= K; k += 32) {
        __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(row + k));
        __m256i r = _mm256_and_si256((r_shift == 4) ? _mm256_srli_epi16(v, 4) : _mm256_srli_epi16(v, 2), v_mask);
        vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(r, v_zero));
    }
    s = sbp_hsum_u64_i32(vsad);
    for (; k < K; ++k) s += (int32_t)((row[k] >> r_shift) & mask);
    return s - (int32_t)K * (int32_t)(1u << (r_shift - 1));
}
#endif

/* Unified uint8_t (32-lane AVX2) GEMM / GEMV — zero sign tracking, O(MK + NK). */
static inline int32_t sbp_row_sum_u8(const sbp_uop_cfg_t *c, const uint8_t *row, size_t K) {
    int32_t s = 0;
    size_t k = 0;
    if (c->phase_mask != 0x0000u) {
        const int r_shift = (c->phase_mask == 0x000Fu) ? 4 : 2;
        const uint8_t mask = (uint8_t)c->phase_mask;
#if defined(__AVX2__)
        return sbp_polar_row_sum_u8(row, K, r_shift, mask);
#else
        for (; k < K; ++k) s += (int32_t)((row[k] >> r_shift) & mask);
        return s - (int32_t)K * (int32_t)(1u << (r_shift - 1));
#endif
    }
#if defined(__AVX2__)
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_mask = _mm256_set1_epi8((char)(c->mask & 0xFFu));
    __m256i vsad = v_zero;
    for (; k + 32 <= K; k += 32) {
        __m256i v = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(row + k)), v_mask);
        vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(v, v_zero));
    }
    s = sbp_hsum_u64_i32(vsad);
#endif
    for (; k < K; ++k) s += (int32_t)(row[k] & c->mask);
    return s - (int32_t)K * (int32_t)c->one;
}

static inline void sbp_uop_gemm_u8_nt(const sbp_uop_cfg_t *c,
                                      const uint8_t *W, const uint8_t *B_T,
                                      int32_t *Y, size_t M, size_t K, size_t N) {
    if (c->phase_mask != 0x0000u) {
        int32_t b_sum_buf[256];
        for (size_t n0 = 0; n0 < N; n0 += 256) {
            const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
            for (size_t j = 0; j < nc; ++j)
                b_sum_buf[j] = sbp_row_sum_u8(c, B_T + (n0 + j) * K, K);
            for (size_t m = 0; m < M; ++m) {
                const int32_t ws = sbp_row_sum_u8(c, W + m * K, K);
                int32_t *ym = Y + m * N + n0;
                for (size_t j = 0; j < nc; ++j) ym[j] = ws + b_sum_buf[j];
            }
        }
        return;
    }
    /* SBP8 / SBP4: zero-widening 32-lane native uint8_t P00F vadd:
     *   sum_k vadd(a_k, b_k, cin_k) = sum_k a_k + sum_k b_k - K*mp + sum_k cin_k */
    const int32_t mp   = (int32_t)c->msb;
    const int32_t k_mp = (int32_t)K * mp;
#if defined(__AVX2__)
    if (c->msb == 0x0080u || c->msb == 0x0008u) {
        const __m256i v_zero = _mm256_setzero_si256();
        const __m256i v_mask = _mm256_set1_epi8((char)(c->mask & 0xFFu));
        const __m256i v_msb  = _mm256_set1_epi8((char)(c->msb & 0xFFu));
        const __m256i v_2mp1 = _mm256_set1_epi8((char)((mp << 1) - 1));
        const int is_u8      = (c->msb == 0x0080u);
        const int rshift     = is_u8 ? 7 : 3;
        const size_t K32     = K & ~(size_t)31u;
        int32_t b_raw[256];
        for (size_t n0 = 0; n0 < N; n0 += 256) {
            const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
            for (size_t j = 0; j < nc; ++j) {
                const uint8_t *bn = B_T + (n0 + j) * K;
                __m256i vsad = v_zero;
                size_t k = 0;
                for (; k < K32; k += 32)
                    vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(
                           _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(bn + k)), v_mask), v_zero));
                int32_t s = sbp_hsum_u64_i32(vsad);
                for (; k < K; ++k) s += (int32_t)(bn[k] & c->mask);
                b_raw[j] = s;
            }
            for (size_t m = 0; m < M; ++m) {
                const uint8_t *wm = W + m * K;
                __m256i vsad = v_zero;
                size_t kw = 0;
                for (; kw < K32; kw += 32)
                    vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(
                           _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(wm + kw)), v_mask), v_zero));
                int32_t ws = sbp_hsum_u64_i32(vsad);
                for (; kw < K; ++kw) ws += (int32_t)(wm[kw] & c->mask);
                const int32_t base = ws - k_mp;
                size_t j = 0;
                for (; j + 2 <= nc; j += 2) {
                    const uint8_t *b0p = B_T + (n0 + j + 0) * K, *b1p = B_T + (n0 + j + 1) * K;
                    __m256i s0v = v_zero, s1v = v_zero;
                    for (size_t kb = 0; kb < K32; kb += 4096) {
                        const size_t kend = (kb + 4096 < K32) ? (kb + 4096) : K32;
                        __m256i c0 = v_zero, c1 = v_zero;
                        for (size_t k = kb; k < kend; k += 32) {
                            __m256i a  = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(wm + k)), v_mask);
                            __m256i b0 = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(b0p + k)), v_mask);
                            __m256i b1 = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(b1p + k)), v_mask);
                            __m256i ab0 = _mm256_add_epi8(a, b0);
                            __m256i sn0 = _mm256_andnot_si256(_mm256_or_si256(a, b0), v_msb);
                            __m256i mx0 = _mm256_and_si256(_mm256_xor_si256(a, b0), v_msb);
                            __m256i cy0 = is_u8 ? _mm256_andnot_si256(_mm256_cmpeq_epi8(_mm256_max_epu8(ab0, a), ab0), mx0)
                                                : _mm256_and_si256(_mm256_cmpgt_epi8(ab0, v_2mp1), mx0);
                            c0 = _mm256_add_epi8(c0, _mm256_srli_epi16(_mm256_or_si256(sn0, cy0), rshift));

                            __m256i ab1 = _mm256_add_epi8(a, b1);
                            __m256i sn1 = _mm256_andnot_si256(_mm256_or_si256(a, b1), v_msb);
                            __m256i mx1 = _mm256_and_si256(_mm256_xor_si256(a, b1), v_msb);
                            __m256i cy1 = is_u8 ? _mm256_andnot_si256(_mm256_cmpeq_epi8(_mm256_max_epu8(ab1, a), ab1), mx1)
                                                : _mm256_and_si256(_mm256_cmpgt_epi8(ab1, v_2mp1), mx1);
                            c1 = _mm256_add_epi8(c1, _mm256_srli_epi16(_mm256_or_si256(sn1, cy1), rshift));
                        }
                        s0v = _mm256_add_epi64(s0v, _mm256_sad_epu8(c0, v_zero));
                        s1v = _mm256_add_epi64(s1v, _mm256_sad_epu8(c1, v_zero));
                    }
                    int32_t s0 = sbp_hsum_u64_i32(s0v);
                    int32_t s1 = sbp_hsum_u64_i32(s1v);
                    for (size_t kt = K32; kt < K; ++kt) {
                        int32_t av = (int32_t)(wm[kt] & c->mask), bv0 = (int32_t)(b0p[kt] & c->mask), bv1 = (int32_t)(b1p[kt] & c->mask);
                        s0 += (int32_t)((~(av | bv0) & mp) != 0) | ((int32_t)(((av ^ bv0) & mp) != 0) & (int32_t)((av + bv0) >= (mp << 1)));
                        s1 += (int32_t)((~(av | bv1) & mp) != 0) | ((int32_t)(((av ^ bv1) & mp) != 0) & (int32_t)((av + bv1) >= (mp << 1)));
                    }
                    Y[m * N + n0 + j + 0] = base + b_raw[j + 0] + s0;
                    Y[m * N + n0 + j + 1] = base + b_raw[j + 1] + s1;
                }
                for (; j < nc; ++j) {
                    const uint8_t *bn = B_T + (n0 + j) * K;
                    __m256i sv = v_zero;
                    for (size_t kb = 0; kb < K32; kb += 4096) {
                        const size_t kend = (kb + 4096 < K32) ? (kb + 4096) : K32;
                        __m256i c0 = v_zero;
                        for (size_t k = kb; k < kend; k += 32) {
                            __m256i a  = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(wm + k)), v_mask);
                            __m256i b  = _mm256_and_si256(_mm256_loadu_si256((const __m256i *)(const void *)(bn + k)), v_mask);
                            __m256i ab = _mm256_add_epi8(a, b);
                            __m256i sn = _mm256_andnot_si256(_mm256_or_si256(a, b), v_msb);
                            __m256i mx = _mm256_and_si256(_mm256_xor_si256(a, b), v_msb);
                            __m256i cy = is_u8 ? _mm256_andnot_si256(_mm256_cmpeq_epi8(_mm256_max_epu8(ab, a), ab), mx)
                                               : _mm256_and_si256(_mm256_cmpgt_epi8(ab, v_2mp1), mx);
                            c0 = _mm256_add_epi8(c0, _mm256_srli_epi16(_mm256_or_si256(sn, cy), rshift));
                        }
                        sv = _mm256_add_epi64(sv, _mm256_sad_epu8(c0, v_zero));
                    }
                    int32_t s0 = sbp_hsum_u64_i32(sv);
                    for (size_t kt = K32; kt < K; ++kt) {
                        int32_t av = (int32_t)(wm[kt] & c->mask), bv = (int32_t)(bn[kt] & c->mask);
                        s0 += (int32_t)((~(av | bv) & mp) != 0) | ((int32_t)(((av ^ bv) & mp) != 0) & (int32_t)((av + bv) >= (mp << 1)));
                    }
                    Y[m * N + n0 + j] = base + b_raw[j] + s0;
                }
            }
        }
        return;
    }
#endif
    (void)k_mp;
    for (size_t m = 0; m < M; ++m)
        for (size_t n = 0; n < N; ++n) {
            int32_t acc = 0;
            for (size_t k = 0; k < K; ++k) acc += sbp_uop_delta(c, (uint16_t)W[m * K + k], (uint16_t)B_T[n * K + k]);
            Y[m * N + n] = acc;
        }
}

/* Packed SBP4 (2 nibbles/byte: even=lo, odd=hi; row stride Kb = K>>1 bytes)
 * zero-widening 64-nibble/load native uint8_t P00F vadd. */
static inline void sbp_uop_gemm_sbp4_packed_nt(const uint8_t *W, const uint8_t *B_T,
                                               int32_t *Y, size_t M, size_t K, size_t N) {
    const size_t Kb = K >> 1;
    const int32_t k_mp = (int32_t)(Kb * 2u) * 8;
    sbp_uop_cfg_t c = sbp_uop_sbp4();
#if defined(__AVX2__)
    (void)c;
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_0f   = _mm256_set1_epi8(0x0F);
    const __m256i v_msb  = _mm256_set1_epi8(0x08);
    const __m256i v_15   = _mm256_set1_epi8(15);
    const size_t Kb32    = Kb & ~(size_t)31u;
    int32_t b_raw[256];
    for (size_t n0 = 0; n0 < N; n0 += 256) {
        const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
        for (size_t j = 0; j < nc; ++j) {
            const uint8_t *bn = B_T + (n0 + j) * Kb;
            __m256i vsad = v_zero;
            size_t k = 0;
            for (; k < Kb32; k += 32) {
                __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(bn + k));
                vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(
                       _mm256_add_epi8(_mm256_and_si256(v, v_0f), _mm256_and_si256(_mm256_srli_epi16(v, 4), v_0f)), v_zero));
            }
            int32_t s = sbp_hsum_u64_i32(vsad);
            for (; k < Kb; ++k) s += (int32_t)(bn[k] & 0xFu) + (int32_t)(bn[k] >> 4);
            b_raw[j] = s;
        }
        for (size_t m = 0; m < M; ++m) {
            const uint8_t *wm = W + m * Kb;
            __m256i vsad = v_zero;
            size_t kw = 0;
            for (; kw < Kb32; kw += 32) {
                __m256i v = _mm256_loadu_si256((const __m256i *)(const void *)(wm + kw));
                vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(
                       _mm256_add_epi8(_mm256_and_si256(v, v_0f), _mm256_and_si256(_mm256_srli_epi16(v, 4), v_0f)), v_zero));
            }
            int32_t ws = sbp_hsum_u64_i32(vsad);
            for (; kw < Kb; ++kw) ws += (int32_t)(wm[kw] & 0xFu) + (int32_t)(wm[kw] >> 4);
            const int32_t base = ws - k_mp;
            for (size_t j = 0; j < nc; ++j) {
                const uint8_t *bn = B_T + (n0 + j) * Kb;
                __m256i sv = v_zero;
                for (size_t kb = 0; kb < Kb32; kb += 2048) {
                    const size_t kend = (kb + 2048 < Kb32) ? (kb + 2048) : Kb32;
                    __m256i cv = v_zero;
                    for (size_t k = kb; k < kend; k += 32) {
                        __m256i rw = _mm256_loadu_si256((const __m256i *)(const void *)(wm + k));
                        __m256i rb = _mm256_loadu_si256((const __m256i *)(const void *)(bn + k));
                        __m256i al = _mm256_and_si256(rw, v_0f), bl = _mm256_and_si256(rb, v_0f);
                        __m256i ah = _mm256_and_si256(_mm256_srli_epi16(rw, 4), v_0f), bh = _mm256_and_si256(_mm256_srli_epi16(rb, 4), v_0f);
                        __m256i abl = _mm256_add_epi8(al, bl), abh = _mm256_add_epi8(ah, bh);
                        __m256i snl = _mm256_andnot_si256(_mm256_or_si256(al, bl), v_msb);
                        __m256i mxl = _mm256_and_si256(_mm256_xor_si256(al, bl), v_msb);
                        __m256i cyl = _mm256_and_si256(_mm256_cmpgt_epi8(abl, v_15), mxl);
                        __m256i snh = _mm256_andnot_si256(_mm256_or_si256(ah, bh), v_msb);
                        __m256i mxh = _mm256_and_si256(_mm256_xor_si256(ah, bh), v_msb);
                        __m256i cyh = _mm256_and_si256(_mm256_cmpgt_epi8(abh, v_15), mxh);
                        cv = _mm256_add_epi8(cv, _mm256_add_epi8(
                             _mm256_srli_epi16(_mm256_or_si256(snl, cyl), 3),
                             _mm256_srli_epi16(_mm256_or_si256(snh, cyh), 3)));
                    }
                    sv = _mm256_add_epi64(sv, _mm256_sad_epu8(cv, v_zero));
                }
                int32_t s0 = sbp_hsum_u64_i32(sv);
                for (size_t kt = Kb32; kt < Kb; ++kt) {
                    int32_t al = (int32_t)(wm[kt] & 0xFu), bl = (int32_t)(bn[kt] & 0xFu);
                    int32_t ah = (int32_t)(wm[kt] >> 4),    bh = (int32_t)(bn[kt] >> 4);
                    s0 += (int32_t)((~(al | bl) & 8) != 0) | ((int32_t)(((al ^ bl) & 8) != 0) & (int32_t)((al + bl) >= 16));
                    s0 += (int32_t)((~(ah | bh) & 8) != 0) | ((int32_t)(((ah ^ bh) & 8) != 0) & (int32_t)((ah + bh) >= 16));
                }
                Y[m * N + n0 + j] = base + b_raw[j] + s0;
            }
        }
    }
#else
    (void)k_mp;
    for (size_t m = 0; m < M; ++m)
        for (size_t n = 0; n < N; ++n) {
            int32_t acc = 0;
            const uint8_t *wm = W + m * Kb, *bn = B_T + n * Kb;
            for (size_t k = 0; k < Kb; ++k)
                acc += sbp_uop_delta(&c, (uint16_t)(wm[k] & 0xFu), (uint16_t)(bn[k] & 0xFu))
                     + sbp_uop_delta(&c, (uint16_t)(wm[k] >> 4),    (uint16_t)(bn[k] >> 4));
            Y[m * N + n] = acc;
        }
#endif
}

/* Packed Polar4 (2 nibbles/byte: even=lo, odd=hi; row stride Kb = K>>1 bytes)
 * exact factored O(MK + NK) radial sum directly on packed bytes. */
static inline int32_t sbp_polar4_packed_row_sum(const uint8_t *row, size_t Kb) {
    int32_t s = 0;
    size_t k = 0;
#if defined(__AVX2__)
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_03   = _mm256_set1_epi8(0x03);
    __m256i vsad = v_zero;
    for (; k + 32 <= Kb; k += 32) {
        __m256i v  = _mm256_loadu_si256((const __m256i *)(const void *)(row + k));
        __m256i r0 = _mm256_and_si256(_mm256_srli_epi16(v, 2), v_03);
        __m256i r1 = _mm256_and_si256(_mm256_srli_epi16(v, 6), v_03);
        vsad = _mm256_add_epi64(vsad, _mm256_sad_epu8(_mm256_add_epi8(r0, r1), v_zero));
    }
    s = sbp_hsum_u64_i32(vsad);
#elif defined(__wasm_simd128__)
    const v128_t v_03 = wasm_i8x16_splat(0x03);
    v128_t vacc = wasm_i32x4_splat(0);
    for (; k + 16 <= Kb; k += 16) {
        v128_t v  = wasm_v128_load(row + k);
        v128_t r0 = wasm_v128_and(wasm_u16x8_shr(v, 2), v_03);
        v128_t r1 = wasm_v128_and(wasm_u16x8_shr(v, 6), v_03);
        v128_t rs = wasm_i8x16_add(r0, r1);
        vacc = wasm_i32x4_add(vacc, wasm_i32x4_extadd_pairwise_i16x8(wasm_u16x8_extadd_pairwise_u8x16(rs)));
    }
    s = wasm_i32x4_extract_lane(vacc, 0) + wasm_i32x4_extract_lane(vacc, 1)
      + wasm_i32x4_extract_lane(vacc, 2) + wasm_i32x4_extract_lane(vacc, 3);
#endif
    for (; k < Kb; ++k) s += (int32_t)((row[k] >> 2) & 3u) + (int32_t)((row[k] >> 6) & 3u);
    return s - (int32_t)(Kb * 2u) * 2;
}

static inline void sbp_uop_gemm_polar4_packed_nt(const uint8_t *W, const uint8_t *B_T,
                                                 int32_t *Y, size_t M, size_t K, size_t N) {
    const size_t Kb = K >> 1;
    int32_t b_sum_buf[256];
    for (size_t n0 = 0; n0 < N; n0 += 256) {
        const size_t nc = (n0 + 256 <= N) ? 256 : (N - n0);
        for (size_t j = 0; j < nc; ++j)
            b_sum_buf[j] = sbp_polar4_packed_row_sum(B_T + (n0 + j) * Kb, Kb);
        for (size_t m = 0; m < M; ++m) {
            const int32_t ws = sbp_polar4_packed_row_sum(W + m * Kb, Kb);
            int32_t *ym = Y + m * N + n0;
            for (size_t j = 0; j < nc; ++j) ym[j] = ws + b_sum_buf[j];
        }
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_CYLINDERS_SIMD_H */
