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

/* 1. Softmax shift: out[i] = sbp_ai_softmax_shift(f, x[i], x_max) */
static inline void sbp_ai_softmax_shift_n(const sbp_ai_fmt_t *f,
                                          const uint32_t *x, uint32_t x_max,
                                          uint32_t *out, size_t n) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_msb = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_xm  = _mm256_set1_epi32((int32_t)x_max);
    const __m256i v_q   = _mm256_set1_epi32((int32_t)f->q);
    const __m256i v_lo  = _mm256_set1_epi32(2);
    const __m256i v_hi  = _mm256_set1_epi32((int32_t)f->top);
    for (; i + 8 <= n; i += 8) {
        __m256i vx  = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        __m256i s_x = _mm256_cmpgt_epi32(v_msb, vx);
        __m256i s_m = _mm256_cmpgt_epi32(v_msb, v_xm);
        __m256i v_one_i = _mm256_set1_epi32(1);
        __m256i dx  = _mm256_sub_epi32(_mm256_add_epi32(vx, _mm256_and_si256(s_x, v_one_i)), v_msb);
        __m256i dm  = _mm256_sub_epi32(_mm256_add_epi32(v_xm, _mm256_and_si256(s_m, v_one_i)), v_msb);
        __m256i d   = _mm256_sub_epi32(dx, dm);
        __m256i neg = _mm256_cmpgt_epi32(_mm256_setzero_si256(), d);
        __m256i raw = _mm256_add_epi32(_mm256_sub_epi32(v_msb, _mm256_and_si256(neg, v_one_i)), d);
        __m256i gt  = _mm256_cmpgt_epi32(raw, v_hi);
        __m256i lt  = _mm256_cmpgt_epi32(v_lo, raw);
        /* Fast path: handle rare multi-step rebase in scalar fallback */
        if (_mm256_movemask_epi8(_mm256_or_si256(gt, lt)) == 0) {
            _mm256_storeu_si256((__m256i *)(void *)(out + i), raw);
        } else {
            for (size_t k = 0; k < 8; ++k)
                out[i + k] = sbp_ai_softmax_shift(f, x[i + k], x_max);
        }
    }
    (void)v_q;
#elif defined(__wasm_simd128__)
    const v128_t v_msb = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_xm  = wasm_i32x4_splat((int32_t)x_max);
    const v128_t v_lo  = wasm_i32x4_splat(2);
    const v128_t v_hi  = wasm_i32x4_splat((int32_t)f->top);
    const v128_t v_one_i = wasm_i32x4_splat(1);
    const v128_t v_zero  = wasm_i32x4_splat(0);
    for (; i + 4 <= n; i += 4) {
        v128_t vx  = wasm_v128_load(x + i);
        v128_t s_x = wasm_i32x4_gt(v_msb, vx);
        v128_t s_m = wasm_i32x4_gt(v_msb, v_xm);
        v128_t dx  = wasm_i32x4_sub(wasm_i32x4_add(vx, wasm_v128_and(s_x, v_one_i)), v_msb);
        v128_t dm  = wasm_i32x4_sub(wasm_i32x4_add(v_xm, wasm_v128_and(s_m, v_one_i)), v_msb);
        v128_t d   = wasm_i32x4_sub(dx, dm);
        v128_t neg = wasm_i32x4_gt(v_zero, d);
        v128_t raw = wasm_i32x4_add(wasm_i32x4_sub(v_msb, wasm_v128_and(neg, v_one_i)), d);
        v128_t oob = wasm_v128_or(wasm_i32x4_gt(raw, v_hi), wasm_i32x4_gt(v_lo, raw));
        if (!wasm_v128_any_true(oob)) {
            wasm_v128_store(out + i, raw);
        } else {
            for (size_t k = 0; k < 4; ++k)
                out[i + k] = sbp_ai_softmax_shift(f, x[i + k], x_max);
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

/* 6. Mirror-safe Softmax accumulation (switches ONE->MSB before sum) */
static inline uint32_t sbp_ai_softmax_accum_n(const sbp_ai_fmt_t *f, uint32_t sum_off,
                                              const uint32_t *g_geo, size_t n,
                                              int32_t *beta) {
    for (size_t i = 0; i < n; ++i)
        sum_off = sbp_ai_softmax_accum(f, sum_off, g_geo[i], beta);
    return sum_off;
}

/* 7. DenseMAC dot product (signed geo mul on ONE -> explicit geo_to_off -> MSB sum) */
static inline uint32_t sbp_ai_dot_n(const sbp_ai_fmt_t *f, uint32_t acc,
                                    const uint32_t *w, const uint32_t *x,
                                    size_t k_len, int32_t *beta) {
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi32((int32_t)f->msb);
    const __m256i v_one  = _mm256_set1_epi32((int32_t)f->one);
    const __m256i v_gap  = _mm256_set1_epi32((int32_t)f->gap);
    const __m256i v_mask = _mm256_set1_epi32((int32_t)f->mask);
    const __m256i v_top  = _mm256_set1_epi32((int32_t)f->top);
    const __m256i v_zero = _mm256_setzero_si256();
    for (; i + 8 <= k_len; i += 8) {
        __m256i vw = _mm256_loadu_si256((const __m256i *)(const void *)(w + i));
        __m256i vx = _mm256_loadu_si256((const __m256i *)(const void *)(x + i));
        /* Sentinel guard: 0 or mask in either operand -> scalar lane fallback */
        __m256i sent = _mm256_or_si256(
            _mm256_or_si256(_mm256_cmpeq_epi32(vw, v_zero), _mm256_cmpeq_epi32(vw, v_mask)),
            _mm256_or_si256(_mm256_cmpeq_epi32(vx, v_zero), _mm256_cmpeq_epi32(vx, v_mask)));
        __m256i sw = _mm256_cmpgt_epi32(v_msb, vw);
        __m256i sx = _mm256_cmpgt_epi32(v_msb, vx);
        __m256i mw = _mm256_blendv_epi8(vw, _mm256_sub_epi32(v_mask, vw), sw);
        __m256i mx = _mm256_blendv_epi8(vx, _mm256_sub_epi32(v_mask, vx), sx);
        __m256i rg = _mm256_sub_epi32(_mm256_add_epi32(mw, mx), v_one);
        __m256i oob = _mm256_or_si256(_mm256_cmpgt_epi32(rg, v_top),
                                      _mm256_cmpgt_epi32(v_msb, rg));
        if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
            __m256i neg  = _mm256_xor_si256(sw, sx);
            __m256i dmag = _mm256_sub_epi32(rg, v_one);
            __m256i d    = _mm256_blendv_epi8(dmag, _mm256_sub_epi32(v_zero, dmag), neg);
            __m256i lo   = _mm256_unpacklo_epi32(d, d);
            __m256i hi   = _mm256_unpackhi_epi32(d, d);
            __m256i s4   = _mm256_add_epi32(lo, hi);
            int32_t s_arr[8];
            _mm256_storeu_si256((__m256i *)(void *)s_arr, s4);
            int32_t blk = s_arr[0] + s_arr[2] + s_arr[4] + s_arr[6];
            int32_t raw = (int32_t)acc + blk;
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
    (void)v_gap;
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)f->msb);
    const v128_t v_one  = wasm_i32x4_splat((int32_t)f->one);
    const v128_t v_gap  = wasm_i32x4_splat((int32_t)f->gap);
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
            int32_t raw = (int32_t)acc + tmp[0] + tmp[1] + tmp[2] + tmp[3];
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
    (void)v_gap;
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
        __m256i sum32 = _mm256_madd_epi16(sum16, _mm256_set1_epi16(1));
        int32_t tmp[8];
        _mm256_storeu_si256((__m256i *)(void *)tmp, sum32);
        acc += tmp[0] + tmp[1] + tmp[2] + tmp[3] + tmp[4] + tmp[5] + tmp[6] + tmp[7];
    }
    (void)v_msb;
#elif defined(__wasm_simd128__)
    const v128_t v_one  = wasm_i8x16_splat((char)0xC0u);
    const v128_t v_mask = wasm_i8x16_splat((char)0xFFu);
    const v128_t v_zero = wasm_i8x16_splat(0);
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
        v128_t lo  = wasm_i16x8_extend_low_i8x16(sdm);
        v128_t hi  = wasm_i16x8_extend_high_i8x16(sdm);
        v128_t s16 = wasm_i16x8_add(lo, hi);
        int16_t tmp[8];
        wasm_v128_store(tmp, s16);
        for (int t = 0; t < 8; ++t) acc += tmp[t];
    }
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
static inline int32_t sbp_ai_dot_hoisted_sbp16_n(const uint16_t *w, const uint16_t *x, size_t n) {
    const int32_t one = 0xC000;
    int32_t acc = 0;
    size_t i = 0;
#if defined(__AVX2__)
    const __m256i v_one = _mm256_set1_epi32(one);
    __m256i vacc = _mm256_setzero_si256();
    for (; i + 8 <= n; i += 8) {
        __m256i vw = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(w + i)));
        __m256i vx = _mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i *)(const void *)(x + i)));
        __m256i dp = _mm256_add_epi32(_mm256_sub_epi32(vw, v_one), _mm256_sub_epi32(vx, v_one));
        vacc = _mm256_add_epi32(vacc, dp);
    }
    int32_t tmp[8];
    _mm256_storeu_si256((__m256i *)(void *)tmp, vacc);
    for (int k = 0; k < 8; ++k) acc += tmp[k];
#endif
    for (; i < n; ++i)
        acc += ((int32_t)w[i] - one) + ((int32_t)x[i] - one);
    return acc;
}

static inline uint32_t sbp_ai_resolve_hoisted(const sbp_ai_fmt_t *f, int32_t acc_d,
                                              int32_t total_scale, int32_t *beta) {
    int32_t raw = (int32_t)f->msb + acc_d + total_scale * (int32_t)f->q;
    return sbp_ai_lin_clamp_rebase(f, raw, beta);
}

static inline void sbp_ai_gemm_hoisted_sbp16_nt(const sbp_ai_fmt_t *f,
                                                const uint16_t *W, const uint16_t *B_T,
                                                int32_t scale_w, int32_t scale_b,
                                                uint32_t *Y, size_t M, size_t K, size_t N,
                                                int32_t *beta) {
    const int32_t total_scale = (int32_t)K * (scale_w + scale_b);
    for (size_t m = 0; m < M; ++m) {
        const uint16_t *wr = W + m * K;
        uint32_t *yr = Y + m * N;
        for (size_t n = 0; n < N; ++n) {
            int32_t acc_d = sbp_ai_dot_hoisted_sbp16_n(wr, B_T + n * K, K);
            yr[n] = sbp_ai_resolve_hoisted(f, acc_d, total_scale, beta);
        }
    }
}

/* Register-blocked 4x4 O(M*N*K) AVX2 microkernel for 3-stage hoisted SBP16 GEMM.
 * Uses 16-bit epi16 subtraction around ONE (16 lanes/op) where delta fits in int16,
 * widening via _mm256_madd_epi16(x, 1) to 32-bit accumulators for zero overflow. */
static inline void sbp_ai_gemm_hoisted_sbp16_4x4_nt(const sbp_ai_fmt_t *f,
                                                    const uint16_t *W, const uint16_t *B_T,
                                                    int32_t scale_w, int32_t scale_b,
                                                    uint32_t *Y, size_t M, size_t K, size_t N,
                                                    int32_t *beta) {
    const int32_t total_scale = (int32_t)K * (scale_w + scale_b);
    size_t m = 0;
#if defined(__AVX2__)
    const __m256i v_one16 = _mm256_set1_epi16((short)0xC000u);
    const __m256i v_ones  = _mm256_set1_epi16(1);
    for (; m + 4 <= M; m += 4) {
        const uint16_t *w0 = W + (m + 0) * K;
        const uint16_t *w1 = W + (m + 1) * K;
        const uint16_t *w2 = W + (m + 2) * K;
        const uint16_t *w3 = W + (m + 3) * K;
        size_t n = 0;
        for (; n + 4 <= N; n += 4) {
            const uint16_t *b0 = B_T + (n + 0) * K;
            const uint16_t *b1 = B_T + (n + 1) * K;
            const uint16_t *b2 = B_T + (n + 2) * K;
            const uint16_t *b3 = B_T + (n + 3) * K;
            __m256i a00 = _mm256_setzero_si256(), a01 = _mm256_setzero_si256(), a02 = _mm256_setzero_si256(), a03 = _mm256_setzero_si256();
            __m256i a10 = _mm256_setzero_si256(), a11 = _mm256_setzero_si256(), a12 = _mm256_setzero_si256(), a13 = _mm256_setzero_si256();
            __m256i a20 = _mm256_setzero_si256(), a21 = _mm256_setzero_si256(), a22 = _mm256_setzero_si256(), a23 = _mm256_setzero_si256();
            __m256i a30 = _mm256_setzero_si256(), a31 = _mm256_setzero_si256(), a32 = _mm256_setzero_si256(), a33 = _mm256_setzero_si256();
            size_t k = 0;
            for (; k + 16 <= K; k += 16) {
                __m256i vw0 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(w0 + k)), v_one16);
                __m256i vw1 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(w1 + k)), v_one16);
                __m256i vw2 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(w2 + k)), v_one16);
                __m256i vw3 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(w3 + k)), v_one16);
                __m256i vb0 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(b0 + k)), v_one16);
                __m256i vb1 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(b1 + k)), v_one16);
                __m256i vb2 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(b2 + k)), v_one16);
                __m256i vb3 = _mm256_sub_epi16(_mm256_loadu_si256((const __m256i *)(const void *)(b3 + k)), v_one16);
                a00 = _mm256_add_epi32(a00, _mm256_madd_epi16(_mm256_add_epi16(vw0, vb0), v_ones));
                a01 = _mm256_add_epi32(a01, _mm256_madd_epi16(_mm256_add_epi16(vw0, vb1), v_ones));
                a02 = _mm256_add_epi32(a02, _mm256_madd_epi16(_mm256_add_epi16(vw0, vb2), v_ones));
                a03 = _mm256_add_epi32(a03, _mm256_madd_epi16(_mm256_add_epi16(vw0, vb3), v_ones));
                a10 = _mm256_add_epi32(a10, _mm256_madd_epi16(_mm256_add_epi16(vw1, vb0), v_ones));
                a11 = _mm256_add_epi32(a11, _mm256_madd_epi16(_mm256_add_epi16(vw1, vb1), v_ones));
                a12 = _mm256_add_epi32(a12, _mm256_madd_epi16(_mm256_add_epi16(vw1, vb2), v_ones));
                a13 = _mm256_add_epi32(a13, _mm256_madd_epi16(_mm256_add_epi16(vw1, vb3), v_ones));
                a20 = _mm256_add_epi32(a20, _mm256_madd_epi16(_mm256_add_epi16(vw2, vb0), v_ones));
                a21 = _mm256_add_epi32(a21, _mm256_madd_epi16(_mm256_add_epi16(vw2, vb1), v_ones));
                a22 = _mm256_add_epi32(a22, _mm256_madd_epi16(_mm256_add_epi16(vw2, vb2), v_ones));
                a23 = _mm256_add_epi32(a23, _mm256_madd_epi16(_mm256_add_epi16(vw2, vb3), v_ones));
                a30 = _mm256_add_epi32(a30, _mm256_madd_epi16(_mm256_add_epi16(vw3, vb0), v_ones));
                a31 = _mm256_add_epi32(a31, _mm256_madd_epi16(_mm256_add_epi16(vw3, vb1), v_ones));
                a32 = _mm256_add_epi32(a32, _mm256_madd_epi16(_mm256_add_epi16(vw3, vb2), v_ones));
                a33 = _mm256_add_epi32(a33, _mm256_madd_epi16(_mm256_add_epi16(vw3, vb3), v_ones));
            }
            const __m256i accs[4][4] = {
                { a00, a01, a02, a03 },
                { a10, a11, a12, a13 },
                { a20, a21, a22, a23 },
                { a30, a31, a32, a33 }
            };
            const uint16_t *wrows[4] = { w0, w1, w2, w3 };
            const uint16_t *brows[4] = { b0, b1, b2, b3 };
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    int32_t tmp[8], s = 0;
                    _mm256_storeu_si256((__m256i *)(void *)tmp, accs[r][c]);
                    for (int t = 0; t < 8; ++t) s += tmp[t];
                    for (size_t kt = k; kt < K; ++kt)
                        s += ((int32_t)wrows[r][kt] - 0xC000) + ((int32_t)brows[c][kt] - 0xC000);
                    Y[(m + (size_t)r) * N + (n + (size_t)c)] = sbp_ai_resolve_hoisted(f, s, total_scale, beta);
                }
            }
        }
        for (; n < N; ++n) {
            for (size_t r = 0; r < 4; ++r) {
                int32_t s = sbp_ai_dot_hoisted_sbp16_n(W + (m + r) * K, B_T + n * K, K);
                Y[(m + r) * N + n] = sbp_ai_resolve_hoisted(f, s, total_scale, beta);
            }
        }
    }
#endif
    for (; m < M; ++m) {
        const uint16_t *wr = W + m * K;
        uint32_t *yr = Y + m * N;
        for (size_t n = 0; n < N; ++n) {
            int32_t acc_d = sbp_ai_dot_hoisted_sbp16_n(wr, B_T + n * K, K);
            yr[n] = sbp_ai_resolve_hoisted(f, acc_d, total_scale, beta);
        }
    }
}

/* Signed 4x4 register-blocked O(M*N*K) AVX2 microkernel for 3-stage hoisted SBP16 GEMM.
 * Handles arbitrary positive & negative SBP16 weights/activations:
 *   sign bit = (w < 0x8000) ^ (b < 0x8000)  (exact SBP16 sign-mirror XNOR/XOR)
 *   mag      = sign ? (0xFFFF - word) : word
 *   d_prod   = (mag_w - ONE) + (mag_b - ONE)
 *   signed_d = sign ? -d_prod : d_prod      (branchless AVX2 sign apply)
 * Zero float, zero double, zero FMA, zero inner-loop rebasing. */
static inline void sbp_ai_gemm_signed_hoisted_sbp16_4x4_nt(const sbp_ai_fmt_t *f,
                                                           const uint16_t *W, const uint16_t *B_T,
                                                           uint32_t *Y, size_t M, size_t K, size_t N,
                                                           int32_t *beta) {
    size_t m = 0;
#if defined(__AVX2__)
    const __m256i v_msb16  = _mm256_set1_epi16((short)0x8000u);
    const __m256i v_mask16 = _mm256_set1_epi16((short)0xFFFFu);
    const __m256i v_one16  = _mm256_set1_epi16((short)0xC000u);
    for (; m + 4 <= M; m += 4) {
        const uint16_t *w0 = W + (m + 0) * K;
        const uint16_t *w1 = W + (m + 1) * K;
        const uint16_t *w2 = W + (m + 2) * K;
        const uint16_t *w3 = W + (m + 3) * K;
        size_t n = 0;
        for (; n + 4 <= N; n += 4) {
            const uint16_t *b0 = B_T + (n + 0) * K;
            const uint16_t *b1 = B_T + (n + 1) * K;
            const uint16_t *b2 = B_T + (n + 2) * K;
            const uint16_t *b3 = B_T + (n + 3) * K;
            __m256i a00 = _mm256_setzero_si256(), a01 = _mm256_setzero_si256(), a02 = _mm256_setzero_si256(), a03 = _mm256_setzero_si256();
            __m256i a10 = _mm256_setzero_si256(), a11 = _mm256_setzero_si256(), a12 = _mm256_setzero_si256(), a13 = _mm256_setzero_si256();
            __m256i a20 = _mm256_setzero_si256(), a21 = _mm256_setzero_si256(), a22 = _mm256_setzero_si256(), a23 = _mm256_setzero_si256();
            __m256i a30 = _mm256_setzero_si256(), a31 = _mm256_setzero_si256(), a32 = _mm256_setzero_si256(), a33 = _mm256_setzero_si256();
            size_t k = 0;
            for (; k + 16 <= K; k += 16) {
                /* Load & extract sign (-1 if neg, 0 if pos) + magnitude delta from ONE */
                __m256i rw0 = _mm256_loadu_si256((const __m256i *)(const void *)(w0 + k));
                __m256i rw1 = _mm256_loadu_si256((const __m256i *)(const void *)(w1 + k));
                __m256i rw2 = _mm256_loadu_si256((const __m256i *)(const void *)(w2 + k));
                __m256i rw3 = _mm256_loadu_si256((const __m256i *)(const void *)(w3 + k));
                __m256i rb0 = _mm256_loadu_si256((const __m256i *)(const void *)(b0 + k));
                __m256i rb1 = _mm256_loadu_si256((const __m256i *)(const void *)(b1 + k));
                __m256i rb2 = _mm256_loadu_si256((const __m256i *)(const void *)(b2 + k));
                __m256i rb3 = _mm256_loadu_si256((const __m256i *)(const void *)(b3 + k));

                /* SBP16: neg iff high bit (0x8000) == 0, so sign_mask = ~srai(w, 15) */
                __m256i sw0 = _mm256_xor_si256(_mm256_srai_epi16(rw0, 15), v_mask16);
                __m256i sw1 = _mm256_xor_si256(_mm256_srai_epi16(rw1, 15), v_mask16);
                __m256i sw2 = _mm256_xor_si256(_mm256_srai_epi16(rw2, 15), v_mask16);
                __m256i sw3 = _mm256_xor_si256(_mm256_srai_epi16(rw3, 15), v_mask16);
                __m256i sb0 = _mm256_xor_si256(_mm256_srai_epi16(rb0, 15), v_mask16);
                __m256i sb1 = _mm256_xor_si256(_mm256_srai_epi16(rb1, 15), v_mask16);
                __m256i sb2 = _mm256_xor_si256(_mm256_srai_epi16(rb2, 15), v_mask16);
                __m256i sb3 = _mm256_xor_si256(_mm256_srai_epi16(rb3, 15), v_mask16);

                /* mag = (w ^ sign_mask), delta = mag - ONE */
                __m256i dw0 = _mm256_sub_epi16(_mm256_xor_si256(rw0, sw0), v_one16);
                __m256i dw1 = _mm256_sub_epi16(_mm256_xor_si256(rw1, sw1), v_one16);
                __m256i dw2 = _mm256_sub_epi16(_mm256_xor_si256(rw2, sw2), v_one16);
                __m256i dw3 = _mm256_sub_epi16(_mm256_xor_si256(rw3, sw3), v_one16);
                __m256i db0 = _mm256_sub_epi16(_mm256_xor_si256(rb0, sb0), v_one16);
                __m256i db1 = _mm256_sub_epi16(_mm256_xor_si256(rb1, sb1), v_one16);
                __m256i db2 = _mm256_sub_epi16(_mm256_xor_si256(rb2, sb2), v_one16);
                __m256i db3 = _mm256_sub_epi16(_mm256_xor_si256(rb3, sb3), v_one16);

                /* Widen to 32-bit before negation to prevent INT16_MIN (-32768) wrap */
                #define SBP_SIGNED_MAC(ACC, DW, DB, SW, SB) do { \
                    __m256i _sm = _mm256_xor_si256((SW), (SB)); \
                    __m256i _dlo = _mm256_add_epi32(_mm256_cvtepi16_epi32(_mm256_castsi256_si128((DW))), \
                                                    _mm256_cvtepi16_epi32(_mm256_castsi256_si128((DB)))); \
                    __m256i _dhi = _mm256_add_epi32(_mm256_cvtepi16_epi32(_mm256_extracti128_si256((DW), 1)), \
                                                    _mm256_cvtepi16_epi32(_mm256_extracti128_si256((DB), 1))); \
                    __m256i _mlo = _mm256_cvtepi16_epi32(_mm256_castsi256_si128(_sm)); \
                    __m256i _mhi = _mm256_cvtepi16_epi32(_mm256_extracti128_si256(_sm, 1)); \
                    _dlo = _mm256_sub_epi32(_mm256_xor_si256(_dlo, _mlo), _mlo); \
                    _dhi = _mm256_sub_epi32(_mm256_xor_si256(_dhi, _mhi), _mhi); \
                    (ACC) = _mm256_add_epi32((ACC), _mm256_add_epi32(_dlo, _dhi)); \
                } while (0)

                SBP_SIGNED_MAC(a00, dw0, db0, sw0, sb0); SBP_SIGNED_MAC(a01, dw0, db1, sw0, sb1);
                SBP_SIGNED_MAC(a02, dw0, db2, sw0, sb2); SBP_SIGNED_MAC(a03, dw0, db3, sw0, sb3);
                SBP_SIGNED_MAC(a10, dw1, db0, sw1, sb0); SBP_SIGNED_MAC(a11, dw1, db1, sw1, sb1);
                SBP_SIGNED_MAC(a12, dw1, db2, sw1, sb2); SBP_SIGNED_MAC(a13, dw1, db3, sw1, sb3);
                SBP_SIGNED_MAC(a20, dw2, db0, sw2, sb0); SBP_SIGNED_MAC(a21, dw2, db1, sw2, sb1);
                SBP_SIGNED_MAC(a22, dw2, db2, sw2, sb2); SBP_SIGNED_MAC(a23, dw2, db3, sw2, sb3);
                SBP_SIGNED_MAC(a30, dw3, db0, sw3, sb0); SBP_SIGNED_MAC(a31, dw3, db1, sw3, sb1);
                SBP_SIGNED_MAC(a32, dw3, db2, sw3, sb2); SBP_SIGNED_MAC(a33, dw3, db3, sw3, sb3);
                #undef SBP_SIGNED_MAC
            }
            const __m256i accs[4][4] = {
                { a00, a01, a02, a03 }, { a10, a11, a12, a13 },
                { a20, a21, a22, a23 }, { a30, a31, a32, a33 }
            };
            const uint16_t *wrows[4] = { w0, w1, w2, w3 };
            const uint16_t *brows[4] = { b0, b1, b2, b3 };
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    int32_t tmp[8], s = 0;
                    _mm256_storeu_si256((__m256i *)(void *)tmp, accs[r][c]);
                    for (int t = 0; t < 8; ++t) s += tmp[t];
                    for (size_t kt = k; kt < K; ++kt) {
                        uint8_t sw = (uint8_t)(wrows[r][kt] < 0x8000u);
                        uint8_t sb = (uint8_t)(brows[c][kt] < 0x8000u);
                        int32_t dw = (int32_t)(sw ? (0xFFFFu - wrows[r][kt]) : wrows[r][kt]) - 0xC000;
                        int32_t db = (int32_t)(sb ? (0xFFFFu - brows[c][kt]) : brows[c][kt]) - 0xC000;
                        s += (sw ^ sb) ? -(dw + db) : (dw + db);
                    }
                    Y[(m + (size_t)r) * N + (n + (size_t)c)] = sbp_ai_lin_clamp_rebase(f, (int32_t)f->msb + s, beta);
                }
            }
        }
        /* Ensure trailing columns (N % 4 != 0) are computed via exact scalar path */
        for (; n < N; ++n) {
            for (size_t r = 0; r < 4; ++r) {
                int32_t s = 0;
                for (size_t kt = 0; kt < K; ++kt) {
                    uint8_t sw = (uint8_t)(W[(m + r) * K + kt] < 0x8000u);
                    uint8_t sb = (uint8_t)(B_T[n * K + kt] < 0x8000u);
                    int32_t dw = (int32_t)(sw ? (0xFFFFu - W[(m + r) * K + kt]) : W[(m + r) * K + kt]) - 0xC000;
                    int32_t db = (int32_t)(sb ? (0xFFFFu - B_T[n * K + kt]) : B_T[n * K + kt]) - 0xC000;
                    s += (sw ^ sb) ? -(dw + db) : (dw + db);
                }
                Y[(m + r) * N + n] = sbp_ai_lin_clamp_rebase(f, (int32_t)f->msb + s, beta);
            }
        }
        (void)v_msb16;
    }
#endif
    for (; m < M; ++m) {
        for (size_t n = 0; n < N; ++n) {
            int32_t s = 0;
            for (size_t k = 0; k < K; ++k) {
                uint8_t sw = (uint8_t)(W[m * K + k] < 0x8000u);
                uint8_t sb = (uint8_t)(B_T[n * K + k] < 0x8000u);
                int32_t dw = (int32_t)(sw ? (0xFFFFu - W[m * K + k]) : W[m * K + k]) - 0xC000;
                int32_t db = (int32_t)(sb ? (0xFFFFu - B_T[n * K + k]) : B_T[n * K + k]) - 0xC000;
                s += (sw ^ sb) ? -(dw + db) : (dw + db);
            }
            Y[m * N + n] = sbp_ai_lin_clamp_rebase(f, (int32_t)f->msb + s, beta);
        }
    }
}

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
static inline int32_t sbp_uop_delta(const sbp_uop_cfg_t *c, uint16_t w, uint16_t b) {
    if (!c->signed_op) {
        /* Polar wrap-free single op: rho delta + phase wrap */
        int32_t r_shift = (c->phase_mask == 0x00FFu) ? 8 :
                          (c->phase_mask == 0x000Fu) ? 4 : 2;
        int32_t r_mid   = (int32_t)(1u << (r_shift - 1));
        int32_t rw = (int32_t)((w >> r_shift) & c->phase_mask) - r_mid;
        int32_t rb = (int32_t)((b >> r_shift) & c->phase_mask) - r_mid;
        return rw + rb;
    }
    uint8_t sw = (uint8_t)(w < c->msb);
    uint8_t sb = (uint8_t)(b < c->msb);
    int32_t dw = (int32_t)(sw ? (c->mask - w) : w) - (int32_t)c->one;
    int32_t db = (int32_t)(sb ? (c->mask - b) : b) - (int32_t)c->one;
    return (sw ^ sb) ? -(dw + db) : (dw + db);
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
#endif
    for (; i < n; ++i) out[i] = (uint16_t)((in[i] & rm) | ((in[i] + dt) & pm));
}

/* Unified uint16_t (16-lane AVX2) GEMM — sign is structural (MSB bit 15 for SBP16), branchless. */
static inline void sbp_uop_gemm_nt(const sbp_uop_cfg_t *c,
                                   const uint16_t *W, const uint16_t *B_T,
                                   int32_t *Y, size_t M, size_t K, size_t N) {
    if (c->phase_mask == 0x0000u && c->signed_op && c->msb == 0x8000u) {
        /* 16-lane branchless AVX2 structural-sign inner loop */
        for (size_t m = 0; m < M; ++m)
            for (size_t n = 0; n < N; ++n) {
                int32_t acc = 0;
                size_t k = 0;
#if defined(__AVX2__)
                const __m256i v_mask = _mm256_set1_epi16((short)0xFFFFu);
                const __m256i v_one  = _mm256_set1_epi16((short)c->one);
                __m256i vacc = _mm256_setzero_si256();
                for (; k + 16 <= K; k += 16) {
                    __m256i rw = _mm256_loadu_si256((const __m256i *)(const void *)(W + m * K + k));
                    __m256i rb = _mm256_loadu_si256((const __m256i *)(const void *)(B_T + n * K + k));
                    __m256i sw = _mm256_xor_si256(_mm256_srai_epi16(rw, 15), v_mask);
                    __m256i sb = _mm256_xor_si256(_mm256_srai_epi16(rb, 15), v_mask);
                    __m256i dw = _mm256_sub_epi16(_mm256_xor_si256(rw, sw), v_one);
                    __m256i db = _mm256_sub_epi16(_mm256_xor_si256(rb, sb), v_one);
                    __m256i sm = _mm256_xor_si256(sw, sb);
                    __m256i dlo = _mm256_add_epi32(_mm256_cvtepi16_epi32(_mm256_castsi256_si128(dw)),
                                                   _mm256_cvtepi16_epi32(_mm256_castsi256_si128(db)));
                    __m256i dhi = _mm256_add_epi32(_mm256_cvtepi16_epi32(_mm256_extracti128_si256(dw, 1)),
                                                   _mm256_cvtepi16_epi32(_mm256_extracti128_si256(db, 1)));
                    __m256i mlo = _mm256_cvtepi16_epi32(_mm256_castsi256_si128(sm));
                    __m256i mhi = _mm256_cvtepi16_epi32(_mm256_extracti128_si256(sm, 1));
                    dlo = _mm256_sub_epi32(_mm256_xor_si256(dlo, mlo), mlo);
                    dhi = _mm256_sub_epi32(_mm256_xor_si256(dhi, mhi), mhi);
                    vacc = _mm256_add_epi32(vacc, _mm256_add_epi32(dlo, dhi));
                }
                int32_t tmp[8];
                _mm256_storeu_si256((__m256i *)(void *)tmp, vacc);
                for (int t = 0; t < 8; ++t) acc += tmp[t];
#endif
                for (; k < K; ++k) acc += sbp_uop_delta(c, W[m * K + k], B_T[n * K + k]);
                Y[m * N + n] = acc;
            }
        return;
    }
    for (size_t m = 0; m < M; ++m)
        for (size_t n = 0; n < N; ++n) {
            int32_t acc = 0;
            for (size_t k = 0; k < K; ++k)
                acc += sbp_uop_delta(c, W[m * K + k], B_T[n * K + k]);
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
#endif
    for (; i < n; ++i) out[i] = (uint8_t)((in[i] & rm) | ((in[i] + dt) & pm));
}

/* Unified uint8_t (32-lane AVX2) GEMM — sign is structural (MSB bit), branchless. */
static inline void sbp_uop_gemm_u8_nt(const sbp_uop_cfg_t *c,
                                      const uint8_t *W, const uint8_t *B_T,
                                      int32_t *Y, size_t M, size_t K, size_t N) {
    if (c->phase_mask == 0x0000u && c->msb == 0x0080u && c->signed_op) {
        for (size_t m = 0; m < M; ++m)
            for (size_t n = 0; n < N; ++n) {
                int32_t acc = 0;
                size_t k = 0;
#if defined(__AVX2__)
                const __m256i v_one  = _mm256_set1_epi8((char)c->one);
                const __m256i v_msb  = _mm256_set1_epi8((char)0x80u);
                const __m256i v_zero = _mm256_setzero_si256();
                const __m256i v_ones = _mm256_set1_epi16(1);
                __m256i vacc = _mm256_setzero_si256();
                for (; k + 32 <= K; k += 32) {
                    __m256i rw = _mm256_loadu_si256((const __m256i *)(const void *)(W + m * K + k));
                    __m256i rb = _mm256_loadu_si256((const __m256i *)(const void *)(B_T + n * K + k));
                    __m256i sw = _mm256_cmpgt_epi8(v_zero, _mm256_xor_si256(rw, v_msb));
                    __m256i sb = _mm256_cmpgt_epi8(v_zero, _mm256_xor_si256(rb, v_msb));
                    __m256i dw = _mm256_sub_epi8(_mm256_xor_si256(rw, sw), v_one);
                    __m256i db = _mm256_sub_epi8(_mm256_xor_si256(rb, sb), v_one);
                    __m256i sm = _mm256_xor_si256(sw, sb);
                    /* Widen to 16-bit before add/negate to prevent INT8_MIN (-128) wrap */
                    __m256i dw_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(dw));
                    __m256i db_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(db));
                    __m256i dw_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(dw, 1));
                    __m256i db_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(db, 1));
                    __m256i sm_lo = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(sm));
                    __m256i sm_hi = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(sm, 1));
                    __m256i lo = _mm256_add_epi16(dw_lo, db_lo);
                    __m256i hi = _mm256_add_epi16(dw_hi, db_hi);
                    lo = _mm256_sub_epi16(_mm256_xor_si256(lo, sm_lo), sm_lo);
                    hi = _mm256_sub_epi16(_mm256_xor_si256(hi, sm_hi), sm_hi);
                    vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(lo, v_ones));
                    vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(hi, v_ones));
                }
                int32_t tmp[8];
                _mm256_storeu_si256((__m256i *)(void *)tmp, vacc);
                for (int t = 0; t < 8; ++t) acc += tmp[t];
#endif
                for (; k < K; ++k) acc += sbp_uop_delta(c, (uint16_t)W[m * K + k], (uint16_t)B_T[n * K + k]);
                Y[m * N + n] = acc;
            }
        return;
    }
    for (size_t m = 0; m < M; ++m)
        for (size_t n = 0; n < N; ++n) {
            int32_t acc = 0;
            for (size_t k = 0; k < K; ++k)
                acc += sbp_uop_delta(c, (uint16_t)W[m * K + k], (uint16_t)B_T[n * K + k]);
            Y[m * N + n] = acc;
        }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_CYLINDERS_SIMD_H */
