/*
 * sbp8_train_tile.h — Tiled 8-bit SBP8 Training Kernel (Forward, Backward, SGD)
 *
 * Uses the exact same super-block tile geometry (SBP8_TILE_ELEMS = 256 = 8 * 32)
 * and SoA contiguous layout as sdk/ml/sbp4_tiled.h:
 *   - Forward     : Y  = W * X     (32-lane AVX2 structural-sign SBP8 delta add)
 *   - Backward dX : dX = W^T * dY  (same single primitive!)
 *   - Backward dW : dW += dY x X   (int32 outer-product tile accumulator)
 *   - SGD step    : W -= dW >> lr  (pure integer shift LR, clamped to finite SBP8)
 *
 * Zero float, zero double, zero libm, zero multiply inside the hot loop,
 * zero malloc (all buffers caller-supplied and reused across steps).
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP8_TRAIN_TILE_H
#define SBP8_TRAIN_TILE_H

#include "sbp_ai_kernel.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SBP8_TR_MSB  0x80u
#define SBP8_TR_ONE  0xC0u
#define SBP8_TR_MASK 0xFFu
#define SBP8_TR_TOP  0xFDu
#define SBP8_TR_TILE 256u /* matches 8 * 32 tile from sbp4_tiled.h */

/* Signed displacement decode/encode for finite SBP8 (exact virtual sign mirror) */
static inline int32_t sbp8_tr_to_disp(uint8_t w) {
    return (w < SBP8_TR_MSB) ? ((int32_t)w + 1 - (int32_t)SBP8_TR_MSB)
                             : ((int32_t)w - (int32_t)SBP8_TR_MSB);
}

static inline uint8_t sbp8_tr_from_disp(int32_t d) {
    if (d > 125)  d = 125;   /* clamp to SBP8_TR_TOP (0xFD) */
    if (d < -125) d = -125;  /* clamp to 2 (skip 0=ZERO, 1=-INF) */
    return (d < 0) ? (uint8_t)((int32_t)SBP8_TR_MSB - 1 + d)
                   : (uint8_t)((int32_t)SBP8_TR_MSB + d);
}

/* Forward pass: delegates directly to the single unified inference/training
 * 32-lane AVX2 kernel in sdk/ml/sbp_ai_kernel.h (zero duplicated SIMD code!). */
static inline void sbp8_train_fwd_tile(const uint8_t *W, const uint8_t *x,
                                       int32_t *y_out, size_t M, size_t K) {
    sbp_uop_cfg_t c8 = sbp_uop_sbp8();
    sbp_k_gemv_u8(&c8, W, x, y_out, M, K);
}

/* Forward pass: linear-disp dot for exact MSE gradient matching (AVX2 / WASM SIMD128) */
static inline void sbp8_train_fwd_linear(const uint8_t *W, const uint8_t *x,
                                         int32_t *y_out, size_t M, size_t K) {
#if defined(__AVX2__)
    const __m256i v_msb = _mm256_set1_epi16((short)SBP8_TR_MSB);
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i16x8_splat((int16_t)SBP8_TR_MSB);
#endif
    for (size_t m = 0u; m < M; ++m) {
        int32_t acc = 0;
        const uint8_t *wr = W + m * K;
        size_t k = 0u;
#if defined(__AVX2__)
        __m256i vacc = _mm256_setzero_si256();
        for (; k + 16u <= K; k += 16u) {
            __m256i vw = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(const void *)(wr + k)));
            __m256i vx = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i *)(const void *)(x + k)));
            __m256i dw = _mm256_sub_epi16(_mm256_sub_epi16(vw, v_msb), _mm256_cmpgt_epi16(v_msb, vw));
            __m256i dx = _mm256_sub_epi16(_mm256_sub_epi16(vx, v_msb), _mm256_cmpgt_epi16(v_msb, vx));
            vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(dw, dx));
        }
        acc += sbp_hsum_i32(vacc);
#elif defined(__wasm_simd128__)
        v128_t vacc = wasm_i32x4_splat(0);
        for (; k + 8u <= K; k += 8u) {
            v128_t vw = wasm_u16x8_load8x8(wr + k);
            v128_t vx = wasm_u16x8_load8x8(x + k);
            v128_t dw = wasm_i16x8_sub(wasm_i16x8_sub(vw, v_msb), wasm_i16x8_gt(v_msb, vw));
            v128_t dx = wasm_i16x8_sub(wasm_i16x8_sub(vx, v_msb), wasm_i16x8_gt(v_msb, vx));
            vacc = wasm_i32x4_add(vacc, wasm_i32x4_dot_i16x8(dw, dx));
        }
        acc += wasm_i32x4_extract_lane(vacc, 0) + wasm_i32x4_extract_lane(vacc, 1)
             + wasm_i32x4_extract_lane(vacc, 2) + wasm_i32x4_extract_lane(vacc, 3);
#endif
        for (; k < K; ++k) {
            acc += sbp8_tr_to_disp(wr[k]) * sbp8_tr_to_disp(x[k]);
        }
        y_out[m] = acc;
    }
}

/* Backward dX = W^T * dY (AVX2 / WASM SIMD128 tiled outer-accumulate) */
static inline void sbp8_train_bwd_x_tile(const uint8_t *W, const int32_t *dy,
                                         int32_t *dx_out, size_t M, size_t K) {
    for (size_t k = 0u; k < K; ++k) dx_out[k] = 0;
#if defined(__AVX2__)
    const __m256i v_msb = _mm256_set1_epi32((int32_t)SBP8_TR_MSB);
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)SBP8_TR_MSB);
#endif
    for (size_t m = 0u; m < M; ++m) {
        int32_t g = dy[m];
        if (g == 0) continue;
        const uint8_t *wr = W + m * K;
#if defined(__AVX2__)
        const __m256i vg = _mm256_set1_epi32(g);
#elif defined(__wasm_simd128__)
        const v128_t vg  = wasm_i32x4_splat(g);
#endif
        for (size_t base = 0u; base < K; base += SBP8_TR_TILE) {
            size_t end = base + SBP8_TR_TILE;
            if (end > K) end = K;
            size_t k = base;
#if defined(__AVX2__)
            for (; k + 8u <= end; k += 8u) {
                __m256i vw = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(wr + k)));
                __m256i dw = _mm256_sub_epi32(_mm256_sub_epi32(vw, v_msb), _mm256_cmpgt_epi32(v_msb, vw));
                __m256i vd = _mm256_loadu_si256((const __m256i *)(const void *)(dx_out + k));
                _mm256_storeu_si256((__m256i *)(void *)(dx_out + k),
                                    _mm256_add_epi32(vd, _mm256_mullo_epi32(vg, dw)));
            }
#elif defined(__wasm_simd128__)
            for (; k + 4u <= end; k += 4u) {
                v128_t vw = wasm_u32x4_make(wr[k], wr[k + 1u], wr[k + 2u], wr[k + 3u]);
                v128_t dw = wasm_i32x4_sub(wasm_i32x4_sub(vw, v_msb), wasm_i32x4_gt(v_msb, vw));
                v128_t vd = wasm_v128_load(dx_out + k);
                wasm_v128_store(dx_out + k, wasm_i32x4_add(vd, wasm_i32x4_mul(vg, dw)));
            }
#endif
            for (; k < end; ++k) {
                dx_out[k] += g * sbp8_tr_to_disp(wr[k]);
            }
        }
    }
}

/* Backward dW += dY x X (AVX2 / WASM SIMD128 tiled outer-product accumulate) */
static inline void sbp8_train_bwd_w_tile(const int32_t *dy, const uint8_t *x,
                                         int32_t *dw_acc, size_t M, size_t K) {
#if defined(__AVX2__)
    const __m256i v_msb = _mm256_set1_epi32((int32_t)SBP8_TR_MSB);
#elif defined(__wasm_simd128__)
    const v128_t v_msb  = wasm_i32x4_splat((int32_t)SBP8_TR_MSB);
#endif
    for (size_t m = 0u; m < M; ++m) {
        int32_t g = dy[m];
        if (g == 0) continue;
        int32_t *dwr = dw_acc + m * K;
#if defined(__AVX2__)
        const __m256i vg = _mm256_set1_epi32(g);
#elif defined(__wasm_simd128__)
        const v128_t vg  = wasm_i32x4_splat(g);
#endif
        for (size_t base = 0u; base < K; base += SBP8_TR_TILE) {
            size_t end = base + SBP8_TR_TILE;
            if (end > K) end = K;
            size_t k = base;
#if defined(__AVX2__)
            for (; k + 8u <= end; k += 8u) {
                __m256i vx = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(x + k)));
                __m256i dx = _mm256_sub_epi32(_mm256_sub_epi32(vx, v_msb), _mm256_cmpgt_epi32(v_msb, vx));
                __m256i vd = _mm256_loadu_si256((const __m256i *)(const void *)(dwr + k));
                _mm256_storeu_si256((__m256i *)(void *)(dwr + k),
                                    _mm256_add_epi32(vd, _mm256_mullo_epi32(vg, dx)));
            }
#elif defined(__wasm_simd128__)
            for (; k + 4u <= end; k += 4u) {
                v128_t vx = wasm_u32x4_make(x[k], x[k + 1u], x[k + 2u], x[k + 3u]);
                v128_t dx = wasm_i32x4_sub(wasm_i32x4_sub(vx, v_msb), wasm_i32x4_gt(v_msb, vx));
                v128_t vd = wasm_v128_load(dwr + k);
                wasm_v128_store(dwr + k, wasm_i32x4_add(vd, wasm_i32x4_mul(vg, dx)));
            }
#endif
            for (; k < end; ++k) {
                dwr[k] += g * sbp8_tr_to_disp(x[k]);
            }
        }
    }
}

/* Odd-symmetric shift matching engine/P07N_SBP8TrainFinite.v sym_shift_odd */
static inline int32_t sbp8_tr_sym_shift(int32_t g, uint32_t k) {
    if (k >= 31u) return 0;
    return (g < 0) ? -((int32_t)((0u - (uint32_t)g) >> k)) : (int32_t)((uint32_t)g >> k);
}

/* Pure-SBP8 SGD update via unified P00F vadd (sbp_ai_lin_sub).
 * Uses true SBP L_beta base-change rebase (N06_RebaseLine: any positive base
 * ratio alpha = ln(B)/ln(B0), with alpha = 2 step as the C integer fast path).
 *   - When beta_out is provided, overflow steps *beta_out via sbp_ai_lin_sub.
 *   - When beta_out is NULL (no rebase frame), saturates strictly to [2,253]
 *     (P09N_SBP8TrainFinite.v) so sentinels 0/1/254/255 are never hit. */
static inline void sbp8_train_sgd_step_beta(uint8_t *W, const int32_t *dw_acc,
                                            size_t count, uint32_t lr_shift,
                                            int32_t *beta_out) {
    sbp_ai_fmt_t f = sbp_ai_fmt_sbp8();
    size_t i = 0u;
#if defined(__AVX2__)
    if (lr_shift < 31u) {
        const __m256i v_zero = _mm256_setzero_si256();
        const __m256i v_msb  = _mm256_set1_epi32((int32_t)SBP8_TR_MSB);
        const __m256i v_lo   = _mm256_set1_epi32(2);
        const __m256i v_hi   = _mm256_set1_epi32(253);
        const __m256i v_c125 = _mm256_set1_epi32(125);
        const __m256i v_n125 = _mm256_set1_epi32(-125);
        const __m256i v_sh   = _mm256_set1_epi32((int32_t)lr_shift);
        for (; i + 8u <= count; i += 8u) {
            __m256i vg   = _mm256_loadu_si256((const __m256i *)(const void *)(dw_acc + i));
            __m256i gneg = _mm256_cmpgt_epi32(v_zero, vg);
            __m256i amag = _mm256_sub_epi32(_mm256_xor_si256(vg, gneg), gneg);
            __m256i sh_m = _mm256_srlv_epi32(amag, v_sh);
            __m256i step = _mm256_sub_epi32(_mm256_xor_si256(sh_m, gneg), gneg);
            step = _mm256_max_epi32(v_n125, _mm256_min_epi32(v_c125, step));
            __m256i vw   = _mm256_cvtepu8_epi32(_mm_loadl_epi64((const __m128i *)(const void *)(W + i)));
            __m256i sent = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, vw), _mm256_cmpgt_epi32(vw, v_hi));
            __m256i dw   = _mm256_sub_epi32(_mm256_sub_epi32(vw, v_msb), _mm256_cmpgt_epi32(v_msb, vw));
            __m256i dn   = _mm256_sub_epi32(dw, step);
            __m256i neg  = _mm256_cmpgt_epi32(v_zero, dn);
            __m256i raw  = _mm256_add_epi32(_mm256_add_epi32(v_msb, neg), dn);
            __m256i oob  = _mm256_or_si256(_mm256_cmpgt_epi32(v_lo, raw), _mm256_cmpgt_epi32(raw, v_hi));
            if (_mm256_movemask_epi8(_mm256_or_si256(sent, oob)) == 0) {
                /* Keep unchanged W[i] where step == 0 (exact match with scalar `if (step == 0) continue;`) */
                __m256i res = _mm256_blendv_epi8(raw, vw, _mm256_cmpeq_epi32(step, v_zero));
                __m128i p16 = _mm_packus_epi32(_mm256_castsi256_si128(res), _mm256_extracti128_si256(res, 1));
                __m128i p8  = _mm_packus_epi16(p16, p16);
                _mm_storel_epi64((__m128i *)(void *)(W + i), p8);
            } else {
                for (size_t k = 0u; k < 8u; ++k) {
                    int32_t st = sbp8_tr_sym_shift(dw_acc[i + k], lr_shift);
                    if (st == 0) continue;
                    uint32_t sw = sbp8_tr_from_disp(st);
                    int32_t eb = 0;
                    uint32_t wn = sbp_ai_lin_sub(&f, (uint32_t)W[i + k], sw, &eb);
                    if (beta_out) *beta_out += eb;
                    else if (eb > 0) wn = ((int32_t)W[i + k] >= (int32_t)sw) ? 253u : 2u;
                    if (wn < 2u) wn = 2u;
                    if (wn > 253u) wn = 253u;
                    W[i + k] = (uint8_t)wn;
                }
            }
        }
    }
#endif
    for (; i < count; ++i) {
        int32_t step = sbp8_tr_sym_shift(dw_acc[i], lr_shift);
        if (step == 0) continue;
        uint32_t step_w = sbp8_tr_from_disp(step);
        int32_t elem_b = 0;
        uint32_t w_new = sbp_ai_lin_sub(&f, (uint32_t)W[i], step_w, &elem_b);
        if (beta_out) {
            *beta_out += elem_b;
        } else {
            if (elem_b > 0) w_new = ((int32_t)W[i] >= (int32_t)step_w) ? 253u : 2u;
        }
        if (w_new < 2u) w_new = 2u;
        if (w_new > 253u) w_new = 253u;
        W[i] = (uint8_t)w_new;
    }
}

static inline void sbp8_train_sgd_step(uint8_t *W, const int32_t *dw_acc,
                                       size_t count, uint32_t lr_shift) {
    int32_t beta = 0;
    sbp8_train_sgd_step_beta(W, dw_acc, count, lr_shift, &beta);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP8_TRAIN_TILE_H */
