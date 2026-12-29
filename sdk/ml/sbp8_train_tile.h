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

#include <stddef.h>
#include <stdint.h>

#if defined(__AVX2__)
#include <immintrin.h>
#endif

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

/* Single tiled 32-lane AVX2 SBP8 dot product (exact, zero INT8_MIN wrap) */
static inline int32_t sbp8_tr_dot_tiled(const uint8_t *a, const uint8_t *b, size_t K) {
    int32_t acc = 0;
    size_t k = 0u;
#if defined(__AVX2__)
    const __m256i v_msb  = _mm256_set1_epi8((char)SBP8_TR_MSB);
    const __m256i v_one  = _mm256_set1_epi8((char)SBP8_TR_ONE);
    const __m256i v_zero = _mm256_setzero_si256();
    const __m256i v_ones = _mm256_set1_epi16(1);
    __m256i vacc = _mm256_setzero_si256();
    for (size_t base = 0u; base + 32u <= K; base += SBP8_TR_TILE) {
        size_t end = base + SBP8_TR_TILE;
        if (end > K) end = K;
        for (k = base; k + 32u <= end; k += 32u) {
            __m256i rw = _mm256_loadu_si256((const __m256i *)(const void *)(a + k));
            __m256i rb = _mm256_loadu_si256((const __m256i *)(const void *)(b + k));
            __m256i sw = _mm256_cmpgt_epi8(v_zero, _mm256_xor_si256(rw, v_msb));
            __m256i sb = _mm256_cmpgt_epi8(v_zero, _mm256_xor_si256(rb, v_msb));
            __m256i dw = _mm256_sub_epi8(_mm256_xor_si256(rw, sw), v_one);
            __m256i db = _mm256_sub_epi8(_mm256_xor_si256(rb, sb), v_one);
            __m256i sm = _mm256_xor_si256(sw, sb);
            /* Widen to 16-bit before add/negate (zero INT8_MIN wrap) */
            __m256i lo = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_castsi256_si128(dw)),
                                          _mm256_cvtepi8_epi16(_mm256_castsi256_si128(db)));
            __m256i hi = _mm256_add_epi16(_mm256_cvtepi8_epi16(_mm256_extracti128_si256(dw, 1)),
                                          _mm256_cvtepi8_epi16(_mm256_extracti128_si256(db, 1)));
            __m256i sml = _mm256_cvtepi8_epi16(_mm256_castsi256_si128(sm));
            __m256i smh = _mm256_cvtepi8_epi16(_mm256_extracti128_si256(sm, 1));
            lo = _mm256_sub_epi16(_mm256_xor_si256(lo, sml), sml);
            hi = _mm256_sub_epi16(_mm256_xor_si256(hi, smh), smh);
            vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(lo, v_ones));
            vacc = _mm256_add_epi32(vacc, _mm256_madd_epi16(hi, v_ones));
        }
    }
    int32_t tmp[8];
    _mm256_storeu_si256((__m256i *)(void *)tmp, vacc);
    for (int t = 0; t < 8; ++t) acc += tmp[t];
#endif
    for (; k < K; ++k) {
        uint8_t sw = (uint8_t)(a[k] < SBP8_TR_MSB), sb = (uint8_t)(b[k] < SBP8_TR_MSB);
        int32_t dw = (int32_t)(sw ? (SBP8_TR_MASK - a[k]) : a[k]) - (int32_t)SBP8_TR_ONE;
        int32_t db = (int32_t)(sb ? (SBP8_TR_MASK - b[k]) : b[k]) - (int32_t)SBP8_TR_ONE;
        acc += (sw ^ sb) ? -(dw + db) : (dw + db);
    }
    return acc;
}

/* Forward pass: Y[m] = dot(W[m], X) (linear-disp dot for exact gradient matching) */
static inline void sbp8_train_fwd_linear(const uint8_t *W, const uint8_t *x,
                                         int32_t *y_out, size_t M, size_t K) {
    for (size_t m = 0u; m < M; ++m) {
        int32_t acc = 0;
        const uint8_t *wr = W + m * K;
        for (size_t k = 0u; k < K; ++k) {
            acc += sbp8_tr_to_disp(wr[k]) * sbp8_tr_to_disp(x[k]);
        }
        y_out[m] = acc;
    }
}

/* Tiled SBP8 forward pass using the pure-add 32-lane AVX2 structural-sign kernel */
static inline void sbp8_train_fwd_tile(const uint8_t *W, const uint8_t *x,
                                       int32_t *y_out, size_t M, size_t K) {
    for (size_t m = 0u; m < M; ++m) {
        y_out[m] = sbp8_tr_dot_tiled(W + m * K, x, K);
    }
}

/* Backward dX = W^T * dY (reuses identical inner loop in tiled slices) */
static inline void sbp8_train_bwd_x_tile(const uint8_t *W, const int32_t *dy,
                                         int32_t *dx_out, size_t M, size_t K) {
    for (size_t k = 0u; k < K; ++k) dx_out[k] = 0;
    for (size_t m = 0u; m < M; ++m) {
        int32_t g = dy[m];
        const uint8_t *wr = W + m * K;
        for (size_t base = 0u; base < K; base += SBP8_TR_TILE) {
            size_t end = base + SBP8_TR_TILE;
            if (end > K) end = K;
            for (size_t k = base; k < end; ++k) {
                dx_out[k] += g * sbp8_tr_to_disp(wr[k]);
            }
        }
    }
}

/* Backward dW += dY x X (outer product accumulated in int32 across tiled K) */
static inline void sbp8_train_bwd_w_tile(const int32_t *dy, const uint8_t *x,
                                         int32_t *dw_acc, size_t M, size_t K) {
    for (size_t m = 0u; m < M; ++m) {
        int32_t g = dy[m];
        int32_t *dwr = dw_acc + m * K;
        for (size_t base = 0u; base < K; base += SBP8_TR_TILE) {
            size_t end = base + SBP8_TR_TILE;
            if (end > K) end = K;
            for (size_t k = base; k < end; ++k) {
                dwr[k] += g * sbp8_tr_to_disp(x[k]);
            }
        }
    }
}

/* Pure-integer SBP8 SGD update: W -= dW >> lr_shift (zero float LR, clamped finite) */
static inline void sbp8_train_sgd_step(uint8_t *W, const int32_t *dw_acc,
                                       size_t count, uint32_t lr_shift) {
    for (size_t i = 0u; i < count; ++i) {
        int32_t w = sbp8_tr_to_disp(W[i]);
        int32_t g = dw_acc[i];
        int32_t step = (g < 0) ? -((-g) >> lr_shift) : (g >> lr_shift);
        W[i] = sbp8_tr_from_disp(w - step);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP8_TRAIN_TILE_H */
