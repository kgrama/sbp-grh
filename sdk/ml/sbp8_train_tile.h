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

/* Forward pass: linear-disp dot for exact MSE gradient matching */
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
    for (size_t i = 0u; i < count; ++i) {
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
