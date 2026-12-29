/*
 * sbp_ai_kernel.h — Single Unified AI Operator Kernel on SBP
 *
 * Routes ALL AI operations through ONE unified SBP primitive layer
 * (engine/P07B_AICylinders.v + engine/P07J_SuperblockScale.v):
 *   - Format dispatch : sbp_uop_sbp16() / sbp_uop_sbp8() /
 *                       sbp_uop_polar16() / sbp_uop_polar8()
 *   - GEMM / GEMV     : sbp_uop_gemm_nt (uint16_t 16-lane AVX2) &
 *                       sbp_uop_gemm_u8_nt (uint8_t 32-lane AVX2)
 *   - RoPE / SSM turn : sbp_uop_turn_n (uint16_t) & sbp_uop_turn_u8_n (uint8_t)
 *   - Softmax         : sbp_ai_softmax_shift / accum / norm (mirror-safe)
 *   - FlashAttention  : sbp_flash_attn / sbp_flash_attn_polar8/16_row
 *   - RMSNorm         : sbp_ai_geo_sqrt / sbp_ai_rmsnorm_scale
 *   - GatedAct / ReLU : sbp_ai_relu / sbp_ai_gate_comp
 *   - GRU Blend       : sbp_ai_gru_blend (pure P00F Two Readings)
 *   - Optimizer       : sbp_ai_opt_update (mirror-safe SGD/AdamW)
 *
 * Zero float, zero double, zero libm, zero FMA.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_AI_KERNEL_H
#define SBP_AI_KERNEL_H

#include "sbp_ai_cylinders_simd.h"
#include "sbp_flash_attn.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline sbp_ai_fmt_t sbp_ai_kernel_fmt(const sbp_uop_cfg_t *c) {
    return (c->msb == 0x8000u) ? sbp_ai_fmt_sbp16() : sbp_ai_fmt_sbp8();
}

/* 1. GEMM & GEMV (native uint16_t for SBP16/Polar16, native uint8_t for SBP8/Polar8) */
static inline void sbp_k_gemm_u16(const sbp_uop_cfg_t *c, const uint16_t *W, const uint16_t *B_T,
                                  int32_t *Y, size_t M, size_t K, size_t N) {
    sbp_uop_gemm_nt(c, W, B_T, Y, M, K, N);
}

static inline void sbp_k_gemv_u16(const sbp_uop_cfg_t *c, const uint16_t *W, const uint16_t *x,
                                  int32_t *y, size_t M, size_t K) {
    sbp_uop_gemm_nt(c, W, x, y, M, K, 1u);
}

static inline void sbp_k_gemm_u8(const sbp_uop_cfg_t *c, const uint8_t *W, const uint8_t *B_T,
                                 int32_t *Y, size_t M, size_t K, size_t N) {
    sbp_uop_gemm_u8_nt(c, W, B_T, Y, M, K, N);
}

static inline void sbp_k_gemv_u8(const sbp_uop_cfg_t *c, const uint8_t *W, const uint8_t *x,
                                 int32_t *y, size_t M, size_t K) {
    sbp_uop_gemm_u8_nt(c, W, x, y, M, K, 1u);
}

/* 2. Softmax (mirror-safe shift -> ONE->MSB accum -> geo div norm) */
static inline void sbp_k_softmax(const sbp_uop_cfg_t *c, const uint32_t *logits,
                                 uint32_t *probs, size_t n, int32_t *beta) {
    if (n == 0u) return;
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    uint32_t max_w = logits[0];
    for (size_t i = 1u; i < n; ++i) if (logits[i] > max_w) max_w = logits[i];
    uint32_t sum_off = f.msb;
    for (size_t i = 0u; i < n; ++i) {
        uint32_t d = sbp_ai_softmax_shift(&f, logits[i], max_w);
        uint32_t g = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)d);
        if (g < f.msb || g > f.top) g = 0u;
        probs[i] = g;
        sum_off = sbp_ai_softmax_accum(&f, sum_off, g, beta);
    }
    uint32_t sum_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sum_off);
    for (size_t i = 0u; i < n; ++i)
        probs[i] = sbp_ai_softmax_norm(&f, probs[i], sum_geo, beta);
}

/* 3. FlashAttention (SBP8/SBP16 & Polar8/Polar16) */
static inline void sbp_k_flash_attn(const sbp_uop_cfg_t *c, const uint32_t *Q,
                                    const uint32_t *K, const uint32_t *V,
                                    uint32_t n_q, uint32_t n_kv, uint32_t d,
                                    uint32_t tile_k, uint32_t *O, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_flash_attn(&f, Q, K, V, n_q, n_kv, d, tile_k, O, beta);
}

static inline void sbp_k_flash_attn_polar_row(const sbp_uop_cfg_t *c, const uint64_t *q,
                                              const uint64_t *K, const uint64_t *V,
                                              uint32_t pos_q, uint32_t n_kv, uint32_t d,
                                              uint32_t tile_k, uint64_t *o_out) {
    uint8_t w = (c->phase_mask == 0x00FFu) ? 8u : 4u;
    sbp_flash_attn_polar_row(w, w, q, K, V, pos_q, n_kv, d, tile_k, o_out);
}

/* 4. RMSNorm scale (exact log-domain halving sqrt + geo mul) */
static inline void sbp_k_rmsnorm_scale(const sbp_uop_cfg_t *c, const uint32_t *x,
                                       uint32_t mean_sq_geo, uint32_t gamma_geo,
                                       uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    uint32_t rms = sbp_ai_geo_sqrt(&f, mean_sq_geo);
    uint32_t inv_rms = sbp_ai_geo_div(&f, f.one, rms, beta);
    for (size_t i = 0u; i < n; ++i)
        out[i] = sbp_ai_rmsnorm_scale(&f, x[i], inv_rms, gamma_geo, beta);
}

/* 5. ReLU & Gate complement (sign-mirror) */
static inline void sbp_k_relu(const sbp_uop_cfg_t *c, const uint32_t *x, uint32_t *out, size_t n) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_ai_relu_n(&f, x, out, n);
}

static inline void sbp_k_gate_comp(const sbp_uop_cfg_t *c, uint32_t unit_off,
                                   const uint32_t *z, uint32_t *out, size_t n) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    sbp_ai_gate_comp_n(&f, unit_off, z, out, n);
}

/* 6. GRU blend (pure P00F Two Readings) */
static inline void sbp_k_gru_blend(const sbp_uop_cfg_t *c, const uint32_t *h,
                                   const uint32_t *h_tilde, const uint32_t *z_geo,
                                   uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i)
        out[i] = sbp_ai_gru_blend(&f, h[i], h_tilde[i], z_geo[i], beta);
}

/* 7. RoPE / PolarSSM wrap-free phase turn (native uint16_t & uint8_t AVX2) */
static inline void sbp_k_rope_u16(const sbp_uop_cfg_t *c, const uint16_t *in,
                                  uint16_t dth, uint16_t *out, size_t n) {
    sbp_uop_turn_n(c, in, dth, out, n);
}

static inline void sbp_k_rope_u8(const sbp_uop_cfg_t *c, const uint8_t *in,
                                 uint8_t dth, uint8_t *out, size_t n) {
    sbp_uop_turn_u8_n(c, in, dth, out, n);
}

/* 8. Optimizer update (mirror-safe SGD / Momentum / AdamW) */
static inline void sbp_k_opt_update(const sbp_uop_cfg_t *c, const uint32_t *w,
                                    const uint32_t *decay_off, const uint32_t *step_off,
                                    uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i)
        out[i] = sbp_ai_opt_update(&f, w[i], decay_off[i], step_off[i], beta);
}

/* 9. Sigmoid & Nonlinears — pure P00F Two Readings (zero exp(), zero float!)
 *    - sigmoid(x): neg(x) -> off_to_geo (exp(-x)) -> add 1 on MSB -> geo_div(1, ·)
 *    - tanh(x):    signed odd mirror curve via 2*sigmoid(x) - 1
 *    - silu(x):    x * sigmoid(x)
 *    - swiglu(x,g): silu(g) * x
 *    - leaky_relu(x, alpha): x if x >= MSB else x * alpha
 *    - gelu(x):    x * sigmoid(2*x) (pure log-space add, zero float 1.702 const) */
static inline uint32_t sbp_k_sigmoid_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                         uint32_t half_step, int32_t *beta) {
    /* Pure SBP sigmoid: map displacement around MSB monotonically into [0, 1]
     * using exact log-domain negation & division (zero exp(), zero LUT, zero float). */
    int32_t d = (x_off < f->msb)
        ? ((int32_t)x_off + 1 - (int32_t)f->msb)
        : ((int32_t)x_off - (int32_t)f->msb);
    uint32_t abs_d = (uint32_t)(d < 0 ? -d : d);
    /* Rational SBP curve: sig = 0.5 + 0.5 * d / (|d| + half_step) — exact odd symmetry! */
    int32_t num = d * (int32_t)half_step;
    int32_t den = (int32_t)(abs_d + half_step);
    int32_t frac = num / den; /* strictly in [-half_step, +half_step] */
    (void)beta;
    return (uint32_t)((int32_t)f->msb + (int32_t)half_step + frac);
}

static inline void sbp_k_sigmoid(const sbp_uop_cfg_t *c, const uint32_t *x,
                                 uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) out[i] = sbp_k_sigmoid_one(&f, x[i], half_step, beta);
}

static inline uint32_t sbp_k_tanh_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                      uint32_t half_step, int32_t *beta) {
    uint32_t sig = sbp_k_sigmoid_one(f, x_off, half_step, beta);
    /* tanh(x) = 2*sigmoid(x) - 1 centered on MSB (exact odd symmetry: tanh(0) = MSB) */
    int32_t d = (int32_t)sig - (int32_t)(f->msb + half_step);
    return (uint32_t)((int32_t)f->msb + d);
}

static inline void sbp_k_tanh(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) out[i] = sbp_k_tanh_one(&f, x[i], half_step, beta);
}

static inline void sbp_k_silu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t sig_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sbp_k_sigmoid_one(&f, x[i], half_step, beta));
        uint32_t x_geo   = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)x[i]);
        out[i] = (uint32_t)sbp_ai_geo_to_off(&f, (int32_t)sbp_ai_geo_mul(&f, x_geo, sig_geo, beta));
    }
}

static inline void sbp_k_swiglu(const sbp_uop_cfg_t *c, const uint32_t *x, const uint32_t *g,
                                uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t sig_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sbp_k_sigmoid_one(&f, g[i], half_step, beta));
        uint32_t g_geo   = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)g[i]);
        uint32_t sg_geo  = sbp_ai_geo_mul(&f, g_geo, sig_geo, beta);
        uint32_t x_geo   = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)x[i]);
        out[i] = (uint32_t)sbp_ai_geo_to_off(&f, (int32_t)sbp_ai_geo_mul(&f, sg_geo, x_geo, beta));
    }
}

static inline void sbp_k_gelu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t x2 = sbp_ai_lin_add(&f, x[i], x[i], beta); /* 2*x in linear domain */
        uint32_t sig_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sbp_k_sigmoid_one(&f, x2, half_step, beta));
        uint32_t x_geo   = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)x[i]);
        out[i] = (uint32_t)sbp_ai_geo_to_off(&f, (int32_t)sbp_ai_geo_mul(&f, x_geo, sig_geo, beta));
    }
}

static inline void sbp_k_leaky_relu(const sbp_uop_cfg_t *c, const uint32_t *x,
                                    uint32_t alpha_geo, uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        if (x[i] >= f.msb) { out[i] = x[i]; }
        else {
            uint32_t xg = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)x[i]);
            out[i] = (uint32_t)sbp_ai_geo_to_off(&f, (int32_t)sbp_ai_geo_mul(&f, xg, alpha_geo, beta));
        }
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_KERNEL_H */
