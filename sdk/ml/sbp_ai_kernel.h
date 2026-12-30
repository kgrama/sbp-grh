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

static inline sbp_ai_fmt_t sbp_ai_fmt_sbp4(void) {
    sbp_ai_fmt_t f = { 0x0008u, 0x000Cu, 0x000Fu, 0x000Du, 4u, 4u };
    return f;
}

static inline sbp_ai_fmt_t sbp_ai_kernel_fmt(const sbp_uop_cfg_t *c) {
    if (c->msb == 0x8000u) return sbp_ai_fmt_sbp16();
    if (c->msb == 0x0008u) return sbp_ai_fmt_sbp4();
    return sbp_ai_fmt_sbp8();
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

/* 9. Sigmoid & Nonlinears — native exact SBP integer forms (zero exp(), zero float!)
 *    - sigmoid(x): exact odd-symmetric rational SBP curve 0.5 + 0.5*d/(|d| + half_step)
 *    - tanh(x):    signed odd-mirror curve centered on MSB (tanh(0) = MSB)
 *    - silu(x):    x * sigmoid(x) (sigmoid mapped onto <= ONE log-factor)
 *    - swiglu(x,g): silu(g) * x
 *    - leaky_relu(x, alpha): x if x >= MSB else sign-preserving scale by alpha
 *    - gelu(x):    x * sigmoid(2*x) (pure log-space add, zero float 1.702 const) */
static inline uint32_t sbp_k_sigmoid_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                         uint32_t half_step, int32_t *beta) {
    (void)beta;
    if (sbp_ai_is_sentinel(f, x_off)) return x_off;
    if (half_step == 0u) return (x_off >= f->msb) ? f->msb : f->msb;
    int32_t d = (x_off < f->msb)
        ? ((int32_t)x_off + 1 - (int32_t)f->msb)
        : ((int32_t)x_off - (int32_t)f->msb);
    uint32_t abs_d = (uint32_t)(d < 0 ? -d : d);
    uint32_t den = abs_d + half_step;
    /* Guard overflow via bounded step: valid SBP words keep abs_d <= f->msb */
    uint32_t mag_frac = (den > 0u) ? (uint32_t)((abs_d * half_step) / den) : 0u;
    int32_t frac = (d < 0) ? -(int32_t)mag_frac : (int32_t)mag_frac;
    int32_t raw = (int32_t)f->msb + (int32_t)half_step + frac;
    if (raw > (int32_t)f->top) raw = (int32_t)f->top;
    return (uint32_t)raw;
}

static inline void sbp_k_sigmoid(const sbp_uop_cfg_t *c, const uint32_t *x,
                                 uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) out[i] = sbp_k_sigmoid_one(&f, x[i], half_step, beta);
}

static inline uint32_t sbp_k_tanh_one(const sbp_ai_fmt_t *f, uint32_t x_off,
                                      uint32_t half_step, int32_t *beta) {
    uint32_t sig = sbp_k_sigmoid_one(f, x_off, half_step, beta);
    /* Centered odd-symmetric tanh: maps sigmoid in [msb, msb+2*half_step] onto [-2*hs, +2*hs] */
    int32_t d = 2 * ((int32_t)sig - (int32_t)(f->msb + half_step));
    return sbp_ai_lin_clamp_rebase(f, (d < 0) ? ((int32_t)f->msb - 1 + d) : ((int32_t)f->msb + d), beta);
}

static inline void sbp_k_tanh(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) out[i] = sbp_k_tanh_one(&f, x[i], half_step, beta);
}

/* Sign-preserving conversion of linear offset word -> geometric word around ONE */
static inline uint32_t sbp_k_sig_to_geo_att(const sbp_ai_fmt_t *f, uint32_t sig_off, uint32_t half_step) {
    /* sigmoid=1.0 (msb+2*half_step) maps to ONE; smaller sigmoid maps strictly < ONE */
    int32_t att = (int32_t)sig_off - (int32_t)(f->msb + 2u * half_step);
    int32_t g = (int32_t)f->one + att;
    return (g < (int32_t)f->msb) ? f->msb : (uint32_t)g;
}

static inline uint32_t sbp_k_scale_signed_geo(const sbp_ai_fmt_t *f, uint32_t x_off,
                                              uint32_t factor_geo, int32_t *beta) {
    if (sbp_ai_is_sentinel(f, x_off) || x_off == f->msb) return x_off;
    uint8_t neg = (uint8_t)(x_off < f->msb);
    uint32_t mag_off = neg ? (f->mask - x_off) : x_off;
    uint32_t mag_geo = (uint32_t)sbp_ai_off_to_geo(f, (int32_t)mag_off);
    uint32_t scaled_geo = sbp_ai_geo_mul(f, mag_geo, factor_geo, beta);
    int32_t scaled_off_s = sbp_ai_geo_to_off(f, (int32_t)scaled_geo);
    if (scaled_off_s < (int32_t)f->msb) return f->msb; /* underflowed magnitude clamps to 0 */
    uint32_t scaled_off = (uint32_t)scaled_off_s;
    return neg ? (f->mask - scaled_off) : scaled_off;
}

static inline void sbp_k_silu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, x[i], half_step, beta), half_step);
        out[i] = sbp_k_scale_signed_geo(&f, x[i], sig_g, beta);
    }
}

static inline void sbp_k_swiglu(const sbp_uop_cfg_t *c, const uint32_t *x, const uint32_t *g,
                                uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, g[i], half_step, beta), half_step);
        uint32_t sg = sbp_k_scale_signed_geo(&f, g[i], sig_g, beta);
        uint32_t sg_mag = (sg < f.msb) ? (f.mask - sg) : sg;
        uint32_t sg_geo = (uint32_t)sbp_ai_off_to_geo(&f, (int32_t)sg_mag);
        uint32_t res = sbp_k_scale_signed_geo(&f, x[i], sg_geo, beta);
        out[i] = (sg < f.msb && !sbp_ai_is_sentinel(&f, res)) ? (f.mask - res) : res;
    }
}

static inline void sbp_k_gelu(const sbp_uop_cfg_t *c, const uint32_t *x,
                              uint32_t *out, size_t n, uint32_t half_step, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        uint32_t x2 = sbp_ai_lin_add(&f, x[i], x[i], beta); /* 2*x in linear domain */
        uint32_t sig_g = sbp_k_sig_to_geo_att(&f, sbp_k_sigmoid_one(&f, x2, half_step, beta), half_step);
        out[i] = sbp_k_scale_signed_geo(&f, x[i], sig_g, beta);
    }
}

static inline void sbp_k_leaky_relu(const sbp_uop_cfg_t *c, const uint32_t *x,
                                    uint32_t alpha_geo, uint32_t *out, size_t n, int32_t *beta) {
    sbp_ai_fmt_t f = sbp_ai_kernel_fmt(c);
    for (size_t i = 0u; i < n; ++i) {
        out[i] = (x[i] >= f.msb) ? x[i] : sbp_k_scale_signed_geo(&f, x[i], alpha_geo, beta);
    }
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_KERNEL_H */
