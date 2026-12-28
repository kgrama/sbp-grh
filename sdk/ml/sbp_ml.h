/*
 * sbp_ml.h — SBP-ML SDK: Pure uint32_t / int32_t AI & ML Primitives
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Strictly grounded in:
 *   - engine/P00F_TwoReadings.v   (geo vs off readings, virtual sign-mirror vadd, rebase)
 *   - engine/P00G_ReadingDomains.v (integer, log, linear, angular, and polar line domains)
 *
 * Hard guarantees inside sbp_ml.h and sbp_ml.c:
 *   - uint32_t / int32_t arithmetic ONLY (plus uint8_t / uint16_t packed storage)
 *   - ZERO uint64_t, ZERO int64_t
 *   - ZERO float, ZERO double
 *   - ZERO LUTs, ZERO exp/ln/sin/cos/sqrt library calls
 *   - Fast direct dual-reading switch (one displacement, geo <-> off)
 *   - Every boundary crossing returns an int32_t rebase delta (beta_delta)
 */
#ifndef SBP_ML_H
#define SBP_ML_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* Formats & Result Types                                                    */
/* ========================================================================= */

typedef enum {
    SBP_ML_POLAR8_44  = 0,  /* uint8_t:  4-bit rho (mid=8),     4-bit theta (mod 16) */
    SBP_ML_POLAR8_71  = 1,  /* uint8_t:  1-bit sign (k*pi),     7-bit rho (mid=64, 0=sentinel) */
    SBP_ML_SBP8       = 2,  /* uint8_t:  idx=3, lin=5 (msb=0x80, one=0xC0, Q=0x20) */
    SBP_ML_POLAR16_88 = 3,  /* uint16_t: 8-bit rho (mid=128),   8-bit theta (mod 256) */
    SBP_ML_SBP16      = 4   /* uint16_t: idx=4, lin=12 (msb=0x8000, one=0xC000, Q=0x1000) */
} sbp_ml_fmt_t;

/* Core uint32_t result with automatic rebase delta (P00F rebase_preserves_offset_reading) */
typedef struct {
    uint32_t word;
    int32_t  beta;
} sbp_ml_res_t;

/* Packed format constants */
#define SBP_ML_P8_44_R_MID   8u
#define SBP_ML_P8_44_R_MAX   15u
#define SBP_ML_P8_44_R_HALF  8u
#define SBP_ML_P8_44_T_MASK  0x0Fu

#define SBP_ML_P8_71_R_MID   64u
#define SBP_ML_P8_71_R_MAX   127u
#define SBP_ML_P8_71_R_HALF  64u

#define SBP_ML_SBP8_MSB      0x80u
#define SBP_ML_SBP8_ONE      0xC0u
#define SBP_ML_SBP8_Q        0x20u
#define SBP_ML_SBP8_MASK     0xFFu

#define SBP_ML_P16_88_R_MID  128u
#define SBP_ML_P16_88_R_MAX  255u
#define SBP_ML_P16_88_R_HALF 128u
#define SBP_ML_P16_88_T_MASK 0xFFu

#define SBP_ML_SBP16_MSB     0x8000u
#define SBP_ML_SBP16_ONE     0xC000u
#define SBP_ML_SBP16_Q       0x1000u
#define SBP_ML_SBP16_MASK    0xFFFFu

/* ========================================================================= */
/* 1. Core P00F / P00G uint32_t Number-Line Primitives                       */
/* ========================================================================= */

/* Pack / unpack helpers */
static inline uint8_t sbp_ml_p8_44_pack(uint32_t rho, uint32_t theta) {
    return (uint8_t)(((rho & 0x0Fu) << 4) | (theta & 0x0Fu));
}
static inline uint32_t sbp_ml_p8_44_rho(uint8_t w)   { return (uint32_t)((w >> 4) & 0x0Fu); }
static inline uint32_t sbp_ml_p8_44_theta(uint8_t w) { return (uint32_t)(w & 0x0Fu); }

static inline uint8_t sbp_ml_p8_71_pack(uint32_t sign, uint32_t rho) {
    if (rho == 0u) return 0u;
    return (uint8_t)(((sign & 1u) << 7) | (rho & 0x7Fu));
}
static inline uint32_t sbp_ml_p8_71_sign(uint8_t w) { return (uint32_t)((w >> 7) & 1u); }
static inline uint32_t sbp_ml_p8_71_rho(uint8_t w)  { return (uint32_t)(w & 0x7Fu); }

static inline uint16_t sbp_ml_p16_88_pack(uint32_t rho, uint32_t theta) {
    return (uint16_t)(((rho & 0xFFu) << 8) | (theta & 0xFFu));
}
static inline uint32_t sbp_ml_p16_88_rho(uint16_t w)   { return (uint32_t)((w >> 8) & 0xFFu); }
static inline uint32_t sbp_ml_p16_88_theta(uint16_t w) { return (uint32_t)(w & 0xFFu); }

/* Rebase integer displacement into [min_w, max_w] with step `stride`. */
static inline sbp_ml_res_t sbp_ml_rebase_i32(int32_t raw, int32_t min_w, int32_t max_w, int32_t stride) {
    sbp_ml_res_t res;
    int32_t beta = 0;
    while (raw > max_w) { raw -= stride; beta++; }
    while (raw < min_w) { raw += stride; beta--; }
    res.word = (uint32_t)raw;
    res.beta = beta;
    return res;
}

/* Geometric (log) reading about mirror `one`: add=mul, sub=div, reflect=recip, halving=sqrt */
static inline sbp_ml_res_t sbp_ml_geo_mul(uint32_t one, uint32_t min_w, uint32_t max_w,
                                          uint32_t stride, uint32_t a, uint32_t b) {
    int32_t raw = (int32_t)a + (int32_t)b - (int32_t)one;
    return sbp_ml_rebase_i32(raw, (int32_t)min_w, (int32_t)max_w, (int32_t)stride);
}
static inline sbp_ml_res_t sbp_ml_geo_div(uint32_t one, uint32_t min_w, uint32_t max_w,
                                          uint32_t stride, uint32_t a, uint32_t b) {
    int32_t raw = (int32_t)a - (int32_t)b + (int32_t)one;
    return sbp_ml_rebase_i32(raw, (int32_t)min_w, (int32_t)max_w, (int32_t)stride);
}
static inline sbp_ml_res_t sbp_ml_geo_recip(uint32_t one, uint32_t min_w, uint32_t max_w,
                                            uint32_t stride, uint32_t a) {
    int32_t raw = 2 * (int32_t)one - (int32_t)a;
    return sbp_ml_rebase_i32(raw, (int32_t)min_w, (int32_t)max_w, (int32_t)stride);
}
static inline uint32_t sbp_ml_geo_sqrt(uint32_t one, uint32_t a) {
    int32_t d = (int32_t)a - (int32_t)one;
    return (uint32_t)((int32_t)one + (d >> 1));
}

/* Offset (linear) reading about virtual sign mirror flanks mp_pos = msb, mp_neg = msb - 1 */
static inline uint32_t sbp_ml_off_neg(uint32_t msb, uint32_t mask, uint32_t a) {
    return (uint32_t)(((2u * msb - 1u) - a) & mask);
}
static inline sbp_ml_res_t sbp_ml_off_add(uint32_t msb, uint32_t max_w, uint32_t stride,
                                          uint32_t a, uint32_t b) {
    /* P00F virtual_sign_mirror_four_cases */
    int32_t sa = (a >= msb) ? 1 : 0;
    int32_t sb = (b >= msb) ? 1 : 0;
    int32_t da = sa ? (int32_t)(a - msb) : -(int32_t)((msb - 1u) - a);
    int32_t db = sb ? (int32_t)(b - msb) : -(int32_t)((msb - 1u) - b);
    int32_t sum = da + db;
    int32_t raw = (sum >= 0) ? ((int32_t)msb + sum) : ((int32_t)(msb - 1u) + sum);
    return sbp_ml_rebase_i32(raw, 0, (int32_t)max_w, (int32_t)stride);
}
static inline sbp_ml_res_t sbp_ml_off_sub(uint32_t msb, uint32_t max_w, uint32_t stride,
                                          uint32_t a, uint32_t b) {
    return sbp_ml_off_add(msb, max_w, stride, a, sbp_ml_off_neg(msb, max_w, b));
}

/* Angular reading mod N (power-of-two mask = N - 1) */
static inline uint32_t sbp_ml_ang_add(uint32_t mask, uint32_t a, uint32_t b) { return (a + b) & mask; }
static inline uint32_t sbp_ml_ang_sub(uint32_t mask, uint32_t a, uint32_t b) { return (a - b) & mask; }
static inline uint32_t sbp_ml_ang_conj(uint32_t mask, uint32_t a) { return (0u - a) & mask; }

/* Direct dual-reading switch (P00F): reinterpret displacement directly between geo and off */
static inline uint32_t sbp_ml_switch_off_to_geo(uint32_t msb, uint32_t one, uint32_t min_w,
                                                uint32_t max_w, uint32_t stride,
                                                uint32_t w, int32_t *beta) {
    int32_t d = (w >= msb) ? (int32_t)(w - msb) : -(int32_t)((msb - 1u) - w);
    sbp_ml_res_t r = sbp_ml_rebase_i32((int32_t)one + d, (int32_t)min_w, (int32_t)max_w, (int32_t)stride);
    if (beta) *beta += r.beta;
    return r.word;
}
static inline uint32_t sbp_ml_switch_geo_to_off(uint32_t one, uint32_t msb, uint32_t max_w,
                                                uint32_t stride, uint32_t w, int32_t *beta) {
    int32_t d = (int32_t)w - (int32_t)one;
    int32_t raw = (d >= 0) ? ((int32_t)msb + d) : ((int32_t)(msb - 1u) + d);
    sbp_ml_res_t r = sbp_ml_rebase_i32(raw, 0, (int32_t)max_w, (int32_t)stride);
    if (beta) *beta += r.beta;
    return r.word;
}

/* ========================================================================= */
/* 2. Per-Format Scalar Ops (Polar8 4:4, 7:1, SBP8, Polar16 8:8, SBP16)      */
/* ========================================================================= */

/* Polar8 (4:4) */
uint8_t sbp_ml_p8_44_mul(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_44_div(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_44_conj(uint8_t a);
uint8_t sbp_ml_p8_44_neg(uint8_t a);
uint8_t sbp_ml_p8_44_rot90(uint8_t a);
uint8_t sbp_ml_p8_44_sqrt(uint8_t a);

/* Polar8 (7:1 theta0 = k*pi) */
uint8_t sbp_ml_p8_71_mul(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_71_div(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_71_add(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_71_sub(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_p8_71_neg(uint8_t a);
uint8_t sbp_ml_p8_71_sqrt(uint8_t a);

/* SBP8 (idx=3, lin=5) */
uint8_t sbp_ml_sbp8_mul(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_sbp8_div(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_sbp8_add(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_sbp8_sub(uint8_t a, uint8_t b, int32_t *beta);
uint8_t sbp_ml_sbp8_neg(uint8_t a);
uint8_t sbp_ml_sbp8_sqrt(uint8_t a);

/* Polar16 (8:8) */
uint16_t sbp_ml_p16_88_mul(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_p16_88_div(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_p16_88_conj(uint16_t a);
uint16_t sbp_ml_p16_88_neg(uint16_t a);
uint16_t sbp_ml_p16_88_rot90(uint16_t a);
uint16_t sbp_ml_p16_88_sqrt(uint16_t a);

/* SBP16 (idx=4, lin=12) */
uint16_t sbp_ml_sbp16_mul(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_sbp16_div(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_sbp16_add(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_sbp16_sub(uint16_t a, uint16_t b, int32_t *beta);
uint16_t sbp_ml_sbp16_neg(uint16_t a);
uint16_t sbp_ml_sbp16_sqrt(uint16_t a);

/* ========================================================================= */
/* 3. Format Conversions (pure integer bit-shifts)                           */
/* ========================================================================= */

uint8_t  sbp_ml_conv_p8_44_to_p8_71(uint8_t w);
uint8_t  sbp_ml_conv_p8_71_to_p8_44(uint8_t w);
uint16_t sbp_ml_conv_p8_44_to_p16_88(uint8_t w);
uint8_t  sbp_ml_conv_p16_88_to_p8_44(uint16_t w);
uint16_t sbp_ml_conv_p8_71_to_sbp16(uint8_t w);
uint8_t  sbp_ml_conv_sbp16_to_p8_71(uint16_t w);
uint16_t sbp_ml_conv_sbp8_to_sbp16(uint8_t w);
uint8_t  sbp_ml_conv_sbp16_to_sbp8(uint16_t w);
uint8_t  sbp_ml_conv_sbp8_to_p8_71(uint8_t w);
uint8_t  sbp_ml_conv_p8_71_to_sbp8(uint8_t w);
uint16_t sbp_ml_conv_p16_88_to_sbp16(uint16_t w);
uint16_t sbp_ml_conv_sbp16_to_p16_88(uint16_t w);

/* ========================================================================= */
/* 4. Linear & Spatial Ops: GEMV, Tiled GEMM, Conv2D                         */
/* ========================================================================= */

/* Same-format 8-bit & 16-bit */
void sbp_ml_gemv_p8_71(const uint8_t *W, const uint8_t *x, uint8_t *y,
                       uint32_t M, uint32_t K, int32_t *beta);
void sbp_ml_gemv_sbp8(const uint8_t *W, const uint8_t *x, uint8_t *y,
                      uint32_t M, uint32_t K, int32_t *beta);
void sbp_ml_gemv_sbp16(const uint16_t *W, const uint16_t *x, uint16_t *y,
                       uint32_t M, uint32_t K, int32_t *beta);
/* Mixed-precision: 8-bit weights/inputs -> 16-bit accumulator/output */
void sbp_ml_gemv_p8_71_to_sbp16(const uint8_t *W, const uint8_t *x, uint16_t *y,
                                uint32_t M, uint32_t K, int32_t *beta);
void sbp_ml_gemv_sbp8_to_sbp16(const uint8_t *W, const uint8_t *x, uint16_t *y,
                               uint32_t M, uint32_t K, int32_t *beta);

/* Tiled GEMM (C = A * B, tile T=16) */
void sbp_ml_gemm_p8_71(const uint8_t *A, const uint8_t *B, uint8_t *C,
                       uint32_t M, uint32_t N, uint32_t K, int32_t *beta);
void sbp_ml_gemm_sbp16(const uint16_t *A, const uint16_t *B, uint16_t *C,
                       uint32_t M, uint32_t N, uint32_t K, int32_t *beta);
void sbp_ml_gemm_p8_71_to_sbp16(const uint8_t *A, const uint8_t *B, uint16_t *C,
                                uint32_t M, uint32_t N, uint32_t K, int32_t *beta);

/* 2D Convolution (3x3 periodic) */
void sbp_ml_conv2d_3x3_p8_71(const uint8_t *img, const uint8_t *kern, uint8_t *out,
                             uint32_t H, uint32_t W, int32_t *beta);
void sbp_ml_conv2d_3x3_sbp16(const uint16_t *img, const uint16_t *kern, uint16_t *out,
                             uint32_t H, uint32_t W, int32_t *beta);
void sbp_ml_conv2d_3x3_p8_71_to_sbp16(const uint8_t *img, const uint8_t *kern, uint16_t *out,
                                      uint32_t H, uint32_t W, int32_t *beta);

/* ========================================================================= */
/* 5. Sequence & Attention: RoPE, KV-Dot, Softmax, FWHT, SSM                 */
/* ========================================================================= */

void sbp_ml_rope_p8_44(const uint8_t *x, const uint8_t *freq, uint8_t *out,
                       uint32_t n, uint32_t pos, int32_t *beta);
void sbp_ml_rope_p16_88(const uint16_t *x, const uint16_t *freq, uint16_t *out,
                        uint32_t n, uint32_t pos, int32_t *beta);

/* Hermitian KV dot product: sum q[i] * conj(k[i]) */
uint8_t  sbp_ml_kv_dot_p8_44(const uint8_t *q, const uint8_t *k, uint32_t n, int32_t *beta);
uint16_t sbp_ml_kv_dot_p16_88(const uint16_t *q, const uint16_t *k, uint32_t n, int32_t *beta);
uint16_t sbp_ml_kv_dot_p8_44_to_p16_88(const uint8_t *q, const uint8_t *k, uint32_t n, int32_t *beta);

/* Softmax using P00F direct dual-reading switch (off_sub -> geo -> off_add -> geo_div) */
void sbp_ml_softmax_sbp8(const uint8_t *logits, uint8_t *probs, uint32_t n, int32_t *beta);
void sbp_ml_softmax_sbp16(const uint16_t *logits, uint16_t *probs, uint32_t n, int32_t *beta);
void sbp_ml_softmax_sbp8_to_sbp16(const uint8_t *logits, uint16_t *probs, uint32_t n, int32_t *beta);

/* FWHT butterfly: (a+b, a-b) in offset reading */
void sbp_ml_fwht_sbp8(uint8_t *buf, uint32_t n, int32_t *beta);
void sbp_ml_fwht_sbp16(uint16_t *buf, uint32_t n, int32_t *beta);

/* SSM / Mamba recurrence: h_t = A * h_{t-1} + B * x_t */
uint8_t  sbp_ml_ssm_step_p8_44(uint8_t h, uint8_t A, uint8_t B, uint8_t x, int32_t *beta);
uint16_t sbp_ml_ssm_step_p16_88(uint16_t h, uint16_t A, uint16_t B, uint16_t x, int32_t *beta);

/* ========================================================================= */
/* 6. Activations & Gating (pure uint32_t sign-mirror gates)                 */
/* ========================================================================= */

uint8_t  sbp_ml_relu_sbp8(uint8_t x);
uint8_t  sbp_ml_abs_sbp8(uint8_t x);
uint8_t  sbp_ml_leaky_relu_sbp8(uint8_t x, uint8_t alpha, int32_t *beta);
uint8_t  sbp_ml_silu_sbp8(uint8_t x, int32_t *beta);
uint8_t  sbp_ml_glu_sbp8(uint8_t x, uint8_t g, int32_t *beta);
uint8_t  sbp_ml_swiglu_sbp8(uint8_t x, uint8_t g, int32_t *beta);
uint8_t  sbp_ml_geglu_sbp8(uint8_t x, uint8_t g, int32_t *beta);

uint16_t sbp_ml_relu_sbp16(uint16_t x);
uint16_t sbp_ml_abs_sbp16(uint16_t x);
uint16_t sbp_ml_leaky_relu_sbp16(uint16_t x, uint16_t alpha, int32_t *beta);
uint16_t sbp_ml_silu_sbp16(uint16_t x, int32_t *beta);
uint16_t sbp_ml_glu_sbp16(uint16_t x, uint16_t g, int32_t *beta);
uint16_t sbp_ml_swiglu_sbp16(uint16_t x, uint16_t g, int32_t *beta);
uint16_t sbp_ml_geglu_sbp16(uint16_t x, uint16_t g, int32_t *beta);

/* ========================================================================= */
/* 7. Optimizers: AdamW, SGD+Momentum, GD (zero float, zero uint64_t)        */
/* ========================================================================= */

typedef struct {
    uint8_t w, m, v;
    int32_t beta_w, beta_m, beta_v;
} sbp_ml_adamw_state_p8_71_t;

typedef struct {
    uint8_t w, m, v;
    int32_t beta_w, beta_m, beta_v;
} sbp_ml_adamw_state_p8_44_t;

typedef struct {
    uint16_t w, m, v;
    int32_t  beta_w, beta_m, beta_v;
} sbp_ml_adamw_state_p16_88_t;

typedef struct {
    uint16_t w, m, v;
    int32_t  beta_w, beta_m, beta_v;
} sbp_ml_adamw_state_sbp16_t;

void sbp_ml_adamw_step_p8_44(sbp_ml_adamw_state_p8_44_t *st, uint8_t g,
                             uint8_t b1, uint8_t one_m_b1,
                             uint8_t b2, uint8_t one_m_b2,
                             uint8_t lr, uint8_t decay, uint8_t eps);

void sbp_ml_adamw_step_p8_71(sbp_ml_adamw_state_p8_71_t *st, uint8_t g,
                             uint8_t b1, uint8_t one_m_b1,
                             uint8_t b2, uint8_t one_m_b2,
                             uint8_t lr, uint8_t decay, uint8_t eps);

void sbp_ml_adamw_step_p16_88(sbp_ml_adamw_state_p16_88_t *st, uint16_t g,
                              uint16_t b1, uint16_t one_m_b1,
                              uint16_t b2, uint16_t one_m_b2,
                              uint16_t lr, uint16_t decay, uint16_t eps);

void sbp_ml_adamw_step_sbp16(sbp_ml_adamw_state_sbp16_t *st, uint16_t g,
                             uint16_t b1, uint16_t one_m_b1,
                             uint16_t b2, uint16_t one_m_b2,
                             uint16_t lr, uint16_t decay, uint16_t eps);

/* SGD + Momentum & GD */
void sbp_ml_sgd_mom_step_p8_71(uint8_t *w, uint8_t *v, uint8_t g,
                               uint8_t lr, uint8_t mom, int32_t *beta);
void sbp_ml_sgd_mom_step_sbp16(uint16_t *w, uint16_t *v, uint16_t g,
                               uint16_t lr, uint16_t mom, int32_t *beta);
void sbp_ml_gd_step_p8_71(uint8_t *w, uint8_t g, uint8_t lr, int32_t *beta);
void sbp_ml_gd_step_sbp16(uint16_t *w, uint16_t g, uint16_t lr, int32_t *beta);

/* ========================================================================= */
/* 8. Default SBP-ML Bit Size (16-bit SBP16 by default; 8-bit via -DSBP_ML_DEFAULT_BITS=8) */
/* ========================================================================= */

#ifndef SBP_ML_DEFAULT_BITS
#define SBP_ML_DEFAULT_BITS 16
#endif

#if SBP_ML_DEFAULT_BITS == 8
typedef uint8_t sbp_ml_word_t;
#define SBP_ML_WORD_MSB       SBP_ML_SBP8_MSB
#define SBP_ML_WORD_ONE       SBP_ML_SBP8_ONE
#define SBP_ML_WORD_Q         SBP_ML_SBP8_Q
#define SBP_ML_WORD_MASK      SBP_ML_SBP8_MASK
#define sbp_ml_mul            sbp_ml_sbp8_mul
#define sbp_ml_div            sbp_ml_sbp8_div
#define sbp_ml_add            sbp_ml_sbp8_add
#define sbp_ml_sub            sbp_ml_sbp8_sub
#define sbp_ml_neg            sbp_ml_sbp8_neg
#define sbp_ml_sqrt           sbp_ml_sbp8_sqrt
#define sbp_ml_gemv           sbp_ml_gemv_sbp8
#define sbp_ml_softmax        sbp_ml_softmax_sbp8
#define sbp_ml_fwht           sbp_ml_fwht_sbp8
#define sbp_ml_relu           sbp_ml_relu_sbp8
#define sbp_ml_abs            sbp_ml_abs_sbp8
#define sbp_ml_leaky_relu     sbp_ml_leaky_relu_sbp8
#define sbp_ml_silu           sbp_ml_silu_sbp8
#define sbp_ml_glu            sbp_ml_glu_sbp8
#define sbp_ml_swiglu         sbp_ml_swiglu_sbp8
#define sbp_ml_geglu          sbp_ml_geglu_sbp8
#elif SBP_ML_DEFAULT_BITS == 16
typedef uint16_t sbp_ml_word_t;
#define SBP_ML_WORD_MSB       SBP_ML_SBP16_MSB
#define SBP_ML_WORD_ONE       SBP_ML_SBP16_ONE
#define SBP_ML_WORD_Q         SBP_ML_SBP16_Q
#define SBP_ML_WORD_MASK      SBP_ML_SBP16_MASK
#define sbp_ml_mul            sbp_ml_sbp16_mul
#define sbp_ml_div            sbp_ml_sbp16_div
#define sbp_ml_add            sbp_ml_sbp16_add
#define sbp_ml_sub            sbp_ml_sbp16_sub
#define sbp_ml_neg            sbp_ml_sbp16_neg
#define sbp_ml_sqrt           sbp_ml_sbp16_sqrt
#define sbp_ml_gemv           sbp_ml_gemv_sbp16
#define sbp_ml_gemm           sbp_ml_gemm_sbp16
#define sbp_ml_conv2d_3x3     sbp_ml_conv2d_3x3_sbp16
#define sbp_ml_softmax        sbp_ml_softmax_sbp16
#define sbp_ml_fwht           sbp_ml_fwht_sbp16
#define sbp_ml_relu           sbp_ml_relu_sbp16
#define sbp_ml_abs            sbp_ml_abs_sbp16
#define sbp_ml_leaky_relu     sbp_ml_leaky_relu_sbp16
#define sbp_ml_silu           sbp_ml_silu_sbp16
#define sbp_ml_glu            sbp_ml_glu_sbp16
#define sbp_ml_swiglu         sbp_ml_swiglu_sbp16
#define sbp_ml_geglu          sbp_ml_geglu_sbp16
#define sbp_ml_adamw_state_t  sbp_ml_adamw_state_sbp16_t
#define sbp_ml_adamw_step     sbp_ml_adamw_step_sbp16
#define sbp_ml_sgd_mom_step   sbp_ml_sgd_mom_step_sbp16
#define sbp_ml_gd_step        sbp_ml_gd_step_sbp16
#else
#error "SBP_ML_DEFAULT_BITS must be 8 or 16 (not 32)"
#endif

#ifdef __cplusplus
}
#endif
#endif /* SBP_ML_H */
