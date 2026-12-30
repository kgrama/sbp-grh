/*
 * sbp_ai_cylinders.h — C implementation of engine/P07B_AICylinders.v
 *
 * Verified P07 series of 8 AI Operator Cylinders on SBP Two-Reading
 * and Polar Mirror Lines.
 *
 * Pure 32-bit unsigned integer arithmetic:
 *   - ZERO float, ZERO double, ZERO uint64_t, ZERO libm.
 *   - Explicit reading-domain switches (ai_off_to_geo / ai_geo_to_off)
 *     eliminate ONE-vs-MSB mirror mixing.
 *   - Exact sign-mirror / geometric-mirror separation, sentinel guards,
 *     and constant-step +/-Q rebasing.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_AI_CYLINDERS_H
#define SBP_AI_CYLINDERS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint32_t msb;   /* sign mirror H = 2^(W-1)       (e.g. 0x8000 for SBP16) */
    uint32_t one;   /* unit mirror ONE = 3Q          (e.g. 0xC000 for SBP16) */
    uint32_t q;     /* quarter / index radix step Q  (e.g. 0x4000 for SBP16) */
    uint32_t gap;   /* exact mirror gap: one - msb   (e.g. 0x4000 for SBP16) */
    uint32_t mask;  /* word mask: 2^W - 1            (e.g. 0xFFFF for SBP16) */
    uint32_t top;   /* largest finite code: mask - 2 (e.g. 0xFFFD for SBP16) */
} sbp_ai_fmt_t;

static inline sbp_ai_fmt_t sbp_ai_fmt_sbp16(void) {
    sbp_ai_fmt_t f = { 0x8000u, 0xC000u, 0x4000u, 0x4000u, 0xFFFFu, 0xFFFDu };
    return f;
}

static inline sbp_ai_fmt_t sbp_ai_fmt_sbp8(void) {
    sbp_ai_fmt_t f = { 0x80u, 0xC0u, 0x40u, 0x40u, 0xFFu, 0xFDu };
    return f;
}

/* Sentinel separation (checked before sign or arithmetic) */
static inline uint8_t sbp_ai_is_sentinel(const sbp_ai_fmt_t *f, uint32_t w) {
    return (uint8_t)(w <= 1u || w > f->top);
}

/* Explicit P00F reading-domain switches (eliminates ONE-vs-MSB mixing) */
static inline int32_t sbp_ai_off_to_geo(const sbp_ai_fmt_t *f, int32_t a) {
    return a + (int32_t)f->gap;
}

static inline int32_t sbp_ai_geo_to_off(const sbp_ai_fmt_t *f, int32_t a) {
    return a - (int32_t)f->gap;
}

/* True SBP L_beta base-change rebase (N06_RebaseLine / P00M1_RebaseCore):
 * L_beta supports ANY positive base ratio alpha = ln(B)/ln(B0) via
 * rebase_compose / rebase_ratio / rebase_inv / rebase_pow. This C helper uses
 * the alpha = 2 integer step (d -> d / 2, (*beta)++) as a fast path on overflow. */
static inline uint32_t sbp_ai_lin_clamp_rebase(const sbp_ai_fmt_t *f, int32_t raw, int32_t *beta) {
    const int32_t lo = 2; /* skip 0 (ZERO) and 1 (-INF) */
    const int32_t hi = (int32_t)f->top;
    const int32_t mp = (int32_t)f->msb;
    while (raw > hi || raw < lo) {
        int32_t d = (raw < mp) ? (raw + 1 - mp) : (raw - mp);
        int32_t d_half = (d < 0) ? -((-d + 1) >> 1) : ((d + 1) >> 1);
        if (d_half == d) break;
        raw = (d_half < 0) ? (mp - 1 + d_half) : (mp + d_half);
        if (beta) (*beta)++;
    }
    if (raw > hi) raw = hi;
    if (raw < lo) raw = lo;
    return (uint32_t)raw;
}

/* Exact P00F_TwoReadings.v virtual sign-mirror adder:
 *   vadd a b_eff cin = a + b_eff - mp_pos + cin */
static inline int32_t sbp_ai_vadd(int32_t mp_pos, int32_t a, int32_t b_eff, int32_t cin) {
    return a + b_eff - mp_pos + cin;
}

static inline uint32_t sbp_ai_lin_add(const sbp_ai_fmt_t *f, uint32_t a, uint32_t b, int32_t *beta) {
    if (a == f->mask || b == f->mask) return f->mask; /* NaN */
    if (a == 0u) return b;
    if (b == 0u) return a;
    if ((a == 1u && b == f->mask - 1u) || (a == f->mask - 1u && b == 1u)) return f->mask; /* -INF + +INF = NaN */
    if (sbp_ai_is_sentinel(f, a)) return a;
    if (sbp_ai_is_sentinel(f, b)) return b;
    const int32_t mp = (int32_t)f->msb;
    const int32_t ai = (int32_t)a, bi = (int32_t)b;
    const int32_t same_neg = (int32_t)((~(ai | bi) & mp) != 0);
    const int32_t mixed    = (int32_t)(((ai ^ bi) & mp) != 0);
    /* Complement/unit-mirror carry threshold (2*mp - 1 = mask); reconciled with
     * sign-mirror threshold (2*mp) in engine/P09A_CommonSBPKernel.v §3b. */
    const int32_t carry    = (int32_t)((ai + bi) >= ((mp << 1) - 1));
    const int32_t raw      = sbp_ai_vadd(mp, ai, bi, same_neg | (mixed & carry));
    return sbp_ai_lin_clamp_rebase(f, raw, beta);
}

static inline uint32_t sbp_ai_lin_sub(const sbp_ai_fmt_t *f, uint32_t a, uint32_t b, int32_t *beta) {
    const uint32_t b_neg = sbp_ai_is_sentinel(f, b) ? b : (uint32_t)(f->mask - b);
    return sbp_ai_lin_add(f, a, b_neg, beta);
}

static inline uint32_t sbp_ai_lin_neg(const sbp_ai_fmt_t *f, uint32_t a) {
    if (sbp_ai_is_sentinel(f, a)) return a;
    return (uint32_t)(f->mask - a);
}

/* Signed geometric mul/div/rec on unit mirror f->one (sign-fold + XNOR restore) */
static inline uint32_t sbp_ai_geo_mul(const sbp_ai_fmt_t *f, uint32_t a, uint32_t b, int32_t *beta) {
    const uint32_t pos_inf = f->mask - 1u;
    const uint8_t a_inf = (uint8_t)(a == 1u || a == pos_inf);
    const uint8_t b_inf = (uint8_t)(b == 1u || b == pos_inf);
    if (a == f->mask || b == f->mask) return f->mask; /* NaN */
    if ((a_inf && b == 0u) || (b_inf && a == 0u)) return f->mask; /* INF * 0 = NaN */
    if (a == 0u || b == 0u) return 0u;                 /* ZERO */
    uint8_t sa = (uint8_t)(a < f->msb);
    uint8_t sb = (uint8_t)(b < f->msb);
    if (a_inf || b_inf) return (sa ^ sb) ? 1u : pos_inf; /* signed INF */
    uint32_t ma = sa ? (f->mask - a) : a;
    uint32_t mb = sb ? (f->mask - b) : b;
    int32_t raw = (int32_t)ma + (int32_t)mb - (int32_t)f->one;
    int32_t lo = (int32_t)f->msb;
    int32_t hi = (int32_t)f->top;
    while (raw > hi) {
        raw -= (int32_t)f->q;
        if (beta) (*beta)++;
    }
    while (raw < lo) {
        raw += (int32_t)f->q;
        if (beta) (*beta)--;
    }
    uint32_t mag = (uint32_t)raw;
    return (sa ^ sb) ? (f->mask - mag) : mag;
}

static inline uint32_t sbp_ai_geo_div(const sbp_ai_fmt_t *f, uint32_t a, uint32_t b, int32_t *beta) {
    const uint32_t pos_inf = f->mask - 1u;
    const uint8_t a_inf = (uint8_t)(a == 1u || a == pos_inf);
    const uint8_t b_inf = (uint8_t)(b == 1u || b == pos_inf);
    if (a == f->mask || b == f->mask || b == 0u) return f->mask; /* NaN / div0 */
    if (a_inf && b_inf) return f->mask;                          /* INF / INF = NaN */
    if (a == 0u || b_inf) return 0u;                             /* 0 / x or x / INF = 0 */
    uint8_t sa = (uint8_t)(a < f->msb);
    uint8_t sb = (uint8_t)(b < f->msb);
    if (a_inf) return (sa ^ sb) ? 1u : pos_inf;                  /* INF / finite */
    uint32_t ma = sa ? (f->mask - a) : a;
    uint32_t mb = sb ? (f->mask - b) : b;
    int32_t raw = (int32_t)ma - (int32_t)mb + (int32_t)f->one;
    int32_t lo = (int32_t)f->msb;
    int32_t hi = (int32_t)f->top;
    while (raw > hi) {
        raw -= (int32_t)f->q;
        if (beta) (*beta)++;
    }
    while (raw < lo) {
        raw += (int32_t)f->q;
        if (beta) (*beta)--;
    }
    uint32_t mag = (uint32_t)raw;
    return (sa ^ sb) ? (f->mask - mag) : mag;
}

/* ========================================================================= */
/* 1. DenseMAC Cylinder (Linear / GEMV / GEMM / Conv2D)                      */
/* ========================================================================= */
static inline uint32_t sbp_ai_dense_mac(const sbp_ai_fmt_t *f, uint32_t acc,
                                        uint32_t w, uint32_t x, int32_t *beta) {
    uint32_t prod_geo = sbp_ai_geo_mul(f, w, x, beta);
    if (sbp_ai_is_sentinel(f, prod_geo)) return acc;
    /* Sign-aware explicit P00F/P07B geo->off switch, accumulated via mirror-safe sbp_ai_lin_add */
    uint32_t term_off = (prod_geo < f->msb)
        ? (f->mask - (uint32_t)sbp_ai_geo_to_off(f, (int32_t)(f->mask - prod_geo)))
        : (uint32_t)sbp_ai_geo_to_off(f, (int32_t)prod_geo);
    return sbp_ai_lin_add(f, acc, term_off, beta);
}

/* ========================================================================= */
/* 2. SoftmaxNorm Cylinder (Mirror-Safe Attention Normalization)             */
/* ========================================================================= */
static inline uint32_t sbp_ai_softmax_shift(const sbp_ai_fmt_t *f, uint32_t x, uint32_t x_max) {
    return sbp_ai_lin_sub(f, x, x_max, (int32_t *)0);
}

static inline uint32_t sbp_ai_softmax_accum(const sbp_ai_fmt_t *f, uint32_t sum_off,
                                            uint32_t g_geo, int32_t *beta) {
    if (g_geo == 0u || sbp_ai_is_sentinel(f, g_geo) || g_geo < f->msb) return sum_off;
    int32_t g_off = sbp_ai_geo_to_off(f, (int32_t)g_geo);
    if (g_off < (int32_t)f->msb) g_off = (int32_t)f->msb;
    if (g_off > (int32_t)f->top) g_off = (int32_t)f->top;
    return sbp_ai_lin_add(f, sum_off, (uint32_t)g_off, beta);
}

static inline uint32_t sbp_ai_softmax_norm(const sbp_ai_fmt_t *f, uint32_t g_geo,
                                           uint32_t sum_geo, int32_t *beta) {
    return sbp_ai_geo_div(f, g_geo, sum_geo, beta);
}

/* ========================================================================= */
/* 3. RMSNormCyl (Exact Log-Domain Halving Sqrt & Scale)                     */
/* ========================================================================= */
static inline uint32_t sbp_ai_geo_sqrt(const sbp_ai_fmt_t *f, uint32_t a) {
    if (a < f->msb || sbp_ai_is_sentinel(f, a)) return f->mask; /* guard negative/sentinel */
    int32_t d = (int32_t)a - (int32_t)f->one;
    return (uint32_t)((int32_t)f->one + (d >> 1));
}

static inline uint32_t sbp_ai_rmsnorm_scale(const sbp_ai_fmt_t *f, uint32_t x,
                                            uint32_t inv_rms, uint32_t gamma, int32_t *beta) {
    uint32_t t = sbp_ai_geo_mul(f, x, inv_rms, beta);
    return sbp_ai_geo_mul(f, t, gamma, beta);
}

/* ========================================================================= */
/* 4. GatedActCyl (Sign-Mirror ReLU & Mirror-Safe 1 - z)                     */
/* ========================================================================= */
static inline uint32_t sbp_ai_gate_comp(const sbp_ai_fmt_t *f, uint32_t unit_off, uint32_t z) {
    return sbp_ai_lin_sub(f, f->msb + unit_off, z, (int32_t *)0);
}

static inline uint32_t sbp_ai_relu(const sbp_ai_fmt_t *f, uint32_t x) {
    return (x < f->msb) ? f->msb : x;
}

/* ========================================================================= */
/* 5. GRUCellCyl (Pure P00F Two-Readings Blend — sign-aware mirror switches) */
static inline uint32_t sbp_ai_gru_blend(const sbp_ai_fmt_t *f, uint32_t h,
                                        uint32_t h_tilde, uint32_t z_geo, int32_t *beta) {
    uint32_t dh_off = sbp_ai_lin_sub(f, h_tilde, h, beta);
    if (sbp_ai_is_sentinel(f, dh_off) || dh_off == f->msb) return h;
    if (sbp_ai_is_sentinel(f, z_geo)) return h;
    uint8_t neg = (uint8_t)(dh_off < f->msb);
    uint32_t mag_off = neg ? (f->mask - dh_off) : dh_off;
    if (mag_off > f->top - f->gap) mag_off = f->top - f->gap;
    int32_t  dh_geo = sbp_ai_off_to_geo(f, (int32_t)mag_off);
    uint32_t scaled_geo = sbp_ai_geo_mul(f, z_geo, (uint32_t)dh_geo, beta);
    if (sbp_ai_is_sentinel(f, scaled_geo)) return h;
    uint8_t sneg = (uint8_t)(scaled_geo < f->msb);
    uint32_t smag_geo = sneg ? (f->mask - scaled_geo) : scaled_geo;
    int32_t  smag_off = sbp_ai_geo_to_off(f, (int32_t)smag_geo);
    if (smag_off < (int32_t)f->msb) smag_off = (int32_t)f->msb;
    if (smag_off > (int32_t)f->top) smag_off = (int32_t)f->top;
    uint32_t scaled_off = (neg ^ sneg) ? (f->mask - (uint32_t)smag_off) : (uint32_t)smag_off;
    return sbp_ai_lin_add(f, h, scaled_off, beta);
}

/* ========================================================================= */
/* 6 & 7. PolarAttnCyl (RoPE) & PolarSSMCyl (Zero-Drift Unit Rotation)       */
/* ========================================================================= */
typedef struct {
    uint16_t rho;   /* radial log-magnitude word on L_rho */
    uint16_t theta; /* phase word on S^1 (0..65535 = [0, 2*pi)) */
} sbp_ai_polar_t;

static inline sbp_ai_polar_t sbp_ai_rope_turn(sbp_ai_polar_t p, uint16_t dtheta) {
    sbp_ai_polar_t r = { p.rho, (uint16_t)(p.theta + dtheta) };
    return r;
}

static inline sbp_ai_polar_t sbp_ai_attn_conj(sbp_ai_polar_t p) {
    sbp_ai_polar_t r = { p.rho, (uint16_t)(~p.theta) };
    return r;
}

static inline sbp_ai_polar_t sbp_ai_ssm_unit_step(sbp_ai_polar_t state, uint16_t omega) {
    return sbp_ai_rope_turn(state, omega);
}

/* ========================================================================= */
/* 8. OptimizerCyl (SGD / Momentum / AdamW Signed Mirror Update)             */
/* ========================================================================= */
static inline uint32_t sbp_ai_opt_update(const sbp_ai_fmt_t *f, uint32_t w,
                                         uint32_t decay_off, uint32_t step_off, int32_t *beta) {
    uint32_t delta = sbp_ai_lin_add(f, decay_off, step_off, beta);
    return sbp_ai_lin_sub(f, w, delta, beta);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_AI_CYLINDERS_H */
