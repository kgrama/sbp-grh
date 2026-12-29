/*
 * sbp_micro.h — Zero-Dependency Single-Header SBP for Microcontrollers
 *
 * Designed for AVR (ATmega328P / Arduino Uno), ARM Cortex-M0+, ESP32, RP2040,
 * STM32, and RV32IMC:
 *   - Single header, NO .c file required, only #include <stdint.h>
 *   - ZERO float, ZERO double, ZERO libm, ZERO uint64_t/int64_t
 *   - ZERO malloc, ZERO static state, ZERO lookup tables (0 B Flash / 0 B SRAM)
 *
 * Implements the exact verified primitives from:
 *   - engine/P00F_TwoReadings.v       (virtual sign mirror, ONE/MSB switch)
 *   - engine/P00J_PolarMirrorCylinder.v (wrap-free Polar8/Polar16 S^1)
 *   - engine/P07J_SuperblockScale.v   (relative-scale delta alignment)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_MICRO_H
#define SBP_MICRO_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 1. Format Constants (SBP8 / SBP16 / Polar8 / Polar16)                     */
/* ========================================================================= */
#define SBP_U8_MSB      ((uint8_t)0x80u)
#define SBP_U8_ONE      ((uint8_t)0xC0u)
#define SBP_U8_Q        ((uint8_t)0x40u)
#define SBP_U8_MASK     ((uint8_t)0xFFu)
#define SBP_U8_TOP      ((uint8_t)0xFDu)

#define SBP_U16_MSB     ((uint16_t)0x8000u)
#define SBP_U16_ONE     ((uint16_t)0xC000u)
#define SBP_U16_Q       ((uint16_t)0x4000u)
#define SBP_U16_MASK    ((uint16_t)0xFFFFu)
#define SBP_U16_TOP     ((uint16_t)0xFFFDu)

typedef struct {
    uint16_t msb;   /* sign mirror H       */
    uint16_t one;   /* unit mirror ONE     */
    uint16_t q;     /* superblock stride Q */
    uint16_t mask;  /* word mask 2^W - 1   */
    uint16_t top;   /* max finite word     */
} sbp_u_fmt_t;

static inline sbp_u_fmt_t sbp_u_fmt8(void) {
    sbp_u_fmt_t f = { SBP_U8_MSB, SBP_U8_ONE, SBP_U8_Q, SBP_U8_MASK, SBP_U8_TOP };
    return f;
}

static inline sbp_u_fmt_t sbp_u_fmt16(void) {
    sbp_u_fmt_t f = { SBP_U16_MSB, SBP_U16_ONE, SBP_U16_Q, SBP_U16_MASK, SBP_U16_TOP };
    return f;
}

static inline uint8_t sbp_u_is_sentinel(const sbp_u_fmt_t *f, uint16_t w) {
    return (uint8_t)(w <= 1u || w > f->top);
}

/* Explicit P00F reading switches (MSB <-> ONE) */
static inline int32_t sbp_u_off_to_geo(const sbp_u_fmt_t *f, int32_t a) {
    return a + (int32_t)(f->one - f->msb);
}

static inline int32_t sbp_u_geo_to_off(const sbp_u_fmt_t *f, int32_t a) {
    return a - (int32_t)(f->one - f->msb);
}

/* ========================================================================= */
/* 2. Superblock-Scale Delta Alignment (P07J_SuperblockScale.v)              */
/* ========================================================================= */
static inline int32_t sbp_u_align_delta(int32_t d, int32_t s_from, int32_t s_to, int32_t q) {
    return d + (s_from - s_to) * q;
}

static inline uint16_t sbp_u_rebase(const sbp_u_fmt_t *f, int32_t raw,
                                    int32_t lo, int32_t hi, int32_t *beta) {
    int32_t step = (int32_t)f->q;
    while (raw > hi) { raw -= step; if (beta) (*beta)++; }
    while (raw < lo) { raw += step; if (beta) (*beta)--; }
    return (uint16_t)raw;
}

/* ========================================================================= */
/* 3. Linear Reading Ops (exact P00F virtual sign mirror +0=msb, -0=msb-1)   */
/* ========================================================================= */
static inline int32_t sbp_u_lin_disp(const sbp_u_fmt_t *f, uint16_t a) {
    return (a < f->msb)
        ? ((int32_t)a + 1 - (int32_t)f->msb)
        : ((int32_t)a - (int32_t)f->msb);
}

static inline uint16_t sbp_u_lin_neg(const sbp_u_fmt_t *f, uint16_t a) {
    if (sbp_u_is_sentinel(f, a)) return a;
    return (uint16_t)(f->mask - a);
}

static inline uint16_t sbp_u_lin_add(const sbp_u_fmt_t *f, uint16_t a, uint16_t b, int32_t *beta) {
    int32_t d = sbp_u_lin_disp(f, a) + sbp_u_lin_disp(f, b);
    int32_t raw = (d < 0) ? ((int32_t)f->msb - 1 + d) : ((int32_t)f->msb + d);
    return sbp_u_rebase(f, raw, 2, (int32_t)f->top, beta);
}

static inline uint16_t sbp_u_lin_sub(const sbp_u_fmt_t *f, uint16_t a, uint16_t b, int32_t *beta) {
    int32_t d = sbp_u_lin_disp(f, a) - sbp_u_lin_disp(f, b);
    int32_t raw = (d < 0) ? ((int32_t)f->msb - 1 + d) : ((int32_t)f->msb + d);
    return sbp_u_rebase(f, raw, 2, (int32_t)f->top, beta);
}

/* ========================================================================= */
/* 4. Geometric Reading Ops (sign-fold + add/sub around ONE + XNOR restore)  */
/* ========================================================================= */
static inline uint16_t sbp_u_geo_mul(const sbp_u_fmt_t *f, uint16_t a, uint16_t b, int32_t *beta) {
    if (a == f->mask || b == f->mask) return f->mask;
    if (a == 0u || b == 0u) return 0u;
    uint8_t sa = (uint8_t)(a < f->msb);
    uint8_t sb = (uint8_t)(b < f->msb);
    uint16_t ma = sa ? (uint16_t)(f->mask - a) : a;
    uint16_t mb = sb ? (uint16_t)(f->mask - b) : b;
    int32_t raw = (int32_t)ma + (int32_t)mb - (int32_t)f->one;
    uint16_t mag = sbp_u_rebase(f, raw, (int32_t)f->msb, (int32_t)f->top, beta);
    return (sa ^ sb) ? (uint16_t)(f->mask - mag) : mag;
}

static inline uint16_t sbp_u_geo_div(const sbp_u_fmt_t *f, uint16_t a, uint16_t b, int32_t *beta) {
    if (a == f->mask || b == f->mask || b == 0u) return f->mask;
    if (a == 0u) return 0u;
    uint8_t sa = (uint8_t)(a < f->msb);
    uint8_t sb = (uint8_t)(b < f->msb);
    uint16_t ma = sa ? (uint16_t)(f->mask - a) : a;
    uint16_t mb = sb ? (uint16_t)(f->mask - b) : b;
    int32_t raw = (int32_t)ma - (int32_t)mb + (int32_t)f->one;
    uint16_t mag = sbp_u_rebase(f, raw, (int32_t)f->msb, (int32_t)f->top, beta);
    return (sa ^ sb) ? (uint16_t)(f->mask - mag) : mag;
}

/* Exact log-domain halving square root (zero Newton loop, zero float) */
static inline uint16_t sbp_u_geo_sqrt(const sbp_u_fmt_t *f, uint16_t a) {
    if (a < f->msb || sbp_u_is_sentinel(f, a)) return f->mask;
    return (uint16_t)((int32_t)f->one + (((int32_t)a - (int32_t)f->one) >> 1));
}

/* ========================================================================= */
/* 5. Wrap-Free Polar8 (4:4) & Polar16 (8:8) on S^1 (zero branch cut)        */
/* ========================================================================= */
static inline uint8_t sbp_u_p8_pack(uint8_t rho, uint8_t th) {
    return (uint8_t)(((rho & 0x0Fu) << 4) | (th & 0x0Fu));
}
static inline uint8_t sbp_u_p8_rho(uint8_t w)   { return (uint8_t)((w >> 4) & 0x0Fu); }
static inline uint8_t sbp_u_p8_theta(uint8_t w) { return (uint8_t)(w & 0x0Fu); }
static inline uint8_t sbp_u_p8_turn(uint8_t w, uint8_t dth) {
    return (uint8_t)((w & 0xF0u) | ((w + dth) & 0x0Fu));
}
static inline uint8_t sbp_u_p8_rot90(uint8_t w) { return sbp_u_p8_turn(w, 4u); }
static inline uint8_t sbp_u_p8_conj(uint8_t w)  {
    return sbp_u_p8_pack(sbp_u_p8_rho(w), (uint8_t)(0x0Fu - sbp_u_p8_theta(w)));
}

static inline uint16_t sbp_u_p16_pack(uint8_t rho, uint8_t th) {
    return (uint16_t)(((uint16_t)rho << 8) | (uint16_t)th);
}
static inline uint8_t sbp_u_p16_rho(uint16_t w)   { return (uint8_t)((w >> 8) & 0xFFu); }
static inline uint8_t sbp_u_p16_theta(uint16_t w) { return (uint8_t)(w & 0xFFu); }
static inline uint16_t sbp_u_p16_turn(uint16_t w, uint8_t dth) {
    return (uint16_t)((w & 0xFF00u) | ((uint16_t)((w & 0x00FFu) + dth) & 0x00FFu));
}
static inline uint16_t sbp_u_p16_rot90(uint16_t w) { return sbp_u_p16_turn(w, 64u); }
static inline uint16_t sbp_u_p16_conj(uint16_t w)  {
    return sbp_u_p16_pack(sbp_u_p16_rho(w), (uint8_t)(0xFFu - sbp_u_p16_theta(w)));
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_MICRO_H */
