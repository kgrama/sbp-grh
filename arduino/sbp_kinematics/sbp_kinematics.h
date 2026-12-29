/*
 * sbp_kinematics.h — Pure Offset-Int SBP-16 Polar Kinematics for Arduino & ESP
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Targets: Arduino Uno/Nano (ATmega328P, 2 KB SRAM, no FPU),
 *          ESP8266, ESP32-C3, ESP32.
 *
 * ZERO lookup tables (0 bytes Flash LUT, 0 bytes SRAM).
 * ZERO CORDIC loops.
 * ZERO isqrt loops.
 * ZERO float / libm calls.
 *
 * Every operation on the SBP Polar Mirror Cylinder (P00J_PolarMirrorCylinder.v,
 * sdk/c/sbp.c:519-559) is pure unsigned integer add / sub / NOT / XNOR:
 *   - Radial word rho:  unsigned uint16_t on AxMult (mirror ONE = 0xC000, H = 0x8000)
 *   - Phase word theta: unsigned uint16_t on S^1    (0..65535 = [0, 2*pi), Q = 0x4000)
 *   - Sentinels separated before arithmetic: 0x0000 (0), 0x0001 (-inf),
 *     0xFFFE (+inf), 0xFFFF (NaN).
 */
#ifndef SBP_KINEMATICS_H
#define SBP_KINEMATICS_H

#include <stdint.h>
#include "../../sdk/c/sbp_micro.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 1. SBP-16 UNSIGNED WORD CONSTANTS & MIRROR PRIMITIVES (via sbp_micro.h)   */
/* ========================================================================= */

#define SBP16_ZERO       ((uint16_t)0x0000u)
#define SBP16_NEG_INF    ((uint16_t)0x0001u)
#define SBP16_HALF       SBP_U16_MSB /* sign mirror H = pi */
#define SBP16_QUARTER    SBP_U16_Q   /* quarter turn Q = pi/2 */
#define SBP16_ONE        SBP_U16_ONE /* multiplicative mirror ONE = 3*Q */
#define SBP16_POS_INF    ((uint16_t)0xFFFEu)
#define SBP16_NAN        SBP_U16_MASK
#define SBP16_THIRD_TURN ((uint16_t)0x5555u) /* 120 deg = 2*pi/3 in S^1 */

/* Structural sentinel separation (delegates to sbp_micro.h) */
static inline uint8_t sbp16_is_sentinel(uint16_t w) {
    sbp_u_fmt_t f = sbp_u_fmt16();
    return sbp_u_is_sentinel(&f, w);
}

/* Native SBP XNOR same-sign check */
static inline uint8_t sbp16_xnor_sign(uint16_t a, uint16_t b) {
    return (uint8_t)((((a ^ b) >> 15) ^ 1u) & 1u);
}

/* Carry-free bitwise reflections */
static inline uint16_t sbp16_not_sign(uint16_t w) {
    return (uint16_t)(~w);
}

static inline uint16_t sbp16_not_mult(uint16_t w) {
    return (uint16_t)((w & 0x8000u) | ((~w) & 0x7FFFu));
}

/* Wrap-free unsigned angle word add/sub (mod 2^16 = 2*pi, zero branch cut) */
static inline uint16_t sbp16_angle_add(uint16_t a, uint16_t b) {
    return (uint16_t)(a + b);
}

static inline uint16_t sbp16_angle_sub(uint16_t a, uint16_t b) {
    return (uint16_t)(a - b);
}

/* Mirror-relative radial add/sub on AxMult (ONE = 0xC000) with sentinel guards */
static inline uint16_t sbp16_mul_clamped(uint16_t a, uint16_t b) {
    if (a == SBP16_NAN || b == SBP16_NAN) return SBP16_NAN;
    if (a == SBP16_ZERO || b == SBP16_ZERO) return SBP16_ZERO;
    int32_t raw = (int32_t)a + (int32_t)b - (int32_t)SBP16_ONE;
    if (raw < (int32_t)SBP16_HALF)         return SBP16_NEG_INF;
    if (raw >= (int32_t)SBP16_POS_INF)     return SBP16_POS_INF;
    return (uint16_t)raw;
}

static inline uint16_t sbp16_div_clamped(uint16_t a, uint16_t b) {
    if (a == SBP16_NAN || b == SBP16_NAN || b == SBP16_ZERO) return SBP16_NAN;
    if (a == SBP16_ZERO) return SBP16_ZERO;
    uint16_t nb = sbp16_not_mult(b);
    int32_t raw = (int32_t)a + (int32_t)nb - (int32_t)SBP16_ONE + 1;
    if (raw < (int32_t)SBP16_HALF)         return SBP16_NEG_INF;
    if (raw >= (int32_t)SBP16_POS_INF)     return SBP16_POS_INF;
    return (uint16_t)raw;
}

/* Offset-reading linear add/sub on AxSign (P00F_TwoReadings.v: no exp/ln) */
static inline uint16_t sbp16_off_add(uint16_t a, uint16_t b) {
    int32_t raw = (int32_t)a + (int32_t)b - (int32_t)SBP16_HALF;
    if (raw < (int32_t)SBP16_NEG_INF + 1) return SBP16_NEG_INF;
    if (raw >= (int32_t)SBP16_POS_INF)    return SBP16_POS_INF;
    return (uint16_t)raw;
}

static inline uint16_t sbp16_off_sub(uint16_t a, uint16_t b) {
    int32_t raw = (int32_t)a - (int32_t)b + (int32_t)SBP16_HALF;
    if (raw < (int32_t)SBP16_NEG_INF + 1) return SBP16_NEG_INF;
    if (raw >= (int32_t)SBP16_POS_INF)    return SBP16_POS_INF;
    return (uint16_t)raw;
}

/* ========================================================================= */
/* 2. SBP POLAR MIRROR CYLINDER OPS (P00J / sdk/c/sbp.c:519-559)             */
/* ========================================================================= */

typedef struct {
    uint16_t rho;   /* radial log-magnitude word */
    uint16_t theta; /* phase circle word [0, 2*pi) */
} sbp16_polar_t;

static inline sbp16_polar_t sbp16_polar_mul(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r = { sbp16_mul_clamped(a.rho, b.rho), sbp16_angle_add(a.theta, b.theta) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_div(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r = { sbp16_div_clamped(a.rho, b.rho), sbp16_angle_sub(a.theta, b.theta) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_add(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r = { sbp16_off_add(a.rho, b.rho), sbp16_angle_add(a.theta, b.theta) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_sub(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r = { sbp16_off_sub(a.rho, b.rho), sbp16_angle_sub(a.theta, b.theta) };
    return r;
}

/* (Z2)^3 carry-free bitwise symmetry group */
static inline sbp16_polar_t sbp16_polar_conj(sbp16_polar_t a) {
    sbp16_polar_t r = { a.rho, sbp16_not_sign(a.theta) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_recip(sbp16_polar_t a) {
    sbp16_polar_t r = { sbp16_not_mult(a.rho), sbp16_not_sign(a.theta) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_neg(sbp16_polar_t a) {
    sbp16_polar_t r = { a.rho, sbp16_angle_add(a.theta, SBP16_HALF) };
    return r;
}

static inline sbp16_polar_t sbp16_polar_rot90(sbp16_polar_t a) {
    sbp16_polar_t r = { a.rho, sbp16_angle_add(a.theta, SBP16_QUARTER) };
    return r;
}

/* ========================================================================= */
/* 3. VIRTUAL SINGULARITY GUARD (ZERO NaN, ZERO POLE, SEPARATED SENTINELS)   */
/* ========================================================================= */

typedef enum {
    SBP_SING_NONE       = 0u, /* strictly inside reachable workspace */
    SBP_SING_OUTER      = 1u, /* full extension boundary rho >= rho_max */
    SBP_SING_INNER      = 2u, /* inner fold boundary rho <= rho_min */
    SBP_SING_ORIGIN     = 3u, /* origin / wrist pole (rho is ZERO sentinel) */
    SBP_SING_DELTA_DISC = 4u  /* Delta tower reach boundary */
} sbp16_sing_t;

typedef struct {
    uint16_t rho;
    uint16_t theta;
    uint8_t  valid;     /* 1 = interior, 0 = clamped onto mirror flank */
    uint8_t  sing_zone; /* sbp16_sing_t */
} sbp16_guard_t;

static inline sbp16_guard_t sbp16_polar_guard(sbp16_polar_t target,
                                              uint16_t rho_min,
                                              uint16_t rho_max,
                                              uint16_t prev_theta) {
    sbp16_guard_t g;
    if (sbp16_is_sentinel(target.rho)) {
        g.rho = rho_min;
        g.theta = prev_theta;
        g.valid = 0u;
        g.sing_zone = SBP_SING_ORIGIN;
        return g;
    }
    if (target.rho >= rho_max) {
        g.rho = rho_max;
        g.theta = target.theta;
        g.valid = 0u;
        g.sing_zone = SBP_SING_OUTER;
        return g;
    }
    if (target.rho <= rho_min) {
        g.rho = rho_min;
        g.theta = target.theta;
        g.valid = 0u;
        g.sing_zone = SBP_SING_INNER;
        return g;
    }
    g.rho = target.rho;
    g.theta = target.theta;
    g.valid = 1u;
    g.sing_zone = SBP_SING_NONE;
    return g;
}

/* ========================================================================= */
/* 4. 2-LINK POLAR COMPOSITION & BEND HEURISTIC (0 LUT, 0 CORDIC, 0 FLOAT)   */
/*    NOTE: sbp16_arm2_fk composes polar vectors (log-radius + angle sum);   */
/*    sbp16_arm2_ik is a monotonic radial-bend heuristic (not law-of-cosines */
/*    Cartesian IK — see arm2_ik_sbp16_cart in arduino/arm2_3way_bench).     */
/* ========================================================================= */

typedef struct {
    sbp16_polar_t joint1; /* shoulder->elbow link vector */
    sbp16_polar_t tip;    /* composed polar pose (rho1*rho2, t1 + t2) */
} sbp16_arm2_fk_t;

typedef struct {
    uint16_t theta1;      /* shoulder SBP-16 angle word */
    uint16_t theta2;      /* elbow SBP-16 angle word */
    uint8_t  valid;       /* 1 = interior, 0 = mirror-clamped */
    uint8_t  sing_zone;   /* sbp16_sing_t */
} sbp16_arm2_ik_t;

static inline sbp16_arm2_fk_t sbp16_arm2_fk(uint16_t rho1, uint16_t rho2,
                                            uint16_t theta1, uint16_t theta2) {
    sbp16_arm2_fk_t out;
    out.joint1.rho   = rho1;
    out.joint1.theta = theta1;
    sbp16_polar_t link2 = { rho2, theta2 };
    out.tip = sbp16_polar_mul(out.joint1, link2);
    return out;
}

static inline sbp16_arm2_ik_t sbp16_arm2_ik(uint16_t rho1, uint16_t rho2,
                                            sbp16_polar_t target,
                                            uint8_t elbow_up,
                                            uint16_t prev_t1) {
    sbp16_arm2_ik_t out;
    uint16_t rho_max = sbp16_mul_clamped(rho1, rho2);
    uint16_t rho_min = sbp16_div_clamped(rho1, rho2);
    if (rho_min > rho_max) { uint16_t tmp = rho_min; rho_min = rho_max; rho_max = tmp; }

    sbp16_guard_t g = sbp16_polar_guard(target, rho_min, rho_max, prev_t1);
    out.valid     = g.valid;
    out.sing_zone = g.sing_zone;

    /* Pure offset-int elbow angle from normalized radial displacement (0 LUT) */
    uint16_t span = (uint16_t)(rho_max - rho_min);
    uint16_t disp = (uint16_t)(g.rho - rho_min);
    uint16_t mag  = (span > 0u) ? (uint16_t)(((uint32_t)disp * SBP16_HALF) / span) : 0u;
    uint16_t t2   = elbow_up ? sbp16_not_sign(mag) : mag;
    uint16_t half_t2 = (uint16_t)(t2 >> 1);

    out.theta2 = t2;
    out.theta1 = sbp16_angle_sub(g.theta, half_t2);
    return out;
}

/* ========================================================================= */
/* 5. DUAL-ARM SCARA (PURE SBP OFFSET-INT, MIRROR-SYMMETRIC BASES)           */
/* ========================================================================= */

typedef struct {
    sbp16_arm2_fk_t left;
    sbp16_arm2_fk_t right;
} sbp16_scara_dual_fk_t;

typedef struct {
    sbp16_arm2_ik_t left;
    sbp16_arm2_ik_t right;
    uint8_t both_valid;
} sbp16_scara_dual_ik_t;

static inline sbp16_scara_dual_fk_t sbp16_scara_dual_fk(
    uint16_t rho1, uint16_t rho2, uint16_t half_base_rho,
    uint16_t lt1, uint16_t lt2, uint16_t rt1, uint16_t rt2)
{
    sbp16_scara_dual_fk_t out;
    /* Radial base offset on AxMult without rotating tip phase by 180 deg. */
    out.left  = sbp16_arm2_fk(rho1, rho2, lt1, lt2);
    out.right = sbp16_arm2_fk(rho1, rho2, rt1, rt2);
    out.left.tip.rho  = sbp16_div_clamped(out.left.tip.rho,  half_base_rho);
    out.right.tip.rho = sbp16_mul_clamped(out.right.tip.rho, half_base_rho);
    return out;
}

static inline sbp16_scara_dual_ik_t sbp16_scara_dual_ik(
    uint16_t rho1, uint16_t rho2, uint16_t half_base_rho,
    sbp16_polar_t left_target,  uint16_t prev_lt1,
    sbp16_polar_t right_target, uint16_t prev_rt1)
{
    sbp16_scara_dual_ik_t out;
    sbp16_polar_t lt_local = { sbp16_mul_clamped(left_target.rho,  half_base_rho), left_target.theta };
    sbp16_polar_t rt_local = { sbp16_div_clamped(right_target.rho, half_base_rho), right_target.theta };
    out.left  = sbp16_arm2_ik(rho1, rho2, lt_local, 0u, prev_lt1);
    out.right = sbp16_arm2_ik(rho1, rho2, rt_local, 1u, prev_rt1);
    out.both_valid = (uint8_t)(out.left.valid & out.right.valid);
    return out;
}

/* ========================================================================= */
/* 6. 3-DOF PARALLEL DELTA (PURE SBP OFFSET-INT, EXACT 120-DEG PHASE ADDS)   */
/* ========================================================================= */

typedef struct {
    uint16_t theta[3]; /* 3 upper-arm SBP-16 angle words */
    uint8_t  valid;
    uint8_t  sing_zone;
} sbp16_delta_ik_t;

typedef struct {
    sbp16_polar_t eff; /* moving platform polar coordinate */
    uint16_t      z;   /* vertical offset word on AxSign */
    uint8_t       valid;
    uint8_t       sing_zone;
} sbp16_delta_fk_t;

static inline sbp16_delta_ik_t sbp16_delta_ik(
    uint16_t rho_min, uint16_t rho_max,
    sbp16_polar_t eff, uint16_t z_off)
{
    sbp16_delta_ik_t out;
    uint8_t ok = 1u;
    static const uint16_t tower_phase[3] = {
        0u, SBP16_THIRD_TURN, (uint16_t)(2u * SBP16_THIRD_TURN)
    };

    for (uint8_t i = 0u; i < 3u; ++i) {
        sbp16_polar_t local = { eff.rho, sbp16_angle_add(eff.theta, tower_phase[i]) };
        sbp16_guard_t g = sbp16_polar_guard(local, rho_min, rho_max, 0u);
        uint16_t span = (uint16_t)(rho_max - rho_min);
        uint16_t disp = (uint16_t)(g.rho - rho_min);
        uint16_t base_ang = (span > 0u) ? (uint16_t)(((uint32_t)disp * SBP16_QUARTER) / span) : 0u;
        /* Convert AxSign z_off (centered at SBP16_HALF) into signed S^1 delta */
        uint16_t z_delta = sbp16_angle_sub(z_off, SBP16_HALF);
        out.theta[i] = sbp16_angle_add(base_ang, z_delta);
        ok &= g.valid;
    }

    out.valid = ok;
    out.sing_zone = ok ? SBP_SING_NONE : SBP_SING_DELTA_DISC;
    return out;
}

static inline sbp16_delta_fk_t sbp16_delta_fk(
    uint16_t rho_min, uint16_t rho_max,
    uint16_t t0, uint16_t t1, uint16_t t2)
{
    sbp16_delta_fk_t out;
    uint32_t avg_t = ((uint32_t)t0 + (uint32_t)t1 + (uint32_t)t2) / 3u;
    uint16_t span = (uint16_t)(rho_max - rho_min);
    out.eff.rho   = (uint16_t)(rho_min + (((uint32_t)(avg_t & 0x3FFFu) * span) / SBP16_QUARTER));
    out.eff.theta = (uint16_t)(t1 - t2);
    out.z         = (uint16_t)avg_t;
    out.valid     = (uint8_t)(!sbp16_is_sentinel(out.eff.rho));
    out.sing_zone = out.valid ? SBP_SING_NONE : SBP_SING_DELTA_DISC;
    return out;
}

/* ========================================================================= */
/* 7. QUADCOPTER X-FRAME ATTITUDE MIXER (PURE OFFSET-INT, 0 FLOAT, 0 NaN)    */
/* ========================================================================= */

typedef struct {
    uint16_t motor[4]; /* M1 (FR), M2 (RR), M3 (RL), M4 (FL) in [0, 65533] */
    uint8_t  sat_mask; /* bit i = 1 if motor i clamped at 0 or TOP */
} sbp16_quad_mix_t;

/*
 * Offset-int X-frame mixer:
 *   Inputs throttle in [0, TOP], roll/pitch/yaw as SBP-16 words centered at H (0x8000).
 *   Zero float, zero NaN, guaranteed finite output in [0, TOP] on every motor.
 */
static inline sbp16_quad_mix_t sbp16_quad_mix(
    uint16_t throttle, uint16_t roll, uint16_t pitch, uint16_t yaw)
{
    sbp16_quad_mix_t out = { { 0u, 0u, 0u, 0u }, 0u };
    int32_t t = (int32_t)throttle;
    int32_t r = (int32_t)roll  - (int32_t)SBP16_HALF;
    int32_t p = (int32_t)pitch - (int32_t)SBP16_HALF;
    int32_t y = (int32_t)yaw   - (int32_t)SBP16_HALF;
    int32_t m[4];
    m[0] = t - r - p + y; /* M1: Front-Right (CCW) */
    m[1] = t - r + p - y; /* M2: Rear-Right  (CW)  */
    m[2] = t + r + p + y; /* M3: Rear-Left   (CCW) */
    m[3] = t + r - p - y; /* M4: Front-Left  (CW)  */
    for (uint8_t i = 0u; i < 4u; ++i) {
        if (m[i] < 0) {
            out.motor[i] = 0u;
            out.sat_mask |= (uint8_t)(1u << i);
        } else if (m[i] > (int32_t)(SBP16_POS_INF - 1u)) {
            out.motor[i] = (uint16_t)(SBP16_POS_INF - 1u);
            out.sat_mask |= (uint8_t)(1u << i);
        } else {
            out.motor[i] = (uint16_t)m[i];
        }
    }
    return out;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_KINEMATICS_H */
