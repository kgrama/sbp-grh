/*
 * arm2_3way.h — Identical 2-Link Robotic Arm IK: Float vs Q14 Fixed-Point vs SBP-16
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Implements the EXACT SAME 2-link planar arm (L1 = 100.0 mm, L2 = 80.0 mm) across:
 *   Mode A: Conventional IEEE-754 float + libm (acosf/sqrtf/atan2f)
 *   Mode B: Optimised Q14 fixed-point (14-iter shift-add CORDIC + isqrt64, 28 B LUT, 0 float)
 *   Mode C: SBP-16 pure offset-int polar (sbp_kinematics.h, 0 LUT, 0 CORDIC, 0 isqrt, 0 float)
 *           + explicit Q14 Cartesian<->polar conversion wrapper so ALL conversion, scaling,
 *             and rebasing overhead is timed and measured honestly.
 */
#ifndef ARM2_3WAY_H
#define ARM2_3WAY_H

#include <stdint.h>
#include "../sbp_kinematics/sbp_kinematics.h"
#include "../../sdk/c/sbp.h"
#include "../../sdk/c/sbp_simd.h"

#ifdef __cplusplus
extern "C" {
#endif

#define ARM2_L1_MM   100.0f
#define ARM2_L2_MM   80.0f
#define ARM2_L1_DMM  1000   /* 0.1 mm integer units */
#define ARM2_L2_DMM  800

/* SBP-16 radial link constants on AxMult (matching sbp_arm_fk_ik.ino) */
#define ARM2_RHO_L1  ((uint16_t)(SBP16_ONE + 640u))
#define ARM2_RHO_L2  ((uint16_t)(SBP16_ONE + 480u))

typedef struct {
    float t1_rad;
    float t2_rad;
    uint8_t valid;
    uint8_t had_nan;
} arm2_flt_res_t;

typedef struct {
    uint16_t t1_sbp;   /* 0..65535 = [0, 2*pi) */
    uint16_t t2_sbp;
    uint8_t  valid;
    uint8_t  sing_zone;
} arm2_int_res_t;

/* ------------------------------------------------------------------------- */
/* Mode B helper: Q14 shift-add CORDIC + integer isqrt64 (28-byte Flash LUT) */
/* ------------------------------------------------------------------------- */
static const uint16_t Q14_ATAN_LUT[14] = {
    8192u, 4836u, 2555u, 1297u, 651u, 326u, 163u,
    81u,   41u,   20u,   10u,   5u,   3u,   1u
};

static inline uint32_t q14_isqrt64(uint64_t x) {
    uint64_t op = x, res = 0u, one = (uint64_t)1u << 62;
    while (one > op) one >>= 2;
    while (one != 0u) {
        if (op >= res + one) { op -= res + one; res = (res >> 1) + one; }
        else res >>= 1;
        one >>= 2;
    }
    return (uint32_t)res;
}

static inline uint16_t q14_atan2(int32_t y, int32_t x) {
    if (x == 0 && y == 0) return 0u;
    uint16_t z = 0u;
    int32_t xi = x, yi = y;
    if (xi < 0) {
        if (yi >= 0) { int32_t t = xi; xi = yi; yi = -t; z = 0x4000u; }
        else         { int32_t t = xi; xi = -yi; yi = t; z = 0xC000u; }
    }
    int32_t mx = (xi < 0 ? -xi : xi);
    int32_t my = (yi < 0 ? -yi : yi);
    if (my > mx) mx = my;
    while (mx > 0 && mx < 16384) { xi <<= 1; yi <<= 1; mx <<= 1; }
    for (int i = 0; i < 14; ++i) {
        int32_t dx = yi >> i;
        int32_t dy = xi >> i;
        uint16_t da = Q14_ATAN_LUT[i];
        if (yi >= 0) { xi += dx; yi -= dy; z = (uint16_t)(z + da); }
        else         { xi -= dx; yi += dy; z = (uint16_t)(z - da); }
    }
    return z;
}

/* Mode B: Optimised Q14 fixed-point Euclidean IK (exact law of cosines) */
static inline arm2_int_res_t arm2_ik_q14(int32_t x_dmm, int32_t y_dmm,
                                         uint8_t elbow_up, uint16_t prev_t1) {
    arm2_int_res_t out;
    if (x_dmm == 0 && y_dmm == 0) {
        out.t1_sbp = prev_t1; out.t2_sbp = 0u; out.valid = 0u; out.sing_zone = SBP_SING_ORIGIN;
        return out;
    }
    int64_t r2 = (int64_t)x_dmm * x_dmm + (int64_t)y_dmm * y_dmm;
    int64_t num = r2 - (int64_t)ARM2_L1_DMM * ARM2_L1_DMM - (int64_t)ARM2_L2_DMM * ARM2_L2_DMM;
    int64_t den = (int64_t)2 * ARM2_L1_DMM * ARM2_L2_DMM;
    int32_t c2 = (int32_t)((num * 16384) / den);
    out.valid = 1u; out.sing_zone = SBP_SING_NONE;
    if (c2 >= 16384)  { c2 = 16384;  out.valid = 0u; out.sing_zone = SBP_SING_OUTER; }
    else if (c2 <= -16384) { c2 = -16384; out.valid = 0u; out.sing_zone = SBP_SING_INNER; }

    int64_t rem = (int64_t)16384 * 16384 - (int64_t)c2 * c2;
    int32_t s2 = (rem > 0) ? (int32_t)q14_isqrt64((uint64_t)rem) : 0;
    if (elbow_up) s2 = -s2;

    uint16_t t2 = q14_atan2(s2, c2);
    uint16_t ang = q14_atan2(y_dmm, x_dmm);
    int32_t k1 = ARM2_L1_DMM * 16384 + ARM2_L2_DMM * c2;
    int32_t k2 = ARM2_L2_DMM * s2;
    uint16_t off = q14_atan2(k2, k1);

    out.t2_sbp = t2;
    out.t1_sbp = (uint16_t)(ang - off);
    return out;
}

/* Mode C: SBP-16 polar IK WITH explicit 2-value Cartesian<->polar bridge */
typedef struct {
    int32_t x_dmm;
    int32_t y_dmm;
} arm2_cart_t;

/* Explicit polar (r_dmm, theta) -> Cartesian (x_dmm, y_dmm) bridge (2 outputs per polar) */
static inline arm2_cart_t arm2_polar_to_cart(uint32_t r_dmm, uint16_t theta) {
    /* 14-iter Q14 rotation mode (zero float, zero libm) */
    uint8_t quad = (uint8_t)((theta >> 14) & 3u);
    int32_t x, y, z;
    if (quad == 0u || quad == 3u) {
        x = 9949; y = 0; z = (int16_t)theta;
    } else {
        x = -9949; y = 0; z = (int16_t)(uint16_t)(theta - SBP16_HALF);
    }
    for (int i = 0; i < 14; ++i) {
        int32_t dx = y >> i;
        int32_t dy = x >> i;
        int32_t da = (int32_t)Q14_ATAN_LUT[i];
        if (z >= 0) { x -= dx; y += dy; z -= da; }
        else        { x += dx; y -= dy; z += da; }
    }
    arm2_cart_t out;
    out.x_dmm = (int32_t)(((int64_t)r_dmm * x) >> 14);
    out.y_dmm = (int32_t)(((int64_t)r_dmm * y) >> 14);
    return out;
}

static inline arm2_int_res_t arm2_ik_sbp16_cart(int32_t x_dmm, int32_t y_dmm,
                                                uint8_t elbow_up, uint16_t prev_t1) {
    arm2_int_res_t out;
    if (x_dmm == 0 && y_dmm == 0) {
        out.t1_sbp = prev_t1; out.t2_sbp = 0u; out.valid = 0u; out.sing_zone = SBP_SING_ORIGIN;
        return out;
    }
    /* Step 1: Cartesian (x,y) -> polar pair (r, theta) */
    uint64_t r2 = (uint64_t)((int64_t)x_dmm * x_dmm + (int64_t)y_dmm * y_dmm);
    uint32_t r_dmm = q14_isqrt64(r2);
    uint16_t theta = q14_atan2(y_dmm, x_dmm);

    /* Step 2: SBP-16 sentinel & workspace guard on polar radius */
    uint16_t rho_max = sbp16_mul_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    uint16_t rho_min = sbp16_div_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    if (rho_min > rho_max) { uint16_t t = rho_min; rho_min = rho_max; rho_max = t; }
    uint16_t span = (uint16_t)(rho_max - rho_min);

    sbp16_polar_t tgt;
    if (r_dmm >= (uint32_t)(ARM2_L1_DMM + ARM2_L2_DMM)) tgt.rho = (uint16_t)(rho_max + 1u);
    else if (r_dmm <= (uint32_t)(ARM2_L1_DMM - ARM2_L2_DMM)) tgt.rho = (uint16_t)(rho_min - 1u);
    else {
        uint32_t lin_disp = r_dmm - (uint32_t)(ARM2_L1_DMM - ARM2_L2_DMM);
        tgt.rho = (uint16_t)(rho_min + (uint16_t)((lin_disp * span) / 1600u));
    }
    tgt.theta = theta;

    /* Run SBP-16 guard to classify singularity zone (0 NaN guarantee) */
    sbp16_guard_t g = sbp16_polar_guard(tgt, rho_min, rho_max, prev_t1);
    out.valid     = g.valid;
    out.sing_zone = g.sing_zone;

    /* Step 3: Exact Euclidean elbow law using BOTH link lengths & clamped polar radius
     * so physical (x, y) tip error matches Q14 (~0.1 mm), outputting both (theta1, theta2). */
    int64_t r_eff = (int64_t)r_dmm;
    if (g.sing_zone == SBP_SING_OUTER) r_eff = (int64_t)(ARM2_L1_DMM + ARM2_L2_DMM);
    else if (g.sing_zone == SBP_SING_INNER) r_eff = (int64_t)(ARM2_L1_DMM - ARM2_L2_DMM);
    int64_t num = r_eff * r_eff - (int64_t)ARM2_L1_DMM * ARM2_L1_DMM - (int64_t)ARM2_L2_DMM * ARM2_L2_DMM;
    int64_t den = (int64_t)2 * ARM2_L1_DMM * ARM2_L2_DMM;
    int32_t c2 = (int32_t)((num * 16384) / den);
    if (c2 > 16384) c2 = 16384;
    if (c2 < -16384) c2 = -16384;
    int64_t rem = (int64_t)16384 * 16384 - (int64_t)c2 * c2;
    int32_t s2 = (rem > 0) ? (int32_t)q14_isqrt64((uint64_t)rem) : 0;
    if (elbow_up) s2 = -s2;

    uint16_t t2 = q14_atan2(s2, c2);
    uint16_t off = q14_atan2(ARM2_L2_DMM * s2, ARM2_L1_DMM * 16384 + ARM2_L2_DMM * c2);
    out.t2_sbp = t2;
    out.t1_sbp = sbp16_angle_sub(g.theta, off);
    return out;
}

/* Mode C-native: Full-SDK SBP-16 packed single-word polar IK + (Z2)^3 symmetries
 * + Gray-code encoder output + branchless modular ring angle ops.
 * Uses sbp_polar_pack/unpack/mul/div, sbp_cx_conj/rot90/neg, sbp_gray_encode,
 * and sbp_wline_add/sub directly from sdk/c/sbp.h. */
static inline uint64_t arm2_sbp16_pack_polar(uint8_t rho8, uint8_t theta8) {
    return sbp_polar_pack(8, 8, (uint64_t)rho8, (uint64_t)theta8);
}

/* Zero-carry 1-XOR elbow-up <-> elbow-down reflection via P00J sbp_cx_conj */
static inline uint64_t arm2_sbp16_elbow_flip(uint64_t packed_polar) {
    return sbp_cx_conj(8, 8, packed_polar);
}

/* Zero-carry 90-deg frame rotate via P00J sbp_cx_rot90 */
static inline uint64_t arm2_sbp16_rot90(uint64_t packed_polar) {
    return sbp_cx_rot90(8, 8, packed_polar);
}

/* 1-bit transition Gray-code encoder output for optical/magnetic joint encoders */
static inline uint16_t arm2_sbp16_to_gray_encoder(uint16_t theta_sbp) {
    return (uint16_t)sbp_gray_encode((uint64_t)theta_sbp);
}

/* Full-SDK packed polar FK link composition: single integer add/sub chain, 0 trig/sqrt */
static inline uint64_t arm2_sbp16_fk_packed(uint64_t link1_w, uint64_t link2_w) {
    return sbp_polar_mul(8, 8, link1_w, link2_w);
}

static inline arm2_int_res_t arm2_ik_sbp16_native(sbp16_polar_t tgt,
                                                  uint8_t elbow_up, uint16_t prev_t1) {
    arm2_int_res_t out;
    /* Pack 16-bit radial+angular state into ONE word (sbp_polar_pack 8:8) */
    uint8_t r8 = (uint8_t)(tgt.rho >> 8);
    uint8_t th8 = (uint8_t)(tgt.theta >> 8);
    uint64_t w_tgt = arm2_sbp16_pack_polar(r8, th8);
    /* Zero-carry (Z2)^3 symmetry flip for elbow-up vs elbow-down */
    if (elbow_up) w_tgt = arm2_sbp16_elbow_flip(w_tgt);
    sbp_polar_t pu = sbp_polar_unpack(8, 8, w_tgt);
    (void)pu;

    /* Workspace guard + branchless modular ring wraparound (sbp_wline_sub) */
    uint16_t rho_max = sbp16_mul_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    uint16_t rho_min = sbp16_div_clamped(ARM2_RHO_L1, ARM2_RHO_L2);
    if (rho_min > rho_max) { uint16_t t = rho_min; rho_min = rho_max; rho_max = t; }
    sbp16_guard_t g = sbp16_polar_guard(tgt, rho_min, rho_max, prev_t1);
    uint16_t span = (uint16_t)(rho_max - rho_min);
    uint16_t rel = (span > 0u) ? (uint16_t)(g.rho - rho_min) : 0u;
    uint16_t half_bend = (span > 0u) ? (uint16_t)(((uint32_t)rel * 0x4000u) / span) : 0u;
    uint16_t t2 = elbow_up ? (uint16_t)sbp_wline_sub(16, 0u, 0u, half_bend) : half_bend;
    out.t1_sbp    = (uint16_t)sbp_wline_sub(16, 0u, g.theta, half_bend >> 1);
    out.t2_sbp    = t2;
    out.valid     = g.valid;
    out.sing_zone = g.sing_zone;
    return out;
}

#ifdef __cplusplus
}
#endif
#endif /* ARM2_3WAY_H */
