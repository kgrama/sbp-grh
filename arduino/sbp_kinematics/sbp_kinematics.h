/*
 * sbp_kinematics.h — Zero-dependency SBP 16-bit Kinematics for Arduino & ESP
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 *
 * Targets: Arduino Uno/Nano (ATmega328P, 2 KB SRAM, no FPU),
 *          ESP8266, ESP32, ESP32-C3 (tiny RISC-V/Xtensa).
 *
 * Two layers:
 *   1. Native Polar SBP (0 tables, 0 shifters, 0 float):
 *        Angle words are unsigned uint16_t (0..65535 = [0, 2*pi)),
 *        mirror H = 0x8000 (pi), quarter Q = 0x4000 (pi/2).
 *        Log-magnitude words are unsigned uint16_t with ONE = 0xC000 (3*Q).
 *        Polar chaining (CMUL/CDIV) and joint rotation are pure add/sub.
 *   2. Cartesian Bridge FK/IK (0 float, 0 libm, 28-byte Flash atan table):
 *        2-link planar arm Forward Kinematics (theta1, theta2 -> x, y)
 *        and Inverse Kinematics (x, y -> theta1, theta2) in Q14 integer math
 *        (1.0 = 16384) using unsigned 16-bit SBP angle words.
 */
#ifndef SBP_KINEMATICS_H
#define SBP_KINEMATICS_H

#include <stdint.h>

#ifdef ARDUINO
  #if defined(ARDUINO_ARCH_AVR)
    #include <avr/pgmspace.h>
    #define SBP_PROGMEM PROGMEM
    #define SBP_READ_U16(ptr) ((uint16_t)pgm_read_word(ptr))
  #elif defined(ESP8266) || defined(ESP32)
    #include <pgmspace.h>
    #define SBP_PROGMEM PROGMEM
    #define SBP_READ_U16(ptr) ((uint16_t)pgm_read_word(ptr))
  #else
    #define SBP_PROGMEM
    #define SBP_READ_U16(ptr) (*(ptr))
  #endif
#else
  #define SBP_PROGMEM
  #define SBP_READ_U16(ptr) (*(ptr))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================= */
/* 1. SBP-16 UNSIGNED WORD CONSTANTS & NATIVE POLAR OPS (0 TABLES, 0 FLOAT)  */
/* ========================================================================= */

#define SBP16_ZERO       ((uint16_t)0x0000u)
#define SBP16_NEG_INF    ((uint16_t)0x0001u)
#define SBP16_HALF       ((uint16_t)0x8000u) /* sign mirror H = pi */
#define SBP16_QUARTER    ((uint16_t)0x4000u) /* Q = pi/2 */
#define SBP16_ONE        ((uint16_t)0xC000u) /* mult mirror ONE = 3*Q */
#define SBP16_POS_INF    ((uint16_t)0xFFFEu)
#define SBP16_NAN        ((uint16_t)0xFFFFu)

/* Carry-free, shifter-free structural sentinel test */
static inline uint8_t sbp16_is_sentinel(uint16_t w) {
    return (uint8_t)(w <= SBP16_NEG_INF || w >= SBP16_POS_INF);
}

/* Native SBP XNOR same-sign check (zero branches on sign bit) */
static inline uint8_t sbp16_xnor_sign(uint16_t a, uint16_t b) {
    return (uint8_t)((((a ^ b) >> 15) ^ 1u) & 1u);
}

/* Native SBP angle word add/sub (wraps cleanly mod 2^16 = 2*pi) */
static inline uint16_t sbp16_angle_add(uint16_t a, uint16_t b) {
    return (uint16_t)(a + b);
}

static inline uint16_t sbp16_angle_sub(uint16_t a, uint16_t b) {
    return (uint16_t)(a - b);
}

/* Native SBP multiplicative-mirror log add/sub (AxMult: ONE = 0xC000) */
static inline uint16_t sbp16_mul_clamped(uint16_t a, uint16_t b) {
    int32_t raw = (int32_t)a + (int32_t)b - (int32_t)SBP16_ONE;
    if (raw < (int32_t)SBP16_HALF)    return SBP16_NEG_INF;
    if (raw > (int32_t)SBP16_POS_INF - 1) return SBP16_POS_INF;
    return (uint16_t)raw;
}

static inline uint16_t sbp16_div_clamped(uint16_t a, uint16_t b) {
    uint16_t nb = (uint16_t)((b & 0x8000u) | ((~b) & 0x7FFFu));
    int32_t raw = (int32_t)a + (int32_t)nb - (int32_t)SBP16_ONE + 1;
    if (raw < (int32_t)SBP16_HALF)    return SBP16_NEG_INF;
    if (raw > (int32_t)SBP16_POS_INF - 1) return SBP16_POS_INF;
    return (uint16_t)raw;
}

/* Native Polar Complex (P00J / SBP_Ibex CMUL & CDIV): ZERO trig, ZERO sqrt */
typedef struct {
    uint16_t rho;   /* log-magnitude word on AxMult */
    uint16_t theta; /* angle word: 0..65535 = [0, 2*pi) */
} sbp16_polar_t;

static inline sbp16_polar_t sbp16_cmul(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r;
    r.rho   = sbp16_mul_clamped(a.rho, b.rho);
    r.theta = sbp16_angle_add(a.theta, b.theta);
    return r;
}

static inline sbp16_polar_t sbp16_cdiv(sbp16_polar_t a, sbp16_polar_t b) {
    sbp16_polar_t r;
    r.rho   = sbp16_div_clamped(a.rho, b.rho);
    r.theta = sbp16_angle_sub(a.theta, b.theta);
    return r;
}

/* ========================================================================= */
/* 2. CARTESIAN BRIDGE: 2-LINK PLANAR ARM FK & IK (0 FLOAT, 28-BYTE FLASH)   */
/* ========================================================================= */
/*
 * Fixed-point scale: 1.0 = 16384 (Q14).
 * Link lengths L1, L2 and coordinates x, y are signed int32_t in arbitrary
 * integer units (e.g., 0.01 mm, or Q14 unitless).
 *
 * Angles are unsigned uint16_t SBP angle words:
 *   0x0000 =   0 deg
 *   0x4000 =  90 deg
 *   0x8000 = 180 deg
 *   0xC000 = 270 deg (-90 deg)
 * Resolution: 360 / 65536 = 0.00549 deg/LSB (~0.0000959 rad/LSB).
 */

#define SBP_CORDIC_ITERS  14
#define SBP_CORDIC_K_Q14  9949  /* round(16384 * 0.607252935) */

/* atan(2^-i) in uint16_t SBP angle units (65536 = 2*pi), 14 * 2 = 28 bytes Flash */
static const uint16_t sbp_atan_lut[SBP_CORDIC_ITERS] SBP_PROGMEM = {
    8192u, 4836u, 2555u, 1297u, 651u, 326u, 163u,
    81u,   41u,   20u,   10u,   5u,   3u,   1u
};

/* Compute (cos(theta), sin(theta)) in Q14 (1.0 = 16384) with zero float/libm */
static inline void sbp16_cos_sin(uint16_t theta, int16_t *out_cos, int16_t *out_sin) {
    /* Reduce to [-pi/2, pi/2] using SBP top two quadrant bits */
    int32_t x, y, z;
    uint8_t quad = (uint8_t)(theta >> 14); /* 0,1,2,3 */
    if (quad == 0u || quad == 3u) {
        x = SBP_CORDIC_K_Q14;
        y = 0;
        z = (int32_t)(int16_t)theta;
    } else {
        x = -SBP_CORDIC_K_Q14;
        y = 0;
        z = (int32_t)(int16_t)(uint16_t)(theta - SBP16_HALF);
    }

    for (uint8_t i = 0; i < SBP_CORDIC_ITERS; ++i) {
        int32_t dx = y >> i;
        int32_t dy = x >> i;
        int32_t da = (int32_t)SBP_READ_U16(&sbp_atan_lut[i]);
        if (z >= 0) {
            x -= dx;
            y += dy;
            z -= da;
        } else {
            x += dx;
            y -= dy;
            z += da;
        }
    }
    *out_cos = (int16_t)x;
    *out_sin = (int16_t)y;
}

/* Compute atan2(y, x) as SBP uint16_t angle and magnitude sqrt(x^2 + y^2) */
static inline void sbp16_atan2_mag(int32_t y, int32_t x, uint16_t *out_angle, uint32_t *out_mag) {
    uint16_t z = 0u;
    int64_t xi = (int64_t)x;
    int64_t yi = (int64_t)y;

    if (xi == 0 && yi == 0) {
        if (out_angle) *out_angle = 0u;
        if (out_mag)   *out_mag   = 0u;
        return;
    }

    /* Pre-rotate to right half-plane so CORDIC converges across full 360 deg */
    if (xi < 0) {
        if (yi >= 0) {
            int64_t t = xi;
            xi = yi;
            yi = -t;
            z = SBP16_QUARTER; /* +90 deg */
        } else {
            int64_t t = xi;
            xi = -yi;
            yi = t;
            z = (uint16_t)(SBP16_HALF + SBP16_QUARTER); /* +270 deg */
        }
    }

    /* Scale up for full precision if small (pure integer shift) */
    uint8_t norm_shift = 0;
    int64_t ax = xi < 0 ? -xi : xi;
    int64_t ay = yi < 0 ? -yi : yi;
    int64_t mx = ax > ay ? ax : ay;
    while (mx > 0 && mx < 16384 && norm_shift < 14) {
        xi <<= 1;
        yi <<= 1;
        mx <<= 1;
        norm_shift++;
    }

    for (uint8_t i = 0; i < SBP_CORDIC_ITERS; ++i) {
        int64_t dx = yi >> i;
        int64_t dy = xi >> i;
        uint16_t da = SBP_READ_U16(&sbp_atan_lut[i]);
        if (yi >= 0) {
            xi += dx;
            yi -= dy;
            z = (uint16_t)(z + da);
        } else {
            xi -= dx;
            yi += dy;
            z = (uint16_t)(z - da);
        }
    }

    if (out_angle) {
        *out_angle = z;
    }
    if (out_mag) {
        /* Multiply by K = 0.607252935 (~9949 / 16384) and undo norm_shift */
        uint64_t mag = (uint64_t)(xi < 0 ? -xi : xi);
        mag = (mag * (uint64_t)SBP_CORDIC_K_Q14 + 8192u) >> 14;
        *out_mag = (uint32_t)(mag >> norm_shift);
    }
}

/* Integer square root (zero float, zero libm) */
static inline uint32_t sbp_isqrt64(uint64_t n) {
    uint64_t bit = (uint64_t)1u << 62;
    uint64_t res = 0u;
    while (bit > n) bit >>= 2;
    while (bit != 0u) {
        if (n >= res + bit) {
            n -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return (uint32_t)res;
}

typedef struct {
    int32_t x;       /* end-effector x (same units as L1, L2) */
    int32_t y;       /* end-effector y (same units as L1, L2) */
    uint16_t phi;    /* tool orientation = theta1 + theta2 (1 SBP add) */
} sbp16_fk_t;

typedef struct {
    uint16_t theta1; /* shoulder SBP angle word */
    uint16_t theta2; /* elbow SBP angle word */
    uint8_t valid;   /* 1 if reachable, 0 if clamped to workspace boundary */
} sbp16_ik_t;

/*
 * Forward Kinematics (2-link planar arm):
 *   x = L1 * cos(t1) + L2 * cos(t1 + t2)
 *   y = L1 * sin(t1) + L2 * sin(t1 + t2)
 *   phi = t1 + t2   (single uint16_t SBP add)
 */
static inline sbp16_fk_t sbp16_arm2_fk(int32_t L1, int32_t L2,
                                       uint16_t theta1, uint16_t theta2) {
    sbp16_fk_t out;
    int16_t c1, s1, c12, s12;
    uint16_t t12 = sbp16_angle_add(theta1, theta2);

    sbp16_cos_sin(theta1, &c1, &s1);
    sbp16_cos_sin(t12, &c12, &s12);

    out.x   = (int32_t)(((int64_t)L1 * c1  + (int64_t)L2 * c12) >> 14);
    out.y   = (int32_t)(((int64_t)L1 * s1  + (int64_t)L2 * s12) >> 14);
    out.phi = t12;
    return out;
}

/*
 * Inverse Kinematics (2-link planar arm, elbow_up = 0 for elbow-down, 1 for elbow-up):
 *   c2 = (x^2 + y^2 - L1^2 - L2^2) / (2 * L1 * L2)
 *   s2 = +/- sqrt(1 - c2^2)
 *   theta2 = atan2(s2, c2)
 *   theta1 = atan2(y, x) - atan2(L2 * s2, L1 + L2 * c2)
 *
 * Uses zero float, zero libm, and only 28 bytes of Flash LUT.
 */
static inline sbp16_ik_t sbp16_arm2_ik(int32_t L1, int32_t L2,
                                       int32_t x, int32_t y,
                                       uint8_t elbow_up) {
    sbp16_ik_t out;
    int64_t num = (int64_t)x * x + (int64_t)y * y
                - (int64_t)L1 * L1 - (int64_t)L2 * L2;
    int64_t den = 2LL * (int64_t)L1 * (int64_t)L2;

    if (den <= 0) {
        out.theta1 = 0u;
        out.theta2 = 0u;
        out.valid  = 0u;
        return out;
    }

    /* Scale numerator to Q14 */
    int64_t c2_q14 = (num * 16384LL) / den;
    out.valid = 1u;
    if (c2_q14 > 16384LL)  { c2_q14 = 16384LL;  out.valid = 0u; }
    if (c2_q14 < -16384LL) { c2_q14 = -16384LL; out.valid = 0u; }

    /* s2 = +/- sqrt(1 - c2^2) in Q14 */
    int64_t one_minus_c2sq = 16384LL * 16384LL - c2_q14 * c2_q14;
    int32_t s2_q14 = (one_minus_c2sq > 0) ? (int32_t)sbp_isqrt64((uint64_t)one_minus_c2sq) : 0;
    if (elbow_up) s2_q14 = -s2_q14;

    uint16_t t2 = 0u, target_ang = 0u, offset_ang = 0u;
    sbp16_atan2_mag(s2_q14, (int32_t)c2_q14, &t2, (uint32_t *)0);

    sbp16_atan2_mag(y, x, &target_ang, (uint32_t *)0);

    int32_t k1_q14 = (int32_t)(((int64_t)L1 << 14) + (int64_t)L2 * c2_q14);
    int32_t k2_q14 = (int32_t)((int64_t)L2 * s2_q14);
    sbp16_atan2_mag(k2_q14, k1_q14, &offset_ang, (uint32_t *)0);

    out.theta2 = t2;
    out.theta1 = sbp16_angle_sub(target_ang, offset_ang);
    return out;
}

/* ========================================================================= */
/* 3. VIRTUAL SINGULARITY GUARD (ZERO NaN, ZERO POLE, SEPARATED SENTINELS)   */
/* ========================================================================= */

typedef enum {
    SBP_SING_NONE       = 0u, /* strictly inside reachable workspace */
    SBP_SING_OUTER      = 1u, /* full extension boundary |d| >= L1 + L2 */
    SBP_SING_INNER      = 2u, /* inner fold boundary |d| <= |L1 - L2| */
    SBP_SING_ORIGIN     = 3u, /* shoulder/wrist pole (x, y) == (0, 0) */
    SBP_SING_DELTA_DISC = 4u  /* Delta forearm tangent / discriminant <= 0 */
} sbp16_sing_t;

typedef struct {
    uint16_t theta1;
    uint16_t theta2;
    uint8_t  valid;      /* 1 = interior, 0 = boundary/clamped */
    uint8_t  sing_zone;  /* sbp16_sing_t */
    uint16_t det_margin; /* unsigned proximity measure (0 at singularity) */
} sbp16_ik_safe_t;

/*
 * Singularity-safe 2-link IK:
 *   - Never emits NaN or Inf into the angle words (sentinels stay separated).
 *   - At exact origin (0, 0), preserves prev_t1 instead of collapsing via atan2(0,0).
 *   - At outer/inner fold (c2 >= +Q14 or c2 <= -Q14), clamps cleanly onto the
 *     virtual sign-mirror flank (theta2 = 0x0000 or 0x8000) with explicit sing_zone.
 */
static inline sbp16_ik_safe_t sbp16_arm2_ik_safe(int32_t L1, int32_t L2,
                                                 int32_t x, int32_t y,
                                                 uint8_t elbow_up,
                                                 uint16_t prev_t1) {
    sbp16_ik_safe_t out;
    out.valid = 1u;
    out.sing_zone = SBP_SING_NONE;
    out.det_margin = 0u;

    if (x == 0 && y == 0) {
        out.theta1 = prev_t1;
        out.theta2 = (L1 == L2) ? SBP16_HALF : 0u;
        out.valid = 0u;
        out.sing_zone = SBP_SING_ORIGIN;
        return out;
    }

    int64_t num = (int64_t)x * x + (int64_t)y * y
                - (int64_t)L1 * L1 - (int64_t)L2 * L2;
    int64_t den = 2LL * (int64_t)L1 * (int64_t)L2;
    if (den <= 0) {
        out.theta1 = prev_t1;
        out.theta2 = 0u;
        out.valid = 0u;
        out.sing_zone = SBP_SING_ORIGIN;
        return out;
    }

    int64_t c2_q14 = (num * 16384LL) / den;
    if (c2_q14 >= 16384LL) {
        c2_q14 = 16384LL;
        out.valid = 0u;
        out.sing_zone = SBP_SING_OUTER;
    } else if (c2_q14 <= -16384LL) {
        c2_q14 = -16384LL;
        out.valid = 0u;
        out.sing_zone = SBP_SING_INNER;
    }

    int64_t one_minus_c2sq = 16384LL * 16384LL - c2_q14 * c2_q14;
    int32_t s2_q14 = (one_minus_c2sq > 0) ? (int32_t)sbp_isqrt64((uint64_t)one_minus_c2sq) : 0;
    out.det_margin = (uint16_t)(s2_q14 > 0 ? s2_q14 : 0);
    if (elbow_up) s2_q14 = -s2_q14;

    uint16_t t2 = 0u, target_ang = 0u, offset_ang = 0u;
    sbp16_atan2_mag(s2_q14, (int32_t)c2_q14, &t2, (uint32_t *)0);
    sbp16_atan2_mag(y, x, &target_ang, (uint32_t *)0);

    int32_t k1_q14 = (int32_t)(((int64_t)L1 << 14) + (int64_t)L2 * c2_q14);
    int32_t k2_q14 = (int32_t)((int64_t)L2 * s2_q14);
    sbp16_atan2_mag(k2_q14, k1_q14, &offset_ang, (uint32_t *)0);

    out.theta2 = t2;
    out.theta1 = sbp16_angle_sub(target_ang, offset_ang);
    return out;
}

/* ========================================================================= */
/* 4. DUAL-ARM SCARA (COOPERATIVE LEFT/RIGHT BASES, 0 FLOAT, 0 LIBM)         */
/* ========================================================================= */

typedef struct {
    int32_t lx, ly; /* left end-effector */
    int32_t rx, ry; /* right end-effector */
    uint16_t lphi;  /* left tool orientation  = lt1 + lt2 */
    uint16_t rphi;  /* right tool orientation = rt1 + rt2 */
} sbp16_scara_dual_fk_t;

typedef struct {
    sbp16_ik_safe_t left;
    sbp16_ik_safe_t right;
    uint8_t both_valid;
} sbp16_scara_dual_ik_t;

/*
 * Dual-arm SCARA bases at (-base_half_sep, 0) and (+base_half_sep, 0).
 * Both arms share link lengths L1, L2; opposite elbow defaults give symmetric
 * collision-free postures in the central workspace.
 */
static inline sbp16_scara_dual_fk_t sbp16_scara_dual_fk(
    int32_t base_half_sep, int32_t L1, int32_t L2,
    uint16_t lt1, uint16_t lt2,
    uint16_t rt1, uint16_t rt2)
{
    sbp16_scara_dual_fk_t out;
    sbp16_fk_t lf = sbp16_arm2_fk(L1, L2, lt1, lt2);
    sbp16_fk_t rf = sbp16_arm2_fk(L1, L2, rt1, rt2);
    out.lx = lf.x - base_half_sep;
    out.ly = lf.y;
    out.lphi = lf.phi;
    out.rx = rf.x + base_half_sep;
    out.ry = rf.y;
    out.rphi = rf.phi;
    return out;
}

static inline sbp16_scara_dual_ik_t sbp16_scara_dual_ik(
    int32_t base_half_sep, int32_t L1, int32_t L2,
    int32_t lx, int32_t ly, uint8_t l_elbow_up, uint16_t prev_lt1,
    int32_t rx, int32_t ry, uint8_t r_elbow_up, uint16_t prev_rt1)
{
    sbp16_scara_dual_ik_t out;
    out.left  = sbp16_arm2_ik_safe(L1, L2, lx + base_half_sep, ly, l_elbow_up, prev_lt1);
    out.right = sbp16_arm2_ik_safe(L1, L2, rx - base_half_sep, ry, r_elbow_up, prev_rt1);
    out.both_valid = (uint8_t)(out.left.valid & out.right.valid);
    return out;
}

/* ========================================================================= */
/* 5. 3-DOF PARALLEL DELTA ROBOT (0 FLOAT, 0 LIBM, EXACT 120-DEG CONSTANTS)  */
/* ========================================================================= */
/*
 * Geometry (all lengths in integer mm, e.g. f=120, e=40, rf=110, re=240):
 *   f  = base plate apothem (distance from origin to each shoulder pivot)
 *   e  = moving platform apothem
 *   rf = upper arm length
 *   re = forearm (parallelogram rod) length
 *   z  < 0 below the base plate.
 *
 * Angles are unsigned uint16_t SBP angle words:
 *   0x0000 =   0 deg (horizontal outward)
 *   0x4000 = +90 deg (pointing straight down along -z)
 */

#define SBP_COS120_Q14  (-8192)  /* exact -1/2 */
#define SBP_SIN120_Q14  (14189)  /* round(16384 * sqrt(3)/2) */

typedef struct {
    uint16_t theta[3]; /* 3 upper-arm SBP-16 angles */
    uint8_t  valid;    /* 1 if all 3 arms reachable */
    uint8_t  sing_zone;/* SBP_SING_NONE or SBP_SING_DELTA_DISC */
} sbp16_delta_ik_t;

typedef struct {
    int32_t x, y, z;   /* moving platform center (integer mm) */
    uint8_t valid;     /* 1 if 3-sphere intersection real */
    uint8_t sing_zone; /* SBP_SING_NONE or SBP_SING_DELTA_DISC */
} sbp16_delta_fk_t;

/* Rotate (x, y) in Q14 by +120 deg or -120 deg (zero trig calls) */
static inline void sbp16_rot120(int32_t x, int32_t y, int8_t dir, int32_t *ox, int32_t *oy) {
    int32_t s = (dir >= 0) ? SBP_SIN120_Q14 : -SBP_SIN120_Q14;
    *ox = (int32_t)(((int64_t)x * SBP_COS120_Q14 - (int64_t)y * s) >> 14);
    *oy = (int32_t)(((int64_t)x * s + (int64_t)y * SBP_COS120_Q14) >> 14);
}

/* Single Delta arm IK in local y-z plane (x=0 arm). Pure Q8/int64, zero float. */
static inline uint8_t sbp16_delta_ik_yz(
    int32_t f, int32_t e, int32_t rf, int32_t re,
    int32_t x0, int32_t y0, int32_t z0,
    uint16_t *out_theta)
{
    if (z0 == 0) {
        *out_theta = 0u;
        return 0u;
    }
    int64_t y1 = (int64_t)y0 - (int64_t)e;
    int64_t k = ((int64_t)x0 * x0 + y1 * y1 + (int64_t)z0 * z0
               + (int64_t)rf * rf - (int64_t)re * re - (int64_t)f * f) / 2;

    /* zj = a + b * yj in Q8 (scale = 256) to prevent int64 overflow */
    int64_t a = (k * 256) / (int64_t)z0;
    int64_t b = (-(y1 + (int64_t)f) * 256) / (int64_t)z0;

    /* Quadratic in yj (scaled by 256^2): A*yj^2 + 2*Bh*yj + C = 0 */
    int64_t A  = 256LL * 256LL + b * b;
    int64_t Bh = (int64_t)f * 256LL * 256LL + a * b;
    int64_t C  = ((int64_t)f * f - (int64_t)rf * rf) * 256LL * 256LL + a * a;

    /* Discriminant / 4 = Bh^2 - A*C */
    int64_t d = Bh * Bh - A * C;
    uint8_t ok = 1u;
    int64_t sd = 0;
    if (d <= 0) {
        /* Singularity-safe tangent clamp: no NaN, explicit valid=0 */
        ok = 0u;
        sd = 0;
    } else {
        sd = (int64_t)sbp_isqrt64((uint64_t)d);
    }

    /* Outer elbow choice: yj <= -f */
    int64_t yj_q8 = ((-Bh - sd) * 256LL) / A;
    int64_t zj_q8 = a + (b * yj_q8) / 256LL;

    /* theta = atan2(-zj, -(yj + f)) */
    int32_t dy = (int32_t)(-zj_q8);
    int32_t dx = (int32_t)(-(yj_q8 + (int64_t)f * 256LL));
    sbp16_atan2_mag(dy, dx, out_theta, (uint32_t *)0);
    return ok;
}

static inline sbp16_delta_ik_t sbp16_delta_ik(
    int32_t f, int32_t e, int32_t rf, int32_t re,
    int32_t x, int32_t y, int32_t z)
{
    sbp16_delta_ik_t out;
    int32_t rx, ry;
    uint8_t ok0, ok1, ok2;

    ok0 = sbp16_delta_ik_yz(f, e, rf, re, x, y, z, &out.theta[0]);

    sbp16_rot120(x, y, 1, &rx, &ry);
    ok1 = sbp16_delta_ik_yz(f, e, rf, re, rx, ry, z, &out.theta[1]);

    sbp16_rot120(x, y, -1, &rx, &ry);
    ok2 = sbp16_delta_ik_yz(f, e, rf, re, rx, ry, z, &out.theta[2]);

    out.valid = (uint8_t)(ok0 & ok1 & ok2);
    out.sing_zone = out.valid ? SBP_SING_NONE : SBP_SING_DELTA_DISC;
    return out;
}

/*
 * 3-arm Delta FK (3-sphere intersection in pure integer Q8/int64, zero float):
 * Computes platform center (x, y, z) from upper-arm SBP-16 angles theta[0..2].
 */
static inline sbp16_delta_fk_t sbp16_delta_fk(
    int32_t f, int32_t e, int32_t rf, int32_t re,
    uint16_t t0, uint16_t t1, uint16_t t2)
{
    sbp16_delta_fk_t out = { 0, 0, 0, 0u, SBP_SING_DELTA_DISC };
    int16_t c, s;
    int64_t t = (int64_t)(f - e);

    /* Virtual sphere centers (x_i, y_i, z_i) in Q8 */
    sbp16_cos_sin(t0, &c, &s);
    int64_t x1 = 0;
    int64_t y1 = -((t << 14) + (int64_t)rf * c) >> 6;
    int64_t z1 = -((int64_t)rf * s) >> 6;

    sbp16_cos_sin(t1, &c, &s);
    int64_t r2 = ((t << 14) + (int64_t)rf * c) >> 6;
    int64_t x2 = -(r2 * SBP_SIN120_Q14) >> 14;
    int64_t y2 = (r2 * (-SBP_COS120_Q14)) >> 14;
    int64_t z2 = -((int64_t)rf * s) >> 6;

    sbp16_cos_sin(t2, &c, &s);
    int64_t r3 = ((t << 14) + (int64_t)rf * c) >> 6;
    int64_t x3 = (r3 * SBP_SIN120_Q14) >> 14;
    int64_t y3 = (r3 * (-SBP_COS120_Q14)) >> 14;
    int64_t z3 = -((int64_t)rf * s) >> 6;

    int64_t dnm = x2 * (y3 - y1) - x3 * (y2 - y1);
    if (dnm == 0) return out;

    /* w_i = (x_i^2 + y_i^2 + z_i^2) in Q8 (since x_i, y_i, z_i are Q8) */
    int64_t w1 = (x1 * x1 + y1 * y1 + z1 * z1) >> 8;
    int64_t w2 = (x2 * x2 + y2 * y2 + z2 * z2) >> 8;
    int64_t w3 = (x3 * x3 + y3 * y3 + z3 * z3) >> 8;

    /* Cramer's rule:
       x2*x + (y2-y1)*y = (w2-w1)/2 - (z2-z1)*z
       x3*x + (y3-y1)*y = (w3-w1)/2 - (z3-z1)*z
       => x = (a1*z + b1) / dnm,  y = (a2*z + b2) / dnm */
    int64_t a1 = -((z2 - z1) * (y3 - y1) - (z3 - z1) * (y2 - y1));
    int64_t b1 =  ((w2 - w1) * (y3 - y1) - (w3 - w1) * (y2 - y1)) * 128;

    int64_t a2 = -(x2 * (z3 - z1) - x3 * (z2 - z1));
    int64_t b2 =  (x2 * (w3 - w1) - x3 * (w2 - w1)) * 128;

    /* Use unit-mm scale for the final quadratic so int64 cannot overflow */
    int64_t xa = (a1 * 256) / dnm;  /* Q8 slope */
    int64_t xb = b1 / dnm;          /* Q8 intercept */
    int64_t ya = (a2 * 256) / dnm;
    int64_t yb = b2 / dnm;

    int64_t p1 = xb - x1;
    int64_t p2 = yb - y1;
    int64_t Qa = 256LL * 256LL + xa * xa + ya * ya;
    int64_t Qb = xa * p1 + ya * p2 - z1 * 256LL;
    int64_t Qc = (p1 * p1 + p2 * p2 + z1 * z1) - ((int64_t)re * re << 16);

    /* Shrink Qa, Qb, Qc right if needed for 64-bit discriminant safety */
    while (Qb > 2000000000LL || Qb < -2000000000LL ||
           Qa > 2000000000LL || Qc > 2000000000LL || Qc < -2000000000LL) {
        Qa >>= 2;
        Qb >>= 2;
        Qc >>= 2;
    }

    int64_t disc = Qb * Qb - Qa * Qc;
    if (disc < 0 || Qa == 0) {
        out.valid = 0u;
        out.sing_zone = SBP_SING_DELTA_DISC;
        return out;
    }

    int64_t sdisc = (int64_t)sbp_isqrt64((uint64_t)disc);
    int64_t z_q8 = ((-Qb - sdisc) * 256LL) / Qa;
    int64_t x_q8 = (xa * z_q8) / 256LL + xb;
    int64_t y_q8 = (ya * z_q8) / 256LL + yb;

    out.x = (int32_t)((x_q8 + (x_q8 >= 0 ? 128 : -128)) / 256);
    out.y = (int32_t)((y_q8 + (y_q8 >= 0 ? 128 : -128)) / 256);
    out.z = (int32_t)((z_q8 + (z_q8 >= 0 ? 128 : -128)) / 256);
    out.valid = 1u;
    out.sing_zone = SBP_SING_NONE;
    return out;
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_KINEMATICS_H */
