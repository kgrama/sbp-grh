/*
 * sim_cylinders.h — Two-Reading SBP & Polar Mirror Cylinder SDK (C11).
 * Matches Coq/Rocq-extracted hardware_specs/sim_cylinders.ml verbatim:
 *   - P00A_WordStructure (msb, one)
 *   - P00F_TwoReadings   (sadd, ssub, madd, msub, vadd, mirror gap)
 *   - P00E_NumberLineOps (line_reflect)
 *   - P00J_PolarMirrorCylinder (Ft, Qt, cyl_rot90, cyl_not_conj/neg/rad)
 *
 * Pure integer (zero float, zero double, zero libm, zero hardcoded bit widths).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_SCIENCE_SIM_CYLINDERS_H
#define SBP_SCIENCE_SIM_CYLINDERS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline int32_t sc_emod(int32_t a, int32_t n) {
    if (n <= 0) return 0;
    int32_t r = a % n;
    return (r < 0) ? (r + n) : r;
}

static inline int32_t sc_msb(int32_t idx_bits, int32_t lin_bits) {
    return (int32_t)(1u << (idx_bits + lin_bits - 1));
}
static inline int32_t sc_one(int32_t idx_bits, int32_t lin_bits) {
    int32_t m = sc_msb(idx_bits, lin_bits);
    return m + (1 << (idx_bits + lin_bits - 2));
}
static inline int32_t sc_ft(int32_t wt) { return (int32_t)(1u << wt); }
static inline int32_t sc_qt(int32_t wt) { return (int32_t)(1u << (wt - 2)); }
static inline int32_t sc_fr(int32_t wr) { return (int32_t)(1u << wr); }

/* P00F_TwoReadings: SAME word, linear mirror (msb) vs geometric mirror (one) */
static inline int32_t sc_lin_add(int32_t I, int32_t L, int32_t a, int32_t b) { return a + b - sc_msb(I, L); }
static inline int32_t sc_lin_sub(int32_t I, int32_t L, int32_t a, int32_t b) { return a - b + sc_msb(I, L); }
static inline int32_t sc_lin_neg(int32_t I, int32_t L, int32_t a)            { return 2 * sc_msb(I, L) - a; }
static inline int32_t sc_geo_mul(int32_t I, int32_t L, int32_t a, int32_t b) { return a + b - sc_one(I, L); }
static inline int32_t sc_geo_div(int32_t I, int32_t L, int32_t a, int32_t b) { return a - b + sc_one(I, L); }
static inline int32_t sc_geo_rec(int32_t I, int32_t L, int32_t a)            { return 2 * sc_one(I, L) - a; }
static inline int32_t sc_vadd(int32_t I, int32_t L, int32_t a, int32_t b_eff, int32_t cin) {
    return a + b_eff - sc_msb(I, L) + cin;
}
static inline int32_t sc_mirror_gap(int32_t I, int32_t L) { return sc_one(I, L) - sc_msb(I, L); }

/* P00J_PolarMirrorCylinder: (rho, theta) on L_rho x S^1_theta */
typedef struct { int32_t rho; int32_t theta; } sc_pt_t;

static inline sc_pt_t sc_polar_turn(int32_t Wt, int32_t dtheta, sc_pt_t p) {
    sc_pt_t out = { p.rho, sc_emod(p.theta + dtheta, sc_ft(Wt)) };
    return out;
}
static inline sc_pt_t sc_polar_rot90(int32_t Wt, sc_pt_t p) { return sc_polar_turn(Wt, sc_qt(Wt), p); }
static inline sc_pt_t sc_polar_conj(int32_t Wt, sc_pt_t p) {
    sc_pt_t out = { p.rho, (sc_ft(Wt) - 1) - p.theta };
    return out;
}
static inline sc_pt_t sc_polar_neg(int32_t Wt, sc_pt_t p) {
    sc_pt_t out = { p.rho, p.theta ^ (1 << (Wt - 1)) };
    return out;
}
static inline sc_pt_t sc_polar_rad(int32_t Wr, sc_pt_t p) {
    sc_pt_t out = { (sc_fr(Wr) - 1) - p.rho, p.theta };
    return out;
}

/* 10 Simulation Cylinders */
typedef struct { int32_t rho, temp; sc_pt_t b, v; int32_t beta; } sc_protostar_cyl_t;
typedef struct { int32_t r, z; sc_pt_t b, iota; int32_t beta; } sc_fusion_cyl_t;
typedef struct { int32_t a, b, c, beta; } sc_kinetics_cyl_t;
typedef struct { int32_t u, v, beta; } sc_grayscott_cyl_t;
typedef struct { sc_pt_t psi; int32_t pot; } sc_quantum_cyl_t;
typedef struct { int32_t x, y, z; sc_pt_t vxy; int32_t vz, pe, beta; } sc_md_cyl_t;
typedef struct { int32_t ph, ka, v, beta; } sc_eq_cyl_t;
typedef struct { int32_t dist, beta; sc_pt_t phi, psi, omega; } sc_af2_cyl_t;
typedef struct { sc_pt_t vel; int32_t p, d, beta; } sc_fluid_cyl_t;
typedef struct { int32_t r, z; sc_pt_t orb, spin; int32_t beta; } sc_kerr_cyl_t;

static inline sc_protostar_cyl_t sc_pm_step(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dt, int32_t db, int32_t dv, sc_protostar_cyl_t c) {
    sc_protostar_cyl_t o = { sc_lin_add(I,L,c.rho,dr), sc_lin_add(I,L,c.temp,dt), sc_polar_turn(Wt,db,c.b), sc_polar_turn(Wt,dv,c.v), c.beta };
    return o;
}
static inline sc_fusion_cyl_t sc_fl_step(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dz, int32_t dth, sc_fusion_cyl_t c) {
    sc_fusion_cyl_t o = { sc_lin_add(I,L,c.r,dr), sc_lin_add(I,L,c.z,dz), sc_polar_turn(Wt,dth,c.b), sc_polar_turn(Wt,dth,c.iota), c.beta };
    return o;
}
static inline sc_kinetics_cyl_t sc_kn_step(int32_t I, int32_t L, int32_t r1, int32_t r2, int32_t r3, sc_kinetics_cyl_t c) {
    sc_kinetics_cyl_t o = { sc_lin_add(I,L,c.a,sc_lin_sub(I,L,r3,r1)), sc_lin_add(I,L,c.b,sc_lin_sub(I,L,sc_lin_sub(I,L,r1,r2),r3)), sc_lin_add(I,L,c.c,r2), c.beta };
    return o;
}
static inline sc_grayscott_cyl_t sc_gs_step(int32_t I, int32_t L, int32_t du, int32_t dv, sc_grayscott_cyl_t c) {
    sc_grayscott_cyl_t o = { sc_lin_add(I,L,c.u,du), sc_lin_add(I,L,c.v,dv), c.beta };
    return o;
}
static inline int32_t sc_gs_react_uvv(int32_t I, int32_t L, sc_grayscott_cyl_t c) {
    return sc_geo_mul(I, L, c.u, sc_geo_mul(I, L, c.v, c.v));
}
static inline sc_quantum_cyl_t sc_qm_phase_step(int32_t Wt, int32_t dphase, sc_quantum_cyl_t c) {
    sc_quantum_cyl_t o = { sc_polar_turn(Wt, dphase, c.psi), c.pot };
    return o;
}
static inline sc_md_cyl_t sc_md_step(int32_t I, int32_t L, int32_t Wt, int32_t dx, int32_t dy, int32_t dz, int32_t dth, int32_t dvz, int32_t dpe, sc_md_cyl_t c) {
    sc_md_cyl_t o = { sc_lin_add(I,L,c.x,dx), sc_lin_add(I,L,c.y,dy), sc_lin_add(I,L,c.z,dz), sc_polar_turn(Wt,dth,c.vxy), sc_lin_add(I,L,c.vz,dvz), sc_lin_add(I,L,c.pe,dpe), c.beta };
    return o;
}
static inline sc_eq_cyl_t sc_eq_mm_step(int32_t I, int32_t L, int32_t vmax, int32_t s, int32_t km, sc_eq_cyl_t c) {
    int32_t den = sc_lin_add(I, L, km, s);
    int32_t num = sc_geo_mul(I, L, vmax, s);
    sc_eq_cyl_t o = { c.ph, c.ka, sc_geo_div(I, L, num, den), c.beta };
    return o;
}
static inline sc_af2_cyl_t sc_af2_rotate(int32_t Wt, int32_t dphi, int32_t dpsi, int32_t dom, sc_af2_cyl_t c) {
    sc_af2_cyl_t o = { c.dist, c.beta, sc_polar_turn(Wt,dphi,c.phi), sc_polar_turn(Wt,dpsi,c.psi), sc_polar_turn(Wt,dom,c.omega) };
    return o;
}
static inline sc_fluid_cyl_t sc_ff_step(int32_t I, int32_t L, int32_t Wt, int32_t swirl, int32_t dp, int32_t dd, sc_fluid_cyl_t c) {
    sc_fluid_cyl_t o = { sc_polar_turn(Wt,swirl,c.vel), sc_lin_add(I,L,c.p,dp), sc_lin_add(I,L,c.d,dd), c.beta };
    return o;
}
static inline sc_kerr_cyl_t sc_kb_step(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dz, int32_t dth, int32_t fd, sc_kerr_cyl_t c) {
    sc_kerr_cyl_t o = { sc_lin_add(I,L,c.r,dr), sc_lin_add(I,L,c.z,dz), sc_polar_turn(Wt,dth+fd,c.orb), c.spin, c.beta };
    return o;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_SCIENCE_SIM_CYLINDERS_H */
