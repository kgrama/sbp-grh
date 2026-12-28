/*
 * sim_cylinders_wasm.c — Pure-integer freestanding WASM implementation of all 10
 * P00E_NumberLineOps SBP Cylinders extracted from engine/P00Z_SimCylinders.v and
 * engine/P00Y_AlphaFoldCylinder.v (hardware_specs/sim_cylinders.ml).
 *
 * ZERO float, ZERO double, ZERO libm, ZERO sbp_ieee.c, ZERO stdlib, ZERO Q-shifts.
 * Every operation uses the exact parameterized mirror M and angular modulus N:
 *   line_add M p q     = p + q - M
 *   line_sub M p q     = p - q + M
 *   ang_turn N d th    = (th + d) mod N   (Euclidean modulo in [0, N))
 *   nl_rebase M b p B  = (line_add M p (M + b), B - b)
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#include <stdint.h>

#ifdef __wasm__
#define SC_EXPORT(name) __attribute__((export_name(name)))
#else
#define SC_EXPORT(name)
#endif

static inline int32_t sc_emod(int32_t a, int32_t n) {
    if (n <= 0) return 0;
    int32_t r = a % n;
    return (r < 0) ? (r + n) : r;
}

static inline int32_t line_add(int32_t M, int32_t p, int32_t q) { return p + q - M; }
static inline int32_t line_sub(int32_t M, int32_t p, int32_t q) { return p - q + M; }
static inline int32_t ang_turn(int32_t N, int32_t d, int32_t th) { return sc_emod(th + d, N); }
static inline int32_t geo_halve_k(int32_t M, int32_t a, int32_t k)  { return M + ((a - M) >> k); }
static inline int32_t geo_square_k(int32_t M, int32_t a, int32_t k) { return M + ((a - M) << k); }
static inline int32_t sadd_hs(int32_t M, int32_t a, int32_t b, int32_t k) {
    return geo_square_k(M, line_add(M, geo_halve_k(M, a, k), geo_halve_k(M, b, k)), k);
}

/* Per-simulation halve-and-square shift counts k (4^k second-order reduction) */
static const int32_t SC_SIM_K[10] = {
    4, /* 1. Protostar MHD   (256x)  */
    3, /* 2. Fusion W7-X     (64x)   */
    6, /* 3. Stiff Kinetics  (4096x) */
    3, /* 4. Gray-Scott      (64x)   */
    2, /* 5. Quantum Wave    (16x)   */
    4, /* 6. Bouncing Atoms  (256x)  */
    5, /* 7. Acid & Enzymes  (1024x) */
    3, /* 8. AlphaFold       (64x)   */
    4, /* 9. Fluid Flow      (256x)  */
    4  /* 10. Kerr 9-Body    (256x)  */
};

/* Exported core primitives (matches hardware_specs/sim_cylinders.ml) */
SC_EXPORT("sc_line_add") int32_t sc_line_add(int32_t M, int32_t p, int32_t q) { return line_add(M, p, q); }
SC_EXPORT("sc_line_sub") int32_t sc_line_sub(int32_t M, int32_t p, int32_t q) { return line_sub(M, p, q); }
SC_EXPORT("sc_ang_turn") int32_t sc_ang_turn(int32_t N, int32_t d, int32_t th) { return ang_turn(N, d, th); }
SC_EXPORT("sc_sadd_hs")  int32_t sc_sadd_hs(int32_t M, int32_t a, int32_t b, int32_t k) { return sadd_hs(M, a, b, k); }
SC_EXPORT("sc_sim_k")    int32_t sc_sim_k(int32_t sim_id) {
    return (sim_id >= 1 && sim_id <= 10) ? SC_SIM_K[sim_id - 1] : 0;
}

/* Shared output buffer for all 10 cylinder states (zero heap, zero float) */
static int32_t g_out[8];
SC_EXPORT("sc_ptr_out") int32_t *sc_ptr_out(void) { return g_out; }

/* 1. ProtostarCyl step */
SC_EXPORT("sc_pm_step") void sc_pm_step(
    int32_t M, int32_t N,
    int32_t rho, int32_t temp, int32_t b_rho, int32_t b_th, int32_t v_th, int32_t beta,
    int32_t drho, int32_t dtemp, int32_t db_th, int32_t dv_th) {
    g_out[0] = line_add(M, rho, drho);
    g_out[1] = line_add(M, temp, dtemp);
    g_out[2] = b_rho;
    g_out[3] = ang_turn(N, db_th, b_th);
    g_out[4] = ang_turn(N, dv_th, v_th);
    g_out[5] = beta;
}

/* 2. FusionCyl step */
SC_EXPORT("sc_fl_step") void sc_fl_step(
    int32_t M, int32_t N,
    int32_t r, int32_t z, int32_t b_rho, int32_t b_th, int32_t iota, int32_t beta,
    int32_t dr, int32_t dz, int32_t dtheta) {
    g_out[0] = line_add(M, r, dr);
    g_out[1] = line_add(M, z, dz);
    g_out[2] = b_rho;
    g_out[3] = ang_turn(N, dtheta, b_th);
    g_out[4] = ang_turn(N, dtheta, iota);
    g_out[5] = beta;
}

/* 3. KineticsCyl step (exact line mass conservation) */
SC_EXPORT("sc_kn_step") void sc_kn_step(
    int32_t M, int32_t a, int32_t b, int32_t c, int32_t beta,
    int32_t r1, int32_t r2, int32_t r3) {
    g_out[0] = line_add(M, a, line_sub(M, r3, r1));
    g_out[1] = line_add(M, b, line_sub(M, line_sub(M, r1, r2), r3));
    g_out[2] = line_add(M, c, r2);
    g_out[3] = beta;
}

/* 4. GrayScottCyl step */
SC_EXPORT("sc_gs_step") void sc_gs_step(
    int32_t M, int32_t u, int32_t v, int32_t beta, int32_t du, int32_t dv) {
    g_out[0] = line_add(M, u, du);
    g_out[1] = line_add(M, v, dv);
    g_out[2] = beta;
}

/* 5. QuantumCyl unitary phase step */
SC_EXPORT("sc_qm_phase_step") void sc_qm_phase_step(
    int32_t N, int32_t rho, int32_t th, int32_t pot, int32_t dphase) {
    g_out[0] = rho;
    g_out[1] = ang_turn(N, dphase, th);
    g_out[2] = pot;
}

/* 6. MDAtomCyl step */
SC_EXPORT("sc_md_step") void sc_md_step(
    int32_t M, int32_t N,
    int32_t x, int32_t y, int32_t z, int32_t vr, int32_t vth, int32_t vz, int32_t pe, int32_t beta,
    int32_t dx, int32_t dy, int32_t dz, int32_t dtheta, int32_t dvz, int32_t dpe) {
    g_out[0] = line_add(M, x, dx);
    g_out[1] = line_add(M, y, dy);
    g_out[2] = line_add(M, z, dz);
    g_out[3] = vr;
    g_out[4] = ang_turn(N, dtheta, vth);
    g_out[5] = line_add(M, vz, dvz);
    g_out[6] = line_add(M, pe, dpe);
    g_out[7] = beta;
}

/* 7. EqCyl Michaelis-Menten geometric step */
SC_EXPORT("sc_eq_mm_step") void sc_eq_mm_step(
    int32_t M, int32_t ph, int32_t ka, int32_t beta,
    int32_t vmax, int32_t s, int32_t den) {
    g_out[0] = ph;
    g_out[1] = ka;
    g_out[2] = line_sub(M, line_add(M, vmax, s), den);
    g_out[3] = beta;
}

/* 8. AlphaFoldLineCyl rotate & rebase */
SC_EXPORT("sc_af_rotate") void sc_af_rotate(
    int32_t N, int32_t dist, int32_t beta, int32_t phi, int32_t psi, int32_t om,
    int32_t dphi, int32_t dpsi, int32_t dom) {
    g_out[0] = dist;
    g_out[1] = beta;
    g_out[2] = ang_turn(N, dphi, phi);
    g_out[3] = ang_turn(N, dpsi, psi);
    g_out[4] = ang_turn(N, dom, om);
}

SC_EXPORT("sc_af_rebase") void sc_af_rebase(
    int32_t M, int32_t b, int32_t dist, int32_t beta, int32_t phi, int32_t psi, int32_t om) {
    g_out[0] = line_add(M, dist, M + b);
    g_out[1] = beta - b;
    g_out[2] = phi;
    g_out[3] = psi;
    g_out[4] = om;
}

/* 9. FluidCyl step */
SC_EXPORT("sc_ff_step") void sc_ff_step(
    int32_t M, int32_t N,
    int32_t vr, int32_t vth, int32_t p, int32_t d, int32_t beta,
    int32_t swirl, int32_t dp, int32_t dd) {
    g_out[0] = vr;
    g_out[1] = ang_turn(N, swirl, vth);
    g_out[2] = line_add(M, p, dp);
    g_out[3] = line_add(M, d, dd);
    g_out[4] = beta;
}

/* 10. KerrCyl step */
SC_EXPORT("sc_kb_step") void sc_kb_step(
    int32_t M, int32_t N,
    int32_t r, int32_t z, int32_t orb_r, int32_t orb_th, int32_t spin, int32_t beta,
    int32_t dr, int32_t dz, int32_t dtheta, int32_t frame_drag) {
    g_out[0] = line_add(M, r, dr);
    g_out[1] = line_add(M, z, dz);
    g_out[2] = orb_r;
    g_out[3] = ang_turn(N, dtheta + frame_drag, orb_th);
    g_out[4] = spin;
    g_out[5] = beta;
}
