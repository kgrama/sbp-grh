/*
 * sbp_two_readings.h — Core P00F_TwoReadings & P00J_PolarMirrorCylinder API (C11).
 * Same word, two mirrors:
 *   - Linear/offset reading around sign mirror mp = msb(I, L)  (sadd, ssub, lin_neg)
 *   - Geometric/log reading around unit mirror one(I, L)       (madd, msub, geo_rec)
 *   - Exact mirror gap theorem: sadd(a, b) - madd(a, b) == one(I, L) - msb(I, L)
 *   - Polar cylinder symmetries on L_rho(Wr) x S^1_theta(Wt)
 *
 * Pure integer (zero float, zero double, zero libm, zero hardcoded bit widths).
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 */
#ifndef SBP_TWO_READINGS_H
#define SBP_TWO_READINGS_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline int32_t sbp_tr_emod(int32_t a, int32_t n) {
    if (n <= 0) return 0;
    int32_t r = a % n;
    return (r < 0) ? (r + n) : r;
}

static inline int32_t sbp_tr_msb(int32_t I, int32_t L) { return (int32_t)(1u << (I + L - 1)); }
static inline int32_t sbp_tr_one(int32_t I, int32_t L) { return sbp_tr_msb(I, L) + (1 << (I + L - 2)); }
static inline int32_t sbp_tr_mirror_gap(int32_t I, int32_t L) { return sbp_tr_one(I, L) - sbp_tr_msb(I, L); }

/* P00F_TwoReadings */
static inline int32_t sbp_tr_sadd(int32_t I, int32_t L, int32_t a, int32_t b) { return a + b - sbp_tr_msb(I, L); }
static inline int32_t sbp_tr_ssub(int32_t I, int32_t L, int32_t a, int32_t b) { return a - b + sbp_tr_msb(I, L); }
static inline int32_t sbp_tr_lin_neg(int32_t I, int32_t L, int32_t a)         { return 2 * sbp_tr_msb(I, L) - a; }
static inline int32_t sbp_tr_madd(int32_t I, int32_t L, int32_t a, int32_t b) { return a + b - sbp_tr_one(I, L); }
static inline int32_t sbp_tr_msub(int32_t I, int32_t L, int32_t a, int32_t b) { return a - b + sbp_tr_one(I, L); }
static inline int32_t sbp_tr_geo_rec(int32_t I, int32_t L, int32_t a)         { return 2 * sbp_tr_one(I, L) - a; }
static inline int32_t sbp_tr_vadd(int32_t I, int32_t L, int32_t a, int32_t b_eff, int32_t cin) {
    return a + b_eff - sbp_tr_msb(I, L) + cin;
}

/* Halve (sqrt) & square in log space: cuts second-order cross-term u*v by 4^k */
static inline int32_t sbp_tr_geo_halve_k(int32_t I, int32_t L, int32_t a, int32_t k) {
    int32_t one = sbp_tr_one(I, L);
    return one + ((a - one) >> k);
}
static inline int32_t sbp_tr_geo_square_k(int32_t I, int32_t L, int32_t a, int32_t k) {
    int32_t one = sbp_tr_one(I, L);
    return one + ((a - one) << k);
}
static inline int32_t sbp_tr_sadd_hs(int32_t I, int32_t L, int32_t a, int32_t b, int32_t k) {
    int32_t ah = sbp_tr_geo_halve_k(I, L, a, k);
    int32_t bh = sbp_tr_geo_halve_k(I, L, b, k);
    return sbp_tr_geo_square_k(I, L, sbp_tr_madd(I, L, ah, bh), k);
}

/* P00J_PolarMirrorCylinder */
typedef struct { int32_t rho; int32_t theta; } sbp_tr_pt_t;
static inline int32_t sbp_tr_ft(int32_t Wt) { return (int32_t)(1u << Wt); }
static inline int32_t sbp_tr_qt(int32_t Wt) { return (int32_t)(1u << (Wt - 2)); }
static inline int32_t sbp_tr_fr(int32_t Wr) { return (int32_t)(1u << Wr); }

static inline sbp_tr_pt_t sbp_tr_polar_turn(int32_t Wt, int32_t dth, sbp_tr_pt_t p) {
    sbp_tr_pt_t o = { p.rho, sbp_tr_emod(p.theta + dth, sbp_tr_ft(Wt)) };
    return o;
}
static inline sbp_tr_pt_t sbp_tr_polar_rot90(int32_t Wt, sbp_tr_pt_t p) { return sbp_tr_polar_turn(Wt, sbp_tr_qt(Wt), p); }
static inline sbp_tr_pt_t sbp_tr_polar_conj(int32_t Wt, sbp_tr_pt_t p) {
    sbp_tr_pt_t o = { p.rho, (sbp_tr_ft(Wt) - 1) - p.theta };
    return o;
}
static inline sbp_tr_pt_t sbp_tr_polar_neg(int32_t Wt, sbp_tr_pt_t p) {
    sbp_tr_pt_t o = { p.rho, p.theta ^ (1 << (Wt - 1)) };
    return o;
}
static inline sbp_tr_pt_t sbp_tr_polar_rad(int32_t Wr, sbp_tr_pt_t p) {
    sbp_tr_pt_t o = { (sbp_tr_fr(Wr) - 1) - p.rho, p.theta };
    return o;
}

#ifdef __cplusplus
}
#endif
#endif /* SBP_TWO_READINGS_H */
