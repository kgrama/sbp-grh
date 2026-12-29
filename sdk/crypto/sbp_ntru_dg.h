/*
 * sbp_ntru_dg.h — Pure-integer C translation of hardware_specs/p07_ntru_dg.ml
 * Extracted directly from Rocq 9.1.1 module engine/P07E_NTRUDiscreteGaussian.v.
 *
 * ZERO float, ZERO double, ZERO exp(), ZERO libm.
 *
 * License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
 * Copyright (c) 2026 kgrama. No patent license is granted.
 */
#ifndef SBP_NTRU_DG_H
#define SBP_NTRU_DG_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline int64_t sbp_mod_pos(int64_t x, int64_t q) {
    int64_t r = x % q;
    return (r < 0) ? (r + q) : r;
}

/* Extracted from P07E_NTRUDiscreteGaussian.ntru_det */
static inline int64_t sbp_ntru_det(int64_t f, int64_t g, int64_t F, int64_t G) {
    return g * (-F) - (-f) * G;
}

/* Extracted from P07E_NTRUDiscreteGaussian.ntru_v1 / ntru_v2 */
static inline int64_t sbp_ntru_v1(int64_t g, int64_t G, int64_t k0, int64_t k1) {
    return k0 * g + k1 * G;
}

static inline int64_t sbp_ntru_v2(int64_t f, int64_t F, int64_t k0, int64_t k1) {
    return -(k0 * f + k1 * F);
}

/* Extracted from P07E_NTRUDiscreteGaussian.ntru_s1 / ntru_s2 */
static inline int64_t sbp_ntru_s1(int64_t g, int64_t G, int64_t c, int64_t k0, int64_t k1) {
    return c - sbp_ntru_v1(g, G, k0, k1);
}

static inline int64_t sbp_ntru_s2(int64_t f, int64_t F, int64_t k0, int64_t k1) {
    return -sbp_ntru_v2(f, F, k0, k1);
}

/* Extracted from P07E_NTRUDiscreteGaussian.ntru_norm_sq */
static inline int64_t sbp_ntru_norm_sq(int64_t s1, int64_t s2) {
    return s1 * s1 + s2 * s2;
}

/* Exact Falcon verification predicate: (s1*f + s2*g) mod q == (c*f) mod q && norm^2 <= beta^2 */
static inline int sbp_ntru_verifies(int64_t q, int64_t f, int64_t g,
                                    int64_t beta_sq, int64_t c,
                                    int64_t s1, int64_t s2) {
    int64_t lhs = sbp_mod_pos(s1 * f + s2 * g, q);
    int64_t rhs = sbp_mod_pos(c * f, q);
    return (lhs == rhs && sbp_ntru_norm_sq(s1, s2) <= beta_sq) ? 1 : 0;
}

/* Extracted from P07E_NTRUDiscreteGaussian.dg_log_w / dg_log_w2 */
static inline int64_t sbp_dg_log_w(int64_t x, int64_t c) {
    int64_t d = x - c;
    return -(d * d);
}

static inline int64_t sbp_dg_log_w2(int64_t x, int64_t y, int64_t cx, int64_t cy) {
    return sbp_dg_log_w(x, cx) + sbp_dg_log_w(y, cy);
}

#ifdef __cplusplus
}
#endif

#endif /* SBP_NTRU_DG_H */
