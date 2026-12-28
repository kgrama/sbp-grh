// sbp_two_readings.hpp — C++17 wrapper over core P00F_TwoReadings & P00J_PolarMirrorCylinder API.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
#ifndef SBP_TWO_READINGS_HPP
#define SBP_TWO_READINGS_HPP

#include "sbp_two_readings.h"

namespace sbp::two_readings {

inline int32_t msb(int32_t I, int32_t L)                       { return sbp_tr_msb(I, L); }
inline int32_t one(int32_t I, int32_t L)                       { return sbp_tr_one(I, L); }
inline int32_t mirrorGap(int32_t I, int32_t L)                 { return sbp_tr_mirror_gap(I, L); }
inline int32_t sadd(int32_t I, int32_t L, int32_t a, int32_t b){ return sbp_tr_sadd(I, L, a, b); }
inline int32_t ssub(int32_t I, int32_t L, int32_t a, int32_t b){ return sbp_tr_ssub(I, L, a, b); }
inline int32_t linNeg(int32_t I, int32_t L, int32_t a)         { return sbp_tr_lin_neg(I, L, a); }
inline int32_t madd(int32_t I, int32_t L, int32_t a, int32_t b){ return sbp_tr_madd(I, L, a, b); }
inline int32_t msub(int32_t I, int32_t L, int32_t a, int32_t b){ return sbp_tr_msub(I, L, a, b); }
inline int32_t geoRec(int32_t I, int32_t L, int32_t a)         { return sbp_tr_geo_rec(I, L, a); }
inline int32_t vadd(int32_t I, int32_t L, int32_t a, int32_t b, int32_t cin) { return sbp_tr_vadd(I, L, a, b, cin); }
inline int32_t geoHalveK(int32_t I, int32_t L, int32_t a, int32_t k)       { return sbp_tr_geo_halve_k(I, L, a, k); }
inline int32_t geoSquareK(int32_t I, int32_t L, int32_t a, int32_t k)      { return sbp_tr_geo_square_k(I, L, a, k); }
inline int32_t saddHS(int32_t I, int32_t L, int32_t a, int32_t b, int32_t k) { return sbp_tr_sadd_hs(I, L, a, b, k); }

using Pt = sbp_tr_pt_t;
inline Pt polarTurn(int32_t Wt, int32_t d, Pt p) { return sbp_tr_polar_turn(Wt, d, p); }
inline Pt polarRot90(int32_t Wt, Pt p)           { return sbp_tr_polar_rot90(Wt, p); }
inline Pt polarConj(int32_t Wt, Pt p)            { return sbp_tr_polar_conj(Wt, p); }
inline Pt polarNeg(int32_t Wt, Pt p)             { return sbp_tr_polar_neg(Wt, p); }
inline Pt polarRad(int32_t Wr, Pt p)             { return sbp_tr_polar_rad(Wr, p); }

} // namespace sbp::two_readings

#endif // SBP_TWO_READINGS_HPP
