// sim_cylinders.hpp — C++17 wrapper over all 10 Two-Reading SBP & Polar Mirror Cylinders.
// License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
#ifndef SBP_SCIENCE_SIM_CYLINDERS_HPP
#define SBP_SCIENCE_SIM_CYLINDERS_HPP

#include "sim_cylinders.h"

namespace sbp::science {

inline int32_t linAdd(int32_t I, int32_t L, int32_t a, int32_t b) { return sc_lin_add(I, L, a, b); }
inline int32_t linSub(int32_t I, int32_t L, int32_t a, int32_t b) { return sc_lin_sub(I, L, a, b); }
inline int32_t linNeg(int32_t I, int32_t L, int32_t a)            { return sc_lin_neg(I, L, a); }
inline int32_t geoMul(int32_t I, int32_t L, int32_t a, int32_t b) { return sc_geo_mul(I, L, a, b); }
inline int32_t geoDiv(int32_t I, int32_t L, int32_t a, int32_t b) { return sc_geo_div(I, L, a, b); }
inline int32_t geoRec(int32_t I, int32_t L, int32_t a)            { return sc_geo_rec(I, L, a); }
inline int32_t vadd(int32_t I, int32_t L, int32_t a, int32_t b, int32_t cin) { return sc_vadd(I, L, a, b, cin); }
inline int32_t mirrorGap(int32_t I, int32_t L) { return sc_mirror_gap(I, L); }

using Pt           = sc_pt_t;
using ProtostarCyl = sc_protostar_cyl_t;
using FusionCyl    = sc_fusion_cyl_t;
using KineticsCyl  = sc_kinetics_cyl_t;
using GrayScottCyl = sc_grayscott_cyl_t;
using QuantumCyl   = sc_quantum_cyl_t;
using MdCyl        = sc_md_cyl_t;
using EqCyl        = sc_eq_cyl_t;
using Af2Cyl       = sc_af2_cyl_t;
using FluidCyl     = sc_fluid_cyl_t;
using KerrCyl      = sc_kerr_cyl_t;

inline Pt polarTurn(int32_t Wt, int32_t d, Pt p) { return sc_polar_turn(Wt, d, p); }
inline Pt polarRot90(int32_t Wt, Pt p)           { return sc_polar_rot90(Wt, p); }
inline Pt polarConj(int32_t Wt, Pt p)            { return sc_polar_conj(Wt, p); }
inline Pt polarNeg(int32_t Wt, Pt p)             { return sc_polar_neg(Wt, p); }
inline Pt polarRad(int32_t Wr, Pt p)             { return sc_polar_rad(Wr, p); }

inline ProtostarCyl pmStep(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dt, int32_t db, int32_t dv, ProtostarCyl c) { return sc_pm_step(I, L, Wt, dr, dt, db, dv, c); }
inline FusionCyl    flStep(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dz, int32_t dth, FusionCyl c) { return sc_fl_step(I, L, Wt, dr, dz, dth, c); }
inline KineticsCyl  knStep(int32_t I, int32_t L, int32_t r1, int32_t r2, int32_t r3, KineticsCyl c) { return sc_kn_step(I, L, r1, r2, r3, c); }
inline GrayScottCyl gsStep(int32_t I, int32_t L, int32_t du, int32_t dv, GrayScottCyl c) { return sc_gs_step(I, L, du, dv, c); }
inline int32_t      gsReactUvv(int32_t I, int32_t L, GrayScottCyl c) { return sc_gs_react_uvv(I, L, c); }
inline QuantumCyl   qmPhaseStep(int32_t Wt, int32_t dphase, QuantumCyl c) { return sc_qm_phase_step(Wt, dphase, c); }
inline MdCyl        mdStep(int32_t I, int32_t L, int32_t Wt, int32_t dx, int32_t dy, int32_t dz, int32_t dth, int32_t dvz, int32_t dpe, MdCyl c) { return sc_md_step(I, L, Wt, dx, dy, dz, dth, dvz, dpe, c); }
inline EqCyl        eqMmStep(int32_t I, int32_t L, int32_t vmax, int32_t s, int32_t km, EqCyl c) { return sc_eq_mm_step(I, L, vmax, s, km, c); }
inline Af2Cyl       af2Rotate(int32_t Wt, int32_t dphi, int32_t dpsi, int32_t dom, Af2Cyl c) { return sc_af2_rotate(Wt, dphi, dpsi, dom, c); }
inline FluidCyl     ffStep(int32_t I, int32_t L, int32_t Wt, int32_t swirl, int32_t dp, int32_t dd, FluidCyl c) { return sc_ff_step(I, L, Wt, swirl, dp, dd, c); }
inline KerrCyl      kbStep(int32_t I, int32_t L, int32_t Wt, int32_t dr, int32_t dz, int32_t dth, int32_t fd, KerrCyl c) { return sc_kb_step(I, L, Wt, dr, dz, dth, fd, c); }

} // namespace sbp::science

#endif // SBP_SCIENCE_SIM_CYLINDERS_HPP
