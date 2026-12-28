(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Z_SimCylindersExtract.v — Pure-integer OCaml extraction of all 10
 *   cylinders built on [P00F_TwoReadings] and [P00J_PolarMirrorCylinder].
 *   Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt.
From SBP Require Import P00Z_SimCylinders.

Extraction "../hardware_specs/sim_cylinders.ml"
  sbp_lin_add
  sbp_lin_sub
  sbp_lin_neg
  sbp_geo_mul
  sbp_geo_div
  sbp_geo_rec
  sbp_vadd
  polar_turn
  polar_conj
  polar_neg
  polar_rad
  pm_cyl_step
  fl_cyl_step
  kn_cyl_step
  gs_cyl_step
  gs_cyl_react_uvv
  qm_cyl_phase_step
  md_cyl_step
  eq_cyl_mm_step
  af2_cyl_rotate
  ff_cyl_step
  kb_cyl_step.
