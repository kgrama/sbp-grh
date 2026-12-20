(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j_BoundaryNonVanishing.v — Hadamard-de la Vallee Poussin Boundary
    Non-Vanishing & Critical-Strip Zero-Free Regions (Facade).

    Re-exports the five modular sub-developments:
      - `P87j1_BoundaryPoleBounds`: real-axis pole & off-real bounds
      - `P87j2_BoundaryEtaNonVanishing`: eta Lipschitz & boundary non-vanishing
      - `P87j3_EulerMaclaurinCont`: Euler-Maclaurin continuation of zeta
      - `P87j4_StripZeroFreeRegions`: strip helper bounds & unconditional zero-free region
      - `P87j5_PolylogZeroFree`: polylogarithmic zero-free region O((ln(|t|+3))^(-9))

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87j1_BoundaryPoleBounds
  P87j2_BoundaryEtaNonVanishing
  P87j3_EulerMaclaurinCont
  P87j4_StripZeroFreeRegions
  P87j5_PolylogZeroFree.

Notation zeta_real_pole_bound := P87j1_BoundaryPoleBounds.zeta_real_pole_bound (only parsing).
Notation zeta_em_partial := P87j3_EulerMaclaurinCont.zeta_em_partial (only parsing).
Notation r_cpow_tail_cv_0 := P87j3_EulerMaclaurinCont.r_cpow_tail_cv_0 (only parsing).
Notation unconditional_critical_strip_zero_free_region :=
  P87j4_StripZeroFreeRegions.unconditional_critical_strip_zero_free_region (only parsing).
Notation ln_abs_add_3_gt_1 := P87j4_StripZeroFreeRegions.ln_abs_add_3_gt_1 (only parsing).
Notation polylog_critical_strip_zero_free_region :=
  P87j5_PolylogZeroFree.polylog_critical_strip_zero_free_region (only parsing).
