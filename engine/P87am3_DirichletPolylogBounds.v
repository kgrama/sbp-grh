(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am3_DirichletPolylogBounds.v — Polylogarithmic Growth & Horizontal
    Lipschitz Bounds for L(s, chi_p) (Facade)
    (Section 3 part 1 of P87am_DirichletRamanujanKuttaka).

    Re-exports the two modular sub-developments:
      - [P87am3_DirichletPolylogBoundsCore]: height CF, cutoff & Abel tail
        splitting, and polylogarithmic growth bound [qleg_L_polylog_growth].
      - [P87am3_DirichletPolylogBoundsLipschitz]: horizontal step difference
        bound [nat_cpow_neg_horiz_step_diff_bound] and horizontal Lipschitz
        bound [qleg_L_polylog_horiz_lipschitz].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87am3_DirichletPolylogBoundsCore
  P87am3_DirichletPolylogBoundsLipschitz.
