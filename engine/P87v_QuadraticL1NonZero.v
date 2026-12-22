(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87v_QuadraticL1NonZero.v — Non-Vanishing & Positivity of Quadratic Dirichlet
    L-Functions at s = 1 for Every Odd Prime p (L(1, qleg_cyl p) > 0).

    Re-export facade for:
      - [P87v_QuadraticL1NonZeroCore]: Real finite sum `Rsum1`, Abel summation,
        character-sum bound, elementary `sqrt`/harmonic bounds, and the Mertens
        hyperbola identity for `S_mertens`.
      - [P87v_QuadraticL1NonZeroBounds]: Lower/upper bounds on `S_mertens` and
        main positivity/non-vanishing theorems (`qleg_L1_pos`, `qleg_L1_nonzero`,
        `qleg_L1_exists_pos`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From SBP Require Export P87v_QuadraticL1NonZeroCore
                        P87v_QuadraticL1NonZeroBounds.
