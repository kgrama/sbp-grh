(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a0_ExpBoxBounds.v — Complex Exponential, Power-Difference, and
    Log-Weighted P-Series Convergence Bounds on Boxes (Facade; P87ap composed series).

    Re-export facade for:
      - [P87ap3a0_ExpBoxCore]: complex exponential ray derivatives, Lipschitz/quadratic
        bounds, box modulus bounds, and holomorphicity of [nat_cpow_neg].
      - [P87ap3a0_ExpBoxDiffBounds]: real-base power derivatives, uniform box
        second-difference bounds [cpow_neg_R_x_quad_diff_bound], and log-weighted
        p-series convergence [ln_pow2_pseries_converges].

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From SBP Require Export
  P87ap3a0_ExpBoxCore
  P87ap3a0_ExpBoxDiffBounds.
