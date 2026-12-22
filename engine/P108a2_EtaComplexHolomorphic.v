(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a2_EtaComplexHolomorphic.v — Complex Holomorphicity of eta(s) on
    Re(s) > 1 and Second-Order MVT Derivative Bounds (Facade).

    Re-exports the two modular sub-developments:
      - [P108a2_EtaComplexHolomorphicCore]: [eta_deriv_partial],
        [ln_le_exp_div_pos], [mvt_second_order_bound], [nat_cpow_neg_taylor2],
        and [eta_holomorphic_re_gt_1].
      - [P108a2_EtaComplexHolomorphicMvtBounds]: [exp_neg_pos_ln_ge],
        [deriv_x_pow_ln1_bound], and [deriv_x_pow_ln2_bound].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P108a2_EtaComplexHolomorphicCore
  P108a2_EtaComplexHolomorphicMvtBounds.
