(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108a_RiemannStripEta.v — Terms n^(-s), Critical-Strip Eta & Zeta,
 *   and Mirror Formulations of the Riemann Statement
 *
 *  Decomposed core of [P108_Riemann]:
 *    - [line_of_nat], [term_rho], [term_theta], mirror reflection & fixpoint
 *    - [eta_zero], [riemann_hypothesis], [zero_fixed_by_mirror]
 *    - [no_eta_zero_on_real_segment], [eta_exists_in_strip], [zeta_in_strip_exists],
 *      [zeta_eta_agree_re_gt_1], [riemann_euler_product_re_gt_1].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)


From SBP Require Export P108a1_EtaStripRealMirror P108a2_EtaComplexHolomorphic P108a3_EtaStripBridge.
