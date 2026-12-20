(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ae_EulerRamanujanKuttaka.v — Direct Wiring of the Euler Product to
 *   Ramanujan Continued Fractions and Signed Kuttaka 2x2 Transfer Matrices (Facade).
 *
 *  Re-exports the two modular sub-developments:
 *    - `P87ae1_EulerWallisKuttaka`: Euler-Wallis transfer matrices & critical-strip CF bridge
 *    - `P87ae2_StripWeilCollarCF`: two-sided CF bracket, Weil positivity, Mobius Un_cv & collar CF
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Rseries.
From SBP Require N13a_KuttakaSolverLine N13b_RamanujanCFLine N13c_RamanujanExpPadeLine P87t_RamanujanCFError.
From SBP Require Export
  P87ae1_EulerWallisKuttaka
  P87ae2_StripWeilCollarCF.

Theorem ew_chain_ram_exp_mobius_cv_exp : forall L : R,
  Un_cv (N13c_RamanujanExpPadeLine.ram_exp_mobius L) (exp L).
Proof.
  exact N13c_RamanujanExpPadeLine.ram_exp_mobius_cv_exp.
Qed.

Notation rm12 := N13a_KuttakaSolverLine.rm12 (only parsing).
Notation rm22 := N13a_KuttakaSolverLine.rm22 (only parsing).
Notation rmat2_det := N13a_KuttakaSolverLine.rmat2_det (only parsing).
Notation rmat2_mul := N13a_KuttakaSolverLine.rmat2_mul (only parsing).
Notation ew_step_mat := N13a_KuttakaSolverLine.ew_step_mat (only parsing).
Notation ew_chain := N13b_RamanujanCFLine.ew_chain (only parsing).
Notation kuttaka_mat_to_R := N13a_KuttakaSolverLine.kuttaka_mat_to_R (only parsing).
Notation ew_step_mat_is_kuttaka := N13a_KuttakaSolverLine.ew_step_mat_is_kuttaka (only parsing).
