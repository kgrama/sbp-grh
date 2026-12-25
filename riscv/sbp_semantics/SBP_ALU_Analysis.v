(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_ALU_Analysis.v — RISC-V Instruction Mapping for N09–N16.

    Proves every operation in [SBP_Line_Analysis.v] matches its exact RISC-V
    mirror-ALU instruction executed through the singleton `the_alu` / `the_ralu`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_Line_Analysis SBP_SingletonALU SBP_ALU_ISA.

Section AnalysisAluMap.

Variable W : Z.
Hypothesis HW : 4 <= W.

Theorem n09_alu_map : forall a b c beta : SbpWord W,
  n09_decay_step W HW a b = exec_op2 W HW RV_DIV a b /\
  n09_decay_pair W HW a b c = exec_op3 W HW RV_DIV3 a b c /\
  n09_acc_add W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n09_riemann_step W HW a b beta = exec_rop2 W HW RV_RMUL a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n10_alu_map : forall (z1 z2 : SbpComplex W) (beta : SbpWord W),
  n10_osc_mul W HW z1 z2 = exec_cop2 W HW RV_CMUL z1 z2 /\
  n10_osc_div W HW z1 z2 = exec_cop2 W HW RV_CDIV z1 z2 /\
  n10_osc_rmul W HW z1 z2 beta =
    (exec_rop2 W HW RV_RMUL (fst z1) (fst z2) beta,
     exec_op2 W HW RV_ADD (snd z1) (snd z2)).
Proof. repeat split; reflexivity. Qed.

Theorem n11_alu_map : forall a b c beta : SbpWord W,
  n11_gauss_combine W HW a b c = exec_op3 W HW RV_MUL3 a b c /\
  n11_gauss_rcombine W HW a b c beta = exec_rop3 W HW RV_RMUL3 a b c beta /\
  n11_gauss_sym W HW a = exec_op1 W HW RV_NEG a.
Proof. repeat split; reflexivity. Qed.

Theorem n12_alu_map : forall a b : SbpWord W,
  n12_qleg_mul W HW a b =
    sw_apply_sign W HW (exec_xnor_sign W a b) (sw_one W HW) /\
  n12_qleg_neg W HW a = exec_op1 W HW RV_NEG a.
Proof. repeat split; reflexivity. Qed.

Theorem n13_alu_map : forall a b c d beta : SbpWord W,
  n13_kuttaka_step W HW a b = exec_op2 W HW RV_SUB a b /\
  n13_kuttaka_pivot W HW a b c = exec_op3 W HW RV_SUB3 a b c /\
  n13_cf_recip W HW a = exec_op1 W HW RV_RECIP a /\
  n13_cf_rstep W HW a b beta = exec_rop2 W HW RV_RSUB a b beta /\
  n13_det2 W HW a b c d =
    exec_op2 W HW RV_SUB (exec_op2 W HW RV_MUL a d) (exec_op2 W HW RV_MUL b c).
Proof. repeat split; reflexivity. Qed.

Theorem n14_alu_map : forall a b beta : SbpWord W,
  n14_conv_term W HW a b = exec_op2 W HW RV_MUL a b /\
  n14_conv_acc W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n14_conv_diff W HW a b beta = exec_rop2 W HW RV_RSUB a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n15_alu_map : forall a b beta : SbpWord W,
  n15_weight_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n15_chebyshev_acc W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n15_interval_diff W HW a b = exec_op2 W HW RV_SUB a b.
Proof. repeat split; reflexivity. Qed.

Theorem n16_alu_map : forall a b beta : SbpWord W,
  n16_rad_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n16_rad_div W HW a b = exec_op2 W HW RV_DIV a b /\
  n16_rad_rmul W HW a b beta = exec_rop2 W HW RV_RMUL a b beta.
Proof. repeat split; reflexivity. Qed.

End AnalysisAluMap.
