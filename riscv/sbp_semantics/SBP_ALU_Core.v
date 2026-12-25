(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_ALU_Core.v — RISC-V Instruction Mapping for N01–N08 (excl. N04).

    Proves every operation in [SBP_Line_Core.v] matches its exact RISC-V
    mirror-ALU instruction executed through the singleton `the_alu` / `the_ralu`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_SingletonALU SBP_ALU_ISA.

Section CoreAluMap.

Variable W : Z.
Hypothesis HW : 4 <= W.

Theorem n01_alu_map : forall a b : SbpWord W,
  n01_neg W HW a = exec_op1 W HW RV_NEG a /\
  n01_recip W HW a = exec_op1 W HW RV_RECIP a /\
  n01_flip_msb W HW a = exec_op1 W HW RV_FLIP_MSB a /\
  n01_same_sign W a b = exec_xnor_sign W a b /\
  n01_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n01_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n01_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n01_div W HW a b = exec_op2 W HW RV_DIV a b /\
  n01_cancel_0 W HW a b = exec_op2 W HW RV_CANCEL_ZERO a b.
Proof. repeat split; reflexivity. Qed.

Theorem n02_alu_map : forall a b c beta : SbpWord W,
  n02_invert W HW a = exec_op1 W HW RV_NEG a /\
  n02_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n02_div W HW a b = exec_op2 W HW RV_DIV a b /\
  n02_mul3 W HW a b c = exec_op3 W HW RV_MUL3 a b c /\
  n02_rmul W HW a b beta = exec_rop2 W HW RV_RMUL a b beta /\
  n02_rdiv W HW a b beta = exec_rop2 W HW RV_RDIV a b beta /\
  n02_is_ext W a = exec_pred1 W RV_IS_EXT a.
Proof. repeat split; reflexivity. Qed.

Theorem n03_alu_map : forall a b c beta : SbpWord W,
  n03_conj W HW a = exec_op1 W HW RV_NEG a /\
  n03_neg W HW a = exec_op1 W HW RV_FLIP_MSB a /\
  n03_imag_refl W HW a = exec_op1 W HW RV_RECIP a /\
  n03_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n03_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n03_add3 W HW a b c = exec_op3 W HW RV_ADD3 a b c /\
  n03_radd W HW a b beta = exec_rop2 W HW RV_RADD a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n05_alu_map : forall a b c beta : SbpWord W,
  n05_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n05_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n05_radd W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n05_rsub W HW a b beta = exec_rop2 W HW RV_RSUB a b beta /\
  n05_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n05_div W HW a b = exec_op2 W HW RV_DIV a b /\
  n05_scale W HW a b c = exec_op3 W HW RV_MUL3 a b c.
Proof. repeat split; reflexivity. Qed.

Theorem n06_alu_map : forall a b c beta : SbpWord W,
  n06_invert W HW a = exec_op1 W HW RV_NEG a /\
  n06_compose W HW a b = exec_op2 W HW RV_ADD a b /\
  n06_ratio W HW a b = exec_op2 W HW RV_SUB a b /\
  n06_compose3 W HW a b c = exec_op3 W HW RV_ADD3 a b c /\
  n06_step_coarse W HW a = exec_op1 W HW RV_BETA_UP a /\
  n06_step_fine W HW a = exec_op1 W HW RV_BETA_DN a /\
  n06_rcompose W HW a b beta = exec_rop2 W HW RV_RADD a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n07_alu_map : forall (z1 z2 z3 : SbpComplex W) (beta : SbpWord W),
  n07_conj W HW z1 = (fst z1, exec_op1 W HW RV_NEG (snd z1)) /\
  n07_neg W HW z1 = (fst z1, exec_op1 W HW RV_FLIP_MSB (snd z1)) /\
  n07_mul W HW z1 z2 = exec_cop2 W HW RV_CMUL z1 z2 /\
  n07_div W HW z1 z2 = exec_cop2 W HW RV_CDIV z1 z2 /\
  n07_mul3 W HW z1 z2 z3 =
    (exec_op3 W HW RV_MUL3 (fst z1) (fst z2) (fst z3),
     exec_op3 W HW RV_ADD3 (snd z1) (snd z2) (snd z3)) /\
  n07_rmul W HW z1 z2 beta =
    (exec_rop2 W HW RV_RMUL (fst z1) (fst z2) beta,
     exec_op2 W HW RV_ADD (snd z1) (snd z2)) /\
  n07_rdiv W HW z1 z2 beta =
    (exec_rop2 W HW RV_RDIV (fst z1) (fst z2) beta,
     exec_op2 W HW RV_SUB (snd z1) (snd z2)).
Proof. repeat split; reflexivity. Qed.

Theorem n08_alu_map : forall a b : SbpWord W,
  n08_classify W a = exec_classify W a /\
  n08_sign W a = exec_sign W a /\
  n08_is_sentinel W a = exec_pred1 W RV_IS_SENTINEL a /\
  n08_is_finite W a = exec_pred1 W RV_IS_FINITE a /\
  n08_zero W HW = exec_const W HW RV_CONST_ZERO /\
  n08_neg_inf W HW = exec_const W HW RV_CONST_NEG_INF /\
  n08_pos_inf W HW = exec_const W HW RV_CONST_POS_INF /\
  n08_nan W HW = exec_const W HW RV_CONST_NAN /\
  n08_cancel_zero W HW a b = exec_op2 W HW RV_CANCEL_ZERO a b.
Proof. repeat split; reflexivity. Qed.

End CoreAluMap.
