(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_ALU_Algebra.v — RISC-V Instruction Mapping for N17–N33.

    Proves every operation in [SBP_Line_Algebra.v] matches its exact RISC-V
    mirror-ALU instruction executed through the singleton `the_alu` / `the_ralu`.

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_Line_Algebra SBP_SingletonALU SBP_ALU_ISA.

Section AlgebraAluMap.

Variable W : Z.
Hypothesis HW : 4 <= W.

Theorem n17_to_n24_alu_map : forall a b c d beta : SbpWord W,
  n17_height_add W HW a b beta = exec_rop2 W HW RV_RMUL a b beta /\
  n17_gram_det W HW a b c d =
    exec_op2 W HW RV_SUB (exec_op2 W HW RV_MUL a d) (exec_op2 W HW RV_MUL b c) /\
  n18_gap_sub W HW a b beta = exec_rop2 W HW RV_RSUB a b beta /\
  n18_power_diff W HW a b c beta = exec_rop3 W HW RV_RMUL3 a b c beta /\
  n19_res_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n19_res_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n19_unit_mul W HW a b = exec_op2 W HW RV_MUL a b /\
  n19_unit_inv W HW a = exec_op1 W HW RV_RECIP a /\
  n20_cocycle_add W HW a b c = exec_op3 W HW RV_ADD3 a b c /\
  n20_coboundary W HW a b = exec_op2 W HW RV_SUB a b /\
  n20_cup W HW a b = exec_op2 W HW RV_MUL a b /\
  n21_norm_pair W HW a b c = exec_op3 W HW RV_ADD3 a b c /\
  n21_eisenstein_step W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n22_butterfly W HW a b = (exec_op2 W HW RV_ADD a b, exec_op2 W HW RV_SUB a b) /\
  n22_rbutterfly W HW a b beta =
    (exec_rop2 W HW RV_RADD a b beta, exec_rop2 W HW RV_RSUB a b beta) /\
  n23_idele_prod W HW a b c beta = exec_rop3 W HW RV_RMUL3 a b c beta /\
  n23_idele_quot W HW a b beta = exec_rop2 W HW RV_RDIV a b beta /\
  n24_dual_pair W HW a b = (exec_op2 W HW RV_MUL a b, exec_op2 W HW RV_ADD a b) /\
  n24_spectral_sub W HW a b beta = exec_rop2 W HW RV_RSUB a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n25_to_n33_alu_map :
  forall (ax : MirrorAxis) (z1 z2 : SbpComplex W) (a b c beta : SbpWord W),
  n25_logderiv_step W HW a b beta = exec_rop2 W HW RV_RDIV a b beta /\
  n25_ray_acc W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n26_char_mul W HW z1 z2 = exec_cop2 W HW RV_CMUL z1 z2 /\
  n26_char_conj W HW z1 = (fst z1, exec_op1 W HW RV_NEG (snd z1)) /\
  n27_int_step W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n27_int_rscale W HW a b beta = exec_rop2 W HW RV_RMUL a b beta /\
  n28_boost_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n28_boost_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n28_minkowski_pair W HW a b = (exec_op2 W HW RV_MUL a b, exec_op2 W HW RV_SUB a b) /\
  n29_tangent_step W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n29_arc_combine W HW a b c beta = exec_rop3 W HW RV_RMUL3 a b c beta /\
  n30_chord_slope W HW a b beta = exec_rop2 W HW RV_RDIV a b beta /\
  n30_point_combine W HW a b c beta = exec_rop3 W HW RV_RADD3 a b c beta /\
  n31_minor2 W HW a b = exec_op2 W HW RV_SUB a b /\
  n31_entropy_acc W HW a b c beta = exec_rop3 W HW RV_RMUL3 a b c beta /\
  n31_frob_step W HW a b = exec_op2 W HW RV_ADD a b /\
  n32_linear_add W HW a b = exec_op2 W HW RV_ADD a b /\
  n32_linear_sub W HW a b = exec_op2 W HW RV_SUB a b /\
  n32_mult_add W HW a b = exec_op2 W HW RV_MUL a b /\
  n32_mult_sub W HW a b = exec_op2 W HW RV_DIV a b /\
  n32_dual_radd W HW ax a b beta = exec_rop2 W HW (axis_rop2_add ax) a b beta /\
  n32_dual_rsub W HW ax a b beta = exec_rop2 W HW (axis_rop2_sub ax) a b beta /\
  n33_contract2 W HW a b beta = exec_rop2 W HW RV_RADD a b beta /\
  n33_tracefree_step W HW a b beta = exec_rop2 W HW RV_RSUB a b beta /\
  n33_conformal_mul W HW a b beta = exec_rop2 W HW RV_RMUL a b beta /\
  n33_curv_diff W HW a b c beta = exec_rop3 W HW RV_RSUB3 a b c beta.
Proof.
  intros [] z1 z2 a b c beta; repeat split; reflexivity.
Qed.

End AlgebraAluMap.
