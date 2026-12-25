(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_ALU_ISA.v — RISC-V Instruction Mapping & Singleton ALU Execution
      Semantics for SBP Number Lines (N01–N33, excluding N04).

    No shift instructions (no SLL/SRL/SRA), no carry flags, no casts.
    Every instruction executes through the singleton `the_alu` / `the_ralu`
    instances from [SBP_SingletonALU.v] over unsigned `SbpWord W` (`4 <= W`).

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_SingletonALU.

(** ========================================================================= *)
(** 1. RISC-V + SBP MIRROR INSTRUCTION OPCODES (NO SHIFTS, NO CARRY BITS)     *)
(** ========================================================================= *)

Inductive SbpOp2 : Type :=
  | RV_ADD         (** sign-mirror half add  *)
  | RV_SUB         (** sign-mirror half sub  *)
  | RV_MUL         (** mult-mirror half add  *)
  | RV_DIV         (** mult-mirror half sub  *)
  | RV_CANCEL_ZERO. (** XNOR-guarded mirror cancel -> sw_zero *)

Inductive SbpOp3 : Type :=
  | RV_ADD3  (** sign-mirror full add (3 words) *)
  | RV_SUB3  (** sign-mirror full sub (3 words) *)
  | RV_MUL3  (** mult-mirror full add (3 words) *)
  | RV_DIV3. (** mult-mirror full sub (3 words) *)

Inductive SbpROp2 : Type :=
  | RV_RADD  (** rebasing sign-mirror half add *)
  | RV_RSUB  (** rebasing sign-mirror half sub *)
  | RV_RMUL  (** rebasing mult-mirror half add *)
  | RV_RDIV. (** rebasing mult-mirror half sub *)

Inductive SbpROp3 : Type :=
  | RV_RADD3 (** rebasing sign-mirror full add *)
  | RV_RSUB3 (** rebasing sign-mirror full sub *)
  | RV_RMUL3 (** rebasing mult-mirror full add *)
  | RV_RDIV3. (** rebasing mult-mirror full sub *)

Inductive SbpOp1 : Type :=
  | RV_NEG       (** carry-free all-bit NOT (`sw_not_sign`) *)
  | RV_RECIP     (** carry-free sub-MSB NOT (`sw_not_mult`) *)
  | RV_FLIP_MSB  (** carry-free MSB NOT     (`sw_not_msb`)  *)
  | RV_BETA_UP   (** rebase step coarser (+1, clamped)       *)
  | RV_BETA_DN.  (** rebase step finer   (-1, clamped)       *)

Inductive SbpCOp2 : Type :=
  | RV_CMUL  (** polar complex mul: (MUL rho, ADD theta) *)
  | RV_CDIV. (** polar complex div: (DIV rho, SUB theta) *)

Inductive SbpPred1 : Type :=
  | RV_IS_EXT      (** positional positive-half check (`sw_is_pos_half`) *)
  | RV_IS_SENTINEL (** sentinel check (`sw_is_sentinel_b`) *)
  | RV_IS_FINITE.  (** finite-line check (`sw_is_finite_b`) *)

Inductive SbpConst : Type :=
  | RV_CONST_ZERO    (** sentinel 0        *)
  | RV_CONST_NEG_INF (** sentinel 1        *)
  | RV_CONST_POS_INF (** sentinel full - 2 *)
  | RV_CONST_NAN.    (** sentinel full - 1 *)

(** ========================================================================= *)
(** 2. EXECUTION SEMANTICS VIA SINGLETON `the_alu` / `the_ralu`               *)
(** ========================================================================= *)

Section AluExec.

Variable W : Z.
Hypothesis HW : 4 <= W.

Let alu  := the_alu W HW.
Let ralu := the_ralu W HW.

Definition exec_op1 (op : SbpOp1) (rs1 : SbpWord W) : SbpWord W :=
  match op with
  | RV_NEG      => sw_not_sign W HW rs1
  | RV_RECIP    => sw_not_mult W HW rs1
  | RV_FLIP_MSB => sw_not_msb W HW rs1
  | RV_BETA_UP  => beta_step_coarse W HW rs1
  | RV_BETA_DN  => beta_step_fine W HW rs1
  end.

Definition exec_op2 (op : SbpOp2) (rs1 rs2 : SbpWord W) : SbpWord W :=
  match op with
  | RV_ADD         => salu_half W alu AxSign rs1 rs2
  | RV_SUB         => salu_hsub W alu AxSign rs1 rs2
  | RV_MUL         => salu_half W alu AxMult rs1 rs2
  | RV_DIV         => salu_hsub W alu AxMult rs1 rs2
  | RV_CANCEL_ZERO => sign_cancel_zero W HW rs1 rs2
  end.

Definition exec_op3 (op : SbpOp3) (rs1 rs2 rs3 : SbpWord W) : SbpWord W :=
  match op with
  | RV_ADD3 => salu_full W alu AxSign rs1 rs2 rs3
  | RV_SUB3 => salu_fsub W alu AxSign rs1 rs2 rs3
  | RV_MUL3 => salu_full W alu AxMult rs1 rs2 rs3
  | RV_DIV3 => salu_fsub W alu AxMult rs1 rs2 rs3
  end.

Definition exec_rop2 (op : SbpROp2) (rs1 rs2 beta : SbpWord W) : SbpRebased W :=
  match op with
  | RV_RADD => sralu_half W ralu AxSign rs1 rs2 beta
  | RV_RSUB => sralu_hsub W ralu AxSign rs1 rs2 beta
  | RV_RMUL => sralu_half W ralu AxMult rs1 rs2 beta
  | RV_RDIV => sralu_hsub W ralu AxMult rs1 rs2 beta
  end.

Definition exec_rop3 (op : SbpROp3) (rs1 rs2 rs3 beta : SbpWord W) : SbpRebased W :=
  match op with
  | RV_RADD3 => sralu_full W ralu AxSign rs1 rs2 rs3 beta
  | RV_RSUB3 => sralu_fsub W ralu AxSign rs1 rs2 rs3 beta
  | RV_RMUL3 => sralu_full W ralu AxMult rs1 rs2 rs3 beta
  | RV_RDIV3 => sralu_fsub W ralu AxMult rs1 rs2 rs3 beta
  end.

Definition exec_cop2 (op : SbpCOp2) (z1 z2 : SbpComplex W) : SbpComplex W :=
  match op with
  | RV_CMUL => (exec_op2 RV_MUL (fst z1) (fst z2), exec_op2 RV_ADD (snd z1) (snd z2))
  | RV_CDIV => (exec_op2 RV_DIV (fst z1) (fst z2), exec_op2 RV_SUB (snd z1) (snd z2))
  end.

Definition exec_xnor_sign (rs1 rs2 : SbpWord W) : bool :=
  sw_same_sign_xnor W rs1 rs2.

Definition exec_pred1 (op : SbpPred1) (rs1 : SbpWord W) : bool :=
  match op with
  | RV_IS_EXT      => sw_is_pos_half W rs1
  | RV_IS_SENTINEL => sw_is_sentinel_b W rs1
  | RV_IS_FINITE   => sw_is_finite_b W rs1
  end.

Definition exec_classify (rs1 : SbpWord W) : SbpClass :=
  sw_classify W rs1.

Definition exec_sign (rs1 : SbpWord W) : option SbpSign :=
  sw_sign W rs1.

Definition exec_const (op : SbpConst) : SbpWord W :=
  match op with
  | RV_CONST_ZERO    => sw_zero W HW
  | RV_CONST_NEG_INF => sw_neg_inf W HW
  | RV_CONST_POS_INF => sw_pos_inf W HW
  | RV_CONST_NAN     => sw_nan W HW
  end.

(** Axis-indexed opcode dispatch (for dual-reading instructions). *)
Definition axis_op2_add (ax : MirrorAxis) : SbpOp2 :=
  match ax with AxSign => RV_ADD | AxMult => RV_MUL end.

Definition axis_op2_sub (ax : MirrorAxis) : SbpOp2 :=
  match ax with AxSign => RV_SUB | AxMult => RV_DIV end.

Definition axis_rop2_add (ax : MirrorAxis) : SbpROp2 :=
  match ax with AxSign => RV_RADD | AxMult => RV_RMUL end.

Definition axis_rop2_sub (ax : MirrorAxis) : SbpROp2 :=
  match ax with AxSign => RV_RSUB | AxMult => RV_RDIV end.

(** Fundamental algebraic laws of the RISC-V mirror ALU. *)
Theorem exec_add_comm : forall a b : SbpWord W,
  exec_op2 RV_ADD a b = exec_op2 RV_ADD b a.
Proof. exact (sign_half_add_comm W HW). Qed.

Theorem exec_mul_comm : forall a b : SbpWord W,
  exec_op2 RV_MUL a b = exec_op2 RV_MUL b a.
Proof. exact (mult_half_add_comm W HW). Qed.

Theorem exec_add_id_r : forall a : SbpWord W,
  exec_op2 RV_ADD a (sw_msb W HW) = a.
Proof. exact (sign_half_add_id_r W HW). Qed.

Theorem exec_sub_self : forall a : SbpWord W,
  exec_op2 RV_SUB a a = sw_msb W HW.
Proof. exact (sign_half_sub_self W HW). Qed.

Theorem exec_cancel_zero_spec : forall a : SbpWord W,
  exec_op2 RV_CANCEL_ZERO a (exec_op1 RV_NEG a) = sw_zero W HW.
Proof. exact (sign_cancel_zero_spec W HW). Qed.

Theorem exec_neg_involutive : forall a : SbpWord W,
  exec_op1 RV_NEG (exec_op1 RV_NEG a) = a.
Proof. intro a. exact (proj1 (sw_klein_four_group W HW a)). Qed.

Theorem exec_recip_involutive : forall a : SbpWord W,
  exec_op1 RV_RECIP (exec_op1 RV_RECIP a) = a.
Proof. intro a. exact (proj1 (proj2 (sw_klein_four_group W HW a))). Qed.

End AluExec.
