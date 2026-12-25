(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Ibex.v — Ibex Internal PC, ALU, and Counter Replacements Using the
      Singleton SBP Mirror Adders (`the_alu` / `the_ralu`).

    Replaces Ibex's internal carry-chain datapaths with SBP-word-only,
    carry-free, shifter-free mirror adders:
      1. Program Counter (`pc_step`, `pc_branch`, `pc_jalr`, `pc_next`)
      2. Internal Counters (`ctr_inc`, `ctr_reset`, `rctr_inc` for `mcycle`
         and `minstret`)
      3. Register File (x0 hardwired to `sw_zero`) + Full Core Step
         (`ibex_step`) decoding `SbpWord 32` instructions via
         [SBP_ALU_Encoding.v] and executing through `the_alu` / `the_ralu`
         from [SBP_SingletonALU.v].

    Zero casts, zero raw Z carry chains, zero shifters.
    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_SingletonALU SBP_ALU_ISA SBP_ALU_Encoding.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. IBEX PC, COUNTERS & ALU STEP AT ARBITRARY BITWIDTH W (4 <= W)          *)
(** ========================================================================= *)

Section IbexSbp.

Variable W : Z.
Hypothesis HW : 4 <= W.

Let alu  := the_alu W HW.
Let ralu := the_ralu W HW.
Let H    := w_msb W.
Let full := w_full W.

(** Mirror-offset step words for standard counter & PC increments.
    Because `sign_half_add a d` computes `a + (d - H)`, the word encoding
    displacement `+k` above the sign mirror is `sw_mk (H + k)`. *)
Definition w_step (k : Z) (Hk : 0 <= H + k < full) : SbpWord W :=
  sw_mk W (H + k) Hk.

Definition w_step1 : SbpWord W :=
  w_step 1 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

Definition w_step2 : SbpWord W :=
  w_step 2 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

Definition w_step4 : SbpWord W :=
  w_step 4 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

(** ------------------------------------------------------------------------- *)
(** 1a. Program Counter (replaces Ibex IF-stage `pc_if` / `pc_id` adder)      *)
(** ------------------------------------------------------------------------- *)

Definition pc_inc4 (pc : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign pc w_step4.

Definition pc_inc2 (pc : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign pc w_step2.

Definition pc_branch (pc offset : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign pc offset.

Definition pc_jalr (rs1 offset : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign rs1 offset.

Inductive PcSel : Type :=
  | PcSeq4
  | PcSeq2
  | PcBranch : SbpWord W -> PcSel
  | PcJalr   : SbpWord W -> SbpWord W -> PcSel
  | PcTrap   : SbpWord W -> PcSel.

Definition pc_next (pc : SbpWord W) (sel : PcSel) : SbpWord W :=
  match sel with
  | PcSeq4         => pc_inc4 pc
  | PcSeq2         => pc_inc2 pc
  | PcBranch off   => pc_branch pc off
  | PcJalr r1 off  => pc_jalr r1 off
  | PcTrap mtvec   => mtvec
  end.

Theorem pc_inc4_exact : forall pc : SbpWord W,
  sw_code W pc + 4 < full ->
  sw_code W (pc_inc4 pc) = sw_code W pc + 4.
Proof.
  intros pc Hfit. pose proof (sw_range W pc).
  unfold pc_inc4, alu, the_alu, salu_half, sbp_half_add,
         sign_half_add, clamp_full.
  rewrite clamp_window_exact.
  - unfold raw_half, w_step4, w_step, sw_mk. cbn [sw_code]. fold H. ring.
  - unfold raw_half, w_step4, w_step, sw_mk. cbn [sw_code]. fold H full. lia.
Qed.

Theorem pc_branch_zero_offset : forall pc : SbpWord W,
  pc_branch pc (sw_msb W HW) = pc.
Proof.
  intro pc. unfold pc_branch, alu, the_alu, salu_half, sbp_half_add.
  exact (sign_half_add_id_r W HW pc).
Qed.

(** ------------------------------------------------------------------------- *)
(** 1b. Internal Counters (`mcycle`, `minstret`, `mhpmcounter`)               *)
(** ------------------------------------------------------------------------- *)

Definition ctr_reset : SbpWord W := sw_msb W HW.

Definition ctr_inc (ctr : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign ctr w_step1.

Definition ctr_add (ctr delta : SbpWord W) : SbpWord W :=
  salu_half W alu AxSign ctr delta.

Definition rctr_inc (ctr beta : SbpWord W) : SbpRebased W :=
  sralu_half W ralu AxSign ctr w_step1 beta.

Definition rctr_add (ctr delta beta : SbpWord W) : SbpRebased W :=
  sralu_half W ralu AxSign ctr delta beta.

Theorem ctr_inc_exact : forall ctr : SbpWord W,
  sw_code W ctr + 1 < full ->
  sw_code W (ctr_inc ctr) = sw_code W ctr + 1.
Proof.
  intros ctr Hfit. pose proof (sw_range W ctr).
  unfold ctr_inc, alu, the_alu, salu_half, sbp_half_add,
         sign_half_add, clamp_full.
  rewrite clamp_window_exact.
  - unfold raw_half, w_step1, w_step, sw_mk. cbn [sw_code]. fold H. ring.
  - unfold raw_half, w_step1, w_step, sw_mk. cbn [sw_code]. fold H full. lia.
Qed.

Theorem ctr_add_reset_id : forall ctr : SbpWord W,
  ctr_add ctr ctr_reset = ctr.
Proof.
  intro ctr. unfold ctr_add, ctr_reset, alu, the_alu, salu_half, sbp_half_add.
  exact (sign_half_add_id_r W HW ctr).
Qed.

(** ------------------------------------------------------------------------- *)
(** 1c. Ibex Register File & Core State (x0 hardwired to `sw_zero`)           *)
(** ------------------------------------------------------------------------- *)

Record IbexState : Type := mk_ibex_state {
  st_pc       : SbpWord W;
  st_mcycle   : SbpWord W;
  st_minstret : SbpWord W;
  st_beta     : SbpWord W;
  st_regs     : Z -> SbpWord W
}.

Definition reg_read (st : IbexState) (idx : Z) : SbpWord W :=
  if idx =? 0 then sw_zero W HW else st_regs st idx.

Definition reg_write (st : IbexState) (rd : Z) (val : SbpWord W) : Z -> SbpWord W :=
  if rd =? 0 then st_regs st
  else fun i => if i =? rd then val else st_regs st i.

Theorem reg_write_x0_noop : forall st val,
  reg_read (mk_ibex_state (st_pc st) (st_mcycle st) (st_minstret st)
                          (st_beta st) (reg_write st 0 val)) 0 = sw_zero W HW.
Proof.
  intros st val. unfold reg_read. reflexivity.
Qed.

Theorem reg_write_read_same : forall pc cyc ins beta st rd val,
  rd <> 0 ->
  reg_read (mk_ibex_state pc cyc ins beta (reg_write st rd val)) rd = val.
Proof.
  intros pc cyc ins beta st rd val Hne.
  unfold reg_read, reg_write.
  destruct (Z.eqb_spec rd 0); [contradiction |].
  cbn [st_regs].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 1d. Single-Cycle Ibex Execute Step (decodes `SbpWord 32`)                 *)
(** ------------------------------------------------------------------------- *)

Definition ibex_step (st : IbexState) (instr : SbpWord 32) : IbexState :=
  let rd  := dec_rd instr in
  let rs1 := reg_read st (dec_rs1 instr) in
  let rs2 := reg_read st (dec_rs2 instr) in
  let pc' := pc_inc4 (st_pc st) in
  let cyc' := ctr_inc (st_mcycle st) in
  let ins' := ctr_inc (st_minstret st) in
  match decode_instr instr with
  | Some (IOp2 op) =>
      mk_ibex_state pc' cyc' ins' (st_beta st)
                    (reg_write st rd (exec_op2 W HW op rs1 rs2))
  | Some (IOp1 op) =>
      mk_ibex_state pc' cyc' ins' (st_beta st)
                    (reg_write st rd (exec_op1 W HW op rs1))
  | Some (IROp2 op) =>
      let r := exec_rop2 W HW op rs1 rs2 (st_beta st) in
      mk_ibex_state pc' cyc' ins' (rb_beta W r)
                    (reg_write st rd (rb_word W r))
  | Some (IConst c) =>
      mk_ibex_state pc' cyc' ins' (st_beta st)
                    (reg_write st rd (exec_const W HW c))
  | _ =>
      mk_ibex_state pc' cyc' ins' (st_beta st) (st_regs st)
  end.

(** Executing an encoded standard RV32I `ADD` (`0x33`) updates `rd` via the
    singleton sign-mirror half adder, advances `pc` by `pc_inc4`, and ticks
    both `mcycle` and `minstret` via `ctr_inc`. *)
Theorem ibex_step_rv32_add : forall st rd rs1 rs2,
  let instr := encode_instr (IOp2 RV_ADD) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  st_beta st' = st_beta st /\
  (rd mod 32 <> 0 ->
     reg_read st' (rd mod 32) =
       exec_op2 W HW RV_ADD (reg_read st (rs1 mod 32)) (reg_read st (rs2 mod 32))).
Proof.
  intros st rd rs1 rs2 instr st'.
  unfold st', ibex_step, instr.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_OP rd 0x0 rs1 rs2 0x00)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  unfold encode_instr in *. cbn [instr_key] in *.
  rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

(** Executing an encoded `RV_RADD` (`0x2B`) updates `rd` AND `st_beta` via the
    singleton rebasing sign-mirror half adder. *)
Theorem ibex_step_rv_radd : forall st rd rs1 rs2,
  let instr := encode_instr (IROp2 RV_RADD) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  let r     := exec_rop2 W HW RV_RADD (reg_read st (rs1 mod 32))
                                      (reg_read st (rs2 mod 32)) (st_beta st) in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  st_beta st' = rb_beta W r /\
  (rd mod 32 <> 0 -> reg_read st' (rd mod 32) = rb_word W r).
Proof.
  intros st rd rs1 rs2 instr st' r.
  unfold st', ibex_step, instr, r.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_CUSTOM1 rd 0 rs1 rs2 0)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  unfold encode_instr in *. cbn [instr_key] in *.
  rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

(** Self-subtraction `SUB rd, rs1, rs1` writes the sign-mirror identity `sw_msb`. *)
Theorem ibex_step_sub_self : forall st rd rs1,
  rd mod 32 <> 0 ->
  let instr := encode_instr (IOp2 RV_SUB) rd rs1 rs1 in
  reg_read (ibex_step st instr) (rd mod 32) = sw_msb W HW.
Proof.
  intros st rd rs1 Hne instr.
  unfold ibex_step, instr.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_OP rd 0x0 rs1 rs1 0x20)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  unfold encode_instr in *. cbn [instr_key] in *.
  rewrite Hrd, Hrs1, Hrs2.
  rewrite reg_write_read_same by exact Hne.
  apply exec_sub_self.
Qed.

End IbexSbp.
