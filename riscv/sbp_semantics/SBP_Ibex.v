(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Ibex.v — Ibex Internal PC, ALU, and Counter Replacements Using the
      Singleton SBP Mirror Adders (`the_alu` / `the_ralu`).

    Replaces Ibex's internal carry-chain datapaths with SBP-word-only,
    carry-free, shifter-free mirror adders:
      1. Program Counter (`pc_inc4`, `pc_inc2`, `pc_branch`, `pc_jalr`, `pc_next`)
      2. Internal Counters (`ctr_inc`, `ctr_add`, `rctr_inc`, `rctr_add` for
         `mcycle` and `minstret`)
      3. Register File (x0 hardwired to `sw_zero`) + `st_acc` (3rd operand /
         complex second lane) + `st_beta` (rebase coordinate)
      4. Complete `ibex_step` wiring ALL 11 `SbpInstr` constructors (all 34
         encoded instructions) with NO `_ =>` fallthrough on valid opcodes.

    Zero casts, zero raw Z carry chains, zero shifters.
    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_SingletonALU SBP_ALU_ISA SBP_ALU_Encoding.

Open Scope Z_scope.

Section IbexSbp.

Variable W : Z.
Hypothesis HW : 4 <= W.

Let alu  := the_alu W HW.
Let ralu := the_ralu W HW.
Let H    := w_msb W.
Let full := w_full W.

Definition w_step (k : Z) (Hk : 0 <= H + k < full) : SbpWord W :=
  sw_mk W (H + k) Hk.

Definition w_step1 : SbpWord W :=
  w_step 1 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

Definition w_step2 : SbpWord W :=
  w_step 2 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

Definition w_step4 : SbpWord W :=
  w_step 4 (ltac:(pose proof (w_geom W HW) as Hg; fold H full in Hg; lia)).

(** ========================================================================= *)
(** 1. PROGRAM COUNTER                                                        *)
(** ========================================================================= *)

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

(** ========================================================================= *)
(** 2. INTERNAL COUNTERS (`mcycle`, `minstret`, `mhpmcounter`)                *)
(** ========================================================================= *)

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

(** ========================================================================= *)
(** 3. SBP-WORD ENCODING OF PREDICATES, SIGN & CLASS                          *)
(** ========================================================================= *)

Definition bool_to_sw (b : bool) : SbpWord W :=
  if b then sw_one W HW else sw_zero W HW.

Definition sign_to_sw (s : option SbpSign) : SbpWord W :=
  match s with
  | Some SignPos => sw_one W HW
  | Some SignNeg => sw_neg_one W HW
  | None         => sw_zero W HW
  end.

Definition class_to_sw (c : SbpClass) : SbpWord W :=
  match c with
  | ClsSentinel SenZero   => sw_zero W HW
  | ClsSentinel SenNegInf => sw_neg_inf W HW
  | ClsSentinel SenPosInf => sw_pos_inf W HW
  | ClsSentinel SenNaN    => sw_nan W HW
  | ClsFinite SignPos     => sw_one W HW
  | ClsFinite SignNeg     => sw_neg_one W HW
  end.

(** ========================================================================= *)
(** 4. IBEX REGISTER FILE & CORE STATE                                        *)
(** ========================================================================= *)

Record IbexState : Type := mk_ibex_state {
  st_pc       : SbpWord W;
  st_mcycle   : SbpWord W;
  st_minstret : SbpWord W;
  st_beta     : SbpWord W;
  st_acc      : SbpWord W; (** 3rd operand / complex second lane *)
  st_regs     : Z -> SbpWord W
}.

Definition reg_read (st : IbexState) (idx : Z) : SbpWord W :=
  if idx =? 0 then sw_zero W HW else st_regs st idx.

Definition reg_write (st : IbexState) (rd : Z) (val : SbpWord W) : Z -> SbpWord W :=
  if rd =? 0 then st_regs st
  else fun i => if i =? rd then val else st_regs st i.

Theorem reg_write_x0_noop : forall pc cyc ins beta acc st val,
  reg_read (mk_ibex_state pc cyc ins beta acc (reg_write st 0 val)) 0 = sw_zero W HW.
Proof. intros. unfold reg_read. reflexivity. Qed.

Theorem reg_write_read_same : forall pc cyc ins beta acc st rd val,
  rd <> 0 ->
  reg_read (mk_ibex_state pc cyc ins beta acc (reg_write st rd val)) rd = val.
Proof.
  intros pc cyc ins beta acc st rd val Hne.
  unfold reg_read, reg_write.
  destruct (Z.eqb_spec rd 0); [contradiction |].
  cbn [st_regs].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** 5. COMPLETE SINGLE-CYCLE IBEX STEP (ALL 11 `SbpInstr` CONSTRUCTORS)       *)
(** ========================================================================= *)

Definition ibex_step (st : IbexState) (instr : SbpWord 32) : IbexState :=
  let rd   := dec_rd instr in
  let rs1  := reg_read st (dec_rs1 instr) in
  let rs2  := reg_read st (dec_rs2 instr) in
  let acc  := st_acc st in
  let beta := st_beta st in
  let pc'  := pc_inc4 (st_pc st) in
  let cyc' := ctr_inc (st_mcycle st) in
  let ins' := ctr_inc (st_minstret st) in
  match decode_instr instr with
  | Some (IOp1 op) =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (exec_op1 W HW op rs1))
  | Some (IOp2 op) =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (exec_op2 W HW op rs1 rs2))
  | Some (IOp3 op) =>
      let res := exec_op3 W HW op rs1 rs2 acc in
      mk_ibex_state pc' cyc' ins' beta res
                    (reg_write st rd res)
  | Some (IROp2 op) =>
      let r := exec_rop2 W HW op rs1 rs2 beta in
      mk_ibex_state pc' cyc' ins' (rb_beta W r) acc
                    (reg_write st rd (rb_word W r))
  | Some (IROp3 op) =>
      let r := exec_rop3 W HW op rs1 rs2 acc beta in
      mk_ibex_state pc' cyc' ins' (rb_beta W r) (rb_word W r)
                    (reg_write st rd (rb_word W r))
  | Some (ICOp2 op) =>
      let z := exec_cop2 W HW op (rs1, rs2) (acc, beta) in
      mk_ibex_state pc' cyc' ins' beta (snd z)
                    (reg_write st rd (fst z))
  | Some (IPred1 op) =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (bool_to_sw (exec_pred1 W op rs1)))
  | Some (IConst c) =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (exec_const W HW c))
  | Some IXnorSign =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (bool_to_sw (exec_xnor_sign W rs1 rs2)))
  | Some IClassify =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (class_to_sw (exec_classify W rs1)))
  | Some ISign =>
      mk_ibex_state pc' cyc' ins' beta acc
                    (reg_write st rd (sign_to_sw (exec_sign W rs1)))
  | None =>
      mk_ibex_state pc' cyc' (st_minstret st) beta acc (st_regs st)
  end.

(** ========================================================================= *)
(** 6. STEP SOUNDNESS THEOREMS FOR EVERY INSTRUCTION CLASS                    *)
(** ========================================================================= *)

Theorem ibex_step_op1 : forall st op rd rs1 rs2,
  let instr := encode_instr (IOp1 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  (rd mod 32 <> 0 ->
     reg_read st' (rd mod 32) = exec_op1 W HW op (reg_read st (rs1 mod 32))).
Proof.
  intros st op rd rs1 rs2 instr st'.
  unfold st', ibex_step, instr.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IOp1 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 _]]]].
  cbv zeta in Hrd, Hrs1. rewrite Hrd, Hrs1.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_op2 : forall st op rd rs1 rs2,
  let instr := encode_instr (IOp2 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  (rd mod 32 <> 0 ->
     reg_read st' (rd mod 32) =
       exec_op2 W HW op (reg_read st (rs1 mod 32)) (reg_read st (rs2 mod 32))).
Proof.
  intros st op rd rs1 rs2 instr st'.
  unfold st', ibex_step, instr.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IOp2 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  cbv zeta in Hrd, Hrs1, Hrs2. rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_op3 : forall st op rd rs1 rs2,
  let instr := encode_instr (IOp3 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  let res   := exec_op3 W HW op (reg_read st (rs1 mod 32))
                                (reg_read st (rs2 mod 32)) (st_acc st) in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  st_acc st' = res /\
  (rd mod 32 <> 0 -> reg_read st' (rd mod 32) = res).
Proof.
  intros st op rd rs1 rs2 instr st' res.
  unfold st', ibex_step, instr, res.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IOp3 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  cbv zeta in Hrd, Hrs1, Hrs2. rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_rop2 : forall st op rd rs1 rs2,
  let instr := encode_instr (IROp2 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  let r     := exec_rop2 W HW op (reg_read st (rs1 mod 32))
                                 (reg_read st (rs2 mod 32)) (st_beta st) in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  st_beta st' = rb_beta W r /\
  (rd mod 32 <> 0 -> reg_read st' (rd mod 32) = rb_word W r).
Proof.
  intros st op rd rs1 rs2 instr st' r.
  unfold st', ibex_step, instr, r.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IROp2 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  cbv zeta in Hrd, Hrs1, Hrs2. rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_rop3 : forall st op rd rs1 rs2,
  let instr := encode_instr (IROp3 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  let r     := exec_rop3 W HW op (reg_read st (rs1 mod 32))
                                 (reg_read st (rs2 mod 32))
                                 (st_acc st) (st_beta st) in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = ctr_inc (st_minstret st) /\
  st_beta st' = rb_beta W r /\
  st_acc st' = rb_word W r /\
  (rd mod 32 <> 0 -> reg_read st' (rd mod 32) = rb_word W r).
Proof.
  intros st op rd rs1 rs2 instr st' r.
  unfold st', ibex_step, instr, r.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IROp3 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  cbv zeta in Hrd, Hrs1, Hrs2. rewrite Hrd, Hrs1, Hrs2.
  repeat split; try reflexivity.
  intros Hne. apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_cop2 : forall st op rd rs1 rs2,
  let instr := encode_instr (ICOp2 op) rd rs1 rs2 in
  let st'   := ibex_step st instr in
  let z     := exec_cop2 W HW op (reg_read st (rs1 mod 32), reg_read st (rs2 mod 32))
                                 (st_acc st, st_beta st) in
  st_acc st' = snd z /\
  (rd mod 32 <> 0 -> reg_read st' (rd mod 32) = fst z).
Proof.
  intros st op rd rs1 rs2 instr st' z.
  unfold st', ibex_step, instr, z.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (ICOp2 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  cbv zeta in Hrd, Hrs1, Hrs2. rewrite Hrd, Hrs1, Hrs2.
  split; [reflexivity | intros Hne; apply reg_write_read_same; exact Hne].
Qed.

Theorem ibex_step_pred1 : forall st op rd rs1 rs2,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr (IPred1 op) rd rs1 rs2)) (rd mod 32) =
    bool_to_sw (exec_pred1 W op (reg_read st (rs1 mod 32))).
Proof.
  intros st op rd rs1 rs2 Hne. unfold ibex_step.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IPred1 op)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd [_ [Hrs1 _]]]].
  cbv zeta in Hrd, Hrs1. rewrite Hrd, Hrs1.
  apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_const : forall st c rd rs1 rs2,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr (IConst c) rd rs1 rs2)) (rd mod 32) =
    exec_const W HW c.
Proof.
  intros st c rd rs1 rs2 Hne. unfold ibex_step.
  rewrite decode_encode_roundtrip.
  destruct (instr_key (IConst c)) as [[opc f3] f7] eqn:Ek.
  unfold encode_instr. rewrite Ek.
  destruct (extract_fields_roundtrip opc rd f3 rs1 rs2 f7)
    as [_ [Hrd _]].
  cbv zeta in Hrd. rewrite Hrd.
  apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_xnor_sign : forall st rd rs1 rs2,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr IXnorSign rd rs1 rs2)) (rd mod 32) =
    bool_to_sw (exec_xnor_sign W (reg_read st (rs1 mod 32)) (reg_read st (rs2 mod 32))).
Proof.
  intros st rd rs1 rs2 Hne. unfold ibex_step.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_CUSTOM0 rd 4 rs1 rs2 3)
    as [_ [Hrd [_ [Hrs1 [Hrs2 _]]]]].
  unfold encode_instr. cbn [instr_key]. rewrite Hrd, Hrs1, Hrs2.
  apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_classify : forall st rd rs1 rs2,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr IClassify rd rs1 rs2)) (rd mod 32) =
    class_to_sw (exec_classify W (reg_read st (rs1 mod 32))).
Proof.
  intros st rd rs1 rs2 Hne. unfold ibex_step.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_CUSTOM0 rd 4 rs1 rs2 4)
    as [_ [Hrd [_ [Hrs1 _]]]].
  unfold encode_instr. cbn [instr_key]. rewrite Hrd, Hrs1.
  apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_sign : forall st rd rs1 rs2,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr ISign rd rs1 rs2)) (rd mod 32) =
    sign_to_sw (exec_sign W (reg_read st (rs1 mod 32))).
Proof.
  intros st rd rs1 rs2 Hne. unfold ibex_step.
  rewrite decode_encode_roundtrip.
  destruct (extract_fields_roundtrip OPC_CUSTOM0 rd 4 rs1 rs2 5)
    as [_ [Hrd [_ [Hrs1 _]]]].
  unfold encode_instr. cbn [instr_key]. rewrite Hrd, Hrs1.
  apply reg_write_read_same. exact Hne.
Qed.

Theorem ibex_step_sub_self : forall st rd rs1,
  rd mod 32 <> 0 ->
  reg_read (ibex_step st (encode_instr (IOp2 RV_SUB) rd rs1 rs1)) (rd mod 32) =
    sw_msb W HW.
Proof.
  intros st rd rs1 Hne.
  pose proof (ibex_step_op2 st RV_SUB rd rs1 rs1) as [_ [_ [_ Hres]]].
  rewrite Hres by exact Hne. apply exec_sub_self.
Qed.

Theorem ibex_step_invalid_noop : forall st instr,
  decode_instr instr = None ->
  let st' := ibex_step st instr in
  st_pc st' = pc_inc4 (st_pc st) /\
  st_mcycle st' = ctr_inc (st_mcycle st) /\
  st_minstret st' = st_minstret st /\
  st_beta st' = st_beta st /\
  st_acc st' = st_acc st /\
  st_regs st' = st_regs st.
Proof.
  intros st instr Hnone st'. unfold st', ibex_step.
  rewrite Hnone. repeat split; reflexivity.
Qed.

End IbexSbp.
