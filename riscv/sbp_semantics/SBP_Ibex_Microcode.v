(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_Ibex_Microcode.v — 5-Phase Microcode Sequencer Refining [SBP_Ibex.v].

    Expands the single-cycle `ibex_step` into an explicit 5-phase hardware
    microcode sequencer using ONLY `SbpWord W` latches and the singleton
    `the_alu` / `the_ralu` mirror adders:

      PhFetch     : latch `instr` into `u_ir`
      PhRead1     : read `rs1` into `u_a`
      PhRead2     : read `rs2` into `u_b`
      PhExec      : decode `u_ir`, execute via `the_alu` / `the_ralu`, latch
                    `(u_res, u_res2, u_beta', u_we, u_we_acc, u_we_beta, u_valid)`
      PhWriteback : commit enabled latches, advance `pc` (`pc_inc4`),
                    tick `mcycle` (`ctr_inc`), tick `minstret` if `u_valid`,
                    and return to `PhFetch`

    Main Theorem:
      `microcode_refines_ibex_step` — for EVERY `IbexState W` and EVERY
      32-bit `SbpWord 32` instruction (all 11 `SbpInstr` constructors + `None`),
      running the 5-phase microcode sequencer returns to `PhFetch` with
      architectural state **identically equal** to `ibex_step W HW st instr`.

    Zero casts, zero carry chains, zero shifters.
    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_SingletonALU SBP_ALU_ISA SBP_ALU_Encoding
               SBP_Ibex.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SEQUENCER PHASES & 5-PHASE RING                                        *)
(** ========================================================================= *)

Inductive UPhase : Type :=
  | PhFetch
  | PhRead1
  | PhRead2
  | PhExec
  | PhWriteback.

Definition next_phase (p : UPhase) : UPhase :=
  match p with
  | PhFetch     => PhRead1
  | PhRead1     => PhRead2
  | PhRead2     => PhExec
  | PhExec      => PhWriteback
  | PhWriteback => PhFetch
  end.

Theorem next_phase_cycle_5 : forall p : UPhase,
  next_phase (next_phase (next_phase (next_phase (next_phase p)))) = p.
Proof. intros []; reflexivity. Qed.

Theorem next_phase_progress : forall p : UPhase, next_phase p <> p.
Proof. intros []; discriminate. Qed.

(** ========================================================================= *)
(** 2. MICROCODE SEQUENCER STATE & STEP FUNCTION                              *)
(** ========================================================================= *)

Section IbexMicrocode.

Variable W : Z.
Hypothesis HW : 4 <= W.

Record UState : Type := mk_ustate {
  u_arch    : IbexState W;
  u_phase   : UPhase;
  u_ir      : SbpWord 32;
  u_a       : SbpWord W;
  u_b       : SbpWord W;
  u_res     : SbpWord W;
  u_res2    : SbpWord W;
  u_beta'   : SbpWord W;
  u_we      : bool;
  u_we_acc  : bool;
  u_we_beta : bool;
  u_valid   : bool
}.

(** Initial sequencer state at `PhFetch` for a given architectural state. *)
Definition uinit (st : IbexState W) : UState :=
  let z := sw_zero W HW in
  let z32 := sw_zero 32 ltac:(lia) in
  mk_ustate st PhFetch z32 z z z z z false false false false.

(** Single microcode cycle. `instr` is sampled during `PhFetch`. *)
Definition ustep (us : UState) (instr : SbpWord 32) : UState :=
  let st   := u_arch us in
  let ir   := u_ir us in
  let a    := u_a us in
  let b    := u_b us in
  let acc  := st_acc W st in
  let beta := st_beta W st in
  match u_phase us with
  | PhFetch =>
      mk_ustate st PhRead1 instr
                (u_a us) (u_b us) (u_res us) (u_res2 us) (u_beta' us)
                false false false false
  | PhRead1 =>
      mk_ustate st PhRead2 ir
                (reg_read W HW st (dec_rs1 ir))
                (u_b us) (u_res us) (u_res2 us) (u_beta' us)
                false false false false
  | PhRead2 =>
      mk_ustate st PhExec ir
                a (reg_read W HW st (dec_rs2 ir))
                (u_res us) (u_res2 us) (u_beta' us)
                false false false false
  | PhExec =>
      match decode_instr ir with
      | Some (IOp1 op) =>
          mk_ustate st PhWriteback ir a b
                    (exec_op1 W HW op a) acc beta
                    true false false true
      | Some (IOp2 op) =>
          mk_ustate st PhWriteback ir a b
                    (exec_op2 W HW op a b) acc beta
                    true false false true
      | Some (IOp3 op) =>
          let res := exec_op3 W HW op a b acc in
          mk_ustate st PhWriteback ir a b
                    res res beta
                    true true false true
      | Some (IROp2 op) =>
          let r := exec_rop2 W HW op a b beta in
          mk_ustate st PhWriteback ir a b
                    (rb_word W r) acc (rb_beta W r)
                    true false true true
      | Some (IROp3 op) =>
          let r := exec_rop3 W HW op a b acc beta in
          mk_ustate st PhWriteback ir a b
                    (rb_word W r) (rb_word W r) (rb_beta W r)
                    true true true true
      | Some (ICOp2 op) =>
          let z := exec_cop2 W HW op (a, b) (acc, beta) in
          mk_ustate st PhWriteback ir a b
                    (fst z) (snd z) beta
                    true true false true
      | Some (IPred1 op) =>
          mk_ustate st PhWriteback ir a b
                    (bool_to_sw W HW (exec_pred1 W op a)) acc beta
                    true false false true
      | Some (IConst c) =>
          mk_ustate st PhWriteback ir a b
                    (exec_const W HW c) acc beta
                    true false false true
      | Some IXnorSign =>
          mk_ustate st PhWriteback ir a b
                    (bool_to_sw W HW (exec_xnor_sign W a b)) acc beta
                    true false false true
      | Some IClassify =>
          mk_ustate st PhWriteback ir a b
                    (class_to_sw W HW (exec_classify W a)) acc beta
                    true false false true
      | Some ISign =>
          mk_ustate st PhWriteback ir a b
                    (sign_to_sw W HW (exec_sign W a)) acc beta
                    true false false true
      | None =>
          mk_ustate st PhWriteback ir a b
                    (u_res us) acc beta
                    false false false false
      end
  | PhWriteback =>
      let pc'   := pc_inc4 W HW (st_pc W st) in
      let cyc'  := ctr_inc W HW (st_mcycle W st) in
      let ins'  := if u_valid us then ctr_inc W HW (st_minstret W st)
                   else st_minstret W st in
      let beta' := if u_we_beta us then u_beta' us else beta in
      let acc'  := if u_we_acc us  then u_res2 us  else acc in
      let regs' := if u_we us      then reg_write W st (dec_rd ir) (u_res us)
                   else st_regs W st in
      let st'   := mk_ibex_state W pc' cyc' ins' beta' acc' regs' in
      mk_ustate st' PhFetch ir a b
                (u_res us) (u_res2 us) (u_beta' us)
                false false false false
  end.

(** Run all 5 micro-cycles for a single macro-instruction. *)
Definition urun_instr (st : IbexState W) (instr : SbpWord 32) : UState :=
  let s1 := ustep (uinit st) instr in
  let s2 := ustep s1 instr in
  let s3 := ustep s2 instr in
  let s4 := ustep s3 instr in
  ustep s4 instr.

(** ========================================================================= *)
(** 3. REFINEMENT & INVARIANT THEOREMS                                        *)
(** ========================================================================= *)

(** Main Refinement Theorem: 5 cycles of the microcode sequencer produce the
    EXACT same architectural state as `ibex_step`, for every instruction
    (all 11 `SbpInstr` constructors and invalid `None`). *)
Theorem microcode_refines_ibex_step : forall (st : IbexState W) (instr : SbpWord 32),
  let final := urun_instr st instr in
  u_phase final = PhFetch /\
  u_arch final = ibex_step W HW st instr.
Proof.
  intros st instr final.
  unfold final, urun_instr.
  set (s1 := ustep (uinit st) instr).
  assert (Hs1 : u_phase s1 = PhRead1 /\ u_arch s1 = st /\ u_ir s1 = instr)
    by (unfold s1, ustep, uinit; cbn; repeat split; reflexivity).
  destruct Hs1 as [Hp1 [Ha1 Hir1]].
  set (s2 := ustep s1 instr).
  assert (Hs2 : u_phase s2 = PhRead2 /\ u_arch s2 = st /\ u_ir s2 = instr /\
                u_a s2 = reg_read W HW st (dec_rs1 instr))
    by (unfold s2, ustep; rewrite Hp1, Ha1, Hir1; cbn; repeat split; reflexivity).
  destruct Hs2 as [Hp2 [Ha2 [Hir2 Ha_v]]].
  set (s3 := ustep s2 instr).
  assert (Hs3 : u_phase s3 = PhExec /\ u_arch s3 = st /\ u_ir s3 = instr /\
                u_a s3 = reg_read W HW st (dec_rs1 instr) /\
                u_b s3 = reg_read W HW st (dec_rs2 instr))
    by (unfold s3, ustep; rewrite Hp2, Ha2, Hir2, Ha_v; cbn; repeat split; reflexivity).
  destruct Hs3 as [Hp3 [Ha3 [Hir3 [Ha3_v Hb3_v]]]].
  cbv zeta. fold s1 s2 s3.
  change (ustep (ustep s3 instr) instr) with (ustep (ustep s3 instr) instr).
  assert (Hstep4 : forall s,
    u_phase s = PhExec -> u_arch s = st -> u_ir s = instr ->
    u_a s = reg_read W HW st (dec_rs1 instr) ->
    u_b s = reg_read W HW st (dec_rs2 instr) ->
    u_phase (ustep (ustep s instr) instr) = PhFetch /\
    u_arch (ustep (ustep s instr) instr) = ibex_step W HW st instr).
  { intros s Hp Ha Hir Hav Hbv.
    remember (ustep s instr) as s4 eqn:Hs4.
    unfold ustep in Hs4. rewrite Hp, Ha, Hir, Hav, Hbv in Hs4.
    destruct (decode_instr instr) as [op |] eqn:Ed; [destruct op |];
      cbn [u_phase u_arch u_ir u_a u_b u_res u_res2 u_beta'
           u_we u_we_acc u_we_beta u_valid] in Hs4;
      rewrite Hs4; unfold ustep, ibex_step; rewrite Ed;
      cbn [u_phase u_arch u_ir u_a u_b u_res u_res2 u_beta'
           u_we u_we_acc u_we_beta u_valid];
      split; reflexivity. }
  exact (Hstep4 s3 Hp3 Ha3 Hir3 Ha3_v Hb3_v).
Qed.

(** Corollary: architectural register `x0` remains `sw_zero` after any
    5-cycle microcode execution. *)
Theorem microcode_preserves_x0 : forall (st : IbexState W) (instr : SbpWord 32),
  reg_read W HW (u_arch (urun_instr st instr)) 0 = sw_zero W HW.
Proof.
  intros st instr. unfold reg_read. reflexivity.
Qed.

(** Corollary: invalid encodings never increment `minstret` or mutate regs. *)
Theorem microcode_invalid_preserves_regs : forall (st : IbexState W) (instr : SbpWord 32),
  decode_instr instr = None ->
  let st' := u_arch (urun_instr st instr) in
  st_minstret W st' = st_minstret W st /\
  st_regs W st' = st_regs W st /\
  st_acc W st' = st_acc W st /\
  st_beta W st' = st_beta W st.
Proof.
  intros st instr Hnone st'.
  destruct (microcode_refines_ibex_step st instr) as [_ Heq].
  fold st' in Heq. rewrite Heq.
  destruct (ibex_step_invalid_noop W HW st instr Hnone) as [_ [_ [Hi [Hb [Ha Hr]]]]].
  repeat split; assumption.
Qed.

End IbexMicrocode.
