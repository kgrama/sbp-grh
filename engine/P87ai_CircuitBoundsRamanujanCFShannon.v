(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ai_CircuitBoundsRamanujanCFShannon.v — Concrete DAG Boolean Circuit
 *   Model (Wire Sharing), FWHT Parseval Energy, Constructive Shannon
 *   Exponential Circuit Lower Bound, and 5-Bit Corollary
 *
 *  Shannon / DAG-circuit submodule for [P87ai_CircuitBoundsRamanujanCF].
 *  Strictly at or below `P87ae` (ZERO `P108+` imports, ZERO `Admitted`, ZERO
 *  custom `Axiom`, ZERO `Parameter`, ZERO `vm_compute`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N17_SiegelPigeonholeLine
                        N22_HadamardLine
                        P03e_HalfSpacePolyhedron
                        P87ai_CircuitBoundsRamanujanCFCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 6. CONCRETE DAG BOOLEAN CIRCUIT MODEL (WIRE SHARING) & FWHT PARSEVAL      *)
(** ========================================================================= *)

Inductive DagGate : Type :=
| DG_Const : bool -> DagGate
| DG_Input : nat -> DagGate
| DG_Not   : nat -> DagGate
| DG_And   : nat -> nat -> DagGate
| DG_Or    : nat -> nat -> DagGate.

Definition dag_eval_gate (env : nat -> bool) (wires : list bool) (g : DagGate) : bool :=
  match g with
  | DG_Const b => b
  | DG_Input i => env i
  | DG_Not w => negb (nth w wires false)
  | DG_And w1 w2 => andb (nth w1 wires false) (nth w2 wires false)
  | DG_Or  w1 w2 => orb  (nth w1 wires false) (nth w2 wires false)
  end.

Fixpoint dag_eval_wires_aux (env : nat -> bool) (acc : list bool) (gs : list DagGate) : list bool :=
  match gs with
  | [] => acc
  | g :: rest => dag_eval_wires_aux env (acc ++ [dag_eval_gate env acc g]) rest
  end.

Definition dag_eval_out (env : nat -> bool) (gs : list DagGate) : bool :=
  nth (length gs - 1) (dag_eval_wires_aux env [] gs) false.

Definition dag_truth_pm1 (W : nat) (gs : list DagGate) : list Z :=
  map (fun x : nat =>
         if dag_eval_out (fun i => Nat.testbit x i) gs then 1%Z else (- 1)%Z)
      (seq 0 (Nat.pow 2 W)).

Lemma sum_sq_Z_pm1_list : forall (l : list Z),
  Forall (fun z => z = 1%Z \/ z = (- 1)%Z) l ->
  sum_sq_Z l = Z.of_nat (length l).
Proof.
  intros l Hl. induction Hl as [| z rest Hz Hrest IH]; cbn [sum_sq_Z length]; [reflexivity |].
  rewrite IH, Nat2Z.inj_succ.
  destruct Hz as [-> | ->]; lia.
Qed.

(** Exact FWHT Parseval energy of ANY concrete DAG Boolean circuit on [W]
    inputs: its [+-1] truth table has length [2^W] and spectral Parseval energy
    [sum_sq_Z (fwht W tt) = 2^W * 2^W]. *)
Theorem dag_circuit_fwht_parseval : forall (W : nat) (gs : list DagGate),
  let tt := dag_truth_pm1 W gs in
  length tt = Nat.pow 2 W /\
  sum_sq_Z tt = (2 ^ Z.of_nat W)%Z /\
  sum_sq_Z (fwht W tt) = (2 ^ Z.of_nat W * 2 ^ Z.of_nat W)%Z.
Proof.
  intros W gs tt.
  assert (Hlen : length tt = Nat.pow 2 W).
  { unfold tt, dag_truth_pm1. rewrite length_map, length_seq. reflexivity. }
  assert (Hpm1 : Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt).
  { unfold tt, dag_truth_pm1. apply Forall_map, Forall_forall.
    intros x _. destruct (dag_eval_out (fun i => Nat.testbit x i) gs); [left | right]; reflexivity. }
  assert (Hpow : Z.of_nat (Nat.pow 2 W) = (2 ^ Z.of_nat W)%Z).
  { rewrite Nat2Z.inj_pow. reflexivity. }
  assert (Hsq : sum_sq_Z tt = (2 ^ Z.of_nat W)%Z).
  { rewrite sum_sq_Z_pm1_list by exact Hpm1. rewrite Hlen, Hpow. reflexivity. }
  split; [exact Hlen |].
  split; [exact Hsq |].
  rewrite (fwht_parseval W tt Hlen), Hsq. reflexivity.
Qed.

(** ========================================================================= *)
(** 7. CONSTRUCTIVE SHANNON EXPONENTIAL CIRCUIT LOWER BOUND & 5-BIT COROLLARY *)
(** ========================================================================= *)

Definition wf_dag_gate (W S : nat) (g : DagGate) : Prop :=
  match g with
  | DG_Const _ => True
  | DG_Input i => (i < W)%nat
  | DG_Not w => (w < S)%nat
  | DG_And w1 w2 => (w1 < S /\ w2 < S)%nat
  | DG_Or w1 w2 => (w1 < S /\ w2 < S)%nat
  end.

Definition wf_dag_circuit (W S : nat) (gs : list DagGate) : Prop :=
  (length gs <= S)%nat /\ Forall (wf_dag_gate W S) gs.

Definition all_dag_gates (W S : nat) : list DagGate :=
  [DG_Const false; DG_Const true] ++
  map DG_Input (seq 0 W) ++
  map DG_Not (seq 0 S) ++
  flat_map (fun w1 => map (DG_And w1) (seq 0 S)) (seq 0 S) ++
  flat_map (fun w1 => map (DG_Or w1) (seq 0 S)) (seq 0 S).

Lemma length_flat_map_le : forall {A B : Type} (f : A -> list B) (M : nat) (l : list A),
  Forall (fun x => (length (f x) <= M)%nat) l ->
  (length (flat_map f l) <= length l * M)%nat.
Proof.
  intros A B f M l H.
  induction H as [| x xs Hx Hxs IH]; cbn [flat_map length]; [lia |].
  rewrite length_app. lia.
Qed.

Lemma all_dag_gates_length : forall W S : nat,
  length (all_dag_gates W S) = (2 + W + S + 2 * S * S)%nat.
Proof.
  intros W S. unfold all_dag_gates.
  rewrite !length_app, !length_map.
  rewrite (length_flat_map_const _ S (seq 0 S))
    by (intro w1; rewrite length_map, length_seq; reflexivity).
  rewrite (length_flat_map_const _ S (seq 0 S))
    by (intro w1; rewrite length_map, length_seq; reflexivity).
  rewrite !length_seq.
  cbn [length]. ring.
Qed.

Lemma wf_dag_gate_in_all : forall W S g,
  wf_dag_gate W S g -> In g (all_dag_gates W S).
Proof.
  intros W S g Hg.
  unfold all_dag_gates.
  destruct g as [b | i | w | w1 w2 | w1 w2]; simpl in Hg.
  - destruct b; simpl; auto.
  - rewrite !in_app_iff. right; left.
    apply in_map_iff. exists i. split; [reflexivity | apply in_seq; lia].
  - rewrite !in_app_iff. right; right; left.
    apply in_map_iff. exists w. split; [reflexivity | apply in_seq; lia].
  - rewrite !in_app_iff. right; right; right; left.
    apply in_flat_map. exists w1. split; [apply in_seq; lia |].
    apply in_map_iff. exists w2. split; [reflexivity | apply in_seq; lia].
  - rewrite !in_app_iff. right; right; right; right.
    apply in_flat_map. exists w1. split; [apply in_seq; lia |].
    apply in_map_iff. exists w2. split; [reflexivity | apply in_seq; lia].
Qed.

Fixpoint all_lists_of_len {A : Type} (elems : list A) (k : nat) : list (list A) :=
  match k with
  | O => [[]]
  | Datatypes.S k' => flat_map (fun x => map (cons x) (all_lists_of_len elems k')) elems
  end.

Lemma all_lists_of_len_length : forall {A : Type} (elems : list A) (k : nat),
  length (all_lists_of_len elems k) = Nat.pow (length elems) k.
Proof.
  intros A elems k.
  induction k as [| k' IH]; cbn [all_lists_of_len Nat.pow]; [reflexivity |].
  rewrite (length_flat_map_const _ (length (all_lists_of_len elems k'))).
  - rewrite IH. reflexivity.
  - intro x. rewrite length_map. reflexivity.
Qed.

Lemma all_lists_of_len_complete : forall {A : Type} (elems : list A) (k : nat) (l : list A),
  length l = k ->
  Forall (fun x => In x elems) l ->
  In l (all_lists_of_len elems k).
Proof.
  intros A elems k l Hlen Hall.
  revert k Hlen.
  induction Hall as [| x xs Hx Hxs IH]; intros k Hlen.
  - cbn [length] in Hlen. subst k. cbn [all_lists_of_len]. left; reflexivity.
  - destruct k as [| k']; [cbn [length] in Hlen; discriminate |].
    cbn [length] in Hlen. injection Hlen as Hlen'.
    cbn [all_lists_of_len].
    apply in_flat_map. exists x. split; [exact Hx |].
    apply in_map_iff. exists xs. split; [reflexivity | exact (IH k' Hlen')].
Qed.

Definition all_dag_circuits_le (W S : nat) : list (list DagGate) :=
  flat_map (all_lists_of_len (all_dag_gates W S)) (seq 0 (Datatypes.S S)).

Lemma all_dag_circuits_le_complete : forall W S gs,
  wf_dag_circuit W S gs -> In gs (all_dag_circuits_le W S).
Proof.
  intros W S gs [Hlen Hall].
  unfold all_dag_circuits_le.
  apply in_flat_map. exists (length gs).
  split; [apply in_seq; lia |].
  apply all_lists_of_len_complete; [reflexivity |].
  eapply Forall_impl; [| exact Hall].
  intros g Hg. apply wf_dag_gate_in_all; exact Hg.
Qed.

Lemma all_dag_circuits_le_length : forall W S : nat,
  (length (all_dag_circuits_le W S) <= (S + 1) * Nat.pow (2 + W + S + 2 * S * S) S)%nat.
Proof.
  intros W S. unfold all_dag_circuits_le.
  eapply Nat.le_trans.
  - apply (length_flat_map_le _ (Nat.pow (2 + W + S + 2 * S * S) S)).
    apply Forall_forall. intros k Hk.
    apply in_seq in Hk.
    rewrite all_lists_of_len_length, all_dag_gates_length.
    apply Nat.pow_le_mono_r; lia.
  - rewrite length_seq.
    replace (Datatypes.S S) with (S + 1)%nat by lia.
    apply Nat.le_refl.
Qed.

Fixpoint all_pm1_tables (len : nat) : list (list Z) :=
  match len with
  | O => [[]]
  | Datatypes.S len' =>
      map (cons 1%Z) (all_pm1_tables len') ++
      map (cons (- 1)%Z) (all_pm1_tables len')
  end.

Lemma all_pm1_tables_length : forall len : nat,
  length (all_pm1_tables len) = Nat.pow 2 len.
Proof.
  induction len as [| len' IH]; cbn [all_pm1_tables Nat.pow]; [reflexivity |].
  rewrite length_app, !length_map, IH. lia.
Qed.

Lemma NoDup_map_cons : forall {A : Type} (a : A) (l : list (list A)),
  NoDup l -> NoDup (map (cons a) l).
Proof.
  intros A a l Hnd.
  induction Hnd as [| x xs Hnin Hnd IH]; cbn [map]; constructor.
  - intro Hin. apply in_map_iff in Hin as [y [Heq Hy]].
    injection Heq as Hyx. subst y. exact (Hnin Hy).
  - exact IH.
Qed.

Lemma all_pm1_tables_NoDup : forall len : nat,
  NoDup (all_pm1_tables len).
Proof.
  induction len as [| len' IH]; cbn [all_pm1_tables].
  - constructor; [intro H; inversion H | constructor].
  - apply NoDup_app.
    + apply NoDup_map_cons; exact IH.
    + apply NoDup_map_cons; exact IH.
    + intros tt H1 H2.
      apply in_map_iff in H1 as [t1 [Heq1 _]].
      apply in_map_iff in H2 as [t2 [Heq2 _]].
      rewrite <- Heq1 in Heq2. discriminate.
Qed.

Lemma all_pm1_tables_spec : forall len : nat,
  Forall (fun tt => length tt = len /\ Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt)
         (all_pm1_tables len).
Proof.
  induction len as [| len' IH]; cbn [all_pm1_tables].
  - constructor; [split; [reflexivity | constructor] | constructor].
  - apply Forall_app; split; apply Forall_map.
    + eapply Forall_impl; [| exact IH].
      intros tt [Hlen Hpm]. split; [cbn [length]; lia |].
      constructor; [left; reflexivity | exact Hpm].
    + eapply Forall_impl; [| exact IH].
      intros tt [Hlen Hpm]. split; [cbn [length]; lia |].
      constructor; [right; reflexivity | exact Hpm].
Qed.

Lemma pigeonhole_not_in_list : forall (U L : list (list Z)),
  NoDup U ->
  (length L < length U)%nat ->
  exists x, In x U /\ ~ In x L.
Proof.
  intro U. induction U as [| x U' IH]; intros L Hnd Hlt.
  - cbn [length] in Hlt. lia.
  - inversion Hnd as [| ? ? Hnin Hnd']; subst.
    destruct (in_dec (list_eq_dec Z.eq_dec) x L) as [Hxin | Hxnin].
    + destruct (in_split x L Hxin) as [L1 [L2 HL]].
      assert (Hlt' : (length (L1 ++ L2) < length U')%nat).
      { rewrite HL in Hlt. rewrite length_app in Hlt.
        cbn [length] in Hlt. rewrite length_app. lia. }
      destruct (IH (L1 ++ L2) Hnd' Hlt') as [y [HyU HyL]].
      exists y. split; [right; exact HyU |].
      rewrite HL. intro Hyin.
      rewrite in_app_iff in Hyin. cbn [In] in Hyin.
      destruct Hyin as [Hy1 | [Heq | Hy2]].
      * apply HyL. rewrite in_app_iff. left; exact Hy1.
      * subst y. exact (Hnin HyU).
      * apply HyL. rewrite in_app_iff. right; exact Hy2.
    + exists x. split; [left; reflexivity | exact Hxnin].
Qed.

(** Constructive Shannon Exponential Circuit Lower Bound: whenever the number of
    well-formed [DagGate] circuits of size [<= S] on [W] inputs is strictly
    less than [2^(2^W)], there exists a [+-1] truth table [tt] of length [2^W]
    with full FWHT Parseval energy [(2^W)^2] that NO well-formed [DagGate]
    circuit of size [<= S] computes. *)
Theorem shannon_dag_circuit_lower_bound :
  forall W S : nat,
  ((S + 1) * Nat.pow (2 + W + S + 2 * S * S) S < Nat.pow 2 (Nat.pow 2 W))%nat ->
  exists tt : list Z,
    length tt = Nat.pow 2 W /\
    Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt /\
    sum_sq_Z (fwht W tt) = (2 ^ Z.of_nat W * 2 ^ Z.of_nat W)%Z /\
    forall gs : list DagGate, wf_dag_circuit W S gs -> dag_truth_pm1 W gs <> tt.
Proof.
  intros W S Hcnt.
  set (U := all_pm1_tables (Nat.pow 2 W)).
  set (L := map (dag_truth_pm1 W) (all_dag_circuits_le W S)).
  assert (HndU : NoDup U) by apply all_pm1_tables_NoDup.
  assert (HlenLU : (length L < length U)%nat).
  { unfold L, U. rewrite length_map, all_pm1_tables_length.
    pose proof (all_dag_circuits_le_length W S) as Hle. lia. }
  destruct (pigeonhole_not_in_list U L HndU HlenLU) as [tt [HttU HttL]].
  pose proof (proj1 (Forall_forall _ U) (all_pm1_tables_spec (Nat.pow 2 W)) tt HttU)
    as [Hlen Hpm1].
  assert (Hpow : Z.of_nat (Nat.pow 2 W) = (2 ^ Z.of_nat W)%Z).
  { rewrite Nat2Z.inj_pow. reflexivity. }
  assert (Hsq : sum_sq_Z tt = (2 ^ Z.of_nat W)%Z).
  { rewrite sum_sq_Z_pm1_list by exact Hpm1. rewrite Hlen, Hpow. reflexivity. }
  exists tt.
  split; [exact Hlen |].
  split; [exact Hpm1 |].
  split; [rewrite (fwht_parseval W tt Hlen), Hsq; reflexivity |].
  intros gs Hwf Heq.
  apply HttL. unfold L. rewrite <- Heq.
  apply in_map. apply all_dag_circuits_le_complete. exact Hwf.
Qed.

Corollary shannon_hard_table_matches_circuit_parseval :
  forall W S : nat,
  ((S + 1) * Nat.pow (2 + W + S + 2 * S * S) S < Nat.pow 2 (Nat.pow 2 W))%nat ->
  exists tt : list Z,
    length tt = Nat.pow 2 W /\
    Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt /\
    (forall gs : list DagGate,
       sum_sq_Z (fwht W tt) = sum_sq_Z (fwht W (dag_truth_pm1 W gs))) /\
    (forall gs : list DagGate, wf_dag_circuit W S gs -> dag_truth_pm1 W gs <> tt).
Proof.
  intros W S Hcnt.
  destruct (shannon_dag_circuit_lower_bound W S Hcnt) as [tt [Hlen [Hpm [Hpars Hunc]]]].
  exists tt. split; [exact Hlen |]. split; [exact Hpm |]. split.
  - intro gs. rewrite Hpars.
    symmetry. exact (proj2 (proj2 (dag_circuit_fwht_parseval W gs))).
  - exact Hunc.
Qed.

Lemma shannon_5bit_counting_ineq :
  (4 * Nat.pow (2 + 5 + 3 + 2 * 3 * 3) 3 < Nat.pow 2 (Nat.pow 2 5))%nat.
Proof.
  assert (H2_5 : Nat.pow 2 5 = 32%nat) by reflexivity.
  assert (H2_10 : Nat.pow 2 10 = 1024%nat) by reflexivity.
  assert (H2_12 : Nat.pow 2 12 = (4 * Nat.pow 2 10)%nat).
  { change 12%nat with (2 + 10)%nat. rewrite Nat.pow_add_r. reflexivity. }
  assert (H2_32 : Nat.pow 2 32 = (Nat.pow 2 10 * Nat.pow 2 10 * Nat.pow 2 12)%nat).
  { change 32%nat with ((10 + 10) + 12)%nat. rewrite !Nat.pow_add_r. reflexivity. }
  assert (Hbase : (2 + 5 + 3 + 2 * 3 * 3)%nat = 28%nat) by reflexivity.
  rewrite H2_5, H2_32, H2_12, H2_10, Hbase.
  change (Nat.pow 28 3) with (28 * (28 * (28 * 1)))%nat.
  nia.
Qed.

(** Concrete 5-bit Shannon Lower Bound + Explicit [circuit_lower_polyhedron]
    Bridge: proves `4 * 28^3 < 2^32` without unfolding `2^32` into unary
    `nat`, extracts a 5-bit `+-1` truth table with full FWHT Parseval energy
    `32 * 32` uncomputable by any well-formed `DagGate` circuit of size `<= 3`
    (so minimum size is `>= 4`), and discharges `circuit_lower_polyhedron`
    at `S := INR 4`. *)
Theorem shannon_dag_5bit_lower_bound_and_polyhedron :
  (4 * Nat.pow (2 + 5 + 3 + 2 * 3 * 3) 3 < Nat.pow 2 (Nat.pow 2 5))%nat /\
  (exists tt : list Z,
     length tt = 32%nat /\
     Forall (fun z => z = 1%Z \/ z = (- 1)%Z) tt /\
     sum_sq_Z (fwht 5 tt) = (32 * 32)%Z /\
     (forall gs : list DagGate, wf_dag_circuit 5 3 gs -> dag_truth_pm1 5 gs <> tt) /\
     (forall gs : list DagGate, Forall (wf_dag_gate 5 3) gs -> dag_truth_pm1 5 gs = tt -> (4 <= length gs)%nat)) /\
  (forall n_pow c_gap : R,
     0 < n_pow -> n_pow * exp c_gap <= INR 4 ->
     exists u_S u_p,
       in_polyhedron (circuit_lower_polyhedron (INR 4) n_pow c_gap) [u_S; u_p]).
Proof.
  split; [exact shannon_5bit_counting_ineq |].
  split.
  - destruct (shannon_dag_circuit_lower_bound 5 3 shannon_5bit_counting_ineq)
      as [tt [Hlen [Hpm [Hpars Hunc]]]].
    assert (H2_5 : Nat.pow 2 5 = 32%nat) by reflexivity.
    assert (H2Z_5 : (2 ^ Z.of_nat 5 = 32)%Z) by reflexivity.
    rewrite H2_5 in Hlen.
    rewrite H2Z_5 in Hpars.
    exists tt.
    split; [exact Hlen |].
    split; [exact Hpm |].
    split; [exact Hpars |].
    split; [exact Hunc |].
    intros gs Hwf Heq.
    destruct (Nat.le_gt_cases (length gs) 3) as [Hle3 | Hgt3]; [| lia].
    exfalso. apply (Hunc gs); [split; assumption | exact Heq].
  - intros n_pow c_gap Hnp Hbd.
    assert (HS4 : 0 < INR 4) by (apply lt_0_INR; lia).
    apply (proj2 (circuit_lower_bound_gap_polyhedron_iff (INR 4) n_pow c_gap HS4 Hnp)).
    exact Hbd.
Qed.
