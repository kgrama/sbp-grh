(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12H_RebaseStateSpace.v — the state-space stack, and word operations the
    other stacks share.

    Every value is an SBP16 word (P12B1).
      wexp       e^w: the number w is the displacement from 1.0
      wsoftplus  ln (1 + e^w). Below -1 its log is w plus a cubic in e^w,
                 which keeps the relative precision of a small time step
      wgelu      w * sigmoid (1.702 w), the sigmoid form of GELU
      wcenter    the distance from the mean; wnorm of it is LayerNorm, and
                 GroupNorm over the entries of one group
      sstep      one entry of a state: s' = e^(- a dt) s + dt b x
      sread      the output: c . s + d x

    Proved: finite words in, finite words out, and the value of wexp while
    it keeps base e (real).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals List Bool.
From SBP Require Import P96c_CFChain P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P12C_RebaseSoftmax P12D_RebaseNonlin
                        P12E_RebaseTransformer P12F_RebaseDiffusion P12G_RebaseInfer.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Entry by entry. The _pos functions take the number, 2^11 to a unit,
    and give a position. *)

Definition wexp (w : word) : word := wput true (wnum w).

(** ln (ln (1 + u) / u) = - u/2 + 5/24 u^2 - u^3/8 + ..., u = e^n. *)
Definition soft_low (n : Z) : Z :=
  let u := unlog n in
  n - kdiv (u * (12 * Q11 * Q11 - 5 * u * Q11 + 3 * u * u)) (24 * Q11 * Q11).
Definition soft_pos (n : Z) : Z :=
  if n <=? - Q11 then soft_low n else ln16 (lsum sum16 n 0) - ln16 Q11.
Definition wsoftplus (w : word) : word := wput true (soft_pos (wnum w)).

Definition gelu_pos (n : Z) : Z := logsig sum16 (rdiv (1702 * n) 1000).
Definition wgelu (w : word) : word :=
  match w with Sent _ => w | On c b => wput (up16 c) (disp16 c b + gelu_pos (wnum w)) end.

Definition wsigmoid (w : word) : word := wput true (logsig sum16 (wnum w)).

Definition wrelu (w : word) : word :=
  match w with Sent _ => w | On c b => if up16 c then w else zero end.

(** ** 2. The mean *)

Fixpoint wpairs (l : list word) : list word :=
  match l with p :: q :: r => wadd p q :: wpairs r | _ => l end.
Fixpoint wtree (d : nat) (l : list word) : list word :=
  match d with O => l | S d' => wtree d' (wpairs l) end.
Definition wsum (l : list word) : word :=
  hd zero (wtree (Z.to_nat (Z.log2_up (Z.of_nat (length l)))) l).

Definition wmean (l : list word) : word :=
  wshift (- ln16 (Z.of_nat (length l) * Q11)) (wsum l).
Definition wcenter (l : list word) : list word :=
  let m := wneg (wmean l) in map (fun w => wadd w m) l.

(** ** 3. The state *)

Definition sstep (a dt b x s : word) : word :=
  wadd (wmul (wexp (wneg (wmul a dt))) s) (wmul (wmul dt b) x).
Definition sread (cs ss : list word) (d x : word) : word := wadd (wdot cs ss) (wmul d x).

(** ** 4. Everything stays finite *)

Lemma wexp_fin : forall w, fin (wexp w).
Proof. intros. apply wput_fin. Qed.

Lemma wsoftplus_fin : forall w, fin (wsoftplus w).
Proof. intros. apply wput_fin. Qed.

Lemma wsigmoid_fin : forall w, fin (wsigmoid w).
Proof. intros. apply wput_fin. Qed.

Lemma wgelu_fin : forall w, fin w -> fin (wgelu w).
Proof. intros [c | c b] H; [exact H | apply wput_fin]. Qed.

Lemma wrelu_fin : forall w, fin w -> fin (wrelu w).
Proof. intros [c | c b] H; [exact H |]. cbn [wrelu]. destruct (up16 c); [exact H | reflexivity]. Qed.

Lemma wpairs_fin : forall l, Forall fin l -> Forall fin (wpairs l).
Proof.
  intros l.
  assert (X : (Forall fin l -> Forall fin (wpairs l)) /\
              forall p, fin p -> Forall fin l -> Forall fin (wpairs (p :: l))); [| apply X].
  induction l as [| q l [IH1 IH2]].
  - split; [auto |]. intros p P H. constructor; assumption.
  - split.
    + intros H. inversion H; subst. apply IH2; assumption.
    + intros p P H. inversion H; subst. cbn [wpairs]. constructor; [| apply IH1; assumption].
      apply wadd_fin; assumption.
Qed.

Lemma wtree_fin : forall d l, Forall fin l -> Forall fin (wtree d l).
Proof. induction d as [| d IH]; intros l H; [exact H | apply IH, wpairs_fin, H]. Qed.

Theorem wmean_fin : forall l, Forall fin l -> fin (wmean l).
Proof.
  intros l H. unfold wmean, wsum. apply wshift_fin.
  destruct (wtree_fin (Z.to_nat (Z.log2_up (Z.of_nat (length l)))) l H) as [| w r W _];
    [reflexivity | exact W].
Qed.

(** Every step of the state, from any finite words. *)
Theorem sstep_fin : forall a dt b x s, fin dt -> fin b -> fin x -> fin s -> fin (sstep a dt b x s).
Proof.
  intros. apply wadd_fin; apply wmul_fin; try assumption; [apply wexp_fin |].
  apply wmul_fin; assumption.
Qed.

Theorem sread_fin : forall cs ss d x, Forall fin cs -> Forall fin ss -> fin d -> fin x ->
  fin (sread cs ss d x).
Proof. intros. apply wadd_fin; [apply wdot_fin | apply wmul_fin]; assumption. Qed.

(** ** 5. The value of wexp *)

Open Scope R_scope.

Theorem wexp_val : forall w, (Z.abs (wnum w) <= room)%Z -> wval (wexp w) = exp (nep (wnum w)).
Proof.
  intros w H. unfold wexp.
  destruct (wput_spec true (wnum w)) as [c [b [E [_ [U _]]]]].
  rewrite E. cbn [wval]. rewrite (disp_put _ _ c b H E). unfold side. rewrite U. ring.
Qed.
