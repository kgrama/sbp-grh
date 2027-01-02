(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12H_RebaseStateSpace.v — the state-space stack, and word operations the
    other stacks share.

    Every value is an SBP16 word (P12B1).
      wexp       e^w: the number w is the displacement from 1.0
      wsoftplus  ln (1 + e^w). Below -1 its log is w plus a cubic in e^w,
                 which keeps the relative precision of a small time step
      wgelu      w * sigmoid (1.702 w), the sigmoid form of GELU
      wgelut     the tanh form of GELU, w (1 + tanh z) / 2 with
                 z = sqrt (2 / pi) (w + 0.044715 w^3); that factor is
                 sigmoid (2 z) (gelut_sig)
      wtanh      polar: the side of the sign mirror stays, and the position
                 moves by ln (tanh |x| / |x|). The distance from 1.0 of
                 tanh |x| is that of 1 - e^-2|x| less that of 1 + e^-2|x|, the
                 two readings of one gap
      wcenter    the distance from the mean; wnorm of it is LayerNorm, and
                 GroupNorm over the entries of one group
      sstep      one entry of a state: s' = e^(- a dt) s + dt b x
      sread      the output: c . s + d x

    Proved: finite words in, finite words out; the value of wexp while it
    keeps base e (real); wtanh of NOT w is NOT of wtanh w, and its position is
    within the errors P12D takes as hypotheses.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List Bool.
From SBP Require Import P85s_HeterodyneSum P85d_HeterodyneDifference P96c_CFChain
                        P12A_RebaseAccWord P12B_RebaseGemmWord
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

(** 2 z from the number. Past 16 nepers either way the factor no longer
    changes a word that a code can tell. *)
Definition gelut_arg (n : Z) : Z :=
  let m := Z.max (- (16 * Q11)) (Z.min (16 * Q11) n) in
  let cube := kdiv (m * m) Q11 in
  let z := rdiv (m * (1000000 * Q11 + 44715 * cube)) (1000000 * Q11) in
  rdiv (1595769 * z) 1000000.
Definition gelut_pos (n : Z) : Z := logsig sum16 (gelut_arg n).
Definition wgelut (w : word) : word :=
  match w with Sent _ => w | On c b => wput (up16 c) (disp16 c b + gelut_pos (wnum w)) end.

(** The position of tanh |x| from that of |x|. Under 1/32 they differ by less
    than one code; from 1/2 up the number alone gives it (P12D). *)
Definition tanh_pos (p : Z) : Z :=
  let v := unlog p in
  if v <? 64 then p
  else if v <? 1024 then p + tanh_rel sum16 dif16 ln16 v
  else dif16 (2 * v) - sum16 (2 * v).
Definition wtanh (w : word) : word :=
  match w with Sent _ => w | On c b => wput (up16 c) (tanh_pos (disp16 c b)) end.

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

Lemma wgelut_fin : forall w, fin w -> fin (wgelut w).
Proof. intros [c | c b] H; [exact H | apply wput_fin]. Qed.

Lemma wtanh_fin : forall w, fin w -> fin (wtanh w).
Proof. intros [c | c b] H; [exact H | apply wput_fin]. Qed.

(** Only the side tells tanh (- x) from tanh x. *)
Theorem wtanh_neg : forall w, fin w -> wtanh (wneg w) = wneg (wtanh w).
Proof.
  intros [c | c b] H; cbn [fin] in H; [subst c; reflexivity |].
  destruct (wneg_mirror c b H) as [E [U [D _]]]. rewrite E. cbn [wtanh]. rewrite U, D.
  unfold wput. cbv zeta. cbn [wneg].
  destruct (up16 c); cbn [negb]; [reflexivity |]. f_equal. unfold flip. ring.
Qed.

Theorem wtanh_side : forall c b, up16 (code (wtanh (On c b))) = up16 c.
Proof.
  intros c b. cbn [wtanh].
  destruct (wput_spec (up16 c) (tanh_pos (disp16 c b))) as [k [r [-> [_ [U _]]]]]. exact U.
Qed.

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

(** ** 5. The values of wexp and wtanh *)

Open Scope R_scope.

Theorem wexp_val : forall w, (Z.abs (wnum w) <= room)%Z -> wval (wexp w) = exp (nep (wnum w)).
Proof.
  intros w H. unfold wexp.
  destruct (wput_spec true (wnum w)) as [c [b [E [_ [U _]]]]].
  rewrite E. cbn [wval]. rewrite (disp_put _ _ c b H E). unfold side. rewrite U. ring.
Qed.

(** The factor of the tanh form of GELU is a sigmoid. *)
Theorem gelut_sig : forall z, (1 + tanh z) / 2 = rsig (2 * z).
Proof.
  intros z. unfold rsig, tanh, sinh, cosh.
  pose proof (exp_pos z) as P. pose proof (exp_pos (- z)) as M.
  replace (exp (- (2 * z))) with (exp (- z) * / exp z).
  - field. split; lra.
  - rewrite <- exp_Ropp, <- exp_plus. f_equal. ring.
Qed.

Section TanhErr.
Variables En Ed El : R.
Hypothesis Hn : forall g, (0 <= g)%Z -> Rabs (IZR (sum16 g) - NP * corr_sum (nep g)) <= En.
Hypothesis Hd : forall g, (0 < g)%Z -> Rabs (IZR (dif16 g) - NP * corr_diff (nep g)) <= Ed.
Hypothesis Hl : forall g, (0 < g)%Z -> Rabs (IZR (ln16 g) - NP * ln (nep g)) <= El.

(** From 1/2 up: the position of tanh itself. *)
Theorem tanh_pos_far : forall p, (1024 <= unlog p)%Z ->
  Rabs (IZR (tanh_pos p) - NP * ln (tanh (nep (unlog p)))) <= Ed + En.
Proof.
  intros p H. unfold tanh_pos. cbv zeta.
  destruct (Z.ltb_spec (unlog p) 64); [lia |]. destruct (Z.ltb_spec (unlog p) 1024); [lia |].
  apply tanh_err; [exact Hn | exact Hd | lia].
Qed.

(** From 1/32 to 1/2: what is added to the position of |x|. *)
Theorem tanh_pos_near : forall p, (64 <= unlog p < 1024)%Z ->
  Rabs (IZR (tanh_pos p - p) - NP * ln (tanh (nep (unlog p)) / nep (unlog p))) <= Ed + En + 2 * El.
Proof.
  intros p H. unfold tanh_pos. cbv zeta.
  destruct (Z.ltb_spec (unlog p) 64); [lia |]. destruct (Z.ltb_spec (unlog p) 1024); [| lia].
  rewrite Z.add_simpl_l. apply tanh_rel_err; [exact Hn | exact Hd | exact Hl | lia].
Qed.
End TanhErr.
