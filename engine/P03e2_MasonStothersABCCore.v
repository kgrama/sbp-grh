(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03e2_MasonStothersABCCore.v — Univariate Polynomials over R,
 *   Formal Derivatives, and Horner Synthetic Division.
 *
 *  Extracted core from [P03e2_MasonStothersABC].
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Ranalysis1 Bool.
From SBP Require Import N27_RebaseIntegralLine.
Import ListNotations.

Open Scope R_scope.

Definition rpoly : Type := list R.

Fixpoint rpoly_eval (P : rpoly) (x : R) : R :=
  match P with
  | [] => 0
  | a :: rest => a + x * rpoly_eval rest x
  end.

Fixpoint rpoly_add (P Q : rpoly) : rpoly :=
  match P, Q with
  | [], _ => Q
  | _, [] => P
  | a :: Pr, b :: Qr => (a + b) :: rpoly_add Pr Qr
  end.

Fixpoint rpoly_scale (c : R) (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | a :: Pr => (c * a) :: rpoly_scale c Pr
  end.

Definition rpoly_sub (P Q : rpoly) : rpoly :=
  rpoly_add P (rpoly_scale (- 1) Q).

Fixpoint rpoly_mul_aux (P Q : rpoly) : rpoly :=
  match P with
  | [] => []
  | [a] => rpoly_scale a Q
  | a :: Ar => rpoly_add (rpoly_scale a Q) (0 :: rpoly_mul_aux Ar Q)
  end.

Definition rpoly_mul (P Q : rpoly) : rpoly :=
  match Q with
  | [] => []
  | _ => rpoly_mul_aux P Q
  end.

Fixpoint rpoly_deriv_shift (k : nat) (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | a :: rest => (INR k * a) :: rpoly_deriv_shift (S k) rest
  end.

Definition rpoly_deriv (P : rpoly) : rpoly :=
  match P with
  | [] => []
  | _ :: rest => rpoly_deriv_shift 1%nat rest
  end.

Fixpoint rpoly_pow (P : rpoly) (n : nat) : rpoly :=
  match n with
  | O => [1]
  | S k => rpoly_mul P (rpoly_pow P k)
  end.

Definition rpoly_eq (P Q : rpoly) : Prop :=
  forall x : R, rpoly_eval P x = rpoly_eval Q x.

Definition rpoly_divides (D P : rpoly) : Prop :=
  exists Q : rpoly, rpoly_eq P (rpoly_mul D Q).

Lemma rpoly_eval_add : forall P Q x,
  rpoly_eval (rpoly_add P Q) x = rpoly_eval P x + rpoly_eval Q x.
Proof.
  induction P as [| a Pr IH]; intros [| b Qr] x; simpl; try ring.
  rewrite IH; ring.
Qed.

Lemma rpoly_eval_scale : forall c P x,
  rpoly_eval (rpoly_scale c P) x = c * rpoly_eval P x.
Proof.
  intros c P. induction P as [| a Pr IH]; intro x; simpl; [ring | rewrite IH; ring].
Qed.

Lemma rpoly_eval_sub : forall P Q x,
  rpoly_eval (rpoly_sub P Q) x = rpoly_eval P x - rpoly_eval Q x.
Proof.
  intros P Q x. unfold rpoly_sub.
  rewrite rpoly_eval_add, rpoly_eval_scale. ring.
Qed.

Lemma rpoly_eval_mul_aux : forall P Q x,
  rpoly_eval (rpoly_mul_aux P Q) x = rpoly_eval P x * rpoly_eval Q x.
Proof.
  induction P as [| a [| b Br] IH]; intros Q x.
  - simpl; ring.
  - cbn [rpoly_mul_aux rpoly_eval]. rewrite rpoly_eval_scale. ring.
  - change (rpoly_mul_aux (a :: b :: Br) Q)
      with (rpoly_add (rpoly_scale a Q) (0 :: rpoly_mul_aux (b :: Br) Q)).
    rewrite rpoly_eval_add, rpoly_eval_scale.
    cbn [rpoly_eval]. rewrite IH. cbn [rpoly_eval]. ring.
Qed.

Lemma rpoly_eval_mul : forall P Q x,
  rpoly_eval (rpoly_mul P Q) x = rpoly_eval P x * rpoly_eval Q x.
Proof.
  intros P [| b Qr] x.
  - unfold rpoly_mul; cbn [rpoly_eval]; ring.
  - unfold rpoly_mul; apply rpoly_eval_mul_aux.
Qed.

Lemma rpoly_eval_pow : forall P n x,
  rpoly_eval (rpoly_pow P n) x = pow (rpoly_eval P x) n.
Proof.
  intros P n x. induction n as [| k IH].
  - cbn [rpoly_pow rpoly_eval pow]. ring.
  - cbn [rpoly_pow pow]. rewrite rpoly_eval_mul, IH. reflexivity.
Qed.

Lemma rpoly_add_length : forall P Q,
  length (rpoly_add P Q) = Nat.max (length P) (length Q).
Proof.
  induction P as [| a Pr IH]; intros [| b Qr]; simpl; try lia.
  rewrite IH. lia.
Qed.

Lemma rpoly_scale_length : forall c P,
  length (rpoly_scale c P) = length P.
Proof.
  intros c P. induction P as [| a Pr IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma rpoly_sub_length : forall P Q,
  length (rpoly_sub P Q) = Nat.max (length P) (length Q).
Proof.
  intros P Q. unfold rpoly_sub.
  rewrite rpoly_add_length, rpoly_scale_length. reflexivity.
Qed.

Lemma rpoly_deriv_shift_length : forall k P,
  length (rpoly_deriv_shift k P) = length P.
Proof.
  intros k P. revert k. induction P as [| a rest IH]; intro k; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma rpoly_deriv_length : forall P,
  length (rpoly_deriv P) = (length P - 1)%nat.
Proof.
  intros [| a rest]; simpl; [reflexivity | rewrite rpoly_deriv_shift_length; lia].
Qed.

Lemma rpoly_mul_nil_l : forall Q, rpoly_mul [] Q = [].
Proof.
  intros [| b Qr]; reflexivity.
Qed.

Lemma rpoly_mul_nil_r : forall P, rpoly_mul P [] = [].
Proof.
  intro P; reflexivity.
Qed.

Lemma rpoly_mul_nonnil : forall P Q,
  P <> [] -> Q <> [] -> rpoly_mul P Q <> [].
Proof.
  intros [| a [| b Br]] [| q Qr] HP HQ; try congruence; unfold rpoly_mul; simpl; congruence.
Qed.

Lemma rpoly_mul_length : forall P Q,
  P <> [] -> Q <> [] ->
  (length (rpoly_mul P Q) <= length P + length Q - 1)%nat.
Proof.
  intros P Q HP HQ. destruct Q as [| q Qr]; [contradiction |].
  unfold rpoly_mul.
  induction P as [| a Pr IH]; [contradiction |].
  destruct Pr as [| b Br].
  - cbn [rpoly_mul_aux]. rewrite rpoly_scale_length. simpl; lia.
  - change (rpoly_mul_aux (a :: b :: Br) (q :: Qr))
      with (rpoly_add (rpoly_scale a (q :: Qr)) (0 :: rpoly_mul_aux (b :: Br) (q :: Qr))).
    rewrite rpoly_add_length, rpoly_scale_length.
    cbn [length].
    assert (Hsub : (length (rpoly_mul_aux (b :: Br) (q :: Qr)) <=
                    length (b :: Br) + length (q :: Qr) - 1)%nat)
      by (apply IH; discriminate).
    cbn [length] in Hsub. lia.
Qed.

Lemma rpoly_mul_length_any : forall P Q,
  (length (rpoly_mul P Q) <= length P + length Q - 1)%nat.
Proof.
  intros [| a Pr] [| b Qr];
    [rewrite rpoly_mul_nil_l; simpl; lia
    | rewrite rpoly_mul_nil_l; simpl; lia
    | rewrite rpoly_mul_nil_r; simpl; lia
    | apply rpoly_mul_length; discriminate].
Qed.

Lemma rpoly_deriv_shift_S : forall k P x,
  rpoly_eval (rpoly_deriv_shift (S k) P) x =
  rpoly_eval (rpoly_deriv_shift k P) x + rpoly_eval P x.
Proof.
  intros k P. revert k. induction P as [| a rest IH]; intros k x;
    cbn [rpoly_deriv_shift rpoly_eval]; [ring |].
  rewrite IH, S_INR. ring.
Qed.

Lemma rpoly_deriv_shift_0 : forall P x,
  rpoly_eval (rpoly_deriv_shift 0 P) x = x * rpoly_eval (rpoly_deriv P) x.
Proof.
  intros [| a rest] x; simpl; [ring | ring].
Qed.

Lemma rpoly_deriv_cons : forall a rest x,
  rpoly_eval (rpoly_deriv (a :: rest)) x =
  rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x.
Proof.
  intros a rest x. cbn [rpoly_deriv].
  rewrite rpoly_deriv_shift_S, rpoly_deriv_shift_0. ring.
Qed.

Theorem rpoly_deriv_lim : forall P x,
  derivable_pt_lim (rpoly_eval P) x (rpoly_eval (rpoly_deriv P) x).
Proof.
  induction P as [| a rest IH]; intro x.
  - cbn [rpoly_eval rpoly_deriv].
    apply (derivable_pt_lim_ext_eq (fct_cte 0) _ x 0);
      [intro t; reflexivity | apply derivable_pt_lim_const].
  - rewrite rpoly_deriv_cons.
    assert (Hmul : derivable_pt_lim (fun t => t * rpoly_eval rest t) x
                     (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)).
    { apply (derivable_pt_lim_ext_eq (mult_fct id (rpoly_eval rest))).
      - intro t; reflexivity.
      - apply derivable_pt_lim_mult; [apply derivable_pt_lim_id | apply IH]. }
    assert (Hadd : derivable_pt_lim (fun t => a + t * rpoly_eval rest t) x
                     (0 + (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x))).
    { apply (derivable_pt_lim_ext_eq (plus_fct (fct_cte a) (fun t => t * rpoly_eval rest t))).
      - intro t; reflexivity.
      - apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | exact Hmul]. }
    apply (derivable_pt_lim_ext_eq (fun t => a + t * rpoly_eval rest t) (rpoly_eval (a :: rest)) x _).
    + intro t; reflexivity.
    + replace (rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)
        with (0 + (1 * rpoly_eval rest x + x * rpoly_eval (rpoly_deriv rest) x)) by ring.
      exact Hadd.
Qed.

(** Horner synthetic division by `(X - r)`. *)
Fixpoint rpoly_div_lin (P : rpoly) (r : R) : rpoly * R :=
  match P with
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: ((_ :: _) as rest) =>
      let '(Q', rem') := rpoly_div_lin rest r in
      (rem' :: Q', a + r * rem')
  end.

Theorem rpoly_div_lin_spec : forall P r,
  let (Q, rem) := rpoly_div_lin P r in
  (forall x, rpoly_eval P x = (x - r) * rpoly_eval Q x + rem) /\
  rem = rpoly_eval P r /\
  (length Q <= length P - 1)%nat.
Proof.
  induction P as [| a rest IH]; intro r.
  - cbn. split; [intro; ring | split; [ring | lia]].
  - destruct rest as [| b rest'].
    + cbn. split; [intro; ring | split; [ring | lia]].
    + change (rpoly_div_lin (a :: b :: rest') r)
        with (let '(Q', rem') := rpoly_div_lin (b :: rest') r in
              (rem' :: Q', a + r * rem')).
      specialize (IH r).
      destruct (rpoly_div_lin (b :: rest') r) as [Q' rem'].
      destruct IH as [Heval [Hrem Hlen]].
      split; [| split].
      * intro x.
        change (rpoly_eval (a :: b :: rest') x) with (a + x * rpoly_eval (b :: rest') x).
        change (rpoly_eval (rem' :: Q') x) with (rem' + x * rpoly_eval Q' x).
        rewrite Heval. ring.
      * change (rpoly_eval (a :: b :: rest') r) with (a + r * rpoly_eval (b :: rest') r).
        rewrite Hrem. reflexivity.
      * cbn [length] in *. lia.
Qed.

Corollary rpoly_root_factor : forall P r d,
  rpoly_eval P r = 0 ->
  (length P <= S d)%nat ->
  exists Q : rpoly,
    (length Q <= d)%nat /\
    forall x : R, rpoly_eval P x = (x - r) * rpoly_eval Q x.
Proof.
  intros P r d Hroot Hlen.
  pose proof (rpoly_div_lin_spec P r) as Hspec.
  destruct (rpoly_div_lin P r) as [Q rem].
  destruct Hspec as [Heval [Hrem Hqlen]].
  exists Q. split; [lia |].
  intro x. rewrite Heval, Hrem, Hroot. ring.
Qed.

Corollary rpoly_const_root_zero : forall P r,
  rpoly_eval P r = 0 ->
  (length P <= 1)%nat ->
  rpoly_eq P [].
Proof.
  intros P r Hroot Hlen x.
  destruct (rpoly_root_factor P r 0%nat Hroot Hlen) as [Q [Hqlen Heval]].
  destruct Q; simpl in Hqlen; [| lia].
  rewrite Heval. cbn [rpoly_eval]. ring.
Qed.
