(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N23_IdeleNormLine.v — Pure 1D Idele-Norm / Principal Quotient Line.
 *
 *  Collapses all local finite prime valuations [(p, v)] and the archimedean
 *  place [id_arch] onto a single 1D real log-norm line [idele_log_norm] and
 *  its positive exponential norm line [idele_norm = exp (idele_log_norm)]:
 *    1. Finite idele representation [finite_idele], local finite log sum
 *       [idele_fin_log], global log-norm [idele_log_norm], and multiplicative
 *       idele norm [idele_norm].
 *    2. Multiplicative group operations [idele_one], [idele_mul], [idele_inv],
 *       and principal rational ideles [idele_principal]:
 *         - Exact homomorphism [idele_log_norm_mul], [idele_norm_mul].
 *         - Exact involution [idele_inv_invol] and mirror reversal
 *           [idele_inv_mirror_reverses] (negation on log-norm, reciprocal on norm).
 *         - Norm-1 intercept characterization [idele_norm_one_intercept_iff].
 *    3. Principal quotient equivalence [idele_quot_eq]:
 *         - Every principal idele collapses identically onto the [0] / [1]
 *           intercept ([idele_principal_collapses_to_intercept]).
 *         - Multiplying any idele by a principal idele preserves its quotient
 *           class ([idele_mul_principal_quot_eq]).
 *    4. L1 total log-norm [idele_total_norm]:
 *         - Invariant under inversion ([idele_total_norm_inv]) and subadditive
 *           under multiplication ([idele_total_norm_mul_subadd]).
 *         - Two-sided log-norm bounds ([idele_log_norm_bounds]) and two-sided
 *           exponential norm sandwich ([idele_norm_sandwich]).
 *
 *  Pure 1D N-series layer: ZERO P* imports, zero [vm_compute], zero [Admitted],
 *  zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Lia Reals Lra.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE IDELES, LOG-NORM, AND MULTIPLICATIVE NORM LINE                  *)
(** ========================================================================= *)

Record finite_idele : Type := mk_idele {
  id_fin  : list (nat * Z);
  id_arch : R
}.

Fixpoint idele_fin_log (xs : list (nat * Z)) : R :=
  match xs with
  | [] => 0
  | (p, v) :: rest => IZR v * ln (INR p) + idele_fin_log rest
  end.

Definition idele_log_norm (a : finite_idele) : R :=
  id_arch a - idele_fin_log (id_fin a).

Definition idele_norm (a : finite_idele) : R :=
  exp (idele_log_norm a).

Theorem idele_norm_pos : forall a : finite_idele,
  0 < idele_norm a.
Proof.
  intro a. unfold idele_norm. apply exp_pos.
Qed.

(** ========================================================================= *)
(** 2. IDELE GROUP OPERATIONS & PRINCIPAL IDELES                              *)
(** ========================================================================= *)

Definition idele_one : finite_idele :=
  mk_idele [] 0.

Definition idele_mul (a b : finite_idele) : finite_idele :=
  mk_idele (id_fin a ++ id_fin b) (id_arch a + id_arch b).

Definition idele_inv (a : finite_idele) : finite_idele :=
  mk_idele (map (fun '(p, v) => (p, Z.opp v)) (id_fin a)) (- id_arch a).

Definition idele_principal (xs : list (nat * Z)) : finite_idele :=
  mk_idele xs (idele_fin_log xs).

Lemma idele_fin_log_app : forall xs ys : list (nat * Z),
  idele_fin_log (xs ++ ys) = idele_fin_log xs + idele_fin_log ys.
Proof.
  induction xs as [| [p v] rest IH]; intro ys; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma idele_fin_log_inv : forall xs : list (nat * Z),
  idele_fin_log (map (fun '(p, v) => (p, Z.opp v)) xs) = - idele_fin_log xs.
Proof.
  induction xs as [| [p v] rest IH]; simpl.
  - ring.
  - rewrite opp_IZR, IH. ring.
Qed.

Theorem idele_log_norm_one :
  idele_log_norm idele_one = 0 /\ idele_norm idele_one = 1.
Proof.
  unfold idele_norm, idele_log_norm, idele_one; simpl.
  split; [ring | replace (0 - 0) with 0 by ring; apply exp_0].
Qed.

Theorem idele_log_norm_mul : forall a b : finite_idele,
  idele_log_norm (idele_mul a b) = idele_log_norm a + idele_log_norm b.
Proof.
  intros a b. unfold idele_log_norm, idele_mul; simpl.
  rewrite idele_fin_log_app. ring.
Qed.

Theorem idele_norm_mul : forall a b : finite_idele,
  idele_norm (idele_mul a b) = idele_norm a * idele_norm b.
Proof.
  intros a b. unfold idele_norm.
  rewrite idele_log_norm_mul, exp_plus. reflexivity.
Qed.

Theorem idele_inv_invol : forall a : finite_idele,
  idele_inv (idele_inv a) = a.
Proof.
  destruct a as [xs arch]. unfold idele_inv; simpl.
  f_equal; [| ring].
  induction xs as [| [p v] rest IH]; simpl; [reflexivity |].
  f_equal; [f_equal; lia | exact IH].
Qed.

Theorem idele_log_norm_inv : forall a : finite_idele,
  idele_log_norm (idele_inv a) = - idele_log_norm a.
Proof.
  destruct a as [xs arch]. unfold idele_log_norm, idele_inv; simpl.
  rewrite idele_fin_log_inv. ring.
Qed.

Theorem idele_norm_inv : forall a : finite_idele,
  idele_norm (idele_inv a) = / idele_norm a.
Proof.
  intro a. unfold idele_norm.
  rewrite idele_log_norm_inv, exp_Ropp. reflexivity.
Qed.

Theorem idele_inv_mirror_reverses : forall a : finite_idele,
  idele_log_norm (idele_inv a) = - idele_log_norm a /\
  idele_norm (idele_inv a) = / idele_norm a.
Proof.
  intro a. split; [apply idele_log_norm_inv | apply idele_norm_inv].
Qed.

Theorem idele_inv_fixed_iff : forall a : finite_idele,
  idele_log_norm (idele_inv a) = idele_log_norm a <-> idele_log_norm a = 0.
Proof.
  intro a. rewrite idele_log_norm_inv. lra.
Qed.

Theorem idele_norm_eq_1_iff : forall a : finite_idele,
  idele_norm a = 1 <-> idele_log_norm a = 0.
Proof.
  intro a. unfold idele_norm. split; intro H.
  - apply exp_inv. rewrite exp_0. exact H.
  - rewrite H. apply exp_0.
Qed.

Theorem idele_norm_one_intercept_iff : forall a : finite_idele,
  (idele_log_norm (idele_inv a) = idele_log_norm a <-> idele_log_norm a = 0) /\
  (idele_norm a = 1 <-> idele_log_norm a = 0).
Proof.
  intro a. split; [apply idele_inv_fixed_iff | apply idele_norm_eq_1_iff].
Qed.

(** ========================================================================= *)
(** 3. PRINCIPAL QUOTIENT EQUIVALENCE & COLLAPSE TO THE INTERCEPT             *)
(** ========================================================================= *)

Definition idele_quot_eq (a b : finite_idele) : Prop :=
  idele_log_norm a = idele_log_norm b.

Theorem idele_quot_eq_refl : forall a : finite_idele,
  idele_quot_eq a a.
Proof.
  intro a. reflexivity.
Qed.

Theorem idele_quot_eq_sym : forall a b : finite_idele,
  idele_quot_eq a b -> idele_quot_eq b a.
Proof.
  intros a b H. symmetry. exact H.
Qed.

Theorem idele_quot_eq_trans : forall a b c : finite_idele,
  idele_quot_eq a b -> idele_quot_eq b c -> idele_quot_eq a c.
Proof.
  intros a b c Hab Hbc. etransitivity; eassumption.
Qed.

Theorem idele_quot_eq_norm_iff : forall a b : finite_idele,
  idele_quot_eq a b <-> idele_norm a = idele_norm b.
Proof.
  intros a b. unfold idele_quot_eq, idele_norm. split; intro H.
  - rewrite H. reflexivity.
  - apply exp_inv. exact H.
Qed.

Theorem idele_quot_eq_mul_compat : forall a a' b b' : finite_idele,
  idele_quot_eq a a' -> idele_quot_eq b b' ->
  idele_quot_eq (idele_mul a b) (idele_mul a' b').
Proof.
  intros a a' b b' Ha Hb. unfold idele_quot_eq in *.
  rewrite !idele_log_norm_mul, Ha, Hb. reflexivity.
Qed.

Theorem idele_quot_eq_inv_compat : forall a b : finite_idele,
  idele_quot_eq a b -> idele_quot_eq (idele_inv a) (idele_inv b).
Proof.
  intros a b H. unfold idele_quot_eq in *.
  rewrite !idele_log_norm_inv, H. reflexivity.
Qed.

Theorem idele_principal_collapses_to_intercept : forall xs : list (nat * Z),
  idele_log_norm (idele_principal xs) = 0 /\
  idele_norm (idele_principal xs) = 1.
Proof.
  intro xs. unfold idele_norm, idele_log_norm, idele_principal; simpl.
  split.
  - ring.
  - replace (idele_fin_log xs - idele_fin_log xs) with 0 by ring.
    apply exp_0.
Qed.

Theorem idele_mul_principal_quot_eq : forall (a : finite_idele) (xs : list (nat * Z)),
  idele_quot_eq (idele_mul a (idele_principal xs)) a.
Proof.
  intros a xs. unfold idele_quot_eq.
  rewrite idele_log_norm_mul.
  destruct (idele_principal_collapses_to_intercept xs) as [H0 _].
  rewrite H0. ring.
Qed.

Theorem idele_mul_principal_l_quot_eq : forall (xs : list (nat * Z)) (a : finite_idele),
  idele_quot_eq (idele_mul (idele_principal xs) a) a.
Proof.
  intros xs a. unfold idele_quot_eq.
  rewrite idele_log_norm_mul.
  destruct (idele_principal_collapses_to_intercept xs) as [H0 _].
  rewrite H0. ring.
Qed.

(** ========================================================================= *)
(** 4. L1 TOTAL LOG-NORM & TWO-SIDED EXPONENTIAL NORM SANDWICH                *)
(** ========================================================================= *)

Fixpoint idele_fin_abs (xs : list (nat * Z)) : R :=
  match xs with
  | [] => 0
  | (p, v) :: rest => Rabs (IZR v * ln (INR p)) + idele_fin_abs rest
  end.

Definition idele_total_norm (a : finite_idele) : R :=
  Rabs (id_arch a) + idele_fin_abs (id_fin a).

Lemma idele_fin_abs_nonneg : forall xs : list (nat * Z),
  0 <= idele_fin_abs xs.
Proof.
  induction xs as [| [p v] rest IH]; simpl.
  - lra.
  - pose proof (Rabs_pos (IZR v * ln (INR p))). lra.
Qed.

Theorem idele_total_norm_nonneg : forall a : finite_idele,
  0 <= idele_total_norm a.
Proof.
  intro a. unfold idele_total_norm.
  pose proof (Rabs_pos (id_arch a)).
  pose proof (idele_fin_abs_nonneg (id_fin a)).
  lra.
Qed.

Lemma idele_fin_abs_app : forall xs ys : list (nat * Z),
  idele_fin_abs (xs ++ ys) = idele_fin_abs xs + idele_fin_abs ys.
Proof.
  induction xs as [| [p v] rest IH]; intro ys; simpl.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma idele_fin_abs_inv : forall xs : list (nat * Z),
  idele_fin_abs (map (fun '(p, v) => (p, Z.opp v)) xs) = idele_fin_abs xs.
Proof.
  induction xs as [| [p v] rest IH]; simpl.
  - reflexivity.
  - rewrite opp_IZR, <- Ropp_mult_distr_l, Rabs_Ropp, IH. reflexivity.
Qed.

Theorem idele_total_norm_inv : forall a : finite_idele,
  idele_total_norm (idele_inv a) = idele_total_norm a.
Proof.
  destruct a as [xs arch]. unfold idele_total_norm, idele_inv; simpl.
  rewrite Rabs_Ropp, idele_fin_abs_inv. reflexivity.
Qed.

Theorem idele_total_norm_mul_subadd : forall a b : finite_idele,
  idele_total_norm (idele_mul a b) <= idele_total_norm a + idele_total_norm b.
Proof.
  intros a b. unfold idele_total_norm, idele_mul; simpl.
  rewrite idele_fin_abs_app.
  pose proof (Rabs_triang (id_arch a) (id_arch b)).
  lra.
Qed.

Lemma idele_fin_log_abs_bound : forall xs : list (nat * Z),
  Rabs (idele_fin_log xs) <= idele_fin_abs xs.
Proof.
  induction xs as [| [p v] rest IH]; simpl.
  - rewrite Rabs_R0. lra.
  - eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Theorem idele_log_norm_abs_bound : forall a : finite_idele,
  Rabs (idele_log_norm a) <= idele_total_norm a.
Proof.
  intro a. unfold idele_log_norm, idele_total_norm, Rminus.
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp.
  pose proof (idele_fin_log_abs_bound (id_fin a)).
  lra.
Qed.

Theorem idele_log_norm_bounds : forall a : finite_idele,
  - idele_total_norm a <= idele_log_norm a <= idele_total_norm a.
Proof.
  intro a.
  pose proof (idele_log_norm_abs_bound a) as Hb.
  unfold Rabs in Hb. destruct (Rcase_abs (idele_log_norm a)); lra.
Qed.

Lemma exp_le_compat : forall x y : R,
  x <= y -> exp x <= exp y.
Proof.
  intros x y [Hlt | ->].
  - left. apply exp_increasing. exact Hlt.
  - right. reflexivity.
Qed.

Theorem idele_norm_sandwich : forall a : finite_idele,
  exp (- idele_total_norm a) <= idele_norm a <= exp (idele_total_norm a).
Proof.
  intro a. unfold idele_norm.
  destruct (idele_log_norm_bounds a) as [Hlo Hhi].
  split; apply exp_le_compat; assumption.
Qed.
