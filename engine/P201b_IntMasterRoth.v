(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P201b_IntMasterRoth.v — P110 (Roth) Directly on [int_master]
 *
 *  Defines the rational reading [im_rat m = IZR (im_signed m) / INR (im_n m)]
 *  and lifts unconditional Roth for [sqrt 2] and [abc_conjecture -> Roth] for
 *  irrational [n]-th roots onto [P02d_IntegerMaster.int_master].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Rpower Lra.
From SBP Require Import N18_LiouvilleLine P02d_IntegerMaster P109_ABC P110_Roth.

Open Scope R_scope.

(** Rational reading of an [int_master] state: signed numerator [im_signed m]
    (from [P00C_Integers], never sentinel [0]) over natural denominator [im_n m]. *)
Definition im_rat (m : int_master) : R :=
  IZR (im_signed m) / INR (im_n m).

(** Unconditional effective Roth exponent-2 bound for [sqrt 2] on [int_master]. *)
Theorem im_effective_roth_sqrt2 : forall eps : R,
  0 < eps ->
  exists C : R, 0 < C /\
    forall m : int_master,
      (1 <= im_n m)%nat ->
      C / Rpower (INR (im_n m)) (2 + eps) <= Rabs (sqrt 2 - im_rat m).
Proof.
  intros eps Heps.
  destruct (effective_roth_sqrt2 eps Heps) as [C [HC Hbound]].
  exists C. split; [exact HC |].
  intros m Hn. unfold im_rat.
  apply (Hbound (im_signed m) (im_n m) Hn).
  intros Heq. apply (sqrt2_irrational_Z (im_signed m) (im_n m) Hn).
  apply eq_IZR. rewrite !plus_IZR, !mult_IZR, <- INR_IZR_INZ.
  assert (Hq : 0 < INR (im_n m)) by (apply lt_0_INR; lia).
  assert (Hsq : sqrt 2 * sqrt 2 = 2) by (apply sqrt_def; lra).
  assert (Hp : IZR (im_signed m) = sqrt 2 * INR (im_n m)).
  { rewrite Heq. field; lra. }
  rewrite Hp. nra.
Qed.

(** [P109_ABC.abc_conjecture] implies Roth's exponent-2 bound for every
    irrational [n]-th root [base^(1/n)] evaluated on [int_master] rationals. *)
Theorem im_abc_implies_roth_nth_root : forall (base n : nat),
  abc_conjecture ->
  (2 <= base)%nat -> (2 <= n)%nat ->
  let alpha := Rpower (INR base) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall m : int_master,
        (1 <= im_n m)%nat ->
        C / Rpower (INR (im_n m)) (2 + eps) <= Rabs (alpha - im_rat m).
Proof.
  intros base n Habc Hb Hn alpha Hirr eps Heps.
  destruct (abc_implies_roth_nth_root base n Habc Hb Hn Hirr eps Heps) as [C [HC Hbound]].
  exists C. split; [exact HC |].
  intros m Hm. unfold im_rat.
  exact (Hbound (im_signed m) (im_n m) Hm (Hirr (im_signed m) (im_n m) Hm)).
Qed.
