(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00W_HeterodyneSeesaw.v — Finite Heterodyne / Theta-Lift Seesaw Cylinder
 *
 *  Base [P00*] cylinder layer (depends only on [Stdlib] + [N11_GaussianLine],
 *  zero higher-P imports, zero [vm_compute], zero [Admitted], zero custom [Axiom]):
 *    1. Finite inner product [inner_sum xs f g] over any finite base [xs].
 *    2. Heterodyne / theta lift [het_lift xs K f y := inner_sum xs f (fun x => K x y)]
 *       and its transpose [het_lift_adj ys K g x].
 *    3. [heterodyne_seesaw_exact]: exact finite **seesaw / adjointness identity**
 *         [<het_lift xs K f, g>_ys = <f, het_lift_adj ys K g>_xs]
 *       (swapping which side of the heterodyne pairing is summed first).
 *    4. [heterodyne_lift_chain_exact]: composing two heterodyne lifts [K1] then
 *       [K2] equals one composite heterodyne kernel [K_comp x z = <K1 x, K2 _ z>_ys].
 *    5. Gaussian heterodyne kernel [gauss_het_kernel t x y := exp (- t * (x - y)^2)]
 *       is symmetric and self-adjoint ([gauss_het_seesaw_self_adj]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import List Reals Lra.
From SBP Require Import N11_GaussianLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE INNER PRODUCT & HETERODYNE / THETA LIFT                         *)
(** ========================================================================= *)

Fixpoint inner_sum {A : Type} (xs : list A) (f g : A -> R) : R :=
  match xs with
  | [] => 0
  | x :: rest => f x * g x + inner_sum rest f g
  end.

Definition het_lift {A B : Type} (xs : list A) (K : A -> B -> R)
    (f : A -> R) (y : B) : R :=
  inner_sum xs f (fun x => K x y).

Definition het_lift_adj {A B : Type} (ys : list B) (K : A -> B -> R)
    (g : B -> R) (x : A) : R :=
  inner_sum ys g (fun y => K x y).

Lemma inner_sum_scale_l : forall {A : Type} (xs : list A) (c : R) (f g : A -> R),
  inner_sum xs (fun x => c * f x) g = c * inner_sum xs f g.
Proof.
  intros A xs c f g. induction xs as [| x rest IH]; simpl; [ring |].
  rewrite IH. ring.
Qed.

Lemma inner_sum_scale_r : forall {A : Type} (xs : list A) (c : R) (f g : A -> R),
  inner_sum xs f (fun x => c * g x) = c * inner_sum xs f g.
Proof.
  intros A xs c f g. induction xs as [| x rest IH]; simpl; [ring |].
  rewrite IH. ring.
Qed.

Lemma inner_sum_add_l : forall {A : Type} (xs : list A) (f1 f2 g : A -> R),
  inner_sum xs (fun x => f1 x + f2 x) g = inner_sum xs f1 g + inner_sum xs f2 g.
Proof.
  intros A xs f1 f2 g. induction xs as [| x rest IH]; simpl; [ring |].
  rewrite IH. ring.
Qed.

Lemma inner_sum_add_r : forall {A : Type} (xs : list A) (f g1 g2 : A -> R),
  inner_sum xs f (fun x => g1 x + g2 x) = inner_sum xs f g1 + inner_sum xs f g2.
Proof.
  intros A xs f g1 g2. induction xs as [| x rest IH]; simpl; [ring |].
  rewrite IH. ring.
Qed.

Lemma inner_sum_zero_l : forall {A : Type} (xs : list A) (g : A -> R),
  inner_sum xs (fun _ => 0) g = 0.
Proof.
  intros A xs g. induction xs as [| x rest IH]; simpl; [reflexivity |].
  rewrite IH. ring.
Qed.

(** ========================================================================= *)
(** 2. EXACT FINITE SEESAW / ADJOINTNESS IDENTITY                             *)
(** ========================================================================= *)

Theorem heterodyne_seesaw_exact : forall {A B : Type}
    (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R) (g : B -> R),
  inner_sum ys (het_lift xs K f) g = inner_sum xs f (het_lift_adj ys K g).
Proof.
  intros A B xs ys K f g.
  induction xs as [| x rest IH]; unfold het_lift, het_lift_adj in *; simpl.
  - apply inner_sum_zero_l.
  - rewrite inner_sum_add_l, IH.
    f_equal.
    clear IH rest.
    induction ys as [| y resty IHy]; simpl; [ring |].
    rewrite IHy. ring.
Qed.

(** ========================================================================= *)
(** 3. COMPOSITE CHAIN LIFT IDENTITY                                          *)
(** ========================================================================= *)

Definition het_kernel_comp {A B C : Type} (ys : list B)
    (K1 : A -> B -> R) (K2 : B -> C -> R) (x : A) (z : C) : R :=
  inner_sum ys (fun y => K1 x y) (fun y => K2 y z).

Theorem heterodyne_lift_chain_exact : forall {A B C : Type}
    (xs : list A) (ys : list B)
    (K1 : A -> B -> R) (K2 : B -> C -> R) (f : A -> R) (z : C),
  het_lift ys K2 (het_lift xs K1 f) z =
  het_lift xs (het_kernel_comp ys K1 K2) f z.
Proof.
  intros A B C xs ys K1 K2 f z.
  unfold het_lift at 1.
  rewrite heterodyne_seesaw_exact.
  unfold het_lift, het_lift_adj, het_kernel_comp.
  induction xs as [| x rest IH]; simpl; [reflexivity |].
  rewrite IH. f_equal. f_equal.
  clear IH rest.
  induction ys as [| y resty IHy]; simpl; [reflexivity |].
  rewrite IHy. ring.
Qed.

(** ========================================================================= *)
(** 4. SYMMETRIC GAUSSIAN HETERODYNE KERNEL (SELF-ADJOINT SEESAW)             *)
(** ========================================================================= *)

Definition gauss_het_kernel (t x y : R) : R :=
  exp (- t * ((x - y) * (x - y))).

Lemma gauss_het_kernel_sym : forall t x y,
  gauss_het_kernel t x y = gauss_het_kernel t y x.
Proof.
  intros t x y. unfold gauss_het_kernel. f_equal. ring.
Qed.

Lemma inner_sum_ext : forall {A : Type} (xs : list A) (f1 f2 g1 g2 : A -> R),
  (forall x, f1 x = f2 x) ->
  (forall x, g1 x = g2 x) ->
  inner_sum xs f1 g1 = inner_sum xs f2 g2.
Proof.
  intros A xs f1 f2 g1 g2 Hf Hg.
  induction xs as [| x rest IH]; simpl; [reflexivity |].
  rewrite Hf, Hg, IH. reflexivity.
Qed.

Theorem gauss_het_seesaw_self_adj : forall (t : R) (xs : list R) (f g : R -> R),
  inner_sum xs (het_lift xs (gauss_het_kernel t) f) g =
  inner_sum xs f (het_lift xs (gauss_het_kernel t) g).
Proof.
  intros t xs f g.
  rewrite heterodyne_seesaw_exact.
  apply inner_sum_ext; [intros; reflexivity |].
  intros x. unfold het_lift, het_lift_adj.
  apply inner_sum_ext; [intros; reflexivity | intros y; apply gauss_het_kernel_sym].
Qed.

(** ========================================================================= *)
(** 5. CLOSED GAUSSIAN HETERODYNE SEESAW CYLINDER OVER `[0, +inf]`            *)
(** ========================================================================= *)

(** Rescale extended Gaussian time by `/ PI` so that `gauss_kernel_ext`
    matches `gauss_het_kernel` identically on `(0, +inf)`. *)
Definition gt_div_pi (tau : gauss_time_ext) : gauss_time_ext :=
  match tau with
  | gt_zero  => gt_zero
  | gt_pos t => gt_pos (t / PI)
  | gt_inf   => gt_inf
  end.

Lemma gt_div_pi_valid : forall tau,
  gt_valid tau -> gt_valid (gt_div_pi tau).
Proof.
  intros [| t |] Hvalid; simpl in *; try exact I.
  apply Rdiv_lt_0_compat; [exact Hvalid | exact PI_RGT_0].
Qed.

Definition gauss_het_kernel_ext (tau : gauss_time_ext) (x y : R) : R :=
  gauss_kernel_ext (gt_div_pi tau) (x - y).

Theorem gauss_het_kernel_ext_pos_eq : forall (t x y : R),
  gauss_het_kernel_ext (gt_pos t) x y = gauss_het_kernel t x y.
Proof.
  intros t x y.
  unfold gauss_het_kernel_ext, gt_div_pi, gauss_kernel_ext, gauss_kernel, gauss_het_kernel.
  f_equal. pose proof PI_RGT_0. field. lra.
Qed.

Theorem gauss_het_kernel_ext_sym : forall (tau : gauss_time_ext) (x y : R),
  gauss_het_kernel_ext tau x y = gauss_het_kernel_ext tau y x.
Proof.
  intros [| t |] x y; unfold gauss_het_kernel_ext, gt_div_pi, gauss_kernel_ext.
  - reflexivity.
  - unfold gauss_kernel. f_equal. ring.
  - destruct (Req_EM_T (x - y) 0) as [Hxy | Hxy];
    destruct (Req_EM_T (y - x) 0) as [Hyx | Hyx]; try reflexivity; exfalso; lra.
Qed.

Theorem gauss_het_kernel_ext_bounds : forall (tau : gauss_time_ext) (x y : R),
  gt_valid tau ->
  0 <= gauss_het_kernel_ext tau x y <= 1 /\
  gauss_het_kernel_ext tau x x = 1.
Proof.
  intros tau x y Hvalid.
  unfold gauss_het_kernel_ext.
  destruct (gauss_kernel_ext_bounds (gt_div_pi tau) (x - y) (gt_div_pi_valid tau Hvalid))
    as [Hbnd [H0 _]].
  split.
  - exact Hbnd.
  - replace (x - x) with 0 by ring. exact H0.
Qed.

Theorem gauss_het_seesaw_ext_self_adj :
  forall (tau : gauss_time_ext) (xs ys : list R) (f g : R -> R),
    gt_valid tau ->
    inner_sum ys (het_lift xs (gauss_het_kernel_ext tau) f) g =
    inner_sum xs f (het_lift ys (gauss_het_kernel_ext tau) g).
Proof.
  intros tau xs ys f g _.
  rewrite heterodyne_seesaw_exact.
  apply inner_sum_ext; [intros; reflexivity |].
  intros x. unfold het_lift, het_lift_adj.
  apply inner_sum_ext; [intros; reflexivity | intros y; apply gauss_het_kernel_ext_sym].
Qed.

Theorem gauss_het_lift_zero_const : forall (xs : list R) (f : R -> R) (y : R),
  het_lift xs (gauss_het_kernel_ext gt_zero) f y = inner_sum xs f (fun _ => 1).
Proof.
  intros xs f y. unfold het_lift.
  apply inner_sum_ext; [intros; reflexivity | intros x; reflexivity].
Qed.

Lemma gauss_het_lift_inf_not_in : forall (xs : list R) (f : R -> R) (y : R),
  ~ In y xs ->
  het_lift xs (gauss_het_kernel_ext gt_inf) f y = 0.
Proof.
  intros xs f y. induction xs as [| x rest IH]; intros Hni.
  - reflexivity.
  - unfold het_lift in *; simpl in *.
    assert (Hne : x <> y) by (intro Heq; apply Hni; left; exact Heq).
    assert (Hrest : ~ In y rest) by (intro Hin; apply Hni; right; exact Hin).
    rewrite (IH Hrest).
    unfold gauss_het_kernel_ext, gt_div_pi, gauss_kernel_ext.
    destruct (Req_EM_T (x - y) 0) as [Hsub | _]; [exfalso; apply Hne; lra | ring].
Qed.

Theorem gauss_het_lift_inf_diag : forall (xs : list R) (f : R -> R) (y : R),
  NoDup xs ->
  In y xs ->
  het_lift xs (gauss_het_kernel_ext gt_inf) f y = f y.
Proof.
  intros xs f y Hnd. induction Hnd as [| x rest Hni Hnd IH]; intros Hin.
  - contradiction.
  - unfold het_lift; simpl.
    destruct Hin as [Heq | Hin_rest].
    + subst x.
      pose proof (gauss_het_lift_inf_not_in rest f y Hni) as Hzero.
      unfold het_lift in Hzero. rewrite Hzero.
      unfold gauss_het_kernel_ext, gt_div_pi, gauss_kernel_ext.
      destruct (Req_EM_T (y - y) 0) as [_ | Hneq]; [ring | exfalso; apply Hneq; ring].
    + assert (Hne : x <> y) by (intro Heq; subst x; exact (Hni Hin_rest)).
      specialize (IH Hin_rest). unfold het_lift in IH. rewrite IH.
      unfold gauss_het_kernel_ext, gt_div_pi, gauss_kernel_ext.
      destruct (Req_EM_T (x - y) 0) as [Hsub | _]; [exfalso; apply Hne; lra | ring].
Qed.
