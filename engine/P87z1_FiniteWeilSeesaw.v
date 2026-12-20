(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87z1_FiniteWeilSeesaw.v — Finite Definite Theta-Lift Seesaw, 2x2 Gram
 *   Positivity, Bordered Schur Complement, Finite U(1)(Z/mZ) Norm-Sum
 *   Invariance & Finite Weil Cocycle Triviality.
 *
 *  CNN-placed extension of [P00W_HeterodyneSeesaw], [P00U_KuttakaNumberField],
 *  [N19_ResidueModLine], and [P87z_AdelicUnitaryOp] matching
 *  `Lib/Weil/{Seesaw,FiniteCocycle,DefiniteThetaLift}` and
 *  `New/{Determinant/ChainNorms,Spanning/BorderedDeterminant}`.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia.
From SBP Require Import N19_ResidueModLine P00U_KuttakaNumberField
                        P00W_HeterodyneSeesaw P87z_AdelicUnitaryOp.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE SEESAW & CHAINED LIFT REUSE OVER P00W_HeterodyneSeesaw          *)
(** ========================================================================= *)

Theorem finite_seesaw_adjoint : forall {A B : Type}
    (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R) (g : B -> R),
  inner_sum ys (het_lift xs K f) g = inner_sum xs f (het_lift_adj ys K g).
Proof.
  exact (@heterodyne_seesaw_exact).
Qed.

Theorem finite_chained_theta_lift : forall {A B C : Type}
    (xs : list A) (ys : list B)
    (K1 : A -> B -> R) (K2 : B -> C -> R) (f : A -> R) (z : C),
  het_lift ys K2 (het_lift xs K1 f) z =
  het_lift xs (het_kernel_comp ys K1 K2) f z.
Proof.
  exact (@heterodyne_lift_chain_exact).
Qed.

(** ========================================================================= *)
(** 2. 2x2 GRAM DETERMINANT NON-NEGATIVITY & BORDERED SCHUR COMPLEMENT        *)
(** ========================================================================= *)

Lemma inner_sum_sym : forall {A : Type} (xs : list A) (f g : A -> R),
  inner_sum xs f g = inner_sum xs g f.
Proof.
  intros A xs f g. induction xs as [| x rest IH]; simpl; [reflexivity | rewrite IH; ring].
Qed.

Theorem inner_sum_self_nonneg : forall {A : Type} (xs : list A) (f : A -> R),
  0 <= inner_sum xs f f.
Proof.
  intros A xs f. induction xs as [| x rest IH]; simpl; [lra | nra].
Qed.

Theorem inner_sum_self_zero_Forall : forall {A : Type} (xs : list A) (f : A -> R),
  inner_sum xs f f = 0 ->
  Forall (fun x => f x = 0) xs.
Proof.
  intros A xs f Hz. induction xs as [| x rest IH]; simpl in *.
  - constructor.
  - pose proof (inner_sum_self_nonneg rest f) as Hrest.
    assert (Hx : f x = 0) by nra.
    assert (Hs : inner_sum rest f f = 0) by nra.
    constructor; [exact Hx | apply IH; exact Hs].
Qed.

Lemma inner_sum_zero_of_Forall_r : forall {A : Type} (xs : list A) (f g : A -> R),
  Forall (fun x => g x = 0) xs ->
  inner_sum xs f g = 0.
Proof.
  intros A xs f g H. induction H as [| x rest Hx Hrest IH]; simpl; [reflexivity |].
  rewrite Hx, IH. ring.
Qed.

Theorem gram2_det_nonneg : forall {A : Type} (xs : list A) (f g : A -> R),
  0 <= inner_sum xs f f * inner_sum xs g g - inner_sum xs f g * inner_sum xs f g.
Proof.
  intros A xs f g.
  set (a := inner_sum xs g g).
  set (b := inner_sum xs f g).
  set (c := inner_sum xs f f).
  fold c a b.
  pose proof (inner_sum_self_nonneg xs g) as Ha_nn.
  fold a in Ha_nn.
  destruct (Req_dec a 0) as [Ha0 | Hanz].
  - assert (Hg0 : Forall (fun x => g x = 0) xs) by (apply inner_sum_self_zero_Forall; exact Ha0).
    assert (Hb0 : b = 0) by (unfold b; apply inner_sum_zero_of_Forall_r; exact Hg0).
    rewrite Ha0, Hb0. lra.
  - assert (Ha_pos : 0 < a) by lra.
    set (t := - b / a).
    pose proof (inner_sum_self_nonneg xs (fun x => f x + t * g x)) as Hq.
    rewrite inner_sum_add_l in Hq.
    rewrite !inner_sum_add_r, !inner_sum_scale_l, !inner_sum_scale_r in Hq.
    fold c a b in Hq.
    rewrite (inner_sum_sym xs g f) in Hq. fold b in Hq.
    assert (Hid : a * (c + t * b + (t * b + t * (t * a))) = c * a - b * b).
    { unfold t. field. exact Hanz. }
    nra.
Qed.

Corollary gram2_theta_lift_nonneg :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R)
    (f : A -> R) (g : B -> R),
  0 <= inner_sum ys (het_lift xs K f) (het_lift xs K f) * inner_sum ys g g -
       inner_sum ys (het_lift xs K f) g * inner_sum ys (het_lift xs K f) g.
Proof.
  intros A B xs ys K f g. apply gram2_det_nonneg.
Qed.

Theorem bordered_det2_schur : forall a b c d : R,
  a <> 0 ->
  a * d - b * c = a * (d - b * c / a).
Proof.
  intros a b c d Ha. field. exact Ha.
Qed.

(** ========================================================================= *)
(** 3. FINITE U(1)(Z/mZ) NORM-SUM INVARIANCE & FINITE WEIL COCYCLE TRIVIALITY *)
(** ========================================================================= *)

Fixpoint sum_list_R (l : list R) : R :=
  match l with
  | [] => 0
  | x :: tl => x + sum_list_R tl
  end.

Theorem local_u1_norm_sum_inv :
  forall (D m : Z) (g : QuadInt) (h : Z -> R) (us : list QuadInt),
  (0 < m)%Z ->
  local_u1 D m g ->
  sum_list_R (map (fun u => h (res_red m (qi_norm D (qi_mul D g u)))) us) =
  sum_list_R (map (fun u => h (res_red m (qi_norm D u))) us).
Proof.
  intros D m g h us Hm Hg. induction us as [| u rest IH]; simpl; [reflexivity |].
  rewrite (local_u1_preserves_norm D m g u Hm Hg).
  rewrite IH. reflexivity.
Qed.

Theorem finite_weil_cocycle_trivialize :
  forall {G : Type} (mulG : G -> G -> G) (chi rho : G -> R),
  (forall g, chi g <> 0) ->
  (forall g h, rho (mulG g h) = (chi g * chi h / chi (mulG g h)) * (rho g * rho h)) ->
  forall g h,
    chi (mulG g h) * rho (mulG g h) = (chi g * rho g) * (chi h * rho h).
Proof.
  intros G mulG chi rho Hnz Hcoc g h.
  rewrite Hcoc. field. apply Hnz.
Qed.
