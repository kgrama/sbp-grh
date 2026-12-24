(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125e1_UnifiedSbpSeesawBase.v — SBP-Native Shared Base for Theta-Lift &
 *   Arithmetic Tensor-Geometry Facades.
 *
 *  Grounded strictly in SBP's carrier object graph (zero standard-analysis
 *  reinvention, zero duplication, zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]):
 *    - [P00F_TwoReadings]            : [geo], [off], [geo_add_is_product],
 *                                      [geo_neg_is_reciprocal], [reading_gap_nonneg]
 *    - [N33_TensorGeometryLine]      : [Metric2], [mk_metric2], [m2_det], [m2_pos_def]
 *    - [P00W_HeterodyneSeesaw]       : [inner_sum], [het_lift], [het_lift_adj],
 *                                      [het_kernel_comp], [heterodyne_seesaw_exact],
 *                                      [heterodyne_lift_chain_exact]
 *    - [P00R_CylinderEquivalence]    : [cyl_val], [cyl_finite]
 *    - [P00P_SbpLogHeights]          : [sbp_height_le], [sbp_height_pow], [Rsum]
 *    - [P01_BaseVariantCylinder]     : [bvcyl_inv_rho]
 *    - [P02b_PrimePositionCylinder]  : [pp_cyl], [pp_inv_rho_eq_ln]
 *    - [P03a_SiegelBoundCylinder]    : [SiegelLowerCyl]
 *    - [P03b_PeterssonBoundCylinder] : [PeterssonUpperCyl], [petersson_second_moment_pos]
 *    - [P03g_RigidCollisionStructure]: [RigidCollisionStructure],
 *                                      [p03_siegel_petersson_is_rigid_collision]
 *    - [P120_UniversalSolverWitness] : [UniversalSolverBase], [mk_std_usb],
 *                                      [DomainAffineWitness], [daw_of_le], [pos_guard]
 *    - [P125a_ThreeRegimeStabilityLaw]: [StabilityRegime], [usb_stability_regime]
 *
 *  Core SBP unification:
 *    The 2x2 seesaw Gram matrix IS an [N33.Metric2]. Tensor powers scale the
 *    SBP displacement [d -> INR n * d] under [P00F.geo]:
 *      - Rank-1 collapse sits pinned at the mirror [d = 0] ([RegMetastable] forever).
 *      - Non-collapse ([m2_pos_def]) sits strictly off the mirror [d > 0] and is
 *        driven into [RegStable] + [P03b.PeterssonUpperCyl] + [P03g.RigidCollisionStructure]
 *        at finite power [n >= 1].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import P00F_TwoReadings
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P00T_ArakelovDivisor
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03g_RigidCollisionStructure
                        P87ad1_GraySpectralPinpoint
                        P87z1_FiniteWeilSeesaw
                        N05_ContinuousLine
                        N33_TensorGeometryLine
                        P120_UniversalSolverWitness
                        P125a_ThreeRegimeStabilityLaw.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE INNER SUMS & N33.Metric2 GRAM CARRIER ON P00W                   *)
(** ========================================================================= *)

(** The 2x2 seesaw Gram matrix is directly an [N33.Metric2]. *)
Definition seesaw_gram_metric2 {A B : Type}
    (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R) : Metric2 :=
  mk_metric2
    (inner_sum ys (het_lift xs K f1) (het_lift xs K f1))
    (inner_sum ys (het_lift xs K f1) (het_lift xs K f2))
    (inner_sum ys (het_lift xs K f2) (het_lift xs K f2)).

Theorem seesaw_gram_metric2_det_nonneg :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R),
    0 <= m2_det (seesaw_gram_metric2 xs ys K f1 f2).
Proof.
  intros A B xs ys K f1 f2.
  exact (gram2_det_nonneg ys (het_lift xs K f1) (het_lift xs K f2)).
Qed.

(** ========================================================================= *)
(** 2. PARALLEL TENSOR PRODUCT, n-TH POWER & ITERATED SEESAW CHAIN            *)
(** ========================================================================= *)

Definition tensor_fn {A B : Type} (f : A -> R) (g : B -> R) (p : A * B) : R :=
  f (fst p) * g (snd p).

Definition tensor_kernel {A1 B1 A2 B2 : Type}
    (K1 : A1 -> B1 -> R) (K2 : A2 -> B2 -> R)
    (x : A1 * A2) (y : B1 * B2) : R :=
  K1 (fst x) (fst y) * K2 (snd x) (snd y).

Theorem inner_sum_tensor_factor :
  forall {A B : Type} (xs : list A) (ys : list B)
         (f1 g1 : A -> R) (f2 g2 : B -> R),
    inner_sum (list_prod xs ys) (tensor_fn f1 f2) (tensor_fn g1 g2) =
    inner_sum xs f1 g1 * inner_sum ys f2 g2.
Proof.
  intros A B xs ys f1 g1 f2 g2.
  induction xs as [| x rest IH]; simpl; [ring |].
  rewrite inner_sum_app, IH, inner_sum_map.
  assert (Hrow :
    inner_sum ys (fun y => tensor_fn f1 f2 (x, y)) (fun y => tensor_fn g1 g2 (x, y)) =
    (f1 x * g1 x) * inner_sum ys f2 g2).
  { clear IH rest.
    induction ys as [| y ys' IHy]; simpl; [ring |].
    unfold tensor_fn in *; cbn [fst snd] in *; rewrite IHy; ring. }
  rewrite Hrow; ring.
Qed.

Theorem het_lift_tensor_factor :
  forall {A1 B1 A2 B2 : Type}
         (xs1 : list A1) (xs2 : list A2)
         (K1 : A1 -> B1 -> R) (K2 : A2 -> B2 -> R)
         (f1 : A1 -> R) (f2 : A2 -> R) (y1 : B1) (y2 : B2),
    het_lift (list_prod xs1 xs2) (tensor_kernel K1 K2) (tensor_fn f1 f2) (y1, y2) =
    het_lift xs1 K1 f1 y1 * het_lift xs2 K2 f2 y2.
Proof.
  intros A1 B1 A2 B2 xs1 xs2 K1 K2 f1 f2 y1 y2.
  unfold het_lift.
  replace (fun x : A1 * A2 => tensor_kernel K1 K2 x (y1, y2))
    with (tensor_fn (fun x1 => K1 x1 y1) (fun x2 => K2 x2 y2))
    by reflexivity.
  exact (inner_sum_tensor_factor xs1 xs2 f1 (fun x1 => K1 x1 y1) f2 (fun x2 => K2 x2 y2)).
Qed.

Theorem het_kernel_comp_tensor :
  forall {A1 B1 C1 A2 B2 C2 : Type}
         (ys1 : list B1) (ys2 : list B2)
         (K1 : A1 -> B1 -> R) (K1' : A2 -> B2 -> R)
         (K2 : B1 -> C1 -> R) (K2' : B2 -> C2 -> R)
         (x1 : A1) (x2 : A2) (z1 : C1) (z2 : C2),
    het_kernel_comp (list_prod ys1 ys2)
      (tensor_kernel K1 K1') (tensor_kernel K2 K2') (x1, x2) (z1, z2) =
    het_kernel_comp ys1 K1 K2 x1 z1 * het_kernel_comp ys2 K1' K2' x2 z2.
Proof.
  intros. unfold het_kernel_comp.
  exact (inner_sum_tensor_factor ys1 ys2
           (fun y1 => K1 x1 y1) (fun y1 => K2 y1 z1)
           (fun y2 => K1' x2 y2) (fun y2 => K2' y2 z2)).
Qed.

Fixpoint tpow_type (A : Type) (n : nat) : Type :=
  match n with
  | O => unit
  | S k => (A * tpow_type A k)%type
  end.

Fixpoint tpow_space {A : Type} (n : nat) (xs : list A) : list (tpow_type A n) :=
  match n with
  | O => [tt]
  | S k => list_prod xs (tpow_space k xs)
  end.

Fixpoint tpow_fn {A : Type} (n : nat) (f : A -> R) : tpow_type A n -> R :=
  match n with
  | O => fun _ => 1
  | S k => tensor_fn f (tpow_fn k f)
  end.

Fixpoint tpow_kernel {A B : Type} (n : nat) (K : A -> B -> R)
    : tpow_type A n -> tpow_type B n -> R :=
  match n with
  | O => fun _ _ => 1
  | S k => tensor_kernel K (tpow_kernel k K)
  end.

Theorem het_lift_tpow_exact :
  forall {A B : Type} (n : nat) (xs : list A) (K : A -> B -> R)
         (f : A -> R) (y : tpow_type B n),
    het_lift (tpow_space n xs) (tpow_kernel n K) (tpow_fn n f) y =
    tpow_fn n (het_lift xs K f) y.
Proof.
  intros A B n xs K f.
  induction n as [| k IH]; intro y.
  - destruct y; cbn [tpow_space tpow_kernel tpow_fn het_lift inner_sum]; ring.
  - destruct y as [y0 yr].
    change (het_lift (list_prod xs (tpow_space k xs))
                     (tensor_kernel K (tpow_kernel k K))
                     (tensor_fn f (tpow_fn k f)) (y0, yr) =
            het_lift xs K f y0 * tpow_fn k (het_lift xs K f) yr).
    rewrite het_lift_tensor_factor.
    f_equal.
    exact (IH yr).
Qed.

Theorem inner_sum_tpow_lift_exact :
  forall {A B : Type} (n : nat) (xs : list A) (ys : list B)
         (K : A -> B -> R) (f1 f2 : A -> R),
    inner_sum (tpow_space n ys)
      (het_lift (tpow_space n xs) (tpow_kernel n K) (tpow_fn n f1))
      (het_lift (tpow_space n xs) (tpow_kernel n K) (tpow_fn n f2)) =
    pow (inner_sum ys (het_lift xs K f1) (het_lift xs K f2)) n.
Proof.
  intros A B n xs ys K f1 f2.
  transitivity (inner_sum (tpow_space n ys)
                  (tpow_fn n (het_lift xs K f1))
                  (tpow_fn n (het_lift xs K f2))).
  - apply inner_sum_ext;
      [intro y; exact (het_lift_tpow_exact n xs K f1 y)
      | intro y; exact (het_lift_tpow_exact n xs K f2 y)].
  - induction n as [| k IH].
    + cbn [tpow_space tpow_fn pow inner_sum]; ring.
    + change (inner_sum (list_prod ys (tpow_space k ys))
                        (tensor_fn (het_lift xs K f1) (tpow_fn k (het_lift xs K f1)))
                        (tensor_fn (het_lift xs K f2) (tpow_fn k (het_lift xs K f2))) =
              inner_sum ys (het_lift xs K f1) (het_lift xs K f2) *
              pow (inner_sum ys (het_lift xs K f1) (het_lift xs K f2)) k).
      rewrite inner_sum_tensor_factor, IH; reflexivity.
Qed.

Definition seesaw_tpow_metric2 {A B : Type} (n : nat)
    (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R) : Metric2 :=
  seesaw_gram_metric2 (tpow_space n xs) (tpow_space n ys)
    (tpow_kernel n K) (tpow_fn n f1) (tpow_fn n f2).

Theorem seesaw_tpow_metric2_entries :
  forall {A B : Type} (n : nat) (xs : list A) (ys : list B)
         (K : A -> B -> R) (f1 f2 : A -> R),
    let g  := seesaw_gram_metric2 xs ys K f1 f2 in
    let gn := seesaw_tpow_metric2 n xs ys K f1 f2 in
    g11 gn = pow (g11 g) n /\
    g12 gn = pow (g12 g) n /\
    g22 gn = pow (g22 g) n /\
    m2_det gn = pow (g11 g * g22 g) n - pow (g12 g * g12 g) n.
Proof.
  intros A B n xs ys K f1 f2 g gn.
  assert (H11 : g11 gn = pow (g11 g) n)
    by exact (inner_sum_tpow_lift_exact n xs ys K f1 f1).
  assert (H12 : g12 gn = pow (g12 g) n)
    by exact (inner_sum_tpow_lift_exact n xs ys K f1 f2).
  assert (H22 : g22 gn = pow (g22 g) n)
    by exact (inner_sum_tpow_lift_exact n xs ys K f2 f2).
  split; [exact H11 | split; [exact H12 | split; [exact H22 |]]].
  assert (Hpmul : forall a b k, pow a k * pow b k = pow (a * b) k).
  { intros a b k; induction k as [| k' IH]; cbn [pow]; [ring | rewrite <- IH; ring]. }
  unfold m2_det; rewrite H11, H12, H22, !Hpmul; reflexivity.
Qed.

(** Iterated [r]-step sequential seesaw chain ([P00W.heterodyne_lift_chain_exact]). *)
Fixpoint het_lift_iter {A : Type} (r : nat) (xs : list A)
    (K : A -> A -> R) (f : A -> R) : A -> R :=
  match r with
  | O => f
  | S r' => het_lift xs K (het_lift_iter r' xs K f)
  end.

Fixpoint het_kernel_pow {A : Type} (r : nat) (xs : list A)
    (K : A -> A -> R) : A -> A -> R :=
  match r with
  | O => K
  | S r' => het_kernel_comp xs (het_kernel_pow r' xs K) K
  end.

Theorem het_lift_iter_eq_kernel_pow :
  forall {A : Type} (r : nat) (xs : list A) (K : A -> A -> R) (f : A -> R) (y : A),
    het_lift_iter (S r) xs K f y = het_lift xs (het_kernel_pow r xs K) f y.
Proof.
  intros A r xs K f.
  induction r as [| r' IH]; intro y.
  - reflexivity.
  - change (het_lift_iter (S (S r')) xs K f y)
      with (het_lift xs K (het_lift_iter (S r') xs K f) y).
    cbn [het_kernel_pow].
    assert (Hext : het_lift xs K (het_lift_iter (S r') xs K f) y =
                   het_lift xs K (het_lift xs (het_kernel_pow r' xs K) f) y).
    { unfold het_lift; apply inner_sum_ext; [exact IH | intro; reflexivity]. }
    rewrite Hext.
    exact (heterodyne_lift_chain_exact xs xs (het_kernel_pow r' xs K) K f y).
Qed.

Theorem het_lift_iter_seesaw_adjoint :
  forall {A : Type} (r : nat) (xs : list A) (K : A -> A -> R) (f g : A -> R),
    inner_sum xs (het_lift_iter (S r) xs K f) g =
    inner_sum xs f (het_lift_adj xs (het_kernel_pow r xs K) g).
Proof.
  intros A r xs K f g.
  transitivity (inner_sum xs (het_lift xs (het_kernel_pow r xs K) f) g).
  - apply inner_sum_ext;
      [intro y; exact (het_lift_iter_eq_kernel_pow r xs K f y) | intro; reflexivity].
  - exact (heterodyne_seesaw_exact xs xs (het_kernel_pow r xs K) f g).
Qed.

(** ========================================================================= *)
(** 3. SBP TWO-READINGS (P00F) MIRROR LAW & 3-REGIME (P120/P125a) USB         *)
(** ========================================================================= *)

Local Lemma sbp_geo_scale_eq_pow :
  forall (d : R) (n : nat),
    geo 1 1 (INR n * d) = pow (geo 1 1 d) n.
Proof.
  intros d n.
  induction n as [| k IH].
  - cbn [INR pow]; unfold geo.
    replace (1 * (0 * d) / 1) with 0 by field; apply exp_0.
  - rewrite S_INR; cbn [pow].
    replace ((INR k + 1) * d) with (d + INR k * d) by ring.
    rewrite (geo_add_is_product 1 1 ltac:(lra) d (INR k * d)), IH; reflexivity.
Qed.

Theorem sbp_two_readings_displacement_exceeds :
  forall (d M : R),
    0 < d ->
    exists n : nat,
      (1 <= n)%nat /\
      M <= geo 1 1 (INR n * d) /\
      (0 < M -> geo 1 1 (- (INR n * d)) <= / M).
Proof.
  intros d M Hd.
  set (n := S (Z.to_nat (Z.max 0 (up (M / d))))).
  assert (Hn_ge1 : (1 <= n)%nat) by lia.
  assert (Hge : M <= INR n * d).
  { unfold n; rewrite S_INR, INR_IZR_INZ, Z2Nat.id by lia.
    destruct (archimed (M / d)) as [Hup _].
    assert (Hlt : M / d < IZR (Z.max 0 (up (M / d))) + 1).
    { pose proof (IZR_le _ _ (Z.le_max_r 0 (up (M / d)))). lra. }
    apply (Rmult_le_reg_r (/ d)); [apply Rinv_0_lt_compat; exact Hd |].
    replace (INR (Z.to_nat (Z.max 0 (up (M / d)))))
      with (IZR (Z.max 0 (up (M / d)))) in *
      by (rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
    unfold Rdiv in Hlt.
    replace ((IZR (Z.max 0 (up (M / d))) + 1) * d * / d)
      with (IZR (Z.max 0 (up (M / d))) + 1) by (field; lra).
    lra. }
  assert (Hgap : 1 + off 1 1 (INR n * d) <= geo 1 1 (INR n * d))
    by exact (reading_gap_nonneg 1 1 (INR n * d)).
  assert (Hoff_eq : off 1 1 (INR n * d) = INR n * d) by (unfold off; field).
  assert (Hgeo_ge : M <= geo 1 1 (INR n * d)) by lra.
  exists n; split; [exact Hn_ge1 | split; [exact Hgeo_ge |]].
  intro HM.
  rewrite (geo_neg_is_reciprocal 1 1 ltac:(lra) (INR n * d)).
  exact (Rinv_le_contravar M (geo 1 1 (INR n * d)) HM Hgeo_ge).
Qed.

(** [UniversalSolverBase] tracking the [n]-th tensor power of a seesaw Gram [Metric2]. *)
Definition seesaw_power_usb {A B : Type}
    (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R)
    : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun n => let gm := seesaw_tpow_metric2 n xs ys K f1 f2 in
              cyl_finite (g11 gm) (g12 gm))
    (fun n => Rabs (g12 (seesaw_tpow_metric2 n xs ys K f1 f2)))
    (fun n => pos_guard (g11 (seesaw_tpow_metric2 n xs ys K f1 f2)))
    (pos_guard_nondeg nat
       (fun n => Rabs (g12 (seesaw_tpow_metric2 n xs ys K f1 f2)))
       (fun n => g11 (seesaw_tpow_metric2 n xs ys K f1 f2))).

(** ========================================================================= *)
(** 4. EXACT DICHOTOMY: RANK-1 COLLAPSE (d = 0) VS. NON-COLLAPSE (d > 0)      *)
(** ========================================================================= *)

Definition pairing_is_rank1 {A B : Type} (K : A -> B -> R) : Prop :=
  exists (u : A -> R) (v : B -> R), forall x y, K x y = u x * v y.

Theorem rank1_implies_m2_det_zero :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R),
    pairing_is_rank1 K ->
    m2_det (seesaw_gram_metric2 xs ys K f1 f2) = 0.
Proof.
  intros A B xs ys K f1 f2 [u [v HK]].
  assert (Hlift : forall f y, het_lift xs K f y = inner_sum xs f u * v y).
  { intros f y; unfold het_lift.
    replace (inner_sum xs f (fun x => K x y))
      with (inner_sum xs f (fun x => u x * v y))
      by (apply inner_sum_ext; [intro; reflexivity | intro x; symmetry; exact (HK x y)]).
    rewrite (inner_sum_ext xs f f (fun x => u x * v y) (fun x => v y * u x)
               (fun _ => eq_refl) (fun x => Rmult_comm (u x) (v y))).
    rewrite inner_sum_scale_r; ring. }
  unfold m2_det, seesaw_gram_metric2; cbn [g11 g12 g22].
  set (c1 := inner_sum xs f1 u).
  set (c2 := inner_sum xs f2 u).
  rewrite (inner_sum_ext ys (het_lift xs K f1) (fun y => c1 * v y)
                            (het_lift xs K f1) (fun y => c1 * v y)
                            (Hlift f1) (Hlift f1)).
  rewrite (inner_sum_ext ys (het_lift xs K f1) (fun y => c1 * v y)
                            (het_lift xs K f2) (fun y => c2 * v y)
                            (Hlift f1) (Hlift f2)).
  rewrite (inner_sum_ext ys (het_lift xs K f2) (fun y => c2 * v y)
                            (het_lift xs K f2) (fun y => c2 * v y)
                            (Hlift f2) (Hlift f2)).
  rewrite !inner_sum_scale_l, !inner_sum_scale_r; ring.
Qed.

Theorem rank1_tpow_stays_rank1 :
  forall {A B : Type} (K : A -> B -> R) (n : nat),
    pairing_is_rank1 K ->
    pairing_is_rank1 (tpow_kernel n K).
Proof.
  intros A B K n [u [v HK]].
  exists (tpow_fn n u), (tpow_fn n v).
  induction n as [| k IH]; intros x y.
  - cbn [tpow_kernel tpow_fn]; ring.
  - destruct x as [x0 xr], y as [y0 yr].
    cbn [tpow_kernel tpow_fn]; unfold tensor_kernel, tensor_fn; cbn [fst snd].
    rewrite HK, IH; ring.
Qed.

(** A balanced rank-1 (collapsed) kernel stays pinned at the mirror
    [|g12| = g11] in [RegMetastable] at every tensor power [n]. *)
Theorem rank1_balanced_pinned_metastable :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R),
    let g := seesaw_gram_metric2 xs ys K f1 f2 in
    pairing_is_rank1 K ->
    g11 g = g22 g ->
    0 < g11 g ->
    forall n : nat,
      let gn := seesaw_tpow_metric2 n xs ys K f1 f2 in
      m2_det gn = 0 /\
      Rabs (g12 gn) = g11 gn /\
      usb_stability_regime (seesaw_power_usb xs ys K f1 f2) n = RegMetastable.
Proof.
  intros A B xs ys K f1 f2 g Hr1 Hbal Hpos n gn.
  destruct (seesaw_tpow_metric2_entries n xs ys K f1 f2) as [H11 [H12 [H22 _]]].
  fold g gn in H11, H12, H22.
  assert (Hdet0 : m2_det g = 0) by exact (rank1_implies_m2_det_zero xs ys K f1 f2 Hr1).
  assert (Hdetn : m2_det gn = 0)
    by exact (rank1_implies_m2_det_zero _ _ _ _ _ (rank1_tpow_stays_rank1 K n Hr1)).
  assert (Hg11_pos : 0 < g11 gn) by (rewrite H11; apply pow_lt; exact Hpos).
  assert (Hsq : g12 gn * g12 gn = g11 gn * g11 gn).
  { unfold m2_det in Hdetn.
    assert (Heq_diag : g22 gn = g11 gn) by (rewrite H22, H11, Hbal; reflexivity).
    rewrite Heq_diag in Hdetn; lra. }
  assert (Habs_eq : Rabs (g12 gn) = g11 gn).
  { pose proof (Rabs_pos (g12 gn)).
    assert (Habs_sq : Rabs (g12 gn) * Rabs (g12 gn) = g12 gn * g12 gn)
      by (unfold Rabs; destruct (Rcase_abs (g12 gn)); ring).
    nra. }
  split; [exact Hdetn | split; [exact Habs_eq |]].
  unfold usb_stability_regime; cbn [usb_P usb_Q_den seesaw_power_usb mk_std_usb].
  fold gn; rewrite (pos_guard_eq (g11 gn) Hg11_pos), (Rabs_pos_eq (Rabs (g12 gn)) (Rabs_pos _)), Habs_eq.
  destruct (Rle_lt_dec (g11 gn) ((2 / 3) * g11 gn)); [lra |].
  destruct (Rle_lt_dec (g11 gn) (g11 gn)); [reflexivity | lra].
Qed.

Local Lemma pow_lt_pow_iff_pos :
  forall (a b : R) (n : nat),
    0 <= a -> 0 <= b -> (1 <= n)%nat ->
    (a < b <-> pow a n < pow b n).
Proof.
  intros a b n Ha Hb Hn.
  split.
  - intro Hlt.
    induction n as [| k IH]; [lia |].
    destruct k as [| k'].
    + cbn [pow]; lra.
    + change (pow a (S (S k'))) with (a * pow a (S k')).
      change (pow b (S (S k'))) with (b * pow b (S k')).
      assert (Hk : pow a (S k') < pow b (S k')) by (apply IH; lia).
      assert (Hap : 0 <= pow a (S k')) by (apply pow_le; exact Ha).
      assert (Hbp : 0 < pow b (S k')) by (apply pow_lt; lra).
      nra.
  - intro Hpow.
    destruct (Rlt_le_dec a b) as [Hlt | Hge]; [exact Hlt | exfalso].
    assert (Hle : pow b n <= pow a n).
    { clear Hpow Hn.
      induction n as [| k IH]; cbn [pow]; [lra |].
      assert (Hbk : 0 <= pow b k) by (apply pow_le; exact Hb).
      nra. }
    lra.
Qed.

(** Exact non-collapse preservation: [m2_pos_def] at power 1 iff at ANY power [n >= 1],
    and rules out rank-1 collapse at every power [n >= 1]. *)
Theorem m2_pos_def_iff_all_powers_pos_def :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R)
         (f1 f2 : A -> R) (n : nat),
    (1 <= n)%nat ->
    (m2_pos_def (seesaw_gram_metric2 xs ys K f1 f2) <->
     m2_pos_def (seesaw_tpow_metric2 n xs ys K f1 f2)) /\
    (m2_pos_def (seesaw_gram_metric2 xs ys K f1 f2) ->
     ~ pairing_is_rank1 (tpow_kernel n K)).
Proof.
  intros A B xs ys K f1 f2 n Hn.
  set (g := seesaw_gram_metric2 xs ys K f1 f2).
  set (gn := seesaw_tpow_metric2 n xs ys K f1 f2).
  destruct (seesaw_tpow_metric2_entries n xs ys K f1 f2) as [H11 [_ [_ Hdet]]].
  fold g gn in H11, Hdet.
  assert (Hg11_nn : 0 <= g11 g) by exact (inner_sum_self_nonneg ys (het_lift xs K f1)).
  assert (Hg22_nn : 0 <= g22 g) by exact (inner_sum_self_nonneg ys (het_lift xs K f2)).
  assert (Hg12_sq_nn : 0 <= g12 g * g12 g) by nra.
  assert (Hprod_nn : 0 <= g11 g * g22 g) by nra.
  assert (Hiff : m2_pos_def g <-> m2_pos_def gn).
  { unfold m2_pos_def; split; intros [Hp Hd].
    - split; [rewrite H11; apply pow_lt; exact Hp |].
      rewrite Hdet.
      assert (Hlt : g12 g * g12 g < g11 g * g22 g) by (unfold m2_det in Hd; lra).
      pose proof (proj1 (pow_lt_pow_iff_pos _ _ n Hg12_sq_nn Hprod_nn Hn) Hlt).
      lra.
    - split.
      + rewrite H11 in Hp.
        destruct Hg11_nn as [Hlt | Heq]; [exact Hlt |].
        exfalso; rewrite <- Heq in Hp.
        destruct n as [| k]; [lia | cbn [pow] in Hp; lra].
      + rewrite Hdet in Hd.
        assert (Hlt : pow (g12 g * g12 g) n < pow (g11 g * g22 g) n) by lra.
        pose proof (proj2 (pow_lt_pow_iff_pos _ _ n Hg12_sq_nn Hprod_nn Hn) Hlt).
        unfold m2_det; lra. }
  split; [exact Hiff |].
  intros Hpd Hr1.
  destruct (proj1 Hiff Hpd) as [_ Hd_pos].
  pose proof (rank1_implies_m2_det_zero
                (tpow_space n xs) (tpow_space n ys) (tpow_kernel n K)
                (tpow_fn n f1) (tpow_fn n f2) Hr1) as Hd0.
  change (m2_det gn = 0) in Hd0; lra.
Qed.

(** ANY balanced non-collapsed kernel ([m2_pos_def]) sits strictly off the mirror
    ([d > 0]) and enters [RegStable] + [P03b] diagonal dominance at finite power [n >= 1]. *)
Theorem m2_pos_def_balanced_scales_into_reg_stable :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R),
    let g := seesaw_gram_metric2 xs ys K f1 f2 in
    g11 g = g22 g ->
    m2_pos_def g ->
    exists n : nat,
      (1 <= n)%nat /\
      let gn := seesaw_tpow_metric2 n xs ys K f1 f2 in
      0 < g11 gn /\
      Rabs (g12 gn) <= g11 gn / 2 /\
      usb_stability_regime (seesaw_power_usb xs ys K f1 f2) n = RegStable /\
      DomainAffineWitness (seesaw_power_usb xs ys K f1 f2) (fun k => k = n) /\
      0 < g11 gn / 2 /\
      g11 gn / 2 <= g11 gn + g12 gn.
Proof.
  intros A B xs ys K f1 f2 g Hbal [Hg11_pos Hdet_pos].
  assert (Habs_lt : Rabs (g12 g) < g11 g).
  { unfold m2_det in Hdet_pos; rewrite <- Hbal in Hdet_pos.
    assert (Hsq : Rabs (g12 g) * Rabs (g12 g) = g12 g * g12 g)
      by (unfold Rabs; destruct (Rcase_abs (g12 g)); ring).
    pose proof (Rabs_pos (g12 g)).
    nra. }
  assert (Hexists_n : exists n : nat,
    (1 <= n)%nat /\ Rabs (g12 (seesaw_tpow_metric2 n xs ys K f1 f2)) <=
                     g11 (seesaw_tpow_metric2 n xs ys K f1 f2) / 2).
  { destruct (Req_dec (g12 g) 0) as [Hz | Hnz].
    - exists 1%nat; split; [lia |].
      destruct (seesaw_tpow_metric2_entries 1%nat xs ys K f1 f2) as [H11 [H12 _]].
      fold g in H11, H12; rewrite H11, H12, Hz; cbn [pow]; rewrite !Rmult_1_r, Rabs_R0; lra.
    - assert (Habs_pos : 0 < Rabs (g12 g)) by (apply Rabs_pos_lt; exact Hnz).
      set (ratio := g11 g / Rabs (g12 g)).
      assert (Hratio_gt1 : 1 < ratio).
      { unfold ratio; apply (Rmult_lt_reg_r (Rabs (g12 g))); [exact Habs_pos |].
        replace (g11 g / Rabs (g12 g) * Rabs (g12 g)) with (g11 g) by (field; lra).
        lra. }
      set (d := ln ratio).
      assert (Hd_pos : 0 < d)
        by (unfold d; rewrite <- ln_1; apply ln_increasing; lra).
      destruct (sbp_two_readings_displacement_exceeds d 2 Hd_pos) as [n [Hn_ge1 [Hgeo_ge _]]].
      exists n; split; [exact Hn_ge1 |].
      destruct (seesaw_tpow_metric2_entries n xs ys K f1 f2) as [H11 [H12 _]].
      fold g in H11, H12.
      rewrite H11, H12, <- RPow_abs.
      rewrite sbp_geo_scale_eq_pow in Hgeo_ge.
      assert (Hgeo_eq : geo 1 1 d = ratio)
        by (unfold geo, d; replace (1 * ln ratio / 1) with (ln ratio) by field; apply exp_ln; lra).
      rewrite Hgeo_eq in Hgeo_ge.
      assert (Hrat_pow : pow ratio n = pow (g11 g) n / pow (Rabs (g12 g)) n).
      { unfold ratio; clear - Habs_pos.
        induction n as [| k IH]; cbn [pow];
          [field | rewrite IH; field; split; try apply pow_nonzero; lra]. }
      rewrite Hrat_pow in Hgeo_ge.
      assert (Hp_abs : 0 < pow (Rabs (g12 g)) n) by (apply pow_lt; exact Habs_pos).
      apply (Rmult_le_reg_r (/ pow (Rabs (g12 g)) n)); [apply Rinv_0_lt_compat; exact Hp_abs |].
      replace (pow (Rabs (g12 g)) n * / pow (Rabs (g12 g)) n) with 1 by (field; lra).
      replace (pow (g11 g) n / 2 * / pow (Rabs (g12 g)) n)
        with ((pow (g11 g) n / pow (Rabs (g12 g)) n) / 2) by (unfold Rdiv; ring).
      lra. }
  destruct Hexists_n as [n [Hn_ge1 Hmargin]].
  exists n; split; [exact Hn_ge1 |].
  set (gn := seesaw_tpow_metric2 n xs ys K f1 f2) in *.
  destruct (seesaw_tpow_metric2_entries n xs ys K f1 f2) as [H11 _].
  fold g gn in H11.
  assert (Hg11n_pos : 0 < g11 gn) by (rewrite H11; apply pow_lt; exact Hg11_pos).
  assert (Hreg : usb_stability_regime (seesaw_power_usb xs ys K f1 f2) n = RegStable).
  { unfold usb_stability_regime; cbn [usb_P usb_Q_den seesaw_power_usb mk_std_usb].
    fold gn; rewrite (pos_guard_eq (g11 gn) Hg11n_pos), (Rabs_pos_eq (Rabs (g12 gn)) (Rabs_pos _)).
    destruct (Rle_lt_dec (Rabs (g12 gn)) ((2 / 3) * g11 gn)); [reflexivity | lra]. }
  assert (Hdaw : DomainAffineWitness (seesaw_power_usb xs ys K f1 f2) (fun k => k = n)).
  { apply daw_of_le; intros k ->.
    cbn [usb_P usb_Q_den seesaw_power_usb mk_std_usb].
    fold gn; rewrite (pos_guard_eq (g11 gn) Hg11n_pos).
    split; [apply Rabs_pos | split; [exact Hg11n_pos | lra]]. }
  destruct (petersson_second_moment_pos (g11 gn) (g12 gn) Hg11n_pos Hmargin) as [Hhalf Hspan].
  exact (conj Hg11n_pos (conj Hmargin (conj Hreg (conj Hdaw (conj Hhalf Hspan))))).
Qed.

(** Full SBP collision bridge: balanced non-collapsed kernel + [P03a.SiegelLowerCyl]
    yields [n >= 1], [RegStable], [P03b.PeterssonUpperCyl], and [P03g.RigidCollisionStructure]. *)
Theorem m2_pos_def_balanced_builds_p03_collision :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R)
         (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (h_main V delta rowDim m remainder err_lo err_hi : R),
    let g := seesaw_gram_metric2 xs ys K f1 f2 in
    g11 g = g22 g ->
    m2_pos_def g ->
    0 < m ->
    SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
    (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
    exists n : nat,
      (1 <= n)%nat /\
      let gn := seesaw_tpow_metric2 n xs ys K f1 f2 in
      usb_stability_regime (seesaw_power_usb xs ys K f1 f2) n = RegStable /\
      PeterssonUpperCyl h_main V delta rowDim m remainder err_hi (g11 gn) (g12 gn) /\
      (exists RC : RigidCollisionStructure unit unit,
         rc_adm RC tt tt /\
         rc_obs RC tt tt = (V + 2 * delta) / rowDim /\
         rc_rigid_lower RC tt tt = h_main - err_lo /\
         rc_coupled_upper RC tt tt = h_main - m * remainder + err_hi) /\
      remainder <= (err_lo + err_hi) / m.
Proof.
  intros A B xs ys K f1 f2 Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi g Hbal Hpd Hm HS Hshell.
  destruct (m2_pos_def_balanced_scales_into_reg_stable xs ys K f1 f2 Hbal Hpd)
    as [n [Hn_ge1 [Hg11n [Hmargin [Hreg _]]]]].
  set (gn := seesaw_tpow_metric2 n xs ys K f1 f2) in *.
  assert (HP : PeterssonUpperCyl h_main V delta rowDim m remainder err_hi (g11 gn) (g12 gn))
    by exact (mk_petersson_upper_cyl h_main V delta rowDim m remainder err_hi
                (g11 gn) (g12 gn) Hm Hg11n Hmargin Hshell).
  destruct (p03_siegel_petersson_is_rigid_collision
              Place pbase arch_norm pnorm
              h_main V delta rowDim m remainder err_lo err_hi (g11 gn) (g12 gn) HS HP)
    as [RC [Hadm [Hobs [Hlo [Hhi Hrem]]]]].
  exists n; split; [exact Hn_ge1 |].
  split; [exact Hreg |].
  split; [exact HP |].
  split; [exists RC; exact (conj Hadm (conj Hobs (conj Hlo Hhi))) | exact Hrem].
Qed.

(** ========================================================================= *)
(** 5. BASE-FREE PER-PRIME LOCAL FIBER PRICE DEFECT & AMORTIZED POWER HEIGHT  *)
(** ========================================================================= *)

Record LocalPrimeFiberSystem : Type := mk_local_prime_fiber_sys {
  lpfs_primes    : list nat;
  lpfs_H_glob    : R;
  lpfs_arch_H    : R;
  lpfs_pnorm_p   : nat -> R -> R;
  lpfs_p_glob    : R;
  lpfs_pi_loc    : nat -> R;
  lpfs_H_nz      : lpfs_H_glob <> 0;
  lpfs_arch_pos  : 0 < lpfs_arch_H;
  lpfs_pnorm_pos : forall p : nat, In p lpfs_primes -> 0 < lpfs_pnorm_p p lpfs_H_glob;
  lpfs_prod_form :
    ln lpfs_arch_H +
    Rsum (map (fun p => ln (lpfs_pnorm_p p lpfs_H_glob)) lpfs_primes) = 0;
  lpfs_local_bd  :
    forall p : nat, In p lpfs_primes ->
      lpfs_p_glob - lpfs_pi_loc p <= - ln (lpfs_pnorm_p p lpfs_H_glob)
}.

Local Lemma Rsum_map_neg_eq :
  forall {A : Type} (f : A -> R) (xs : list A),
    Rsum (map (fun x => - f x) xs) = - Rsum (map f xs).
Proof.
  intros A f xs; induction xs as [| x rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Theorem adelic_local_price_defect_bound :
  forall (Sys : LocalPrimeFiberSystem),
    Rsum (map (fun p => lpfs_p_glob Sys - lpfs_pi_loc Sys p) (lpfs_primes Sys)) <=
      ln (lpfs_arch_H Sys) /\
    (forall (loss_p : nat -> R) (lnB_p : nat -> R),
       (forall p : nat, In p (lpfs_primes Sys) ->
          lpfs_p_glob Sys - lpfs_pi_loc Sys p = loss_p p * ln (INR p)) ->
       (forall p : nat, In p (lpfs_primes Sys) -> lnB_p p <> 0) ->
       Rsum (map (fun p => loss_p p * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                 (lpfs_primes Sys)) <=
         ln (lpfs_arch_H Sys)).
Proof.
  intro Sys.
  assert (Hsum_le :
    Rsum (map (fun p => lpfs_p_glob Sys - lpfs_pi_loc Sys p) (lpfs_primes Sys)) <=
    ln (lpfs_arch_H Sys)).
  { eapply Rle_trans; [apply Rsum_map_le; exact (lpfs_local_bd Sys) |].
    rewrite Rsum_map_neg_eq; pose proof (lpfs_prod_form Sys); lra. }
  split; [exact Hsum_le |].
  intros loss_p lnB_p Hloss HlnB.
  assert (Hmap_eq :
    map (fun p => loss_p p * bvcyl_inv_rho (pp_cyl (lnB_p p) p)) (lpfs_primes Sys) =
    map (fun p => lpfs_p_glob Sys - lpfs_pi_loc Sys p) (lpfs_primes Sys)).
  { apply map_ext_in; intros p Hin.
    rewrite (pp_inv_rho_eq_ln (lnB_p p) p (HlnB p Hin)); symmetry; exact (Hloss p Hin). }
  rewrite Hmap_eq; exact Hsum_le.
Qed.

Theorem tensor_power_amortized_height :
  forall (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (N : nat) (c : R) (y : Place -> R),
    (forall H, H <> 0 -> 0 < arch_norm H) ->
    arch_norm 1 = 1 ->
    (forall a b, arch_norm (a * b) = arch_norm a * arch_norm b) ->
    (forall p x, 0 <= pnorm p x) ->
    (forall p, pnorm p 1 = 1) ->
    (forall p a b, pnorm p (a * b) = pnorm p a * pnorm p b) ->
    sbp_height_le Place pbase arch_norm pnorm c y ->
    sbp_height_le Place pbase arch_norm pnorm (INR N * c) (fun p => pow (y p) N).
Proof.
  intros Place pbase arch_norm pnorm N c y
         Harch_pos Harch_one Harch_mul Hpnorm_nn Hpnorm_one Hpnorm_mul Hy.
  pose proof (sbp_height_pow Place pbase arch_norm pnorm
                Harch_pos Harch_one Harch_mul Hpnorm_nn Hpnorm_one Hpnorm_mul
                N c y Hy) as Hpow.
  replace (cline_scale 0 (INR N) c) with (INR N * c) in Hpow
    by (unfold cline_scale; ring).
  exact Hpow.
Qed.
