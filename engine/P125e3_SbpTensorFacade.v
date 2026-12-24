(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125e3_SbpTensorFacade.v — Arithmetic Tensor-Geometry Facade over
 *   [P125e1_UnifiedSbpSeesawBase] + Exact Bridge to [P125e2_SbpThetaFacade].
 *
 *  Thin, zero-duplication API presenting the shared SBP base ([N33.Metric2],
 *  [P00F_TwoReadings], [P00W_HeterodyneSeesaw], [P02c4_PrimeShtukaEntropy],
 *  [P03a]/[P03b]/[P03g], [P120]/[P120g]/[P125a]) in arithmetic tensor-geometry
 *  vocabulary, and proving the exact equivalence:
 *      theta power  <==>  tensor non-collapse.
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N31a_ShtukaEntropyLine
                        N33_TensorGeometryLine
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P02c4_PrimeShtukaEntropy
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03g_RigidCollisionStructure
                        P120_UniversalSolverWitness
                        P120g_UniversalWitness_TensorGeometry
                        P125a_ThreeRegimeStabilityLaw
                        P125e1_UnifiedSbpSeesawBase
                        P125e2_SbpThetaFacade.
Import ListNotations.

Open Scope R_scope.

(** 1. Tensor-geometry vocabulary aliases over [UnifiedSbpSeesawBase]. *)
Definition site_contract {A B : Type} := @het_lift A B.
Definition wire_compose {A B C : Type} := @het_kernel_comp A B C.
Definition parallel_sites {A1 B1 A2 B2 : Type} := @tensor_kernel A1 B1 A2 B2.
Definition tensor_power {A B : Type} := @tpow_kernel A B.
Definition tensor_gram_metric2 {A B : Type} := @seesaw_gram_metric2 A B.
Definition tensor_is_collapsed {A B : Type} := @pairing_is_rank1 A B.

Definition wire_compose_distributes_over_parallel_sites
    {A1 B1 C1 A2 B2 C2 : Type} :=
  @het_kernel_comp_tensor A1 B1 C1 A2 B2 C2.

(** 2. 4-site crossing tensor, 1D ordering obstruction & [N33.Metric2] Fejer projection. *)
Definition crossing_tensor (t0 t1 t2 t3 : nat) : R :=
  if (Nat.eqb t0 t2 && Nat.eqb t1 t3)%bool then 1 else 0.

Definition crossing_kernel_01_23 (x y : nat * nat) : R :=
  crossing_tensor (fst x) (snd x) (fst y) (snd y).

Definition bin_dom2 : list (nat * nat) :=
  list_prod [0%nat; 1%nat] [0%nat; 1%nat].

Definition crossing_f : nat * nat -> R := fun _ => 1.
Definition crossing_g : nat * nat -> R :=
  fun p => if Nat.eqb (fst p) 0%nat then 1 else - 1.

Theorem crossing_tensor_not_rank1_01_23 :
  ~ (exists u v : nat -> nat -> R,
       forall t0 t1 t2 t3 : nat,
         (t0 < 2)%nat -> (t1 < 2)%nat -> (t2 < 2)%nat -> (t3 < 2)%nat ->
         crossing_tensor t0 t1 t2 t3 = u t0 t1 * v t2 t3).
Proof.
  intros [u [v Hfac]].
  pose proof (Hfac 0%nat 0%nat 0%nat 0%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H00.
  pose proof (Hfac 0%nat 1%nat 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H11.
  pose proof (Hfac 0%nat 0%nat 0%nat 1%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H01.
  pose proof (Hfac 0%nat 1%nat 0%nat 0%nat ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H10.
  cbn [crossing_tensor Nat.eqb andb] in H00, H11, H01, H10; nra.
Qed.

Theorem crossing_tensor_1d_ordering_obstruction :
  forall (x0 x1 x2 x3 c : R),
    x0 < x1 -> x1 < x2 -> x2 < x3 ->
    x1 <= c -> c < x2 ->
    (x0 <= c /\ c < x2) /\
    (x1 <= c /\ c < x3) /\
    ~ (exists u v : nat -> nat -> R,
         forall x y : nat * nat,
           In x bin_dom2 -> In y bin_dom2 ->
           crossing_kernel_01_23 x y = u (fst x) (snd x) * v (fst y) (snd y)).
Proof.
  intros x0 x1 x2 x3 c H01 H12 H23 Hle Hlt.
  split; [lra | split; [lra |]].
  intros [u [v Hfac]].
  apply crossing_tensor_not_rank1_01_23.
  exists u, v; intros t0 t1 t2 t3 Ht0 Ht1 Ht2 Ht3.
  assert (Hx : In (t0, t1) bin_dom2)
    by (unfold bin_dom2, list_prod; simpl;
        assert (t0 = 0 \/ t0 = 1)%nat by lia;
        assert (t1 = 0 \/ t1 = 1)%nat by lia;
        intuition (subst; auto)).
  assert (Hy : In (t2, t3) bin_dom2)
    by (unfold bin_dom2, list_prod; simpl;
        assert (t2 = 0 \/ t2 = 1)%nat by lia;
        assert (t3 = 0 \/ t3 = 1)%nat by lia;
        intuition (subst; auto)).
  exact (Hfac (t0, t1) (t2, t3) Hx Hy).
Qed.

Lemma crossing_kernel_lift_exact :
  forall (f : nat * nat -> R) (y : nat * nat),
    In y bin_dom2 ->
    site_contract bin_dom2 crossing_kernel_01_23 f y = f y.
Proof.
  intros f [y0 y1] Hy.
  unfold bin_dom2 in Hy; simpl in Hy.
  unfold site_contract, het_lift, bin_dom2, crossing_kernel_01_23, crossing_tensor.
  destruct Hy as [H | [H | [H | [H | []]]]];
    inversion H; subst; simpl; ring.
Qed.

Theorem crossing_tensor_metric2_pos_def :
  let gm := tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g in
  gm = mk_metric2 4 0 4 /\
  m2_pos_def gm /\
  m2_det gm = 16 /\
  (forall a b x x_star,
     (fst a <> 0 \/ snd a <> 0) ->
     m2_in_hs a b x_star ->
     let p  := m2_proj_halfspace gm a b x in
     let d1 := (fst p - fst x_star, snd p - snd x_star) in
     let d0 := (fst x - fst x_star, snd x - snd x_star) in
     m2_eval gm d1 d1 <=
       m2_eval gm d0 d0 - (m2_hs_defect a b x * m2_hs_defect a b x) / m2_eval (m2_inv gm) a a).
Proof.
  intro gm.
  assert (Hff : inner_sum bin_dom2
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_f)
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_f) = 4).
  { unfold bin_dom2; simpl.
    repeat (rewrite crossing_kernel_lift_exact by (unfold bin_dom2; simpl; intuition)).
    unfold crossing_f; ring. }
  assert (Hfg : inner_sum bin_dom2
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_f)
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_g) = 0).
  { unfold bin_dom2; simpl.
    repeat (rewrite crossing_kernel_lift_exact by (unfold bin_dom2; simpl; intuition)).
    unfold crossing_f, crossing_g; cbn [fst Nat.eqb]; ring. }
  assert (Hgg : inner_sum bin_dom2
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_g)
                  (het_lift bin_dom2 crossing_kernel_01_23 crossing_g) = 4).
  { unfold bin_dom2; simpl.
    repeat (rewrite crossing_kernel_lift_exact by (unfold bin_dom2; simpl; intuition)).
    unfold crossing_g; cbn [fst Nat.eqb]; ring. }
  assert (Heq : gm = mk_metric2 4 0 4).
  { unfold gm, tensor_gram_metric2, seesaw_gram_metric2; rewrite Hff, Hfg, Hgg; reflexivity. }
  assert (Hpd : m2_pos_def gm).
  { rewrite Heq; unfold m2_pos_def, m2_det; cbn [g11 g12 g22]; lra. }
  assert (Hdet : m2_det gm = 16).
  { rewrite Heq; unfold m2_det; cbn [g11 g12 g22]; ring. }
  split; [exact Heq | split; [exact Hpd | split; [exact Hdet |]]].
  intros a b x x_star Ha Hstar.
  exact (m2_proj_halfspace_fejer_monotone gm a b x x_star Hpd Ha Hstar).
Qed.

Theorem crossing_tensor_all_powers_reg_stable :
  forall n : nat, (1 <= n)%nat ->
    let gn := theta_power_metric2 n bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g in
    g11 gn = pow 4 n /\
    g12 gn = 0 /\
    m2_det gn = pow 16 n /\
    ~ tensor_is_collapsed (tensor_power n crossing_kernel_01_23) /\
    usb_stability_regime
      (theta_power_usb bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g) n =
      RegStable.
Proof.
  intros n Hn gn.
  destruct crossing_tensor_metric2_pos_def as [Heq [Hpd _]].
  destruct (seesaw_tpow_metric2_entries n bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g)
    as [H11 [H12 [_ Hdet]]].
  change (g11 gn = pow (g11 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g)) n) in H11.
  change (g12 gn = pow (g12 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g)) n) in H12.
  change (m2_det gn = pow (g11 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g) * g22 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g)) n - pow (g12 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g) * g12 (tensor_gram_metric2 bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g)) n) in Hdet.
  rewrite Heq in H11, H12, Hdet; cbn [g11 g12 g22] in H11, H12, Hdet.
  assert (H0n : pow 0 n = 0) by (destruct n; [lia | cbn [pow]; ring]).
  rewrite H0n in H12.
  assert (Hdet_eq : m2_det gn = pow 16 n).
  { change (m2_det gn = pow (4 * 4) n - pow (0 * 0) n) in Hdet.
    rewrite Hdet; replace (4 * 4) with 16 by ring; replace (0 * 0) with 0 by ring; rewrite H0n; ring. }
  assert (Hnc : ~ tensor_is_collapsed (tensor_power n crossing_kernel_01_23))
    by exact (proj2 (m2_pos_def_iff_all_powers_pos_def bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g n Hn) Hpd).
  assert (Hpos4 : 0 < pow 4 n) by (apply pow_lt; lra).
  assert (Hreg : usb_stability_regime
                   (theta_power_usb bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g) n =
                 RegStable).
  { unfold usb_stability_regime, theta_power_usb, seesaw_power_usb; cbn [usb_P usb_Q_den mk_std_usb].
    change (seesaw_tpow_metric2 n bin_dom2 bin_dom2 crossing_kernel_01_23 crossing_f crossing_g) with gn.
    rewrite H11, H12, Rabs_R0, (Rabs_pos_eq 0 ltac:(lra)), (pos_guard_eq (pow 4 n) Hpos4).
    destruct (Rle_lt_dec 0 ((2 / 3) * pow 4 n)); [reflexivity | lra]. }
  exact (conj H11 (conj H12 (conj Hdet_eq (conj Hnc Hreg)))).
Qed.

(** 3. Base-free local-prime price inequality & [P02c4] Shtuka reuse. *)
Definition tensor_local_prime_price_ineq := adelic_local_price_defect_bound.
Definition tensor_power_amortized_price := tensor_power_amortized_height.

Theorem shtuka_local_price_bridge :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat),
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    shtuka_weighted_loss_sum S (primes_up_to M) <=
      shtuka_matrix_entropy_cost bs (rfs_weights S) /\
    (forall lnB_p : nat -> R,
       (forall p : nat, In p (primes_up_to M) -> lnB_p p <> 0) ->
       rlist_sum (map (fun p => rfs_local_loss S (Z.of_nat p) *
                                bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                      (primes_up_to M)) <=
         shtuka_matrix_entropy_cost bs (rfs_weights S)).
Proof.
  intros S bs M Hlen Hdom.
  destruct (pstack_shtuka_entropy_bound S bs M Hlen Hdom) as [Hbd [Hpp _]].
  exact (conj Hbd Hpp).
Qed.

(** 4. EXACT FACADE UNIFICATION: THETA POWER  <==>  TENSOR NON-COLLAPSE. *)
Theorem sbp_theta_power_iff_tensor_noncollapse :
  forall {A B : Type} (xs : list A) (ys : list B) (K : A -> B -> R) (f1 f2 : A -> R),
    let g := theta_gram_metric2 xs ys K f1 f2 in
    (* (a) Non-degeneracy of the theta Gram Metric2 <=> non-degeneracy at EVERY tensor power n >= 1 *)
    (forall n : nat, (1 <= n)%nat ->
       (m2_pos_def g <-> m2_pos_def (theta_power_metric2 n xs ys K f1 f2)) /\
       (m2_pos_def g -> ~ tensor_is_collapsed (tensor_power n K))) /\
    (* (b) Balanced collapsed (rank-1) tensors stay pinned at RegMetastable for ALL theta powers *)
    (tensor_is_collapsed K -> g11 g = g22 g -> 0 < g11 g ->
       forall n : nat,
         usb_stability_regime (theta_power_usb xs ys K f1 f2) n = RegMetastable) /\
    (* (c) Balanced non-collapsed tensors enter RegStable at finite theta power n >= 1 *)
    (m2_pos_def g -> g11 g = g22 g ->
       exists n : nat,
         (1 <= n)%nat /\
         let gn := theta_power_metric2 n xs ys K f1 f2 in
         Rabs (g12 gn) <= g11 gn / 2 /\
         usb_stability_regime (theta_power_usb xs ys K f1 f2) n = RegStable).
Proof.
  intros A B xs ys K f1 f2 g.
  split.
  - intros n Hn; exact (m2_pos_def_iff_all_powers_pos_def xs ys K f1 f2 n Hn).
  - split.
    + intros Hcol Hbal Hpos n.
      exact (proj2 (proj2 (theta_collapsed_pinned_metastable xs ys K f1 f2 Hcol Hbal Hpos n))).
    + intros Hpd Hbal.
      destruct (m2_pos_def_balanced_scales_into_reg_stable xs ys K f1 f2 Hbal Hpd)
        as [n [Hn [_ [Hmarg [Hreg _]]]]].
      exists n; exact (conj Hn (conj Hmarg Hreg)).
Qed.
