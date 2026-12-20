(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap5b_DirichletSeriesHol.v — Dirichlet series on [Re > 1]:
    continued-fraction dominated convergence of the twisted von Mangoldt series,
    holomorphy of bounded-coefficient Dirichlet series, the log-derivative of
    the Euler factor [E_q], and finite-product helpers.

    Zero [Axiom], zero [Parameter], zero [Admitted]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine N13b_RamanujanCFLine N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00A_WordStructure P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore P85f2_ComplexEulerSieve
                        P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87l_LandauCylinderCriterion P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ab2_RealPoleCFBridge P87ao1a_FiniteComplexSums
                        P87ap2a_HolomorphicBoxCore P87ap2_HolomorphicBoxIdentity
                        P87ap3a0_ExpBoxBounds P87ap3a1_DirichletLogDerivCore
                        P87ap3a_DirichletLogDerivHol
                        P87ap3_ZetaRegAndDirichletHol
                        P87ap4_PrimeRemainderAbelCont
                        P87ap5a_HolAntiderivExtend
                        P87ao2a_TwistedThetaCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DOMINATED CONVERGENCE; CONTINUED-FRACTION BOUND FOR VON MANGOLDT       *)
(** ========================================================================= *)

Lemma dirichlet_dom_converges : forall (b : nat -> C) (g : nat -> R) (s : C) (M : R),
  (forall k, c_abs (c_mul (b (S k)) (nat_cpow_neg (S k) s)) <= g k) ->
  (forall N, Rsum_nat g N <= M) ->
  exists L, c_lim (dirichlet_partial b s) L.
Proof.
  intros b g s M Hb HM.
  set (t := fun k => c_mul (b (S k)) (nat_cpow_neg (S k) s)).
  destruct (Rsum_converges_of_dom_bound (fun k => fst (t k)) g M) as [L1 H1];
    [intro k; eapply Rle_trans; [apply (proj1 (c_abs_components (t k))) | apply Hb] | exact HM |].
  destruct (Rsum_converges_of_dom_bound (fun k => snd (t k)) g M) as [L2 H2];
    [intro k; eapply Rle_trans; [apply (proj1 (proj2 (c_abs_components (t k)))) | apply Hb]
    | exact HM |].
  exists (L1, L2); split; cbn [fst snd]; intros eps He.
  - destruct (H1 eps He) as [N HN]; exists N; intros n Hn.
    unfold dirichlet_partial, c_sum_from1. rewrite (proj1 (c_sum_components _ n)).
    exact (HN n Hn).
  - destruct (H2 eps He) as [N HN]; exists N; intros n Hn.
    unfold dirichlet_partial, c_sum_from1. rewrite (proj2 (c_sum_components _ n)).
    exact (HN n Hn).
Qed.

Lemma real_dirichlet_partial_le_lim : forall (f : nat -> R) sg D,
  (forall k, 0 <= f (S k)) ->
  c_lim (dirichlet_partial (fun n => (f n, 0)) (sg, 0)) D ->
  forall N, Rsum_nat (fun k => f (S k) * exp (- sg * ln (INR (S k)))) N <= fst D.
Proof.
  intros f sg D Hf [HD _] N.
  assert (E : forall n, Rsum_nat (fun k => f (S k) * exp (- sg * ln (INR (S k)))) n =
                        fst (dirichlet_partial (fun n => (f n, 0)) (sg, 0) n)).
  { intro n. unfold dirichlet_partial, c_sum_from1. rewrite (proj1 (c_sum_components _ n)).
    apply Rsum_nat_ext_all; intro k; cbn beta; symmetry.
    exact (proj2 (nonneg_dirichlet_term_ray_dom (f (S k)) sg 0 (S k) (Hf k))). }
  assert (Hg : Un_growing (fun n => fst (dirichlet_partial (fun n => (f n, 0)) (sg, 0) n))).
  { intro n. rewrite <- !E. cbn [Rsum_nat].
    assert (0 <= f (S n) * exp (- sg * ln (INR (S n))))
      by (apply Rmult_le_pos; [apply Hf | left; apply exp_pos]).
    lra. }
  rewrite E. exact (growing_ineq _ _ Hg HD N).
Qed.

Lemma vm_partial_real_cf_bound : forall sg N,
  1 < sg <= 2 ->
  Rsum_nat (fun k => von_mangoldt (S k) * exp (- sg * ln (INR (S k)))) N <=
  gcf_p pole_cf_a (pole_cf_b (10 * ln 2) sg) 1 / gcf_q pole_cf_a (pole_cf_b (10 * ln 2) sg) 1.
Proof.
  intros sg N Hsg.
  destruct (von_mangoldt_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; lra)) as [V0 HV0].
  eapply Rle_trans;
    [exact (real_dirichlet_partial_le_lim von_mangoldt sg V0 (fun k => von_mangoldt_nonneg (S k)) HV0 N)
    | exact (proj2 (von_mangoldt_real_pole_cf_bound sg V0 Hsg HV0))].
Qed.

Lemma dirichlet_cyl_abs_le_1 : forall M chi n,
  is_dirichlet_cyl M chi -> c_abs (cyl_decode (chi n)) <= 1.
Proof.
  intros M chi n H. apply cyl_unit_or_zero_abs_le_1. exact (dchi_unit M chi H n).
Qed.

Theorem dirichlet_vm_converges_re_gt_1 : forall M chi s,
  is_dirichlet_cyl M chi -> 1 < fst s ->
  exists V, c_lim (dirichlet_vm_partial chi s) V.
Proof.
  intros M chi [sg t] Hchi Hsg; cbn [fst] in Hsg.
  set (sg' := Rmin sg 2).
  assert (Hsg' : 1 < sg' <= 2)
    by (unfold sg'; split; [apply Rmin_glb_lt; lra | apply Rmin_r]).
  assert (Hle : sg' <= sg) by (unfold sg'; apply Rmin_l).
  unfold dirichlet_vm_partial.
  apply (dirichlet_dom_converges _
           (fun k => von_mangoldt (S k) * exp (- sg' * ln (INR (S k)))) (sg, t)
           (gcf_p pole_cf_a (pole_cf_b (10 * ln 2) sg') 1 /
            gcf_q pole_cf_a (pole_cf_b (10 * ln 2) sg') 1)).
  - intro k. rewrite c_abs_mul, c_abs_scale, nat_cpow_neg_abs; cbn [fst].
    pose proof (von_mangoldt_nonneg (S k)) as Hvm.
    pose proof (dirichlet_cyl_abs_le_1 M chi (S k) Hchi) as H1.
    pose proof (c_abs_nonneg' (cyl_decode (chi (S k)))) as H0.
    pose proof (ln_INR_S_nonneg k) as Hln.
    rewrite Rabs_pos_eq by exact Hvm.
    assert (He : exp (- sg * ln (INR (S k))) <= exp (- sg' * ln (INR (S k)))).
    { apply W.exp_le_mono.
      assert (sg' * ln (INR (S k)) <= sg * ln (INR (S k)))
        by (apply Rmult_le_compat_r; assumption).
      lra. }
    pose proof (exp_pos (- sg * ln (INR (S k)))) as Hep.
    apply Rle_trans with (von_mangoldt (S k) * 1 * exp (- sg * ln (INR (S k)))).
    + apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; assumption.
    + rewrite Rmult_1_r. apply Rmult_le_compat_l; assumption.
  - intro N. apply vm_partial_real_cf_bound; exact Hsg'.
Qed.

Theorem dirichlet_L_deriv_converges_re_gt_1 : forall M chi s,
  is_dirichlet_cyl M chi -> 1 < fst s ->
  exists D, c_lim (dirichlet_L_deriv_partial chi s) D.
Proof.
  intros M chi [sg t] Hchi Hsg; cbn [fst] in Hsg.
  destruct (neg_zeta_deriv_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; lra)) as [D0 HD0].
  unfold dirichlet_L_deriv_partial.
  apply (dirichlet_dom_converges _
           (fun k => ln (INR (S k)) * exp (- sg * ln (INR (S k)))) (sg, t) (fst D0)).
  - intro k. rewrite c_abs_mul, c_abs_scale, nat_cpow_neg_abs; cbn [fst].
    pose proof (dirichlet_cyl_abs_le_1 M chi (S k) Hchi) as H1.
    pose proof (ln_INR_S_nonneg k) as Hl.
    rewrite Rabs_Ropp, Rabs_pos_eq by exact Hl.
    pose proof (exp_pos (- sg * ln (INR (S k)))) as Hep.
    apply Rle_trans with (ln (INR (S k)) * 1 * exp (- sg * ln (INR (S k)))).
    + apply Rmult_le_compat_r; [lra |]. apply Rmult_le_compat_l; assumption.
    + rewrite Rmult_1_r; lra.
  - exact (real_dirichlet_partial_le_lim (fun n => ln (INR n)) sg D0 ln_INR_S_nonneg HD0).
Qed.

(** ========================================================================= *)
(** 2. BOUNDED-COEFFICIENT DIRICHLET SERIES ARE HOLOMORPHIC ON [Re > 1]       *)
(** ========================================================================= *)

Lemma cpow_box_const_le : forall a k,
  (4 * ln (INR (S k)) * ln (INR (S k)) + 2 * ln (INR (S k)) + 1) * exp (- a * ln (INR (S k))) <=
  5 * ((ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
       exp (- ((a - 1) + 1) * ln (INR (S k)))).
Proof.
  intros a k.
  replace (- ((a - 1) + 1) * ln (INR (S k))) with (- a * ln (INR (S k))) by ring.
  rewrite <- Rmult_assoc; apply Rmult_le_compat_r; [left; apply exp_pos |].
  assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  pose proof (ln_INR_S_nonneg k) as Hln0.
  assert (Hln_inc : ln (INR (S k)) <= ln (INR (S (S k))))
    by (left; apply ln_increasing; [lra | apply lt_INR; lia]).
  assert (Hsq : ln (INR (S k)) * ln (INR (S k)) <= ln (INR (S (S k))) * ln (INR (S (S k)))) by nra.
  assert (H21 : 2 * ln (INR (S k)) <= ln (INR (S k)) * ln (INR (S k)) + 1)
    by (pose proof (Rle_0_sqr (ln (INR (S k)) - 1)); unfold Rsqr in *; nra).
  nra.
Qed.

Lemma c_abs_mul_le1 : forall c w B, c_abs c <= 1 -> c_abs w <= B -> c_abs (c_mul c w) <= B.
Proof.
  intros c w B Hc Hw. rewrite c_abs_mul.
  pose proof (c_abs_nonneg' w). apply Rle_trans with (1 * c_abs w); [| lra].
  apply Rmult_le_compat_r; assumption.
Qed.

Theorem dirichlet_series_hol_re_gt_1 : forall (co : nat -> C) (F F' : C -> C),
  (forall n, c_abs (co n) <= 1) ->
  (forall z, 1 < fst z ->
     c_lim (dirichlet_partial co z) (F z) /\
     c_lim (dirichlet_partial (fun n => c_scale (- ln (INR n)) (co n)) z) (F' z)) ->
  is_hol_halfplane 1 F F'.
Proof.
  intros co F F' Hco Hlim a b c d Ha Hab Hcd.
  destruct (ln_pow2_pseries_converges (a - 1) ltac:(lra)) as [S_lim [HS_lim _]].
  set (w := fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
                     exp (- ((a - 1) + 1) * ln (INR (S k)))).
  set (M := fun k => 5 * w k).
  set (fn := fun k z => c_mul (co (S k)) (nat_cpow_neg (S k) z)).
  set (fn' := fun k z => c_mul (co (S k)) (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z))).
  apply (hol_box_series_limit fn fn' F F' M (5 * S_lim) a b c d).
  - intro k; unfold M, w. apply Rmult_le_pos; [lra |].
    apply Rmult_le_pos; [pose proof (Rle_0_sqr (ln (INR (S (S k))))); unfold Rsqr in *; lra
                        | left; apply exp_pos].
  - assert (Hsc : forall N, Rsum_nat M N = 5 * Rsum_nat w N)
      by (clear; induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold M; ring]).
    intros eps Heps; destruct (HS_lim (eps / 5) ltac:(lra)) as [N HN]; exists N; intros n Hn.
    specialize (HN n Hn). unfold R_dist in *; rewrite Hsc.
    replace (5 * Rsum_nat w n - 5 * S_lim) with (5 * (Rsum_nat w n - S_lim)) by ring.
    rewrite Rabs_mult, Rabs_pos_eq by lra.
    assert (H5 : Rabs (Rsum_nat w n - S_lim) < eps / 5) by exact HN; lra.
  - intros k z Hz.
    destruct (hol_box_nat_cpow_neg_gt_1 k a b c d Ha Hab Hcd) as [Hbd _].
    destruct (Hbd z Hz) as [B1 B2].
    pose proof (cpow_box_const_le a k) as HleM. fold (w k) in HleM. fold (M k) in HleM.
    unfold fn, fn'; split; apply c_abs_mul_le1; try apply Hco; eapply Rle_trans; eassumption.
  - intros k z h Hz Hzh.
    destruct (hol_box_nat_cpow_neg_gt_1 k a b c d Ha Hab Hcd) as [_ Hder].
    destruct (Hder z h Hz Hzh) as [D1 D2].
    pose proof (cpow_box_const_le a k) as HleM. fold (w k) in HleM. fold (M k) in HleM.
    pose proof (c_abs_nonneg' h) as Hh0.
    unfold fn, fn'; split.
    + replace (c_sub (c_sub (c_mul (co (S k)) (nat_cpow_neg (S k) (c_add z h)))
                            (c_mul (co (S k)) (nat_cpow_neg (S k) z)))
                     (c_mul (c_mul (co (S k)) (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z))) h))
        with (c_mul (co (S k))
                (c_sub (c_sub (nat_cpow_neg (S k) (c_add z h)) (nat_cpow_neg (S k) z))
                       (c_mul (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z)) h)))
        by c_eq_p5.
      apply c_abs_mul_le1; [apply Hco |].
      eapply Rle_trans; [exact D1 | apply Rmult_le_compat_r; [nra | exact HleM]].
    + replace (c_sub (c_mul (co (S k)) (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) (c_add z h))))
                     (c_mul (co (S k)) (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z))))
        with (c_mul (co (S k))
                (c_sub (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) (c_add z h)))
                       (c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z))))
        by c_eq_p5.
      apply c_abs_mul_le1; [apply Hco |].
      eapply Rle_trans; [exact D2 | apply Rmult_le_compat_r; [exact Hh0 | exact HleM]].
  - intros z [[Hza _] _]. destruct (Hlim z ltac:(lra)) as [HF HF'].
    split; [exact HF |].
    eapply c_lim_ext; [| exact HF'].
    intro N. unfold dirichlet_partial, c_sum_from1.
    induction N as [| n IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH; f_equal. unfold fn'; c_eq_p5.
Qed.

Lemma hol_halfplane_weaken_p5 : forall sig0 sig1 F F',
  sig0 <= sig1 -> is_hol_halfplane sig0 F F' -> is_hol_halfplane sig1 F F'.
Proof. intros sig0 sig1 F F' Hle H a b c d Ha Hab Hcd; apply H; lra. Qed.

Lemma hol_halfplane_ext_on : forall sig0 (F F' G G' : C -> C),
  (forall z, sig0 < fst z -> F z = G z /\ F' z = G' z) ->
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G'.
Proof.
  intros sig0 F F' G G' Heq H a b c d Ha Hab Hcd.
  destruct (H a b c d Ha Hab Hcd) as [K [HK [H1 H2]]].
  assert (Hin : forall z, in_box a b c d z -> sig0 < fst z)
    by (intros z [[? ?] _]; lra).
  exists K; split; [exact HK | split].
  - intros z Hz. destruct (Heq z (Hin z Hz)) as [E1 E2]. rewrite <- E1, <- E2. exact (H1 z Hz).
  - intros z h Hz Hzh.
    destruct (Heq z (Hin z Hz)) as [E1 E2], (Heq _ (Hin _ Hzh)) as [E3 E4].
    rewrite <- E1, <- E2, <- E3, <- E4. exact (H2 z h Hz Hzh).
Qed.

Lemma hol_halfplane_deriv_agree : forall sig0 (F F' G G' : C -> C),
  is_hol_halfplane sig0 F F' -> is_hol_halfplane sig0 G G' ->
  (forall z, sig0 < fst z -> F z = G z) ->
  forall z, sig0 < fst z -> F' z = G' z.
Proof.
  intros sig0 F F' G G' HF HG Heq z Hz.
  apply (hol_halfplane_deriv_unique sig0 G F' G'); [| exact HG | exact Hz].
  apply (hol_halfplane_ext_on sig0 F F' G F'); [| exact HF].
  intros u Hu; split; [exact (Heq u Hu) | reflexivity].
Qed.

(** ========================================================================= *)
(** 3. LOG-DERIVATIVE OF THE EULER FACTOR [E_q] ON [Re > 1]                   *)
(** ========================================================================= *)

Theorem E_q_log_deriv_re_gt_1 : forall q s Zv VZ V0,
  (1 < q)%Z ->
  is_phase_dirichlet_char q (fun _ : Z => 0) ->
  1 < fst s ->
  c_lim (zeta_partial s) Zv ->
  c_lim (von_mangoldt_partial s) VZ ->
  c_lim (dirichlet_vm_partial (phase_char_cyl q (fun _ : Z => 0)) s) V0 ->
  E_q' (Z.to_nat q) s = c_mul (c_sub VZ V0) (E_q (Z.to_nat q) s).
Proof.
  intros q s Zv VZ V0 Hq Hpc Hs HZ HVZ HV0.
  set (chi0 := phase_char_cyl q (fun _ : Z => 0)) in *.
  pose proof (phase_char_cyl_is_dirichlet q _ Hpc) as Hchi. fold chi0 in Hchi.
  destruct (c_lim_choice_halfplane 1 (fun z => dirichlet_L_partial chi0 z)
              (fun z Hz => dirichlet_L_converges_re_gt_1 _ chi0 z Hchi Hz)) as [L0f HL0f].
  destruct (c_lim_choice_halfplane 1 (fun z => dirichlet_L_deriv_partial chi0 z)
              (fun z Hz => dirichlet_L_deriv_converges_re_gt_1 _ chi0 z Hchi Hz)) as [D0f HD0f].
  assert (Hhol0 : is_hol_halfplane 1 L0f D0f).
  { apply (dirichlet_series_hol_re_gt_1 (fun n => cyl_decode (chi0 n))).
    - intro n; exact (dirichlet_cyl_abs_le_1 _ chi0 n Hchi).
    - intros z Hz; split; [exact (HL0f z Hz) | exact (HD0f z Hz)]. }
  pose proof (hol_halfplane_mul 1 (fun z => c_sub z c_one) (fun _ => c_sub c_one c_zero) L0f D0f
                (hol_halfplane_sub 1 (fun z => z) (fun _ => c_one) (fun _ => c_one) (fun _ => c_zero)
                   (hol_halfplane_id 1) (hol_halfplane_const 1 c_one)) Hhol0) as HholL.
  pose proof (hol_halfplane_mul 1 (E_q (Z.to_nat q)) (E_q' (Z.to_nat q)) Z_star Z_star'
                (hol_halfplane_weaken_p5 0 1 _ _ ltac:(lra) (E_q_hol_re_pos (Z.to_nat q)))
                (hol_halfplane_weaken_p5 0 1 _ _ ltac:(lra) Z_star_hol_re_pos)) as HholR.
  assert (Hagree : forall z, 1 < fst z ->
    c_mul (c_sub z c_one) (L0f z) = c_mul (E_q (Z.to_nat q) z) (Z_star z)).
  { intros z Hz. destruct (zeta_converges_re_gt_1 z Hz) as [Zz HZz].
    rewrite (dirichlet_L_principal_eq_euler_zeta q z (L0f z) Zz Hq Hz (HL0f z Hz) HZz).
    rewrite (Z_star_eq_re_gt_1 z Zz Hz HZz). c_eq_p5. }
  pose proof (hol_halfplane_deriv_agree 1 _ _ _ _ HholL HholR Hagree s Hs) as Hd.
  cbn beta in Hd.
  destruct (neg_zeta_deriv_converges_re_gt_1 s Hs) as [Dv HDv].
  pose proof (zeta_mul_von_mangoldt_eq_neg_deriv s Zv VZ Dv Hs HZ HVZ HDv) as HDvE.
  pose proof (dirichlet_L_mul_vm_eq_neg_deriv _ chi0 s (L0f s) V0 (D0f s) Hchi Hs
                (HL0f s Hs) HV0 (HD0f s Hs)) as HLV.
  rewrite (dirichlet_L_principal_eq_euler_zeta q s (L0f s) Zv Hq Hs (HL0f s Hs) HZ) in Hd, HLV.
  rewrite (Z_star_eq_re_gt_1 s Zv Hs HZ), (Z_star_deriv_eq_re_gt_1 s Zv Dv Hs HZ HDv) in Hd.
  rewrite <- HDvE in Hd.
  assert (ED0 : D0f s = c_sub c_zero (c_mul (c_mul (E_q (Z.to_nat q) s) Zv) V0))
    by (rewrite HLV; c_eq_p5).
  rewrite ED0 in Hd.
  set (E := E_q (Z.to_nat q) s) in *. set (E' := E_q' (Z.to_nat q) s) in *.
  set (w := c_sub s c_one) in *.
  set (X := c_sub E' (c_mul (c_sub VZ V0) E)).
  assert (HX : c_mul (c_mul w Zv) X = c_zero).
  { replace (c_mul (c_mul w Zv) X)
      with (c_sub (c_add (c_mul E' (c_mul w Zv)) (c_mul E (c_sub Zv (c_mul w (c_mul Zv VZ)))))
                  (c_add (c_mul (c_sub c_one c_zero) (c_mul E Zv))
                         (c_mul w (c_sub c_zero (c_mul (c_mul E Zv) V0)))))
      by (unfold X; c_eq_p5).
    rewrite Hd; c_eq_p5. }
  apply c_mul_zero_iff in HX. destruct HX as [HwZ | HX0].
  - exfalso. apply c_mul_zero_iff in HwZ. destruct HwZ as [Hw0 | HZ0].
    + apply (f_equal fst) in Hw0. unfold w, c_sub, c_one, c_zero in Hw0; cbn [fst] in Hw0. lra.
    + exact (zeta_nonzero_re_gt_1 s Zv Hs HZ HZ0).
  - unfold X in HX0. set (Y := c_mul (c_sub VZ V0) E) in *.
    apply injective_projections;
      [apply (f_equal fst) in HX0 | apply (f_equal snd) in HX0];
      unfold c_sub, c_zero in HX0; cbn [fst snd] in HX0; lra.
Qed.

(** ========================================================================= *)
(** 4. FINITE HOLOMORPHIC PRODUCTS                                            *)
(** ========================================================================= *)

Lemma c_hol_prod_deriv_log_vals : forall (l : list ((C -> C) * (C -> C))) (vs : list C) (z : C),
  Forall2 (fun p v => snd p z = c_mul v (fst p z)) l vs ->
  c_hol_prod_deriv l z = c_mul (c_sum_l vs) (c_hol_prod l z).
Proof.
  intros l vs z H; induction H as [| [F F'] v l vs Hp _ IH];
    cbn [c_hol_prod c_hol_prod_deriv c_sum_l].
  - c_eq_p5.
  - cbn [fst snd] in Hp. rewrite Hp, IH. c_eq_p5.
Qed.

Lemma c_one_neq_zero_p5 : c_one <> c_zero.
Proof. intro H; apply (f_equal fst) in H; unfold c_one, c_zero in H; cbn [fst] in H; lra. Qed.

Lemma c_hol_prod_nonzero : forall (l : list ((C -> C) * (C -> C))) (z : C),
  (forall p, In p l -> fst p z <> c_zero) -> c_hol_prod l z <> c_zero.
Proof.
  induction l as [| [F F'] l IH]; intros z H; cbn [c_hol_prod].
  - exact c_one_neq_zero_p5.
  - intro E. apply c_mul_zero_iff in E. destruct E as [E | E].
    + exact (H (F, F') (or_introl eq_refl) E).
    + exact (IH z (fun p Hp => H p (or_intror Hp)) E).
Qed.

Lemma c_hol_prod_factor_nonzero : forall (l : list ((C -> C) * (C -> C))) (z : C),
  c_hol_prod l z <> c_zero -> forall p, In p l -> fst p z <> c_zero.
Proof.
  induction l as [| [F F'] l IH]; intros z Hnz p Hin; [destruct Hin |].
  cbn [c_hol_prod] in Hnz. destruct Hin as [<- | Hin]; cbn [fst].
  - intro E; apply Hnz; apply c_mul_zero_iff; left; exact E.
  - apply (IH z); [| exact Hin].
    intro E; apply Hnz; apply c_mul_zero_iff; right; exact E.
Qed.

Lemma Forall2_exists_p5 : forall {A B : Type} (R : A -> B -> Prop) (l : list A),
  (forall a, In a l -> exists b, R a b) -> exists lb, Forall2 R l lb.
Proof.
  intros A B R; induction l as [| a l IH]; intro H.
  - exists nil; constructor.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct (IH (fun x Hx => H x (or_intror Hx))) as [lb Hlb].
    exists (b :: lb); constructor; assumption.
Qed.

(** ========================================================================= *)
(** 5. EXPLICIT Un_cv CONVERGENCE OF DIRICHLET SERIES & VON MANGOLDT ON Re>1  *)
(** ========================================================================= *)

Theorem c_lim_iff_components_un_cv : forall (u : nat -> C) (L : C),
  c_lim u L <->
  Un_cv (fun n => fst (u n)) (fst L) /\
  Un_cv (fun n => snd (u n)) (snd L).
Proof.
  intros u L; unfold c_lim; reflexivity.
Qed.

Theorem dirichlet_vm_converges_un_cv : forall M chi s,
  is_dirichlet_cyl M chi -> 1 < fst s ->
  exists V : C,
    Un_cv (fun n => fst (dirichlet_vm_partial chi s n)) (fst V) /\
    Un_cv (fun n => snd (dirichlet_vm_partial chi s n)) (snd V).
Proof.
  intros M chi s Hchi Hs.
  destruct (dirichlet_vm_converges_re_gt_1 M chi s Hchi Hs) as [V HV].
  exists V; exact HV.
Qed.
