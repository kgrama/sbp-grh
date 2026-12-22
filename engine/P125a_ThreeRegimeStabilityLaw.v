(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125a_ThreeRegimeStabilityLaw.v -- General Stable / Metastable /
 *   Unstable 3-Regime Discretization Law & Finite Euler Product RH Synthesis.
 *
 *  Part 1 of [P125_DiscretizationStabilityClosures]:
 *    1. General 3-regime law on [UniversalSolverBase]:
 *       [usb_stability_regime], [usb_three_regime_stability_dichotomy],
 *       [usb_stable_or_metastable_builds_daw].
 *    2. Finite multiplicative Euler products & 3-regime RH synthesis
 *       (Card #72 -> special-case; Cards #20, #71, special-ns-erh):
 *       [euler_finite_product_connection_bounded],
 *       [discretization_three_regime_rh_synthesis].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N09a_PrimeSieveLine N33_TensorGeometryLine
                        P00R_CylinderEquivalence
                        P85f1_ComplexSeriesCore
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P108t1_CoprimeEulerSieveL
                        P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality
                        P118b_ErhDiscretizationDependence
                        P120_UniversalSolverWitness
                        P121_TensorGeometryGrh
                        P122_SelbergClassCounterexamples
                        P123_RhDiscretizationGeneralCase
                        P124_SbpCarrierBoundClosures.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL 3-REGIME STABLE / METASTABLE / UNSTABLE LAW ON USB             *)
(** ========================================================================= *)

Inductive StabilityRegime : Type :=
  | RegStable
  | RegMetastable
  | RegUnstable.

Definition usb_stability_regime (U : UniversalSolverBase) (x : usb_dom U) : StabilityRegime :=
  let p := Rabs (usb_P U x) in
  let q := usb_Q_den U x in
  if Rle_lt_dec p ((2 / 3) * q) then RegStable
  else if Rle_lt_dec p q then RegMetastable
  else RegUnstable.

Theorem usb_three_regime_stability_dichotomy :
  forall (U : UniversalSolverBase) (nu lam1 C_S : R) (x : usb_dom U),
    0 < nu -> 0 < lam1 -> 0 < C_S ->
    0 < usb_Q_den U x ->
    let r := (nu * lam1 / C_S) * (Rabs (usb_P U x) / usb_Q_den U x) in
    let Om_x := r * r in
    let Om_fold := ns_fold_omega nu lam1 C_S in
    let Om_star := ns_instability_omega nu lam1 C_S in
    match usb_stability_regime U x with
    | RegStable =>
        Rabs (usb_P U x) <= (2 / 3) * usb_Q_den U x /\
        Om_x <= Om_fold /\
        ns_enstrophy_rhs nu lam1 C_S Om_x <= 0 /\
        kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true /\
        (1 / 3) * usb_Q_den U x <= usb_Q_den U x - Rabs (usb_P U x)
    | RegMetastable =>
        (2 / 3) * usb_Q_den U x < Rabs (usb_P U x) /\
        Rabs (usb_P U x) <= usb_Q_den U x /\
        Om_fold < Om_x /\
        Om_x <= Om_star /\
        ns_enstrophy_rhs nu lam1 C_S Om_x <= 0 /\
        kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true /\
        (forall Om2 dt : R, Om_x < Om2 -> Om2 < Om_star -> 0 < dt ->
           ns_enstrophy_rhs nu lam1 C_S Om_x < ns_enstrophy_rhs nu lam1 C_S Om2 /\
           ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
           Om2 - Om_x < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) -
                        (Om_x + dt * ns_enstrophy_rhs nu lam1 C_S Om_x))
    | RegUnstable =>
        usb_Q_den U x < Rabs (usb_P U x) /\
        Om_star < Om_x /\
        0 < ns_enstrophy_rhs nu lam1 C_S Om_x /\
        kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = false /\
        (exists ens_ode : R -> R, ens_ode 0 = Om_x /\ ns_blowup_dual_pinpoint ens_ode) /\
        Rabs (kuttaka_rebase_val (usb_P U x) (usb_Q_den U x)) <= 1
    end.
Proof.
  intros U nu lam1 C_S x Hnu Hlam HCS HQ r Om_x Om_fold Om_star.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS)
    as [HOms [Hsqs [H0s [Hsub Hsup]]]].
  destruct (ns_unforced_fold_contraction_amplification_transition nu lam1 C_S Hnu Hlam HCS)
    as [_ [_ [_ [_ Hamp]]]].
  set (p := Rabs (usb_P U x)).
  set (q := usb_Q_den U x).
  fold q in HQ.
  assert (Hp0 : 0 <= p) by apply Rabs_pos.
  assert (Hthr : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
  assert (Hr0 : 0 <= r).
  { unfold r; fold p q. apply Rmult_le_pos; [lra | unfold Rdiv; apply Rmult_le_pos; [exact Hp0 | left; apply Rinv_0_lt_compat; exact HQ]]. }
  assert (HOmx0 : 0 <= Om_x) by (unfold Om_x; nra).
  assert (HOms_eq : Om_star = (nu * lam1 / C_S) * (nu * lam1 / C_S)) by reflexivity.
  assert (HOmf_eq : Om_fold = ((2 / 3) * (nu * lam1 / C_S)) * ((2 / 3) * (nu * lam1 / C_S))).
  { unfold Om_fold, ns_fold_omega, ns_instability_omega. field; lra. }
  unfold usb_stability_regime; fold p q.
  destruct (Rle_lt_dec p ((2 / 3) * q)) as [Hst | Hgt_f].
  - assert (Hfrac : p / q <= 2 / 3).
    { apply (Rmult_le_reg_r q); [exact HQ | replace (p / q * q) with p by (field; lra); exact Hst]. }
    assert (Hr_le : r <= (2 / 3) * (nu * lam1 / C_S)).
    { unfold r; fold p q.
      replace ((2 / 3) * (nu * lam1 / C_S)) with ((nu * lam1 / C_S) * (2 / 3)) by ring.
      apply Rmult_le_compat_l; [lra | exact Hfrac]. }
    assert (HOm_le_f : Om_x <= Om_fold) by (unfold Om_x; rewrite HOmf_eq; nra).
    assert (HOm_lt_s : Om_x < Om_star) by (unfold Om_fold, ns_fold_omega, Om_star in *; lra).
    assert (Hrhs : ns_enstrophy_rhs nu lam1 C_S Om_x <= 0).
    { destruct (Req_dec Om_x 0) as [Hz | Hnz];
        [rewrite Hz; unfold ns_enstrophy_rhs; rewrite sqrt_0; lra
        | left; exact (Hsub Om_x ltac:(lra) HOm_lt_s)]. }
    assert (Haff : kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true).
    { unfold kuttaka_rebase_is_affine; fold p q.
      rewrite (Rabs_pos_eq q ltac:(lra)).
      destruct (Rle_lt_dec p q); [reflexivity | lra]. }
    repeat split; lra || exact Haff.
  - destruct (Rle_lt_dec p q) as [Hmeta | Hunst].
    + assert (Hfrac_lo : 2 / 3 < p / q).
      { apply (Rmult_lt_reg_r q); [exact HQ | replace (p / q * q) with p by (field; lra); exact Hgt_f]. }
      assert (Hfrac_hi : p / q <= 1).
      { apply (Rmult_le_reg_r q); [exact HQ | replace (p / q * q) with p by (field; lra); lra]. }
      assert (Hr_lo : (2 / 3) * (nu * lam1 / C_S) < r).
      { unfold r; fold p q.
        replace ((2 / 3) * (nu * lam1 / C_S)) with ((nu * lam1 / C_S) * (2 / 3)) by ring.
        apply Rmult_lt_compat_l; [exact Hthr | exact Hfrac_lo]. }
      assert (Hr_hi : r <= nu * lam1 / C_S).
      { unfold r; fold p q.
        replace (nu * lam1 / C_S) with ((nu * lam1 / C_S) * 1) at 2 by ring.
        apply Rmult_le_compat_l; [lra | exact Hfrac_hi]. }
      assert (HOm_gt_f : Om_fold < Om_x) by (unfold Om_x; rewrite HOmf_eq; nra).
      assert (HOm_le_s : Om_x <= Om_star) by (unfold Om_x; rewrite HOms_eq; nra).
      assert (HOm_pos : 0 < Om_x) by (unfold Om_fold, ns_fold_omega, Om_star in *; lra).
      assert (Hrhs : ns_enstrophy_rhs nu lam1 C_S Om_x <= 0).
      { destruct (Req_dec Om_x Om_star) as [Heq | Hne];
          [rewrite Heq; unfold Om_star; rewrite H0s; lra
          | left; exact (Hsub Om_x HOm_pos ltac:(unfold Om_star in *; lra))]. }
      assert (Haff : kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true).
      { unfold kuttaka_rebase_is_affine; fold p q.
        rewrite (Rabs_pos_eq q ltac:(lra)).
        destruct (Rle_lt_dec p q); [reflexivity | lra]. }
      split; [exact Hgt_f |].
      split; [exact Hmeta |].
      split; [exact HOm_gt_f |].
      split; [exact HOm_le_s |].
      split; [exact Hrhs |].
      split; [exact Haff |].
      intros Om2 dt H12 H2s Hdt.
      exact (Hamp Om_x Om2 dt (Rlt_le _ _ HOm_gt_f) H12 H2s Hdt).
    + assert (Hfrac_gt : 1 < p / q).
      { apply (Rmult_lt_reg_r q); [exact HQ | replace (p / q * q) with p by (field; lra); lra]. }
      assert (Hr_gt : nu * lam1 / C_S < r).
      { unfold r; fold p q.
        replace (nu * lam1 / C_S) with ((nu * lam1 / C_S) * 1) at 1 by ring.
        apply Rmult_lt_compat_l; [exact Hthr | exact Hfrac_gt]. }
      assert (HOm_gt_s : Om_star < Om_x) by (unfold Om_x; rewrite HOms_eq; nra).
      assert (Hrhs_pos : 0 < ns_enstrophy_rhs nu lam1 C_S Om_x) by exact (Hsup Om_x HOm_gt_s).
      assert (Haff_false : kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = false).
      { unfold kuttaka_rebase_is_affine; fold p q.
        rewrite (Rabs_pos_eq q ltac:(lra)).
        destruct (Rle_lt_dec p q); [lra | reflexivity]. }
      assert (Hblow : exists ens_ode : R -> R, ens_ode 0 = Om_x /\ ns_blowup_dual_pinpoint ens_ode).
      { destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Om_x Hnu Hlam HCS HOm_gt_s)
          as [_ [_ [_ [_ [Hens0 [_ [_ [Hbl _]]]]]]]].
        eexists; split; [| exact Hbl]; exact Hens0. }
      pose proof (proj1 (usb_projective_always_bounded U) x) as Hproj.
      repeat split; assumption.
Qed.

Theorem usb_stable_or_metastable_builds_daw :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop),
    (forall x : usb_dom U, adm x ->
       0 < usb_Q_den U x /\ usb_stability_regime U x <> RegUnstable) ->
    DomainAffineWitness U adm.
Proof.
  intros U adm Hreg.
  constructor.
  - intros x Hx; exact (proj1 (Hreg x Hx)).
  - intros x Hx.
    destruct (Hreg x Hx) as [HQ Hne].
    unfold usb_stability_regime in Hne.
    unfold kuttaka_rebase_is_affine.
    rewrite (Rabs_pos_eq (usb_Q_den U x) ltac:(lra)).
    destruct (Rle_lt_dec (Rabs (usb_P U x)) ((2 / 3) * usb_Q_den U x)) as [H1 | H1].
    + destruct (Rle_lt_dec (Rabs (usb_P U x)) (usb_Q_den U x)); [reflexivity | lra].
    + destruct (Rle_lt_dec (Rabs (usb_P U x)) (usb_Q_den U x)) as [H2 | H2]; [reflexivity |].
      exfalso; exact (Hne eq_refl).
Qed.

(** ========================================================================= *)
(** 2. FINITE MULTIPLICATIVE EULER PRODUCTS & 3-REGIME RH SYNTHESIS           *)
(**    (Card #72 -> special-case; Cards #20, #71, special-ns-erh)             *)
(** ========================================================================= *)

Fixpoint euler_prod_norm2 (ps : list nat) (alpha : nat -> R) (sigma t : R) : R :=
  match ps with
  | [] => 1
  | p :: rest => euler_factor_norm2 p (alpha p) sigma t * euler_prod_norm2 rest alpha sigma t
  end.

Fixpoint euler_prod_Vr (ps : list nat) (alpha : nat -> R) (sigma t : R) : R :=
  match ps with
  | [] => 0
  | p :: rest => euler_factor_Vr p (alpha p) sigma t + euler_prod_Vr rest alpha sigma t
  end.

Fixpoint euler_prod_conn_ceiling (ps : list nat) (a : R) : R :=
  match ps with
  | [] => 0
  | p :: rest => ln (INR p) / (Rpower (INR p) a - 1) + euler_prod_conn_ceiling rest a
  end.

Fixpoint euler_prod_norm_floor (ps : list nat) (a : R) : R :=
  match ps with
  | [] => 1
  | p :: rest =>
      (1 - Rpower (INR p) (- a)) * (1 - Rpower (INR p) (- a)) *
      euler_prod_norm_floor rest a
  end.

Theorem euler_finite_product_connection_bounded :
  forall (ps : list nat) (alpha : nat -> R) (a : R)
         (phi Vi Vr_s Vi_s : R -> R -> R),
    Forall (fun p => (2 <= p)%nat) ps ->
    0 < a ->
    (forall sigma t : R, a <= sigma ->
       0 < euler_prod_norm_floor ps a /\
       euler_prod_norm_floor ps a <= euler_prod_norm2 ps alpha sigma t /\
       cf_gauss_K (l_conf_field phi (euler_prod_Vr ps alpha) Vi Vr_s Vi_s) sigma t = 0 /\
       christoffel2
         (cf_metric_field (l_conf_field phi (euler_prod_Vr ps alpha) Vi Vr_s Vi_s))
         sigma t i0 i0 i0 <= euler_prod_conn_ceiling ps a) /\
    eta_connection_bounded_on_rays phi (fun u t => (euler_prod_Vr ps alpha u t, Vi u t)) Vr_s Vi_s.
Proof.
  intros ps alpha a phi Vi Vr_s Vi_s Hps Ha.
  assert (Hpoint : forall (qs : list nat) (b sigma t : R),
    Forall (fun p => (2 <= p)%nat) qs -> 0 < b -> b <= sigma ->
    0 < euler_prod_norm_floor qs b /\
    euler_prod_norm_floor qs b <= euler_prod_norm2 qs alpha sigma t /\
    - euler_prod_Vr qs alpha sigma t <= euler_prod_conn_ceiling qs b).
  { induction qs as [| p rest IH]; intros b sigma t Hqs Hb Hbs.
    - cbn; repeat split; lra.
    - inversion Hqs as [| ? ? Hp2 Hrest]; subst.
      destruct (IH b sigma t Hrest Hb Hbs) as [Hfl_pos [Hfl_le Hvr_le]].
      destruct (euler_local_factor_connection_bounded p (alpha p) b sigma t phi Vi Vr_s Vi_s Hp2 Hb Hbs)
        as [H1m [Hnf Hgam]].
      rewrite l_metric_radial_christoffel in Hgam.
      cbn [euler_prod_norm_floor euler_prod_norm2 euler_prod_Vr euler_prod_conn_ceiling].
      assert (Hsq_pos : 0 < (1 - Rpower (INR p) (- b)) * (1 - Rpower (INR p) (- b))) by nra.
      repeat split.
      + apply Rmult_lt_0_compat; assumption.
      + apply Rmult_le_compat; lra.
      + lra. }
  split.
  - intros sigma t Hsig.
    destruct (Hpoint ps a sigma t Hps Ha Hsig) as [Hfp [Hfl Hvr]].
    repeat split; try assumption.
    + apply l_metric_flat.
    + rewrite l_metric_radial_christoffel. exact Hvr.
  - intros b t [Hb0 _].
    exists (euler_prod_conn_ceiling ps b).
    intros u [Hbu _].
    destruct (Hpoint ps b u t Hps ltac:(lra) Hbu) as [_ [_ Hvr]].
    unfold eta_conf_field; rewrite l_metric_radial_christoffel; cbn [fst].
    exact Hvr.
Qed.

Theorem euler_prod_conn_ceiling_strict_mono :
  forall (p : nat) (ps : list nat) (a : R),
    (2 <= p)%nat -> 0 < a ->
    euler_prod_conn_ceiling ps a < euler_prod_conn_ceiling (p :: ps) a.
Proof.
  intros p ps a Hp Ha.
  assert (Hp2 : 2 <= INR p) by (replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; exact Hp).
  assert (Hlnp : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hpa : 1 < Rpower (INR p) a) by (unfold Rpower; rewrite <- exp_0; apply exp_increasing; nra).
  assert (Hterm : 0 < ln (INR p) / (Rpower (INR p) a - 1)) by (apply Rdiv_lt_0_compat; lra).
  cbn [euler_prod_conn_ceiling]; lra.
Qed.

Theorem discretization_three_regime_rh_synthesis :
  (* Regime 1 (Stable): every finite multiplicative Euler product has K = 0, bounded ray
     Christoffel symbol, and nonzero sieve denominator on Re(s) > 0 *)
  (forall (ps : list nat) (alpha : nat -> R) (a : R) (phi Vi Vr_s Vi_s : R -> R -> R),
     Forall (fun p => (2 <= p)%nat) ps -> 0 < a ->
     eta_connection_bounded_on_rays phi (fun u t => (euler_prod_Vr ps alpha u t, Vi u t)) Vr_s Vi_s) /\
  (forall (ps : list nat) (f : nat) (chi : nat -> cyl_val) (s : C),
     PrimeDescList ps -> (1 <= f)%nat -> is_dirichlet_cyl f chi -> 0 < fst s ->
     ~ c_is_zero (euler_sieve_denom ps chi s)) /\
  (* Regime 2 (Metastable growth): adjoining each prime strictly raises the ray ceiling *)
  (forall (p : nat) (ps : list nat) (a : R),
     (2 <= p)%nat -> 0 < a ->
     euler_prod_conn_ceiling ps a < euler_prod_conn_ceiling (p :: ps) a) /\
  (* Regime 3 (Unstable): additive chi_5 truncation, d >= 5 orthogonality failure,
     d = 7/2 non-integral saturation, and flat L-metric connection identity (P123) *)
  ((exists sg_star : R,
      1 / 2 < sg_star < 1 /\
      dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat = (0, 0) /\
      ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0))) /\
   ((forall d j p s, (2 <= p)%nat -> 0 < fst s -> ~ c_is_zero (selberg_local_factor d j p s)) /\
    (forall d p, (5 <= d)%nat -> (2 <= p)%nat ->
       0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) [p])) /\
   (let d := 7 / 2 in
      3 < d /\ (forall n : nat, INR n <> d) /\
      selberg_zero_density_exp d (1 - 1 / d) = 1) /\
   (forall phi Vr Vi Vr_s Vi_s s t,
      cf_gauss_K (l_conf_field phi Vr Vi Vr_s Vi_s) s t = 0 /\
      christoffel2 (cf_metric_field (l_conf_field phi Vr Vi Vr_s Vi_s)) s t i0 i0 i0 = - Vr s t)).
Proof.
  split; [| split; [| split]].
  - intros ps alpha a phi Vi Vr_s Vi_s Hps Ha.
    exact (proj2 (euler_finite_product_connection_bounded ps alpha a phi Vi Vr_s Vi_s Hps Ha)).
  - exact multiplicative_euler_discretization_zero_free.
  - exact euler_prod_conn_ceiling_strict_mono.
  - exact rh_is_a_discretization_problem_over_inputs_and_function.
Qed.
