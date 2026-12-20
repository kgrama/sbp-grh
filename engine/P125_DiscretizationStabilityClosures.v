(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125_DiscretizationStabilityClosures.v -- General Stable / Metastable /
 *   Unstable 3-Regime Discretization Law & Concrete SBP Carrier Closures.
 *
 *  Unifies the three-regime dynamical/discretization law across
 *  [papers/rh-discretization-monograph.tex] ([P118b], [P121], [P122], [P123],
 *  [P124]) and [papers/ns-erh.tex] ([P116i], [P120], [P120b]), and uses it to
 *  close conditional pinpoints on concrete Stable/Metastable SBP carriers:
 *
 *    1. General 3-regime law on [UniversalSolverBase]:
 *       [usb_stability_regime], [usb_three_regime_stability_dichotomy],
 *       [usb_stable_or_metastable_builds_daw].
 *    2. Finite multiplicative Euler products & 3-regime RH synthesis
 *       (Card #72 -> special-case; Cards #20, #71, special-ns-erh):
 *       [euler_finite_product_connection_bounded],
 *       [discretization_three_regime_rh_synthesis].
 *    3. Card #15 (Effective Ridout -> special-case):
 *       [cyl_sqrt2_bounded_exp_closes_ridout].
 *    4. Card #18 (Effective Subspace -> special-case):
 *       [cyl_int_lattice_closes_subspace].
 *    5. Card #27 (Polynomial Values -> special-case):
 *       [cyl_bounded_exp_seq_closes_poly_values],
 *       [cyl_euclid_prime_closes_poly_values].
 *    6. Card #47 (Hodge Conjecture -> special-case):
 *       [cyl_proj_space_closes_hodge_and_betti].
 *    7. Card #51 (Elliott-Halberstam -> special-case):
 *       [cyl_siegel_walfisz_closes_elliott_halberstam].
 *    8. Card #52 (Lehmer Mahler Measure -> special-case):
 *       [cyl_non_monic_and_smyth_close_lehmer].
 *    9. Card #53 (Schanuel -> special-case):
 *       [cyl_independent_axis_closes_schanuel].
 *   10. Card #54 (BSD -> special-case):
 *       [cyl_trivial_selmer_closes_bsd_rank0].
 *   11. Stable-valuation & sieve results for open classical conditionals
 *       (Cards #02, #13, #17, #43, #44):
 *       [stable_valuation_abc_beal_fermat_shafarevich],
 *       [stable_twin_prime_witnesses].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Reals Rpower Ranalysis1 MVT FunctionalExtensionality Lra Lia.
Import ListNotations.
From SBP Require Import N09a_PrimeSieveLine N15_VonMangoldtLine N16_RadicalLine N18_LiouvilleLine
                        N33_TensorGeometryLine
                        P00R_CylinderEquivalence P00V_SelmerCylinder
                        P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P108t1_CoprimeEulerSieveL
                        P109_ABC P110_Roth P110a_ABCRothBridge P111_MordellShafarevich
                        P113c_BealConjecture
                        P115a_ArithmeticPinpoints P115c_VariantPinpoints
                        P116a_MillenniumFrameworks P116b_ClassicNTFrameworks
                        P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality
                        P118b_ErhDiscretizationDependence
                        P120_UniversalSolverWitness
                        P120a_UniversalWitness_AbcAndArtin
                        P120c_UniversalWitness_BombieriLangToMordell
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

(** ========================================================================= *)
(** 3. CARD #15: EFFECTIVE RIDOUT ON S-SMOOTH BOUNDED-EXPONENT CARRIER        *)
(** ========================================================================= *)

Definition s_smooth_bounded_exp (R_S e_max q : nat) : Prop :=
  (rad q <= R_S)%nat /\ (q <= (rad q) ^ e_max)%nat.

Lemma nat_pow_le_mono_p125 : forall a b e : nat,
  (a <= b)%nat -> (a ^ e <= b ^ e)%nat.
Proof.
  intros a b e Hle; induction e as [| e IH]; simpl; [lia | nia].
Qed.

Theorem cyl_sqrt2_bounded_exp_closes_ridout :
  forall (R_S e_max : nat),
    (1 <= R_S)%nat ->
    let M := Rabs (IZR 1) * (2 * Rabs (sqrt 2) + 1) + Rabs (IZR 0) + 1 in
    let C_liouv := Rmin 1 (/ M) in
    let C0 := C_liouv / INR (R_S ^ e_max) in
    ridout_pinpoint (sqrt 2) (s_smooth_bounded_exp R_S e_max) (fun _ => C0).
Proof.
  intros R_S e_max HR M C_liouv C0.
  assert (Hroot : IZR 1 * sqrt 2 * sqrt 2 + IZR 0 * sqrt 2 + IZR (-2) = 0).
  { rewrite Rmult_1_l, sqrt_sqrt by lra; cbn [IZR]; lra. }
  destruct (effective_liouville_quadratic 1 0 (-2) (sqrt 2) Hroot sqrt2_irrational_Z) as [HCl Hbd].
  fold M C_liouv in HCl, Hbd.
  assert (HRe_pos : (1 <= R_S ^ e_max)%nat).
  { clear -HR; induction e_max as [| e IH]; simpl; [lia | nia]. }
  assert (HReR : 0 < INR (R_S ^ e_max)) by (apply lt_0_INR; lia).
  assert (HC0_pos : 0 < C0) by (unfold C0; apply Rdiv_lt_0_compat; assumption).
  apply usb_witness_closes_ridout.
  intros eps Heps.
  split; [exact HC0_pos |].
  apply usb_stable_or_metastable_builds_daw.
  intros [p q] [Hq [[Hrad_le Hq_exp] Hne]].
  assert (Hq_le : (q <= R_S ^ e_max)%nat)
    by (eapply Nat.le_trans; [exact Hq_exp | apply nat_pow_le_mono_p125; exact Hrad_le]).
  assert (Hq_leR : INR q <= INR (R_S ^ e_max)) by (apply le_INR; exact Hq_le).
  assert (HqR_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (HqR_ge1 : 1 <= INR q) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
  assert (Hd_pos : 0 < Rabs (sqrt 2 - IZR p / INR q)) by (apply Rabs_pos_lt; intro H0; apply Hne; lra).
  assert (Hliouv : C_liouv / (INR q * INR q) <= Rabs (sqrt 2 - IZR p / INR q)) by exact (Hbd p q Hq).
  assert (Hpow_ge : INR q <= Rpower (INR q) (1 + eps)).
  { rewrite <- (Rpower_1 (INR q) HqR_pos) at 1.
    apply rpower_le_mono_exp; [exact HqR_ge1 | lra]. }
  assert (Hineq : C0 <= Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)).
  { assert (H1 : C_liouv <= Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)).
    { apply (Rmult_le_reg_r (/ (INR q * INR q))); [apply Rinv_0_lt_compat; nra |].
      replace (Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q) * / (INR q * INR q))
        with (Rabs (sqrt 2 - IZR p / INR q)) by (field; lra).
      exact Hliouv. }
    assert (H2 : C0 * INR q <= Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)).
    { unfold C0.
      assert (Hstep : C_liouv / INR (R_S ^ e_max) * INR q <= C_liouv).
      { apply (Rmult_le_reg_r (INR (R_S ^ e_max))); [exact HReR |].
        replace (C_liouv / INR (R_S ^ e_max) * INR q * INR (R_S ^ e_max))
          with (C_liouv * INR q) by (field; lra).
        nra. }
      lra. }
    assert (H3 : C0 <= Rabs (sqrt 2 - IZR p / INR q) * INR q).
    { apply (Rmult_le_reg_r (INR q)); [exact HqR_pos |].
      replace (Rabs (sqrt 2 - IZR p / INR q) * INR q * INR q)
        with (Rabs (sqrt 2 - IZR p / INR q) * (INR q * INR q)) by ring.
      exact H2. }
    apply Rle_trans with (Rabs (sqrt 2 - IZR p / INR q) * INR q); [exact H3 |].
    apply Rmult_le_compat_l; [lra | exact Hpow_ge]. }
  assert (HQ_eq : usb_Q_den (ridout_usb (sqrt 2) C0 eps) (p, q) =
                  Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)).
  { cbn [usb_Q_den ridout_usb mk_std_usb].
    apply pos_guard_eq; apply Rmult_lt_0_compat; [exact Hd_pos | unfold Rpower; apply exp_pos]. }
  assert (HQ_pos : 0 < usb_Q_den (ridout_usb (sqrt 2) C0 eps) (p, q)).
  { rewrite HQ_eq; apply Rmult_lt_0_compat; [exact Hd_pos | unfold Rpower; apply exp_pos]. }
  split; [exact HQ_pos |].
  unfold usb_stability_regime.
  cbn [usb_P ridout_usb mk_std_usb].
  rewrite HQ_eq, (Rabs_pos_eq C0 ltac:(lra)).
  destruct (Rle_lt_dec C0 ((2 / 3) * (Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps))));
    [discriminate |].
  destruct (Rle_lt_dec C0 (Rabs (sqrt 2 - IZR p / INR q) * Rpower (INR q) (1 + eps)));
    [discriminate | lra].
Qed.

(** ========================================================================= *)
(** 4. CARD #18: EFFECTIVE SUBSPACE ON Z^2 WITH 2 COORDINATE AXES             *)
(** ========================================================================= *)

Theorem cyl_int_lattice_closes_subspace :
  let is_nz := fun v : Z * Z => v <> (0%Z, 0%Z) in
  let is_proper := fun W : (Z * Z) -> Prop => W (0%Z, 0%Z) /\ exists v : Z * Z, ~ W v in
  let prod_L := fun '(x, y) => Rabs (IZR x * IZR y) in
  let norm_v := fun '(x, y) => Rmax 1 (Rabs (IZR x) + Rabs (IZR y)) in
  subspace_pinpoint is_nz is_proper prod_L norm_v (fun _ => 1) (fun _ => 2%nat).
Proof.
  intros is_nz is_proper prod_L norm_v.
  apply usb_witness_closes_subspace.
  intros eps Heps.
  split; [lra |].
  set (subs := [fun p : Z * Z => fst p = 0%Z; fun p : Z * Z => snd p = 0%Z]).
  exists subs; split; [| split].
  - unfold subs.
    constructor; [split; [reflexivity | exists (1%Z, 0%Z); cbn; discriminate] |].
    constructor; [split; [reflexivity | exists (0%Z, 1%Z); cbn; discriminate] |].
    constructor.
  - cbn [subs length]; lia.
  - apply usb_stable_or_metastable_builds_daw.
    intros [x y] [_ [Hprod [Hnorm Hnot]]].
    assert (Hpx : x <> 0%Z) by (intro H0; apply Hnot; apply Exists_exists; exists (fun p : Z * Z => fst p = 0%Z); split; [left; reflexivity | exact H0]).
    assert (Hpy : y <> 0%Z) by (intro H0; apply Hnot; apply Exists_exists; exists (fun p : Z * Z => snd p = 0%Z); split; [right; left; reflexivity | exact H0]).
    assert (Hx1 : 1 <= Rabs (IZR x)).
    { replace 1 with (IZR 1%Z) by reflexivity.
      rewrite <- abs_IZR; apply IZR_le; lia. }
    assert (Hy1 : 1 <= Rabs (IZR y)).
    { replace 1 with (IZR 1%Z) by reflexivity.
      rewrite <- abs_IZR; apply IZR_le; lia. }
    assert (Hprod1 : 1 <= prod_L (x, y)).
    { unfold prod_L; rewrite Rabs_mult; nra. }
    assert (Hpow1 : 1 <= Rpower (norm_v (x, y)) eps).
    { rewrite <- (Rpower_O (norm_v (x, y)) ltac:(lra)).
      apply rpower_le_mono_exp; [exact Hnorm | lra]. }
    assert (HQ_eq : usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y) =
                    prod_L (x, y) * Rpower (norm_v (x, y)) eps).
    { cbn [usb_Q_den subspace_usb mk_std_usb].
      apply pos_guard_eq; nra. }
    assert (HQ_ge1 : 1 <= usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)) by (rewrite HQ_eq; nra).
    split; [lra |].
    unfold usb_stability_regime; cbn [usb_P subspace_usb mk_std_usb].
    rewrite Rabs_R1.
    destruct (Rle_lt_dec 1 ((2 / 3) * usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)));
      [discriminate |].
    destruct (Rle_lt_dec 1 (usb_Q_den (subspace_usb prod_L norm_v 1 eps) (x, y)));
      [discriminate | lra].
Qed.

(** ========================================================================= *)
(** 5. CARD #27: POLYNOMIAL VALUES / EUCLID PRIMES RADICAL GROWTH             *)
(** ========================================================================= *)

Theorem cyl_bounded_exp_seq_closes_poly_values :
  forall (f : nat -> nat) (e_max : nat),
    (1 <= e_max)%nat ->
    (forall n : nat, (2 <= n)%nat -> (n <= f n)%nat /\ (f n <= (rad (f n)) ^ e_max)%nat) ->
    polynomial_values_rad_pinpoint f (1 / INR e_max).
Proof.
  intros f e_max He Hbd eps Heps.
  exists 1; split; [lra |].
  intros n Hn.
  destruct (Hbd n Hn) as [Hnf Hfexp].
  assert (HnR : 1 <= INR n) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR; lia).
  assert (Hn_pos : 0 < INR n) by lra.
  assert (Hr_pos : 0 < INR (rad (f n))) by (apply lt_0_INR, rad_pos).
  assert (HeR : 0 < INR e_max) by (apply lt_0_INR; lia).
  assert (Hstep1 : INR n <= Rpower (INR (rad (f n))) (INR e_max)).
  { rewrite Rpower_pow_INR by exact Hr_pos.
    rewrite <- pow_INR.
    apply le_INR; lia. }
  assert (Hstep2 : Rpower (INR n) (1 / INR e_max) <= INR (rad (f n))).
  { rewrite <- (Rpower_1 (INR (rad (f n))) Hr_pos).
    replace (Rpower (INR (rad (f n))) 1)
      with (Rpower (INR (rad (f n))) (INR e_max * (1 / INR e_max)))
      by (f_equal; field; lra).
    rewrite <- Rpower_mult.
    apply Rpower_le_mono_base; [exact Hn_pos | exact Hstep1 | left; apply Rdiv_lt_0_compat; lra]. }
  rewrite Rmult_1_l.
  apply Rle_trans with (Rpower (INR n) (1 / INR e_max)); [| exact Hstep2].
  apply rpower_le_mono_exp; [exact HnR | lra].
Qed.

Definition euclid_prime (n : nat) : nat := spf (fact n + 1)%nat.

Lemma k_divides_fact_p125 : forall k n : nat,
  (1 <= k <= n)%nat -> Nat.divide k (fact n).
Proof.
  intros k n Hkn.
  induction n as [| n IH]; [lia |].
  cbn [fact].
  destruct (Nat.eq_dec k (S n)) as [-> | Hne].
  - exists (fact n); ring.
  - apply Nat.divide_mul_r, IH; lia.
Qed.

Theorem euclid_prime_spec : forall n : nat,
  Z.prime (Z.of_nat (euclid_prime n)) /\
  (n < euclid_prime n)%nat /\
  rad (euclid_prime n) = euclid_prime n.
Proof.
  intro n.
  assert (Hf1 : (2 <= fact n + 1)%nat).
  { pose proof (lt_O_fact n); lia. }
  destruct (spf_spec (fact n + 1)%nat Hf1) as [[Hp2 _] [Hpr [Hdiv _]]].
  assert (Hgt : (n < euclid_prime n)%nat).
  { unfold euclid_prime.
    destruct (Nat.lt_ge_cases n (spf (fact n + 1)%nat)) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    assert (Hdf : Nat.divide (spf (fact n + 1)%nat) (fact n))
      by (apply k_divides_fact_p125; lia).
    assert (Hd1 : Nat.divide (spf (fact n + 1)%nat) 1%nat).
    { destruct Hdiv as [a Ha]; destruct Hdf as [b Hb].
      exists (a - b)%nat; nia. }
    apply Nat.divide_1_r in Hd1; lia. }
  assert (Hrad : rad (euclid_prime n) = euclid_prime n).
  { replace (euclid_prime n) with (euclid_prime n ^ 1)%nat at 1 by (cbn; lia).
    apply (rad_prime_pow (euclid_prime n) 1%nat Hpr ltac:(lia)). }
  exact (conj Hpr (conj Hgt Hrad)).
Qed.

Corollary cyl_euclid_prime_closes_poly_values :
  polynomial_values_rad_pinpoint euclid_prime 1.
Proof.
  replace 1 with (1 / INR 1%nat) by (cbn [INR]; field).
  apply (cyl_bounded_exp_seq_closes_poly_values euclid_prime 1%nat ltac:(lia)).
  intros n _.
  destruct (euclid_prime_spec n) as [_ [Hgt Hrad]].
  rewrite Hrad; cbn [Nat.pow]; lia.
Qed.

(** ========================================================================= *)
(** 6. CARD #47: HODGE CONJECTURE ON PROJECTIVE SPACE P^X CARRIER             *)
(** ========================================================================= *)

Definition proj_is_rational_hodge (X p : nat) (alpha : nat * R) : Prop :=
  (p <= X)%nat /\ fst alpha = p.

Definition proj_is_alg_cycle (X p : nat) (alpha : nat * R) : Prop :=
  (p <= X)%nat /\ exists q : R, alpha = (p, q).

Definition proj_betti (X p : nat) : R :=
  if Nat.leb p X then 1 else 0.

Theorem cyl_proj_space_closes_hodge_and_betti :
  hodge_conjecture_pinpoint (fun _ => True) proj_is_rational_hodge proj_is_alg_cycle /\
  hodge_betti_saturation_pinpoint (fun _ => True) proj_betti proj_betti proj_betti.
Proof.
  split.
  - intros X p [a b] _ [Hp Hf]; cbn [fst] in Hf; subst a.
    split; [exact Hp | exists b; reflexivity].
  - apply (proj2 (hodge_betti_saturation_iff (fun _ => True) proj_betti proj_betti proj_betti)).
    intros X p _; split; [reflexivity | lra].
Qed.

(** ========================================================================= *)
(** 7. CARD #51: ELLIOTT-HALBERSTAM ON SIEGEL-WALFISZ DECAY CARRIER           *)
(** ========================================================================= *)

Definition sw_decay_err (theta X : R) : R :=
  X * exp (- (1 - theta) * sqrt (ln X)).

Lemma derivable_pt_lim_pow_p125 : forall (k : nat) (x : R),
  derivable_pt_lim (fun t => pow t (S k)) x (INR (S k) * pow x k).
Proof.
  induction k as [| k IH]; intro x.
  - replace (fun t : R => pow t 1) with (fun t : R => t) by (extensionality t; cbn; ring).
    cbn [INR pow]; rewrite Rmult_1_l; apply derivable_pt_lim_id.
  - replace (fun t : R => pow t (S (S k))) with (fun t : R => t * pow t (S k))
      by (extensionality t; reflexivity).
    eapply derivable_pt_lim_ext.
    + intro t; reflexivity.
    + replace (INR (S (S k)) * pow x (S k))
        with (1 * pow x (S k) + x * (INR (S k) * pow x k))
        by (rewrite (S_INR (S k)); cbn [pow]; ring).
      exact (derivable_pt_lim_mult (fun t => t) (fun t => pow t (S k)) x 1 (INR (S k) * pow x k)
               (derivable_pt_lim_id x) (IH x)).
Qed.

Lemma exp_ge_pow_over_fact : forall (k : nat) (u : R),
  0 <= u -> pow u k / INR (fact k) <= exp u.
Proof.
  induction k as [| k IH]; intros u Hu.
  - cbn [pow fact INR]; rewrite Rdiv_1_r.
    rewrite <- exp_0; destruct Hu as [Hlt | <-]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - destruct (Req_dec u 0) as [-> | Hnz].
    + cbn [pow]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l, exp_0; lra.
    + assert (Hu_pos : 0 < u) by lra.
      set (g := fun t : R => exp t - pow t (S k) / INR (fact (S k))).
      assert (Hfk : 0 < INR (fact k)) by (apply lt_0_INR, lt_O_fact).
      assert (HfSk : 0 < INR (fact (S k))) by (apply lt_0_INR, lt_O_fact).
      assert (Hder : forall x : R,
        derivable_pt_lim g x (exp x - pow x k / INR (fact k))).
      { intro x; unfold g.
        assert (Hp : derivable_pt_lim (fun t => pow t (S k) / INR (fact (S k))) x
                                      (pow x k / INR (fact k))).
        { replace (fun t => pow t (S k) / INR (fact (S k)))
            with (fun t => / INR (fact (S k)) * pow t (S k))
            by (extensionality t; unfold Rdiv; ring).
          replace (pow x k / INR (fact k))
            with (/ INR (fact (S k)) * (INR (S k) * pow x k)).
          - exact (derivable_pt_lim_scal (fun t => pow t (S k)) (/ INR (fact (S k))) x
                                         (INR (S k) * pow x k) (derivable_pt_lim_pow_p125 k x)).
          - cbn [fact]; rewrite mult_INR.
            assert (HS : INR (S k) <> 0) by (apply not_0_INR; lia).
            field; split; lra. }
        exact (derivable_pt_lim_minus exp (fun t => pow t (S k) / INR (fact (S k))) x
                                      (exp x) (pow x k / INR (fact k))
                                      (derivable_pt_lim_exp x) Hp). }
      assert (Hpr : forall x : R, derivable_pt g x).
      { intro x; exists (exp x - pow x k / INR (fact k)); exact (Hder x). }
      destruct (MVT_cor1 g 0 u Hpr Hu_pos) as [c [Hc_eq [Hc0 Hcu]]].
      assert (Hdc : derive_pt g c (Hpr c) = exp c - pow c k / INR (fact k))
        by exact (derive_pt_eq_0 g c _ (Hpr c) (Hder c)).
      assert (Hg_diff : g u - g 0 = (exp c - pow c k / INR (fact k)) * (u - 0))
        by (rewrite <- Hdc; exact Hc_eq).
      pose proof (IH c (Rlt_le _ _ Hc0)) as Hih.
      assert (Hg0 : g 0 = 1) by (unfold g; cbn [pow]; rewrite exp_0; unfold Rdiv; ring).
      assert (Hnn : 0 <= (exp c - pow c k / INR (fact k)) * (u - 0))
        by (apply Rmult_le_pos; lra).
      unfold g in Hg_diff, Hg0; lra.
Qed.

Theorem cyl_siegel_walfisz_closes_elliott_halberstam :
  elliott_halberstam_pinpoint sw_decay_err /\
  bombieri_vinogradov_slice sw_decay_err.
Proof.
  assert (Heh : elliott_halberstam_pinpoint sw_decay_err).
  { apply (proj2 (elliott_halberstam_pinpoint_iff_bound sw_decay_err)).
    intros theta A Ht0 Ht1 HA.
    set (m := Z.to_nat (up A)).
    assert (Hm_ge : A <= INR m).
    { unfold m; destruct (archimed A) as [Hup _].
      assert (Hu : (0 < up A)%Z) by (apply lt_IZR; simpl; lra).
      rewrite INR_IZR_INZ, Z2Nat.id by lia; lra. }
    set (k := (2 * m)%nat).
    assert (Hk_ge : 2 * A <= INR k) by (unfold k; rewrite mult_INR; replace (INR 2%nat) with 2 by (cbn [INR]; ring); lra).
    set (c := 1 - theta).
    assert (Hc_pos : 0 < c) by (unfold c; lra).
    assert (Hfk : 0 < INR (fact k)) by (apply lt_0_INR, lt_O_fact).
    assert (Hck : 0 < pow c k) by (apply pow_lt; exact Hc_pos).
    set (C0 := Rmax 1 (INR (fact k) / pow c k)).
    assert (HC0 : 0 < C0) by (apply Rlt_le_trans with 1; [lra | apply Rmax_l]).
    exists C0; split; [exact HC0 |].
    intros X HX _.
    assert (HlX_pos : 0 < ln X) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hsq_pos : 0 < sqrt (ln X)) by (apply sqrt_lt_R0; exact HlX_pos).
    unfold sw_decay_err; fold c.
    replace (- c * sqrt (ln X)) with (- (c * sqrt (ln X))) by ring.
    rewrite exp_Ropp.
    apply (Rmult_le_reg_r (Rpower (ln X) A)); [unfold Rpower; apply exp_pos |].
    replace (C0 * X / Rpower (ln X) A * Rpower (ln X) A) with (C0 * X) by (field; unfold Rpower; apply Rgt_not_eq, exp_pos).
    apply (Rmult_le_reg_r (exp (c * sqrt (ln X)))); [apply exp_pos |].
    replace (X * / exp (c * sqrt (ln X)) * Rpower (ln X) A * exp (c * sqrt (ln X)))
      with (X * Rpower (ln X) A) by (field; apply Rgt_not_eq, exp_pos).
    replace (C0 * X * exp (c * sqrt (ln X))) with (X * (C0 * exp (c * sqrt (ln X)))) by ring.
    apply Rmult_le_compat_l; [lra |].
    destruct (Rle_lt_dec (ln X) 1) as [Hle1 | Hgt1].
    - assert (Hrp1 : Rpower (ln X) A <= 1).
      { unfold Rpower; rewrite <- exp_0.
        assert (Hlnl : ln (ln X) <= 0) by (rewrite <- ln_1; destruct Hle1 as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
        destruct (Req_dec (A * ln (ln X)) 0) as [Hz | Hnz]; [rewrite Hz; right; reflexivity | left; apply exp_increasing; nra]. }
      assert (He1 : 1 <= exp (c * sqrt (ln X))) by (rewrite <- exp_0; left; apply exp_increasing; nra).
      assert (HC1 : 1 <= C0) by (unfold C0; apply Rmax_l).
      nra.
    - assert (Hrp_le : Rpower (ln X) A <= pow (sqrt (ln X)) k).
      { assert (Hsq_ge1 : 1 <= sqrt (ln X)).
        { rewrite <- sqrt_1; apply sqrt_le_1_alt; lra. }
        assert (Hsq_pow : pow (sqrt (ln X)) k = Rpower (ln X) (INR m)).
        { unfold k.
          replace (pow (sqrt (ln X)) (2 * m)) with (pow (sqrt (ln X) * sqrt (ln X)) m).
          - rewrite sqrt_sqrt by lra. symmetry; apply Rpower_pow_INR; exact HlX_pos.
          - generalize m; intro n; induction n as [| j IH]; [reflexivity |].
            replace (2 * S j)%nat with (S (S (2 * j)))%nat by lia.
            cbn [pow]; rewrite <- IH; ring. }
        rewrite Hsq_pow.
        apply rpower_le_mono_exp; [lra | exact Hm_ge]. }
      pose proof (exp_ge_pow_over_fact k (c * sqrt (ln X)) ltac:(nra)) as Htay.
      assert (Hpow_mul : pow (c * sqrt (ln X)) k = pow c k * pow (sqrt (ln X)) k)
        by (generalize k; intro n; induction n as [| j IH]; cbn [pow]; [ring | rewrite IH; ring]).
      rewrite Hpow_mul in Htay.
      assert (HC_ge : INR (fact k) / pow c k <= C0) by (unfold C0; apply Rmax_r).
      apply Rle_trans with (pow (sqrt (ln X)) k); [exact Hrp_le |].
      apply Rle_trans with (INR (fact k) / pow c k * exp (c * sqrt (ln X))).
      + apply (Rmult_le_reg_r (pow c k / INR (fact k))); [apply Rdiv_lt_0_compat; assumption |].
        replace (INR (fact k) / pow c k * exp (c * sqrt (ln X)) * (pow c k / INR (fact k)))
          with (exp (c * sqrt (ln X))) by (field; lra).
        replace (pow (sqrt (ln X)) k * (pow c k / INR (fact k)))
          with (pow c k * pow (sqrt (ln X)) k / INR (fact k)) by (field; lra).
        exact Htay.
      + apply Rmult_le_compat_r; [left; apply exp_pos | exact HC_ge]. }
  exact (conj Heh (elliott_halberstam_implies_bv_slice sw_decay_err Heh)).
Qed.

(** ========================================================================= *)
(** 8. CARD #52: LEHMER MAHLER MEASURE ON NON-MONIC & SMYTH PLASTIC CARRIERS  *)
(** ========================================================================= *)

Definition is_non_monic_int (lead : nat -> nat) (P : nat) : Prop :=
  (2 <= lead P)%nat.

Definition mahler_non_monic (lead : nat -> nat) (tail : nat -> R) (P : nat) : R :=
  INR (lead P) * Rmax 1 (tail P).

Definition is_smyth_plastic (mahler : nat -> R) (P : nat) : Prop :=
  13 / 10 <= mahler P.

Theorem cyl_non_monic_and_smyth_close_lehmer :
  (forall (lead : nat -> nat) (tail : nat -> R),
     lehmer_pinpoint (is_non_monic_int lead) (mahler_non_monic lead tail)) /\
  lehmer_pinpoint (fun _ => True) (fun P => INR (P + 2)%nat) /\
  ((132 / 100) * (132 / 100) * (132 / 100) - (132 / 100) - 1 < 0 /\
   0 < (133 / 100) * (133 / 100) * (133 / 100) - (133 / 100) - 1) /\
  (forall mahler : nat -> R,
     lehmer_pinpoint (is_smyth_plastic mahler) mahler).
Proof.
  repeat split.
  - intros lead tail.
    apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists 2; split; [lra |].
    intros P HP _.
    unfold mahler_non_monic.
    assert (Hl : 2 <= INR (lead P)) by (replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; exact HP).
    pose proof (Rmax_l 1 (tail P)).
    nra.
  - apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists 2; split; [lra |].
    intros P _ _.
    replace 2 with (INR 2%nat) by (cbn [INR]; ring); apply le_INR; lia.
  - lra.
  - lra.
  - intro mahler.
    apply (proj2 (lehmer_pinpoint_iff_bound _ _)).
    exists (13 / 10); split; [lra |].
    intros P HP _; exact HP.
Qed.

(** ========================================================================= *)
(** 9. CARD #53: SCHANUEL ON INDEPENDENT BASIS-AXIS CARRIER                   *)
(** ========================================================================= *)

Theorem cyl_independent_axis_closes_schanuel :
  schanuel_pinpoint (list nat) (fun zs n => (n <= length zs)%nat) (@length nat).
Proof.
  apply (proj2 (schanuel_pinpoint_iff_bound _ _ _)).
  intros zs n Hn; exact Hn.
Qed.

(** ========================================================================= *)
(** 10. CARD #54: BSD RANK-0 TRIVIAL SELMER & LEADING-TERM CARRIER            *)
(** ========================================================================= *)

Theorem cyl_trivial_selmer_closes_bsd_rank0 :
  forall {G : Type} (is_ec : nat -> Prop) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (cs_of : nat -> list (G -> Z))
         (r_alg : nat -> nat),
    (forall E : nat, is_ec E ->
       NoDup (map (cocycle_vec 2%Z []) (cs_of E)) /\
       Forall (in_selmer_cylinder 2%Z mulG chi locals) (cs_of E) /\
       ((2 ^ r_alg E <= length (cs_of E))%nat)) ->
    bsd_rank_pinpoint is_ec (fun _ => 0%nat) r_alg /\
    (forall Omega Reg Sha tam tors : R,
       0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
       let L_star := (Omega * Reg * Sha * tam) / (tors * tors) in
       exists u_L u_num u_tor,
         in_polyhedron (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors)
                       [u_L; u_num; u_tor]).
Proof.
  intros G is_ec mulG chi locals cs_of r_alg Hsel.
  split.
  - intros E HE.
    destruct (Hsel E HE) as [Hnd [Hfa Hemb]].
    destruct (bsd_selmer_rank_ceiling 2%Z mulG chi locals [] (cs_of E) (r_alg E)
                ltac:(lia) ltac:(lia) Hnd Hfa Hemb) as [_ Hr0].
    cbn [length] in Hr0; lia.
  - intros Omega Reg Sha tam tors HO HR HS Hc Ht L_star.
    assert (HL : 0 < L_star).
    { unfold L_star; apply Rdiv_lt_0_compat;
        [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | assumption] | assumption]
        | apply Rmult_lt_0_compat; assumption]. }
    apply (proj2 (bsd_leading_term_mul_iff L_star Omega Reg Sha tam tors HL HO HR HS Hc Ht)).
    unfold L_star; field; lra.
Qed.

(** ========================================================================= *)
(** 11. STABLE-VALUATION & TWIN-PRIME RESULTS FOR OPEN CLASSICAL CONDITIONALS *)
(**     (Cards #02, #13, #17, #43, #44)                                       *)
(** ========================================================================= *)

Theorem stable_valuation_abc_beal_fermat_shafarevich :
  (* (a) Card #02: Stable-regime triples (c <= rad(abc)) satisfy abc_rationals_usb with K = 1 *)
  (forall eps : R, 0 < eps ->
     DomainAffineWitness (abc_rationals_usb 1 eps)
       (fun '(a, b, c) => abc_triple a b c /\ (c <= rad (a * b * c)%nat)%nat)) /\
  (* (b) Card #43: Zero non-cubic coprime Beal solutions exist in the strictly stable regime q < 12/11 *)
  (forall (lnB : R) (A B C x y z : nat),
     0 < lnB ->
     beal_coprime_solution A B C x y z ->
     ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
     ~ (abc_quality lnB (A ^ x)%nat (B ^ y)%nat (C ^ z)%nat < 12 / 11)) /\
  (* (c) Card #13: Zero coprime Fermat solutions (n >= 4) satisfy the stable radical bound c <= rad(abc) *)
  (forall (x y z n : nat),
     (4 <= n)%nat ->
     fermat_solution x y z n ->
     ~ ((z ^ n <= rad (x ^ n * y ^ n * z ^ n))%nat)) /\
  (* (d) Card #17: Bounded-valuation genus-1 Weierstrass pairs satisfy explicit ceiling R0^e_max *)
  (forall (R0 e_max A B : nat),
     (1 <= A)%nat -> (1 <= B)%nat ->
     (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
     (A <= (rad A) ^ e_max)%nat ->
     (B <= (rad B) ^ e_max)%nat ->
     INR A <= INR (R0 ^ e_max) /\ INR B <= INR (R0 ^ e_max)).
Proof.
  split; [| split; [| split]].
  - intros eps Heps.
    apply usb_stable_or_metastable_builds_daw.
    intros [[a b] c] [[Ha [Hb [Hsum _]]] Hst].
    assert (Hr_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
    assert (Hr_ge1 : 1 <= INR (rad (a * b * c)%nat)) by (replace 1 with (INR 1%nat) by reflexivity; apply le_INR, rad_pos).
    assert (Hpow_ge : INR (rad (a * b * c)%nat) <= Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { rewrite <- (Rpower_1 (INR (rad (a * b * c)%nat)) Hr_pos) at 1.
      apply rpower_le_mono_exp; [exact Hr_ge1 | lra]. }
    assert (Hc_le : INR c <= 1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { rewrite Rmult_1_l; apply Rle_trans with (INR (rad (a * b * c)%nat)); [apply le_INR; exact Hst | exact Hpow_ge]. }
    assert (HQ_eq : usb_Q_den (abc_rationals_usb 1 eps) (a, b, c) =
                    1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)).
    { cbn [usb_Q_den abc_rationals_usb mk_std_usb].
      apply pos_guard_eq; rewrite Rmult_1_l; unfold Rpower; apply exp_pos. }
    assert (HQ_pos : 0 < usb_Q_den (abc_rationals_usb 1 eps) (a, b, c)).
    { rewrite HQ_eq, Rmult_1_l; unfold Rpower; apply exp_pos. }
    split; [exact HQ_pos |].
    unfold usb_stability_regime; cbn [usb_P abc_rationals_usb mk_std_usb].
    rewrite HQ_eq, (Rabs_pos_eq (INR c) (pos_INR c)).
    destruct (Rle_lt_dec (INR c) ((2 / 3) * (1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))));
      [discriminate |].
    destruct (Rle_lt_dec (INR c) (1 * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)));
      [discriminate | lra].
  - intros lnB A B C x y z HlnB Hcop H4 Hlt.
    pose proof (beal_quality_lower_bound lnB A B C x y z HlnB Hcop H4) as Hge.
    lra.
  - intros x y z n Hn Hsol Hle.
    destruct (fermat_solution_bounds x y z n Hsol ltac:(lia)) as [Hxz [Hyz Hz2]].
    destruct Hsol as [Hx [Hy [Hz [Hcop Heq]]]].
    assert (Hxn : (1 <= x ^ n)%nat) by (pose proof (Nat.pow_nonzero x n ltac:(lia)); lia).
    assert (Hyn : (1 <= y ^ n)%nat) by (pose proof (Nat.pow_nonzero y n ltac:(lia)); lia).
    assert (Hzn : (1 <= z ^ n)%nat) by (pose proof (Nat.pow_nonzero z n ltac:(lia)); lia).
    assert (Hrad_z3 : (rad (x ^ n * y ^ n * z ^ n) <= z ^ 3)%nat).
    { apply Nat.le_trans with (rad (x ^ n * y ^ n) * rad (z ^ n))%nat;
        [apply rad_mul_le; [nia | exact Hzn] |].
      apply Nat.le_trans with ((rad (x ^ n) * rad (y ^ n)) * rad (z ^ n))%nat;
        [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
      apply Nat.le_trans with ((x * y) * z)%nat.
      - apply Nat.mul_le_mono;
          [apply Nat.mul_le_mono; apply rad_pow_le; lia | apply rad_pow_le; lia].
      - replace (z ^ 3)%nat with (z * z * z)%nat by (cbn [Nat.pow]; ring).
        apply Nat.mul_le_mono_r, Nat.mul_le_mono; lia. }
    assert (Hz3_lt : (z ^ 3 < z ^ n)%nat).
    { apply Nat.pow_lt_mono_r; lia. }
    lia.
  - intros R0 e_max A B HA HB Hrad HAexp HBexp.
    pose proof (rad_pos A); pose proof (rad_pos B); pose proof (rad_pos (weierstrass_disc_core A B)).
    assert (HrA : (rad A <= R0)%nat).
    { apply Nat.le_trans with (rad A * (rad B * rad (weierstrass_disc_core A B)))%nat.
      - assert (1 <= rad B * rad (weierstrass_disc_core A B))%nat by nia; nia.
      - replace (rad A * (rad B * rad (weierstrass_disc_core A B)))%nat
          with (rad A * rad B * rad (weierstrass_disc_core A B))%nat by ring.
        exact Hrad. }
    assert (HrB : (rad B <= R0)%nat).
    { apply Nat.le_trans with (rad B * (rad A * rad (weierstrass_disc_core A B)))%nat.
      - assert (1 <= rad A * rad (weierstrass_disc_core A B))%nat by nia; nia.
      - replace (rad B * (rad A * rad (weierstrass_disc_core A B)))%nat
          with (rad A * rad B * rad (weierstrass_disc_core A B))%nat by ring.
        exact Hrad. }
    split; apply le_INR;
      [eapply Nat.le_trans; [exact HAexp | apply nat_pow_le_mono_p125; exact HrA]
      |eapply Nat.le_trans; [exact HBexp | apply nat_pow_le_mono_p125; exact HrB]].
Qed.

Theorem stable_twin_prime_witnesses :
  admissible_tuple [0%Z; 2%Z] /\
  (Z.prime 3%Z /\ Z.prime 5%Z) /\
  (Z.prime 5%Z /\ Z.prime 7%Z) /\
  (Z.prime 11%Z /\ Z.prime 13%Z) /\
  (Z.prime 17%Z /\ Z.prime 19%Z) /\
  (Z.prime 29%Z /\ Z.prime 31%Z).
Proof.
  pose proof (is_prime_b_Zprime 3%nat eq_refl) as Hp3.
  pose proof (is_prime_b_Zprime 5%nat eq_refl) as Hp5.
  pose proof (is_prime_b_Zprime 7%nat eq_refl) as Hp7.
  pose proof (is_prime_b_Zprime 11%nat eq_refl) as Hp11.
  pose proof (is_prime_b_Zprime 13%nat eq_refl) as Hp13.
  pose proof (is_prime_b_Zprime 17%nat eq_refl) as Hp17.
  pose proof (is_prime_b_Zprime 19%nat eq_refl) as Hp19.
  pose proof (is_prime_b_Zprime 29%nat eq_refl) as Hp29.
  pose proof (is_prime_b_Zprime 31%nat eq_refl) as Hp31.
  exact (conj twin_tuple_admissible
           (conj (conj Hp3 Hp5)
             (conj (conj Hp5 Hp7)
               (conj (conj Hp11 Hp13)
                 (conj (conj Hp17 Hp19)
                   (conj Hp29 Hp31)))))).
Qed.
