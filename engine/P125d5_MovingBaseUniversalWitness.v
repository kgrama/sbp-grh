(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d5_MovingBaseUniversalWitness.v — Universal 4-Piece SBP Solver
 *   Witnesses for the Moving-Base Prime-Line Intercept Filter.
 *
 *  Instantiates [P120_UniversalSolverWitness.UniversalSolverBase] and
 *  [DomainAffineWitness] for the [P125d] moving-base closure with a full
 *  SBP complex [cyl_val] embedding on [S^1]:
 *    1. Unconditional carriers [moving_base_gain_usb] and
 *       [moving_base_intercept_usb] with complex norm, phase-rotation, and
 *       [B_0 < 1] orientation-reversal invariance plus global projective
 *       boundedness [|kuttaka_rebase_val| <= 1].
 *    2. Exact [DomainAffineWitness] equivalences [moving_base_gain_daw_iff],
 *       [moving_base_intercept_daw_iff], and [moving_base_all_intercept_daw_iff].
 *    3. Unconditional constructive [<->] equivalence
 *       [moving_base_usb_iff_p120b_erh_usb] linking moving-base witnesses to
 *       [P120b_UniversalWitness_OpenAiAnalyticErhNs.erh_prime_usb].
 *    4. Conditional closure of Quasi-ERH, full 6-way ERH, and the 4-way
 *       Hilbert-Polya circle ([usb_moving_base_quasi_erh_closure],
 *       [usb_moving_base_closes_full_erh_and_hp]).
 *    5. Exact converse [not_rh_forces_moving_base_usb_unstable]: [~ RH]
 *       forces [moving_base_intercept_usb] into [RegUnstable]
 *       ([kuttaka_rebase_is_affine = false]) infinitely often and launches
 *       prime-oscillation blow-up.
 *
 *  Scope note: the carriers, invariances, projective bounds, and [<->]
 *  equivalence with [P120b.erh_prime_usb] are proved unconditionally.
 *  Quasi-ERH, full ERH, and the Hilbert-Polya circle remain conditional on
 *  [DomainAffineWitness] (equivalent to [sublog_base_drift]); this module
 *  does NOT prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N26_ComplexPrimitiveLine
                        P00F_TwoReadings P00R_CylinderEquivalence
                        P00R_CylinderEquivalenceCore
                        P85f1_ComplexSeriesCore P87ad1_GraySpectralPinpoint
                        P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
                        P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116d_MillenniumStructuralClosure P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF P116j_UnforcedNsErhEmbodiment
                        P120_UniversalSolverWitness P120b_UniversalWitness_OpenAiAnalyticErhNs
                        P125a_ThreeRegimeStabilityLaw
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse P125d4_PrimeLineInterceptFilter
                        P125d4b_PrimeCylinderConstraints
                        P125d4c_HeterodyneAbsorptionBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SBP COMPLEX MOVING-BASE UNIVERSAL SOLVER CARRIERS                      *)
(** ========================================================================= *)

Lemma sbp_moving_base_mag_pos :
  forall (Qr lnB0 Qb lnBb Mr Mb : R) (rho_c beta_c : nat -> R) (X : nat),
    0 < sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X.
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X.
  unfold sbp_moving_base_mag, geo.
  apply exp_pos.
Qed.

Definition moving_base_complex_cyl (Qr lnB0 Qb lnBb Mr Mb : R)
    (rho_c theta_c beta_c : nat -> R) (X : nat) : cyl_val :=
  cyl_finite (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr) (theta_c X).

Theorem moving_base_complex_cyl_norm_and_invariance :
  forall (Qr lnB0 Qb lnBb Mr Mb : R)
         (rho_c theta_c theta_c' beta_c : nat -> R) (X : nat),
    let m := sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X in
    c_norm2 (cyl_decode (moving_base_complex_cyl Qr lnB0 Qb lnBb Mr Mb rho_c theta_c beta_c X)) =
      m * m /\
    c_norm2 (cyl_decode (moving_base_complex_cyl Qr lnB0 Qb lnBb Mr Mb rho_c theta_c' beta_c X)) =
      c_norm2 (cyl_decode (moving_base_complex_cyl Qr lnB0 Qb lnBb Mr Mb rho_c theta_c beta_c X)) /\
    c_norm2 (cyl_decode (moving_base_complex_cyl Qr (- lnB0) Qb lnBb Mr Mb
                           (fun n => 2 * Mr - rho_c n) (fun n => - theta_c n) beta_c X)) =
      c_norm2 (cyl_decode (moving_base_complex_cyl Qr lnB0 Qb lnBb Mr Mb rho_c theta_c beta_c X)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb rho_c theta_c theta_c' beta_c X m.
  repeat split.
  - unfold c_norm2, cyl_decode, moving_base_complex_cyl, m, sbp_moving_base_mag, geo; cbn [fst snd].
    exact (ccx_0_1_norm2 (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr) (theta_c X)).
  - unfold c_norm2, cyl_decode, moving_base_complex_cyl; cbn [fst snd].
    rewrite !ccx_0_1_norm2; reflexivity.
  - unfold c_norm2, cyl_decode, moving_base_complex_cyl; cbn [fst snd].
    rewrite !ccx_0_1_norm2.
    replace ((- lnB0) * calpha Qb lnBb Mb (beta_c X) * (2 * Mr - rho_c X - Mr) / Qr)
      with (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr) by (unfold Rdiv; ring).
    reflexivity.
Qed.

Definition moving_base_gain_usb (Qr lnB0 Qb lnBb Mr Mb : R)
    (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
    (q : Z) (c_q : R) (rho_c theta_c beta_c : nat -> R) : UniversalSolverBase :=
  mk_usb
    Qr (Rabs lnB0) HQr (Rabs_pos_lt lnB0 HlnB0)
    nat
    (moving_base_complex_cyl Qr lnB0 Qb lnBb Mr Mb rho_c theta_c beta_c)
    (1 / 2) 0 1 1 1 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra)
    (prime_erh_gain q c_q)
    (sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c)
    (fun X H =>
       match H with
       | conj _ H0 => Rgt_not_eq _ _ (sbp_moving_base_mag_pos Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) H0
       end).

Definition moving_base_intercept_usb (Qr lnB0 Qb lnBb Mb L : R)
    (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
    (beta_c : nat -> R) : UniversalSolverBase :=
  mk_usb
    Qr (Rabs lnB0) HQr (Rabs_pos_lt lnB0 HlnB0)
    nat
    (fun X => cyl_finite (ln (INR X)) (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X))
    (1 / 2) 0 1 1 1 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra)
    (fun _ => L)
    (fun X => pos_guard (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)))
    (pos_guard_nondeg nat (fun _ => L)
       (fun X => Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X))).

(** ========================================================================= *)
(** 2. UNCONDITIONAL PROJECTIVE BOUNDS & DOMAIN-AFFINE EQUIVALENCES           *)
(** ========================================================================= *)

Theorem moving_base_usb_unconditional_projective :
  forall (Qr lnB0 Qb lnBb Mr Mb L : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (rho_c theta_c beta_c : nat -> R),
    let Ug := moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c in
    let Ui := moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c in
    (forall X : nat, Rabs (kuttaka_rebase_val (usb_P Ug X) (usb_Q_den Ug X)) <= 1) /\
    (forall idx : R -> nat,
       ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (usb_P Ug (idx t)) (usb_Q_den Ug (idx t))))) /\
    (forall X : nat, Rabs (kuttaka_rebase_val (usb_P Ui X) (usb_Q_den Ui X)) <= 1) /\
    (forall idx : R -> nat,
       ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (usb_P Ui (idx t)) (usb_Q_den Ui (idx t))))).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb L HQr HlnB0 q c_q rho_c theta_c beta_c Ug Ui.
  destruct (usb_projective_always_bounded Ug) as [Hg1 [_ Hg3]].
  destruct (usb_projective_always_bounded Ui) as [Hi1 [_ Hi3]].
  repeat split; assumption.
Qed.

Theorem moving_base_gain_daw_iff :
  forall (Qr lnB0 Qb lnBb Mr Mb : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (rho_c theta_c beta_c : nat -> R),
    DomainAffineWitness
      (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
      (fun X => (1 <= X)%nat)
    <->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c.
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c.
  split.
  - intros W X HX.
    pose proof (daw_affine _ _ W X HX) as Haff.
    cbn [usb_P usb_Q_den moving_base_gain_usb] in Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    assert (Hg_nn : 0 <= prime_erh_gain q c_q X).
    { unfold prime_erh_gain. apply Rmult_le_pos; [apply Rabs_pos | left; apply exp_pos]. }
    pose proof (sbp_moving_base_mag_pos Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) as Hm_pos.
    rewrite (Rabs_pos_eq (prime_erh_gain q c_q X) Hg_nn) in Haff.
    rewrite (Rabs_pos_eq (sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) ltac:(lra)) in Haff.
    destruct (Rle_lt_dec (prime_erh_gain q c_q X)
                         (sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X))
      as [Hle | Hgt]; [exact Hle | discriminate].
  - intro Hgain.
    apply daw_of_le.
    intros X HX.
    cbn [usb_P usb_Q_den moving_base_gain_usb].
    assert (Hg_nn : 0 <= prime_erh_gain q c_q X).
    { unfold prime_erh_gain. apply Rmult_le_pos; [apply Rabs_pos | left; apply exp_pos]. }
    pose proof (sbp_moving_base_mag_pos Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) as Hm_pos.
    repeat split; [exact Hg_nn | exact Hm_pos | exact (Hgain X HX)].
Qed.

Theorem moving_base_intercept_daw_iff :
  forall (Qr lnB0 Qb lnBb Mb L : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (beta_c : nat -> R),
    0 < L ->
    (exists X0 : nat, (2 <= X0)%nat /\
       DomainAffineWitness
         (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c)
         (fun X => (X0 <= X)%nat))
    <->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c.
Proof.
  intros Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c HL.
  assert (Hrho_pos : forall X : nat, (2 <= X)%nat ->
    0 < Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)).
  { intros X HX2.
    rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
    pose proof (ln_INR_pos X HX2) as Hln.
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
    apply Rdiv_lt_0_compat; nra. }
  split.
  - intros [X0 [HX0 W]].
    exists X0; split; [exact HX0 |].
    intros X HX.
    pose proof (Hrho_pos X ltac:(lia)) as Hr.
    pose proof (daw_affine _ _ W X HX) as Haff.
    cbn [usb_P usb_Q_den moving_base_intercept_usb] in Haff.
    rewrite pos_guard_eq in Haff by exact Hr.
    unfold kuttaka_rebase_is_affine in Haff.
    rewrite (Rabs_pos_eq L ltac:(lra)) in Haff.
    rewrite (Rabs_pos_eq (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)) ltac:(lra)) in Haff.
    destruct (Rle_lt_dec L (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)))
      as [Hle | Hgt]; [exact Hle | discriminate].
  - intros [X0 [HX0 Hge]].
    exists X0; split; [exact HX0 |].
    apply daw_of_le.
    intros X HX.
    pose proof (Hrho_pos X ltac:(lia)) as Hr.
    cbn [usb_P usb_Q_den moving_base_intercept_usb].
    rewrite pos_guard_eq by exact Hr.
    repeat split; [lra | exact Hr | exact (Hge X HX)].
Qed.

Theorem moving_base_all_intercept_daw_iff :
  forall (Qr lnB0 Qb lnBb Mb : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (beta_c : nat -> R),
    (forall L : R, 0 < L ->
       exists X0 : nat, (2 <= X0)%nat /\
         DomainAffineWitness
           (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c)
           (fun X => (X0 <= X)%nat))
    <->
    prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c.
Proof.
  intros Qr lnB0 Qb lnBb Mb HQr HlnB0 beta_c; split.
  - intros Hall L HL.
    exact (proj1 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c HL) (Hall L HL)).
  - intros Hesc L HL.
    exact (proj2 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c HL) (Hesc L HL)).
Qed.

(** ========================================================================= *)
(** 3. UNCONDITIONAL CONSTRUCTIVE <-> WITH P120b.erh_prime_usb                *)
(** ========================================================================= *)

Theorem moving_base_usb_iff_p120b_erh_usb :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (theta_c : nat -> R),
    0 < Qb -> lnBb <> 0 -> 0 < D ->
    (exists (rho_c beta_c : nat -> R),
       value_dial_bounded Mr D rho_c /\
       DomainAffineWitness
         (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
         (fun X => (1 <= X)%nat) /\
       (forall L : R, 0 < L ->
          exists X0 : nat, (2 <= X0)%nat /\
            DomainAffineWitness
              (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c)
              (fun X => (X0 <= X)%nat)))
    <->
    (forall eps : R, 0 < eps ->
       exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
         DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 q c_q theta_c HQb HlnBb HD.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  split.
  - intros [rho_c [beta_c [Hval [Wg Wi]]]] eps Heps.
    pose proof (proj1 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                         q c_q rho_c theta_c beta_c) Wg) as Hgain.
    pose proof (proj1 (moving_base_all_intercept_daw_iff Qr lnB0 Qb lnBb Mb HQr HlnB0
                         beta_c) Wi) as Hesc.
    pose proof (proj1 (prime_line_escapes_all_intercepts_iff_sublog_drift
                         lnB0 Qb lnBb Mb beta_c HlnB0) Hesc) as Hsub.
    destruct (sublog_moving_base_implies_unforced_ns_confinement
                Qr lnB0 Qb lnBb Mr Mb D q c_q rho_c beta_c HQr HlnB0 HQb Hval Hgain Hsub eps Heps)
      as [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]].
    exists nu, lam1, C_S; split; [exact Hnu | split; [exact Hlam | split; [exact HCS |]]].
    exact (proj2 (erh_prime_usb_witness_iff_omega q c_q eps nu lam1 C_S Hnu Hlam HCS) Hbd).
  - intro Hp120.
    set (rho_c := fun _ : nat => if Rlt_le_dec 0 lnB0 then Mr + D else Mr - D).
    set (Kinv := Qr / (Rabs lnB0 * D)).
    assert (HKinv_pos : 0 < Kinv) by (unfold Kinv; apply Rdiv_lt_0_compat; nra).
    set (a_of := fun X : nat => Kinv * ln (Rmax 1 (prime_erh_gain q c_q X)) + 1).
    set (beta_c := fun X : nat => Mb + (Qb / lnBb) * ln (a_of X)).
    assert (Hln_rmax_nn : forall X : nat, 0 <= ln (Rmax 1 (prime_erh_gain q c_q X))).
    { intro X. rewrite <- ln_1.
      pose proof (Rmax_l 1 (prime_erh_gain q c_q X)) as Hge1.
      destruct Hge1 as [Hlt | Heq]; [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    assert (Ha_ge1 : forall X : nat, 1 <= a_of X).
    { intro X. unfold a_of. pose proof (Hln_rmax_nn X). nra. }
    assert (Hcalpha_eq : forall X : nat, calpha Qb lnBb Mb (beta_c X) = a_of X).
    { intro X. unfold calpha, geo, beta_c.
      replace (lnBb * (Mb + Qb / lnBb * ln (a_of X) - Mb) / Qb)
        with (ln (a_of X)) by (field; lra).
      apply exp_ln. pose proof (Ha_ge1 X); lra. }
    assert (Horient : forall X : nat, lnB0 * (rho_c X - Mr) = Rabs lnB0 * D).
    { intro X. unfold rho_c. destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle].
      - rewrite (Rabs_pos_eq lnB0 ltac:(lra)). ring.
      - rewrite (Rabs_left1 lnB0 Hle). ring. }
    assert (Hval : value_dial_bounded Mr D rho_c).
    { split; [lra |]. intros X _. unfold rho_c.
      destruct (Rlt_le_dec 0 lnB0) as [_ | _].
      - replace (Mr + D - Mr) with D by ring. rewrite Rabs_pos_eq by lra. lra.
      - replace (Mr - D - Mr) with (- D) by ring. rewrite Rabs_Ropp, Rabs_pos_eq by lra. lra. }
    assert (Hgain : prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c).
    { intros X HX.
      change (prime_erh_gain q c_q X <= sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X).
      unfold sbp_moving_base_mag, geo.
      rewrite Hcalpha_eq.
      replace (lnB0 * a_of X * (rho_c X - Mr) / Qr)
        with (a_of X * (lnB0 * (rho_c X - Mr)) / Qr) by (unfold Rdiv; ring).
      rewrite Horient.
      replace (a_of X * (Rabs lnB0 * D) / Qr)
        with (ln (Rmax 1 (prime_erh_gain q c_q X)) + Rabs lnB0 * D / Qr)
        by (unfold a_of, Kinv; field; lra).
      apply Rle_trans with (Rmax 1 (prime_erh_gain q c_q X)); [apply Rmax_r |].
      rewrite <- (exp_ln (Rmax 1 (prime_erh_gain q c_q X))) at 1.
      - assert (Hadd_pos : 0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
        left; apply exp_increasing; lra.
      - pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra. }
    assert (Hsub : sublog_base_drift Qb lnBb Mb beta_c).
    { intros delta Hdelta.
      set (eps := (Rabs lnB0 * D / Qr) * delta).
      assert (Heps : 0 < eps) by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hdelta]).
      destruct (Hp120 eps Heps) as [nu [lam1 [C_S [Hnu [Hlam [HCS W]]]]]].
      pose proof (proj1 (erh_prime_usb_witness_iff_omega q c_q eps nu lam1 C_S Hnu Hlam HCS) W) as Hom.
      set (M := Rmax 1 (nu * lam1 / C_S)).
      assert (HM1 : 1 <= M) by (unfold M; apply Rmax_l).
      assert (HlnM_nn : 0 <= ln M).
      { rewrite <- ln_1. destruct HM1 as [Hlt | Heq]; [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
      exists (Kinv * ln M + 1); split; [nra |].
      intros X HX.
      rewrite Hcalpha_eq.
      pose proof (ln_INR_nonneg X HX) as HlnX.
      assert (Hgain_eps_le : prime_erh_gain_eps q c_q eps X <= nu * lam1 / C_S).
      { pose proof (Hom X HX) as Hx.
        destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
        rewrite <- Hsqs, <- (prime_unforced_sqrt q c_q eps X).
        apply sqrt_le_1_alt; exact Hx. }
      assert (Hexp_ge1 : 1 <= exp (eps * ln (INR X))).
      { rewrite <- exp_0. assert (Hn : 0 <= eps * ln (INR X)) by nra.
        destruct Hn as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
      assert (Hrmax_le : Rmax 1 (prime_erh_gain q c_q X) <= M * exp (eps * ln (INR X))).
      { apply Rmax_lub.
        - nra.
        - replace (prime_erh_gain q c_q X)
            with (prime_erh_gain_eps q c_q eps X * exp (eps * ln (INR X))).
          + apply Rmult_le_compat_r; [left; apply exp_pos |].
            eapply Rle_trans; [exact Hgain_eps_le | unfold M; apply Rmax_r].
          + unfold prime_erh_gain, prime_erh_gain_eps, prime_rem_q.
            rewrite Rmult_assoc, <- exp_plus.
            f_equal; f_equal; ring. }
      assert (Hln_le : ln (Rmax 1 (prime_erh_gain q c_q X)) <= ln M + eps * ln (INR X)).
      { rewrite <- (ln_exp (eps * ln (INR X))).
        rewrite <- ln_mult by (try lra; apply exp_pos).
        assert (Hp1 : 0 < Rmax 1 (prime_erh_gain q c_q X))
          by (pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra).
        destruct Hrmax_le as [Hlt | Heq]; [left; apply ln_increasing; [exact Hp1 | exact Hlt] | right; f_equal; exact Heq]. }
      unfold a_of.
      apply Rle_trans with (Kinv * (ln M + eps * ln (INR X)) + 1); [nra |].
      right; unfold Kinv, eps; field; lra. }
    exists rho_c, beta_c; split; [exact Hval | split].
    + exact (proj2 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                      q c_q rho_c theta_c beta_c) Hgain).
    + exact (proj2 (moving_base_all_intercept_daw_iff Qr lnB0 Qb lnBb Mb HQr HlnB0 beta_c)
               (proj2 (prime_line_escapes_all_intercepts_iff_sublog_drift
                         lnB0 Qb lnBb Mb beta_c HlnB0) Hsub)).
Qed.

(** ========================================================================= *)
(** 4. UNIVERSAL WITNESS CLOSURE (QUASI-ERH, FULL ERH, HP) & ~RH CONVERSE     *)
(** ========================================================================= *)

Theorem usb_moving_base_quasi_erh_closure :
  forall (Qr lnB0 Qb lnBb Mr Mb D L : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c theta_c beta_c : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qb -> 0 < L ->
    D / (Qr * L) < 1 / 2 ->
    value_dial_bounded Mr D rho_c ->
    DomainAffineWitness
      (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
      (fun X => (1 <= X)%nat) ->
    (exists X0 : nat, (2 <= X0)%nat /\
       DomainAffineWitness
         (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c)
         (fun X => (X0 <= X)%nat)) ->
    let beta := 1 / 2 + D / (Qr * L) in
    (forall s L0, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L0 -> ~ c_is_zero L0) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D L HQr HlnB0 q phi c_q rho_c theta_c beta_c
         Hq Hprim HQb HL Hgap Hval Wg Wi beta.
  apply (prime_line_intercept_closes_quasi_erh Qr lnB0 Qb lnBb Mr Mb D L
           q phi c_q rho_c beta_c Hq Hprim HQr HlnB0 HQb HL Hval).
  - exact (proj1 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                    q c_q rho_c theta_c beta_c) Wg).
  - exact (proj1 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c HL) Wi).
  - exact Hgap.
Qed.

Theorem usb_moving_base_closes_full_erh_and_hp :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0),
    0 < Qb ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c theta_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         DomainAffineWitness
           (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
           (fun X => (1 <= X)%nat) /\
         (forall L : R, 0 < L ->
            exists X0 : nat, (2 <= X0)%nat /\
              DomainAffineWitness
                (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_c)
                (fun X => (X0 <= X)%nat))) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
       (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
          forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
       (forall s L, in_critical_strip s ->
          c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
    (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall (p : Z), Z.prime p -> (2 < p)%Z ->
       forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall (p0 : Z) (ps : list Z),
       Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2) /\
    (forall (W_op : Z) (gs : list Z) (alpha : R),
       (1 <= W_op)%Z -> gs <> [] ->
       forall s : C, in_critical_strip s -> eta_zero s ->
         u_closed_to_S1 (fst s) = (-1, 0) /\
         c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
         exists (V_op : Z -> R) (f : Z -> C) (lam : C),
           is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
           (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
           0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
           snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall.
  assert (Herh :
    critical_line_eta /\
    riemann_hypothesis /\
    (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
       (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
          forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
       (forall s L, in_critical_strip s ->
          c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
    (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall (p : Z), Z.prime p -> (2 < p)%Z ->
       forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall (p0 : Z) (ps : list Z),
       Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2)).
  { apply (prime_line_escape_closes_full_erh Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb).
    intros q Hq.
    destruct (Hall q Hq) as [c_q [rho_c [theta_c [beta_c [Hval [Wg Wi]]]]]].
    exists c_q, rho_c, beta_c.
    refine (conj Hval (conj _ _)).
    - exact (proj1 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                      q c_q rho_c theta_c beta_c) Wg).
    - exact (proj1 (moving_base_all_intercept_daw_iff Qr lnB0 Qb lnBb Mb HQr HlnB0 beta_c) Wi). }
  destruct Herh as [Hcl [Hrh [Hgrh [Heis [Hquad Habel]]]]].
  refine (conj Hcl (conj Hrh (conj Hgrh (conj Heis (conj Hquad (conj Habel _)))))).
  intros W_op gs alpha HW Hgs s Hs Hz.
  destruct (hilbert_polya_circle_four_way_iff_rh W_op gs alpha HW Hgs) as [H1 [H2 H3]].
  pose proof (proj1 H1 Hrh) as HP1.
  pose proof (proj1 H2 HP1) as HP2.
  pose proof (proj1 H3 HP2) as HP3.
  exact (conj (HP1 s Hs Hz) (conj (HP2 s Hs Hz) (HP3 s Hs Hz))).
Qed.

Theorem not_rh_forces_moving_base_usb_unstable :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    forall (q : Z) (phi : Z -> R) (c_q Qr lnB0 Qb lnBb Mr Mb D : R)
           (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
           (rho_c theta_c beta_c : nat -> R),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      0 < Qb -> 0 < D ->
      value_dial_bounded Mr D rho_c ->
      DomainAffineWitness
        (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
        (fun X => (1 <= X)%nat) ->
      let L_crit := D / (Qr * (theta - 1 / 2)) in
      let U_int := moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L_crit HQr HlnB0 beta_c in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (2 <= X)%nat /\
         usb_stability_regime U_int X = RegUnstable /\
         kuttaka_rebase_is_affine (usb_P U_int X) (usb_Q_den U_int X) = false /\
         Rabs (kuttaka_rebase_val (usb_P U_int X) (usb_Q_den U_int X)) <= 1) /\
      ~ (exists X0 : nat, (2 <= X0)%nat /\ DomainAffineWitness U_int (fun X => (X0 <= X)%nat)) /\
      (exists eps : R, 0 < eps /\
         ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)).
Proof.
  intro Hnrh.
  destruct (not_rh_forces_prime_line_intercept_collision Hnrh) as [theta [Hth Hcol]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 rho_c theta_c beta_c
         Hq Hprim HQb HD Hval Wg L_crit U_int.
  pose proof (proj1 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                       q c_q rho_c theta_c beta_c) Wg) as Hgain.
  destruct (Hcol q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
              Hq Hprim HQr HlnB0 HQb HD Hval Hgain)
    as [Hinf [Hnout [_ Hblow]]].
  assert (HLc_pos : 0 < L_crit) by (unfold L_crit; apply Rdiv_lt_0_compat; nra).
  split.
  - intro X0.
    destruct (Hinf X0) as [X [HX [HX2 Hlt]]].
    fold L_crit in Hlt.
    exists X; repeat split; try assumption.
    + assert (Hr_pos : 0 < Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)).
      { rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
        pose proof (ln_INR_pos X HX2) as Hln.
        pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
        pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
        apply Rdiv_lt_0_compat; nra. }
      unfold usb_stability_regime.
      unfold U_int; cbn [usb_P usb_Q_den moving_base_intercept_usb].
      rewrite pos_guard_eq by exact Hr_pos.
      rewrite (Rabs_pos_eq L_crit ltac:(lra)).
      destruct (Rle_lt_dec L_crit (2 / 3 * Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X))) as [Hbad | _];
        [lra |].
      destruct (Rle_lt_dec L_crit (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X))) as [Hbad | _];
        [lra | reflexivity].
    + assert (Hr_pos : 0 < Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)).
      { rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
        pose proof (ln_INR_pos X HX2) as Hln.
        pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
        pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
        apply Rdiv_lt_0_compat; nra. }
      unfold kuttaka_rebase_is_affine.
      unfold U_int; cbn [usb_P usb_Q_den moving_base_intercept_usb].
      rewrite pos_guard_eq by exact Hr_pos.
      rewrite (Rabs_pos_eq L_crit ltac:(lra)).
      rewrite (Rabs_pos_eq (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)) ltac:(lra)).
      destruct (Rle_lt_dec L_crit (Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X))) as [Hbad | _];
        [lra | reflexivity].
    + exact (proj1 (usb_projective_always_bounded U_int) X).
  - split.
    + intro Hw. apply Hnout.
      exact (proj1 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L_crit HQr HlnB0 beta_c HLc_pos) Hw).
    + exact Hblow.
Qed.

(** ========================================================================= *)
(** 5. UNCONDITIONAL PRIME-CYLINDER MERTENS WITNESS (UP TO L_wall = 2*D/Qr)   *)
(** ========================================================================= *)

Theorem usb_prime_cylinder_unconditional_mertens_witness :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (theta_c : nat -> R),
    0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    let rho_pc  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    value_dial_bounded Mr D rho_pc /\
    DomainAffineWitness
      (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_pc theta_c beta_pc)
      (fun X => (1 <= X)%nat) /\
    (forall L : R, 0 < L < 2 * D / Qr ->
       exists X0 : nat, (2 <= X0)%nat /\
         DomainAffineWitness
           (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_pc)
           (fun X => (X0 <= X)%nat)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 q c_q theta_c HQb HlnBb HD Hq rho_pc beta_pc.
  destruct (prime_cylinder_constrains_both_moving_base_witnesses
              Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq)
    as [Hval [Hgain [_ Hout]]].
  split; [exact Hval | split].
  - exact (proj2 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                    q c_q rho_pc theta_c beta_pc) Hgain).
  - intros L [HL_pos HL_lt].
    exact (proj2 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_pc HL_pos)
             (Hout L (conj HL_pos HL_lt))).
Qed.

(** ========================================================================= *)
(** 6. TWO-UNEQUAL HETERODYNE ABSORPTION WITNESSES & CONDITIONAL ERH/HP       *)
(** ========================================================================= *)

Theorem usb_two_unequal_het_absorption_discharges_witnesses_beta :
  forall (Qr lnB0 Qb lnBb Mr Mb D beta : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (theta_c : nat -> R)
         (X_pos : nat) (n_sched : nat -> nat),
    0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    1 / 2 <= beta < 1 ->
    two_unequal_het_absorbs_beta q c_q beta X_pos n_sched ->
    let rho_h  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_h := het_absorbed_beta Qr lnB0 Qb lnBb Mb D c_q q X_pos n_sched in
    value_dial_bounded Mr D rho_h /\
    DomainAffineWitness
      (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_h theta_c beta_h)
      (fun X => (1 <= X)%nat) /\
    (1 / 2 < beta ->
       forall L : R, 0 < L < D / (Qr * (beta - 1 / 2)) ->
         exists X0 : nat, (2 <= X0)%nat /\
           DomainAffineWitness
             (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_h)
             (fun X => (X0 <= X)%nat)) /\
    (beta = 1 / 2 ->
       forall L : R, 0 < L ->
         exists X0 : nat, (2 <= X0)%nat /\
           DomainAffineWitness
             (moving_base_intercept_usb Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_h)
             (fun X => (X0 <= X)%nat)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D beta HQr HlnB0 q c_q theta_c X_pos n_sched
         HQb HlnBb HD Hq Hbeta Habs rho_h beta_h.
  destruct (het_absorption_discharges_moving_base_witnesses_beta
              Qr lnB0 Qb lnBb Mr Mb D beta q c_q X_pos n_sched
              HQr HlnB0 HQb HlnBb HD Hq Hbeta Habs)
    as [Hval [Hgain [_ [Hout Hfull]]]].
  split; [exact Hval | split].
  - exact (proj2 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                    q c_q rho_h theta_c beta_h) Hgain).
  - split.
    + intros Hb_gt L [HL_pos HL_lt].
      exact (proj2 (moving_base_intercept_daw_iff Qr lnB0 Qb lnBb Mb L HQr HlnB0 beta_h HL_pos)
               (Hout Hb_gt L (conj HL_pos HL_lt))).
    + intros Hb_eq.
      destruct (Hfull Hb_eq) as [_ Hesc].
      exact (proj2 (moving_base_all_intercept_daw_iff Qr lnB0 Qb lnBb Mb HQr HlnB0 beta_h) Hesc).
Qed.

Theorem usb_two_unequal_het_absorption_closes_full_erh_and_hp :
  (forall q : Z, (1 < q)%Z ->
     exists (c_q : R) (X_pos : nat) (n_sched : nat -> nat),
       two_unequal_het_absorbs_beta q c_q (1 / 2) X_pos n_sched) ->
  critical_line_eta /\
  riemann_hypothesis /\
  (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
     (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
        forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
     (forall s L, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
  (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
  (forall (p : Z), Z.prime p -> (2 < p)%Z ->
     forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
  (forall (p0 : Z) (ps : list Z),
     Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
     forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2) /\
  (forall (W_op : Z) (gs : list Z) (alpha : R),
     (1 <= W_op)%Z -> gs <> [] ->
     forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intro Hall.
  apply (usb_moving_base_closes_full_erh_and_hp 1 1 1 1 0 0 1 ltac:(lra) ltac:(lra) ltac:(lra)).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [X_pos [n_sched Habs]]].
  destruct (usb_two_unequal_het_absorption_discharges_witnesses_beta
              1 1 1 1 0 0 1 (1 / 2) ltac:(lra) ltac:(lra)
              q c_q (fun _ => 0) X_pos n_sched
              ltac:(lra) ltac:(lra) ltac:(lra) Hq ltac:(lra) Habs)
    as [Hval [Wg [_ Wi_full]]].
  exists c_q,
         (prime_cyl_mertens_rho 1 0 1),
         (fun _ => 0),
         (het_absorbed_beta 1 1 1 1 0 1 c_q q X_pos n_sched).
  exact (conj Hval (conj Wg (Wi_full eq_refl))).
Qed.

(** ========================================================================= *)
(** 7. TWO-SIDED BASE-CORRIDOR ERH CLOSURES & ~RH BREAKOUT CONVERSE           *)
(** ========================================================================= *)

Theorem sbp_base_corridor_closes_quasi_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D L : R)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> 0 < L ->
    D / (Qr * L) < 1 / 2 ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    (exists X0 : nat, (2 <= X0)%nat /\
       forall X : nat, (X0 <= X)%nat ->
         exp (- (/ L * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
         sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (/ L * ln (INR X))) ->
    let beta := 1 / 2 + D / (Qr * L) in
    (forall s L0, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L0 -> ~ c_is_zero L0) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D L q phi c_q rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HL Hgap Hval Hgain Hcorr beta.
  apply (prime_line_intercept_closes_quasi_erh Qr lnB0 Qb lnBb Mr Mb D L
           q phi c_q rho_c beta_c Hq Hprim HQr HlnB0 HQb HL Hval Hgain).
  - exact (proj2 (sbp_base_corridor_iff_prime_line_intercept
                    lnB0 Qb lnBb Mb L beta_c HlnB0 HL) Hcorr).
  - exact Hgap.
Qed.

Theorem sbp_subpower_base_corridor_closes_full_erh_and_hp :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c /\
         (forall delta : R, 0 < delta ->
            exists X0 : nat, (2 <= X0)%nat /\
              forall X : nat, (X0 <= X)%nat ->
                exp (- (delta * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
                sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (delta * ln (INR X)))) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
       (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
          forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
       (forall s L, in_critical_strip s ->
          c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
    (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall (p : Z), Z.prime p -> (2 < p)%Z ->
       forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall (p0 : Z) (ps : list Z),
       Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2) /\
    (forall (W_op : Z) (gs : list Z) (alpha : R),
       (1 <= W_op)%Z -> gs <> [] ->
       forall s : C, in_critical_strip s -> eta_zero s ->
         u_closed_to_S1 (fst s) = (-1, 0) /\
         c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
         exists (V_op : Z -> R) (f : Z -> C) (lam : C),
           is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
           (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
           0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
           snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall.
  apply (usb_moving_base_closes_full_erh_and_hp Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [rho_c [beta_c [Hval [Hgain Hsub]]]]].
  exists c_q, rho_c, (fun _ => 0), beta_c.
  refine (conj Hval (conj _ _)).
  - exact (proj2 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                    q c_q rho_c (fun _ => 0) beta_c) Hgain).
  - exact (proj2 (moving_base_all_intercept_daw_iff Qr lnB0 Qb lnBb Mb HQr HlnB0 beta_c)
             (proj2 (sbp_subpower_base_corridor_iff_escape lnB0 Qb lnBb Mb beta_c HlnB0) Hsub)).
Qed.

Theorem not_rh_forces_base_corridor_breakout :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    forall (q : Z) (phi : Z -> R) (c_q Qr lnB0 Qb lnBb Mr Mb D : R)
           (rho_c beta_c : nat -> R),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      0 < Qr -> lnB0 <> 0 -> 0 < Qb -> 0 < D ->
      value_dial_bounded Mr D rho_c ->
      prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
      let r_crit := (theta - 1 / 2) * Qr / D in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (2 <= X)%nat /\
         sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X < exp (- (r_crit * ln (INR X))) /\
         exp (r_crit * ln (INR X)) < sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X).
Proof.
  intro Hnrh.
  destruct (not_rh_forces_prime_line_intercept_collision Hnrh) as [theta [Hth Hcol]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HD Hval Hgain r_crit X0.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  destruct (Hcol q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
              Hq Hprim HQr HlnB0 HQb HD Hval Hgain) as [Hinf _].
  set (L_crit := D / (Qr * (theta - 1 / 2))).
  assert (HLc_pos : 0 < L_crit) by (unfold L_crit; apply Rdiv_lt_0_compat; nra).
  assert (Hprod1 : L_crit * r_crit = 1) by (unfold L_crit, r_crit; field; lra).
  destruct (Hinf X0) as [X [HX [HX2 Hlt]]].
  fold L_crit in Hlt.
  exists X; repeat split; try assumption.
  - pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
    rewrite moving_base_prime_rho_abs in Hlt by (try exact HlnB0; lia).
    apply (Rmult_lt_compat_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) in Hlt; [| exact Hden_pos].
    unfold Rdiv in Hlt; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hlt by lra.
    assert (Hrc_lt : r_crit * ln (INR X) < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)).
    { apply (Rmult_lt_reg_l L_crit); [exact HLc_pos |].
      replace (L_crit * (r_crit * ln (INR X))) with (L_crit * r_crit * ln (INR X)) by ring.
      rewrite Hprod1, Rmult_1_l; exact Hlt. }
    unfold sbp_eff_base_shrink.
    apply exp_increasing; lra.
  - pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
    rewrite moving_base_prime_rho_abs in Hlt by (try exact HlnB0; lia).
    apply (Rmult_lt_compat_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) in Hlt; [| exact Hden_pos].
    unfold Rdiv in Hlt; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hlt by lra.
    assert (Hrc_lt : r_crit * ln (INR X) < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)).
    { apply (Rmult_lt_reg_l L_crit); [exact HLc_pos |].
      replace (L_crit * (r_crit * ln (INR X))) with (L_crit * r_crit * ln (INR X)) by ring.
      rewrite Hprod1, Rmult_1_l; exact Hlt. }
    unfold sbp_eff_base_grow.
    apply exp_increasing; exact Hrc_lt.
Qed.
