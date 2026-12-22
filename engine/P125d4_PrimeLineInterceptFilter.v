(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d4_PrimeLineInterceptFilter.v — Prime-Position Number Line Intercept
 *   Filter and Prime-Oscillation Blow-Up Bridge on the Moving-Base Cylinder.
 *
 *  Couples the SBP prime-position number line ([P02b_PrimePositionCylinder]),
 *  the prime-oscillation / blow-up filter ([P108o_ZeroToPrimeOscillation],
 *  [P108w_PrimeBlowupFilterErh]), and the moving-base drift engine
 *  ([P125d1_MovingBaseCore]–[P125d3_MovingBaseConverse]):
 *    1. Moving-base prime-position coordinate [moving_base_prime_rho] on
 *       [P02b.pp_cyl] with [B_0 < 1] orientation symmetry and invariant
 *       dial-to-prime ratio.
 *    2. Exact equivalence [prime_line_escapes_all_intercepts_iff_sublog_drift]:
 *       escaping every finite prime-line intercept [L > 0] on the moving-base
 *       cylinder is equivalent to [sublog_base_drift].
 *    3. [prime_line_intercept_closes_quasi_erh]: finite prime-line intercept
 *       [L] with [D / (Qr * L) < 1 / 2] closes Quasi-ERH at
 *       [beta = 1 / 2 + D / (Qr * L)], independent of [lnB0].
 *    4. [prime_line_escape_filters_prime_oscillation_blowup],
 *       [prime_line_escape_closes_rh_grh_and_hp], and
 *       [prime_line_escape_closes_full_erh]: conditional closure reducing full
 *       ERH (RH, all coprime-supported Dirichlet GRH, Eisenstein/quadratic/
 *       Abelian Dedekind ERH, and the Hilbert-Polya circle) to the moving-base
 *       filter hypothesis [prime_line_escapes_all_intercepts].
 *    5. [not_rh_forces_prime_line_intercept_collision]: exact converse proving
 *       [~ riemann_hypothesis] unconditionally forces infinitely many
 *       prime-line intercept collisions below [L_crit = D / (Qr * (theta - 1/2))]
 *       and prime-oscillation blow-up (confirming non-vacuity).
 *
 *  Scope note: [prime_line_escapes_all_intercepts] is an exact, bidirectional
 *  filter hypothesis equivalent to [sublog_base_drift]; this module does NOT
 *  prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N26_ComplexPrimitiveLine
                        P00F_TwoReadings P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P85f1_ComplexSeriesCore P87ad1_GraySpectralPinpoint
                        P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
                        P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108j_OpenAiAnalyticPort P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation
                        P108p_ErhUnifiedFrontier P108q1_RamanujanCfStepCore
                        P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116d_MillenniumStructuralClosure
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PRIME-POSITION LINE ON THE MOVING-BASE CYLINDER (P02b x P125d1)        *)
(** ========================================================================= *)

Definition moving_base_lnB (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R :=
  lnB0 * calpha Qb lnBb Mb (beta_c X).

Definition moving_base_prime_rho (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R :=
  pp_rho (moving_base_lnB lnB0 Qb lnBb Mb beta_c X) X.

Lemma moving_base_lnB_neq_0 :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    moving_base_lnB lnB0 Qb lnBb Mb beta_c X <> 0.
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0.
  unfold moving_base_lnB.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  intro Hmul.
  destruct (Rmult_integral _ _ Hmul) as [H0 | H0]; lra.
Qed.

Theorem moving_base_prime_rho_unit :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    moving_base_prime_rho lnB0 Qb lnBb Mb beta_c 1%nat = 0.
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0.
  unfold moving_base_prime_rho.
  apply pp_unit_at_mirror.
  apply moving_base_lnB_neq_0; exact HlnB0.
Qed.

Theorem moving_base_prime_inv_height :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    bvcyl_inv_rho (pp_cyl (moving_base_lnB lnB0 Qb lnBb Mb beta_c X) X) = ln (INR X).
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0.
  apply pp_inv_rho_eq_ln.
  apply moving_base_lnB_neq_0; exact HlnB0.
Qed.

Theorem moving_base_prime_rho_inv_orientation :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    moving_base_prime_rho (- lnB0) Qb lnBb Mb beta_c X =
      - moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X /\
    Rabs (moving_base_prime_rho (- lnB0) Qb lnBb Mb beta_c X) =
      Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X).
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  assert (Heq : moving_base_prime_rho (- lnB0) Qb lnBb Mb beta_c X =
                - moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X).
  { unfold moving_base_prime_rho, moving_base_lnB, pp_rho, pp_cyl; cbn [bv_rho].
    field; split; lra. }
  split; [exact Heq | rewrite Heq, Rabs_Ropp; reflexivity].
Qed.

Theorem moving_base_prime_rho_abs :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    (1 <= X)%nat ->
    Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X) =
      ln (INR X) / (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)).
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0 HX.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  pose proof (ln_INR_nonneg X HX) as Hln.
  unfold moving_base_prime_rho, moving_base_lnB, pp_rho, pp_cyl; cbn [bv_rho].
  destruct (Rtotal_order lnB0 0) as [Hneg | [Hz | Hpos]].
  - rewrite (Rabs_left lnB0 Hneg).
    assert (Hval_le : ln (INR X) / (lnB0 * calpha Qb lnBb Mb (beta_c X)) <= 0).
    { unfold Rdiv.
      replace (- (lnB0 * calpha Qb lnBb Mb (beta_c X))) with ((- lnB0) * calpha Qb lnBb Mb (beta_c X)) by ring.
      assert (Hden : lnB0 * calpha Qb lnBb Mb (beta_c X) < 0) by nra.
      assert (Hinv : / (lnB0 * calpha Qb lnBb Mb (beta_c X)) < 0) by (apply Rinv_lt_0_compat; exact Hden).
      nra. }
    rewrite (Rabs_left1 _ Hval_le).
    field; split; lra.
  - exfalso; exact (HlnB0 Hz).
  - rewrite (Rabs_right lnB0 ltac:(lra)).
    assert (Hval_ge : 0 <= ln (INR X) / (lnB0 * calpha Qb lnBb Mb (beta_c X))).
    { unfold Rdiv. apply Rmult_le_pos; [exact Hln | left; apply Rinv_0_lt_compat; nra]. }
    rewrite (Rabs_pos_eq _ Hval_ge).
    reflexivity.
Qed.

Theorem moving_base_dial_to_prime_ratio_invariant :
  forall (Qr lnB0 Qb lnBb Mr Mb : R) (rho_c beta_c : nat -> R) (X : nat),
    0 < Qr ->
    lnB0 <> 0 ->
    (2 <= X)%nat ->
    (Rabs (rho_c X - Mr) / Qr) /
      Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X) =
    (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) * Rabs (rho_c X - Mr) / Qr) /
      ln (INR X).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X HQr HlnB0 HX2.
  rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
  pose proof (ln_INR_pos X HX2) as Hln.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  field; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 2. CONSTRUCTIVE PREFIX MAX & EQUIVALENCE WITH P125d1 BASE DRIFT           *)
(** ========================================================================= *)

Fixpoint nat_prefix_max (f : nat -> R) (N : nat) : R :=
  match N with
  | O => 0
  | S k => Rmax (nat_prefix_max f k) (f k)
  end.

Lemma nat_prefix_max_nonneg : forall (f : nat -> R) (N : nat),
  0 <= nat_prefix_max f N.
Proof.
  intros f N. induction N as [| k IH]; cbn [nat_prefix_max]; [lra |].
  eapply Rle_trans; [exact IH | apply Rmax_l].
Qed.

Lemma nat_prefix_max_ge : forall (f : nat -> R) (N X : nat),
  (X < N)%nat -> f X <= nat_prefix_max f N.
Proof.
  intros f N. induction N as [| k IH]; intros X HX; [lia |].
  cbn [nat_prefix_max].
  destruct (Nat.eq_dec X k) as [-> | Hne].
  - apply Rmax_r.
  - eapply Rle_trans; [apply IH; lia | apply Rmax_l].
Qed.

Definition prime_line_outside_intercept (lnB0 Qb lnBb Mb L : R) (beta_c : nat -> R) : Prop :=
  exists X0 : nat, (2 <= X0)%nat /\
    forall X : nat, (X0 <= X)%nat ->
      L <= Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X).

Definition prime_line_escapes_all_intercepts (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) : Prop :=
  forall L : R, 0 < L -> prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c.

Theorem prime_line_outside_intercept_implies_linear_drift :
  forall (lnB0 Qb lnBb Mb L : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    0 < L ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c ->
    linear_base_drift_le Qb lnBb Mb (/ (Rabs lnB0 * L)) beta_c.
Proof.
  intros lnB0 Qb lnBb Mb L beta_c HlnB0 HL [X0 [HX0 Hge]] delta Hdelta.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  set (C_d := nat_prefix_max (fun X => calpha Qb lnBb Mb (beta_c X)) X0).
  exists C_d; split; [apply nat_prefix_max_nonneg |].
  intros X HX.
  pose proof (ln_INR_nonneg X HX) as Hln.
  assert (HCd : 0 <= C_d) by apply nat_prefix_max_nonneg.
  destruct (lt_dec X X0) as [Hlt | HgeX].
  - assert (Hpref : calpha Qb lnBb Mb (beta_c X) <= C_d)
      by (unfold C_d; apply (nat_prefix_max_ge (fun X => calpha Qb lnBb Mb (beta_c X)) X0 X Hlt)).
    assert (Hterm : 0 <= (/ (Rabs lnB0 * L) + delta) * ln (INR X)).
    { apply Rmult_le_pos; [| exact Hln].
      assert (Hinv : 0 < / (Rabs lnB0 * L)) by (apply Rinv_0_lt_compat; nra).
      lra. }
    lra.
  - assert (HXge : (X0 <= X)%nat) by lia.
    pose proof (Hge X HXge) as Hrho.
    rewrite moving_base_prime_rho_abs in Hrho by (try exact HlnB0; exact HX).
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
    assert (Hmul : L * (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) <= ln (INR X)).
    { apply (Rmult_le_compat_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) in Hrho; [| lra].
      unfold Rdiv in Hrho.
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hrho by lra.
      exact Hrho. }
    assert (Hcal_le : calpha Qb lnBb Mb (beta_c X) <= / (Rabs lnB0 * L) * ln (INR X)).
    { apply (Rmult_le_reg_l (Rabs lnB0 * L)); [nra |].
      replace (Rabs lnB0 * L * (/ (Rabs lnB0 * L) * ln (INR X)))
        with (ln (INR X)) by (field; lra).
      lra. }
    nra.
Qed.

Theorem prime_line_escapes_all_intercepts_iff_sublog_drift :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    (prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c <->
     sublog_base_drift Qb lnBb Mb beta_c).
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  split.
  - intros Hesc delta Hdelta.
    set (L := / (Rabs lnB0 * delta)).
    assert (HL : 0 < L) by (unfold L; apply Rinv_0_lt_compat; nra).
    destruct (Hesc L HL) as [X0 [HX0 Hge]].
    set (C_d := nat_prefix_max (fun X => calpha Qb lnBb Mb (beta_c X)) X0).
    exists C_d; split; [apply nat_prefix_max_nonneg |].
    intros X HX.
    pose proof (ln_INR_nonneg X HX) as Hln.
    assert (HCd : 0 <= C_d) by apply nat_prefix_max_nonneg.
    destruct (lt_dec X X0) as [Hlt | HgeX].
    + assert (Hpref : calpha Qb lnBb Mb (beta_c X) <= C_d)
        by (unfold C_d; apply (nat_prefix_max_ge (fun X => calpha Qb lnBb Mb (beta_c X)) X0 X Hlt)).
      nra.
    + assert (HXge : (X0 <= X)%nat) by lia.
      pose proof (Hge X HXge) as Hrho.
      rewrite moving_base_prime_rho_abs in Hrho by (try exact HlnB0; exact HX).
      pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
      assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
      assert (Hmul : L * (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) <= ln (INR X)).
      { apply (Rmult_le_compat_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) in Hrho; [| lra].
        unfold Rdiv in Hrho.
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hrho by lra.
        exact Hrho. }
      assert (Hcal_le : calpha Qb lnBb Mb (beta_c X) <= delta * ln (INR X)).
      { apply (Rmult_le_reg_l (Rabs lnB0 * L)); [nra |].
        replace (Rabs lnB0 * L * (delta * ln (INR X))) with (ln (INR X)).
        - lra.
        - unfold L. field; lra. }
      lra.
  - intros Hsub L HL.
    set (delta := / (2 * Rabs lnB0 * L)).
    assert (Hdelta : 0 < delta) by (unfold delta; apply Rinv_0_lt_compat; nra).
    destruct (Hsub delta Hdelta) as [C_d [HCd Hcal]].
    set (u := up (exp (C_d / delta))).
    destruct (archimed (exp (C_d / delta))) as [Hu_gt _].
    fold u in Hu_gt.
    assert (Hu_pos_R : 0 < IZR u) by (eapply Rlt_trans; [apply exp_pos | exact Hu_gt]).
    assert (Hu_pos : (0 < u)%Z) by (apply lt_IZR; cbn [IZR]; exact Hu_pos_R).
    set (X0 := Nat.max 2%nat (Z.to_nat u)).
    exists X0; split; [unfold X0; lia |].
    intros X HX.
    assert (HX1 : (1 <= X)%nat) by (unfold X0 in HX; lia).
    assert (HX2 : (2 <= X)%nat) by (unfold X0 in HX; lia).
    assert (Hu_le_X : (Z.to_nat u <= X)%nat) by (unfold X0 in HX; lia).
    assert (Hexp_lt_X : exp (C_d / delta) < INR X).
    { apply Rlt_le_trans with (IZR u); [exact Hu_gt |].
      rewrite <- (Z2Nat.id u) by lia.
      rewrite <- INR_IZR_INZ.
      apply le_INR; exact Hu_le_X. }
    assert (Hcd_lt : C_d / delta < ln (INR X)).
    { rewrite <- (ln_exp (C_d / delta)).
      apply ln_increasing; [apply exp_pos | exact Hexp_lt_X]. }
    assert (HCd_lt_dln : C_d < delta * ln (INR X)).
    { apply (Rmult_lt_compat_l delta) in Hcd_lt; [| exact Hdelta].
      replace (delta * (C_d / delta)) with C_d in Hcd_lt by (field; lra).
      exact Hcd_lt. }
    pose proof (Hcal X HX1) as Hc.
    assert (Hcal_le : calpha Qb lnBb Mb (beta_c X) <= ln (INR X) / (Rabs lnB0 * L)).
    { apply Rle_trans with (2 * delta * ln (INR X)); [lra |].
      right; unfold delta; field; lra. }
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    rewrite moving_base_prime_rho_abs by (try exact HlnB0; exact HX1).
    apply (Rmult_le_reg_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))); [nra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by nra.
    apply (Rmult_le_compat_l (Rabs lnB0 * L)) in Hcal_le; [| nra].
    replace (Rabs lnB0 * L * (ln (INR X) / (Rabs lnB0 * L)))
      with (ln (INR X)) in Hcal_le by (field; lra).
    lra.
Qed.

(** ========================================================================= *)
(** 3. QUASI-ERH VIA FINITE PRIME-LINE INTERCEPT (BASE-INDEPENDENT beta)      *)
(** ========================================================================= *)

Theorem prime_line_intercept_closes_quasi_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D L : R)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> 0 < L ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c ->
    D / (Qr * L) < 1 / 2 ->
    let beta := 1 / 2 + D / (Qr * L) in
    (forall s L0, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L0 -> ~ c_is_zero L0) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D L q phi c_q rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HL [HD Hval] Hgain Hout Hgap beta.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  assert (Hfrac_nn : 0 <= D / (Qr * L)).
  { unfold Rdiv. apply Rmult_le_pos; [exact HD | left; apply Rinv_0_lt_compat; nra]. }
  assert (Hbeta : 1 / 2 <= beta < 1) by (unfold beta; lra).
  assert (Hrate : 0 <= / (Rabs lnB0 * L)) by (left; apply Rinv_0_lt_compat; nra).
  assert (Hslope : (Rabs lnB0 * D / Qr) * / (Rabs lnB0 * L) <= beta - 1 / 2).
  { right. unfold beta. field; lra. }
  apply (moving_base_quasi_erh_closure Qr lnB0 Qb lnBb Mr Mb D (/ (Rabs lnB0 * L)) beta
           q phi c_q rho_c beta_c Hq Hprim HQr HlnB0 HQb Hbeta Hrate Hslope
           (conj HD Hval) Hgain).
  exact (prime_line_outside_intercept_implies_linear_drift lnB0 Qb lnBb Mb L beta_c HlnB0 HL Hout).
Qed.

(** ========================================================================= *)
(** 4. PRIME OSCILLATION BLOW-UP FILTER (P108w) & FULL ERH CLOSURE            *)
(** ========================================================================= *)

Theorem prime_line_escape_filters_prime_oscillation_blowup :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (q : Z) (c_q : R) (rho_c beta_c : nat -> R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c ->
    forall eps : R, 0 < eps ->
      ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q rho_c beta_c
         HQr HlnB0 HQb Hval Hgain Hesc eps Heps Hblow.
  pose proof (proj1 (prime_line_escapes_all_intercepts_iff_sublog_drift
                       lnB0 Qb lnBb Mb beta_c HlnB0) Hesc) as Hsub.
  destruct (moving_base_drift_implies_beta_decay Qr lnB0 Qb lnBb Mr Mb D 0 (1 / 2)
              q c_q rho_c beta_c HQr HlnB0 HQb ltac:(lra) ltac:(lra) ltac:(lra)
              Hval Hgain Hsub eps Heps) as [C0 [HC0 Hbd]].
  destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow C0)
    as [X [HX Hgt]].
  assert (Hle : prime_erh_gain_eps q c_q eps X <= C0).
  { unfold prime_erh_gain_eps.
    pose proof (Hbd X HX) as Hx.
    change (Rabs (prime_rem_q q c_q X) <= C0 * exp ((1 / 2 - 1 + eps) * ln (INR X))) in Hx.
    apply Rle_trans with (C0 * exp ((1 / 2 - 1 + eps) * ln (INR X)) * exp ((1 / 2 - eps) * ln (INR X))).
    - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hx].
    - rewrite Rmult_assoc, <- exp_plus.
      replace ((1 / 2 - 1 + eps) * ln (INR X) + (1 / 2 - eps) * ln (INR X)) with 0 by lra.
      rewrite exp_0, Rmult_1_r; lra. }
  lra.
Qed.

Theorem prime_line_escape_closes_rh_grh_and_hp :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R)
         (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z -> gs <> [] ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c ->
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) -> s <> (1, 0) -> ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s L, 0 < fst s < 1 / 2 -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, 1 / 2 < fst s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, in_critical_strip s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
       c_is_zero L -> fst s = 1 / 2) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q phi c_q rho_c beta_c W_op gs alpha
         Hq Hprim HW Hgs HQr HlnB0 HQb Hval Hgain Hesc.
  apply (prime_eps_blowup_filter_closes_rh_and_grh q phi c_q W_op gs alpha Hq Hprim HW Hgs).
  exact (prime_line_escape_filters_prime_oscillation_blowup
           Qr lnB0 Qb lnBb Mr Mb D q c_q rho_c beta_c HQr HlnB0 HQb Hval Hgain Hesc).
Qed.

Theorem prime_line_escape_closes_full_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c /\
         prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c) ->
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
       forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall.
  apply (sublog_moving_base_closes_full_erh Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [rho_c [beta_c [Hval [Hgain Hesc]]]]].
  exists c_q, rho_c, beta_c.
  refine (conj Hval (conj Hgain _)).
  exact (proj1 (prime_line_escapes_all_intercepts_iff_sublog_drift
                  lnB0 Qb lnBb Mb beta_c HlnB0) Hesc).
Qed.

(** ========================================================================= *)
(** 5. CONVERSE: ~RH FORCES PRIME-LINE INTERCEPT COLLISION & BLOW-UP          *)
(** ========================================================================= *)

Theorem not_rh_forces_prime_line_intercept_collision :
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
      let L_crit := D / (Qr * (theta - 1 / 2)) in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (2 <= X)%nat /\
         Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X) < L_crit) /\
      ~ prime_line_outside_intercept lnB0 Qb lnBb Mb L_crit beta_c /\
      ~ prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c /\
      (exists eps : R, 0 < eps /\
         ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps)).
Proof.
  intro Hnrh.
  destruct (not_rh_forces_linear_base_drift Hnrh) as [theta [Hth Hlin]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HD Hval Hgain L_crit.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  destruct (Hlin q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
              Hq Hprim HQr HlnB0 HQb HD Hval Hgain) as [Hinf Hnsub].
  set (slope := (theta - 1 / 2) * Qr / (Rabs lnB0 * D)).
  assert (HLc_pos : 0 < L_crit) by (unfold L_crit; apply Rdiv_lt_0_compat; nra).
  assert (Hslope_pos : 0 < slope).
  { unfold slope. apply Rdiv_lt_0_compat; nra. }
  assert (Hprod1 : Rabs lnB0 * slope * L_crit = 1).
  { unfold slope, L_crit. field; lra. }
  assert (Hcoll : forall X0 : nat, exists X : nat,
    (X0 <= X)%nat /\ (2 <= X)%nat /\
    Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X) < L_crit).
  { intro X0.
    destruct (Hinf (Nat.max 2%nat X0)) as [X [HX Hlt]].
    assert (HX1 : (1 <= X)%nat) by lia.
    assert (HX2 : (2 <= X)%nat) by lia.
    exists X; repeat split; try lia.
    pose proof (ln_INR_pos X HX2) as Hln.
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
    rewrite moving_base_prime_rho_abs by (try exact HlnB0; exact HX1).
    apply (Rmult_lt_reg_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))); [nra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by nra.
    apply Rle_lt_trans with (L_crit * (Rabs lnB0 * (slope * ln (INR X)))).
    - right; replace (L_crit * (Rabs lnB0 * (slope * ln (INR X))))
               with ((Rabs lnB0 * slope * L_crit) * ln (INR X)) by ring.
      rewrite Hprod1; ring.
    - fold slope in Hlt; nra. }
  split; [exact Hcoll |].
  split.
  - intros [X0 [HX0 Hge]].
    destruct (Hcoll X0) as [X [HX [_ Hlt]]].
    pose proof (Hge X HX); lra.
  - split.
    + intro Hesc. apply Hnsub.
      exact (proj1 (prime_line_escapes_all_intercepts_iff_sublog_drift
                      lnB0 Qb lnBb Mb beta_c HlnB0) Hesc).
    + assert (Hncl : ~ critical_line_eta).
      { intro Hcl. apply Hnrh. exact (proj1 (critical_line_implies_sbp_rh Hcl)). }
      destruct (not_rh_forces_eps_prime_blowup_dual q phi c_q Hq Hprim Hncl)
        as [_ [eps [Heps [Hblow _]]]].
      exists eps; split; [exact Heps | exact Hblow].
Qed.
