(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d4c_HeterodyneAbsorptionBridge.v — Symmetric Two-Unequal-Operand
 *   Heterodyne Absorption Criterion for the Moving-Base Witnesses.
 *
 *  Uses [P85d_HeterodyneDifference.diff_as_sums],
 *  [P85d_HeterodyneDifference.leading_term_in_codes], and the unconditional
 *  prime-cylinder Mertens bound ([P125d4b_PrimeCylinderConstraints]) to
 *  absorb the remaining moving-base conditions into the doubled heterodyne
 *  sum [sum_terms (het_prime_phase q c_q X) (n_sched X)]:
 *    1. Unconditional symmetric two-unequal-operand envelope
 *       [two_unequal_het_diff_absorbs_sum_terms] and prime-cylinder envelope
 *       [prime_cylinder_het_sum_terms_envelope].
 *    2. Heterodyne absorption trajectory [(prime_cyl_mertens_rho,
 *       het_absorbed_beta)] discharging Witness 1 for ALL [X >= 1] and
 *       reducing Witness 2 (past [L_wall = 2 * D / Qr] or for all [L > 0])
 *       to [two_unequal_het_absorbs_beta].
 *    3. Conditional closures [two_unequal_het_absorption_closes_quasi_erh]
 *       and [two_unequal_het_absorption_closes_full_erh].
 *
 *  Scope note: [two_unequal_het_diff_absorbs_sum_terms],
 *  [prime_cylinder_het_sum_terms_envelope], and Witness 1 hold
 *  unconditionally. Quasi-ERH and full ERH remain conditional on the exact
 *  heterodyne gap-doubling absorption criterion [two_unequal_het_absorbs_beta];
 *  this module does NOT prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N26_ComplexPrimitiveLine
                        N15_VonMangoldtLine N15_VonMangoldtLineChebyshev
                        P00F_TwoReadings P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P85d_HeterodyneDifference P85s_HeterodyneSum
                        P85n1_PrimeAbelCancel P85f1_ComplexSeriesCore
                        P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
                        P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures
                        P125d4_PrimeLineInterceptFilter
                        P125d4b_PrimeCylinderConstraints.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SYMMETRIC TWO-UNEQUAL-OPERAND HETERODYNE ABSORPTION (P85d)             *)
(** ========================================================================= *)

Lemma pow2_nat_ge_1 : forall n : nat, 1 <= INR (Nat.pow 2 n).
Proof.
  intro n.
  assert (Hnat : (1 <= Nat.pow 2 n)%nat).
  { induction n as [| k IH]; [cbn [Nat.pow]; lia |].
    cbn [Nat.pow]; lia. }
  replace 1 with (INR 1) by reflexivity.
  apply le_INR; exact Hnat.
Qed.

Lemma het_diff_ordered_absorb :
  forall (a b : R) (n : nat),
    0 < b -> b < a ->
    let psi := ln a - ln b in
    0 < psi /\
    ln (a - b) = ln a + corr_diff psi /\
    ln (a - b) = ln a + ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) - sum_terms psi n /\
    a - b <= a * exp (- sum_terms psi n).
Proof.
  intros a b n Hb Hba psi.
  assert (Ha : 0 < a) by lra.
  assert (Hpsi : 0 < psi) by (unfold psi; pose proof (ln_increasing b a Hb Hba); lra).
  assert (Hdiff_eq : a - b = a * (1 - exp (- psi))).
  { unfold psi.
    replace (- (ln a - ln b)) with (ln b + - ln a) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
    field; lra. }
  assert (Hcd : ln (a - b) = ln a + corr_diff psi).
  { unfold corr_diff.
    rewrite Hdiff_eq, ln_mult; [reflexivity | exact Ha |].
    assert (He : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
    lra. }
  assert (Hds : ln (a - b) = ln a + ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) - sum_terms psi n).
  { rewrite Hcd, (diff_as_sums psi n Hpsi); ring. }
  assert (Hle : a - b <= a * exp (- sum_terms psi n)).
  { pose proof (pow2_nat_ge_1 n) as Hp2.
    assert (Harg_pos : 0 < INR (Nat.pow 2 n) * psi) by nra.
    assert (He_pos : 0 < exp (- (INR (Nat.pow 2 n) * psi))) by apply exp_pos.
    assert (He_lt1 : exp (- (INR (Nat.pow 2 n) * psi)) < 1)
      by (rewrite <- exp_0; apply exp_increasing; lra).
    assert (Hln_neg : ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) < 0)
      by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- (exp_ln (a - b)) by lra.
    replace (a * exp (- sum_terms psi n)) with (exp (ln a + - sum_terms psi n))
      by (rewrite exp_plus, exp_ln by exact Ha; reflexivity).
    left; apply exp_increasing; lra. }
  repeat split; assumption.
Qed.

Theorem two_unequal_het_diff_absorbs_sum_terms :
  forall (x y : R) (n : nat),
    0 < x -> 0 < y -> x <> y ->
    let psi := Rabs (ln x - ln y) in
    0 < psi /\
    ln (Rabs (x - y)) = ln (Rmax x y) + corr_diff psi /\
    ln (Rabs (x - y)) = ln (Rmax x y) + ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) - sum_terms psi n /\
    Rabs (x - y) <= Rmax x y * exp (- sum_terms psi n) /\
    (forall (L_bits : nat) (lB : R),
       0 < lB -> lB <= 2 ^ L_bits ->
       psi_abs L_bits lB <= INR (Nat.pow 2 n) * psi ->
       2 ^ L_bits * Rabs (ln (1 - exp (- (INR (Nat.pow 2 n) * psi)))) / lB <= 1).
Proof.
  intros x y n Hx Hy Hneq psi.
  destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
  - assert (Hmax : Rmax x y = y) by (apply Rmax_right; lra).
    assert (Habs_d : Rabs (x - y) = y - x) by (rewrite Rabs_left by lra; ring).
    assert (Hpsi_eq : psi = ln y - ln x).
    { unfold psi. pose proof (ln_increasing x y Hx Hlt). rewrite Rabs_left by lra; ring. }
    destruct (het_diff_ordered_absorb y x n Hx Hlt) as [Hp [Hcd [Hds Hbd]]].
    rewrite Hmax, Habs_d, Hpsi_eq.
    repeat split; try assumption.
    intros L_bits lB HlB Hpow Hpa.
    exact (leading_term_in_codes L_bits lB (ln y - ln x) n HlB Hpow Hp Hpa).
  - exfalso; exact (Hneq Heq).
  - assert (Hmax : Rmax x y = x) by (apply Rmax_left; lra).
    assert (Habs_d : Rabs (x - y) = x - y) by (apply Rabs_pos_eq; lra).
    assert (Hpsi_eq : psi = ln x - ln y).
    { unfold psi. pose proof (ln_increasing y x Hy Hgt). apply Rabs_pos_eq; lra. }
    destruct (het_diff_ordered_absorb x y n Hy Hgt) as [Hp [Hcd [Hds Hbd]]].
    rewrite Hmax, Habs_d, Hpsi_eq.
    repeat split; try assumption.
    intros L_bits lB HlB Hpow Hpa.
    exact (leading_term_in_codes L_bits lB (ln x - ln y) n HlB Hpow Hp Hpa).
Qed.

Definition het_prime_phase (q : Z) (c_q : R) (X : nat) : R :=
  Rabs (ln (prime_prog_sum 1%Z (Z.to_nat q) X) -
        ln (ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q)).

Lemma prime_cylinder_max_xy_bound :
  forall (lnB : R) (q : Z) (c_q : R) (X : nat),
    lnB <> 0 -> (1 < q)%Z -> (1 <= X)%nat ->
    Rmax (prime_prog_sum 1%Z (Z.to_nat q) X)
         (ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q) <=
      2 * bvcyl_inv_rho (pp_cyl lnB X) + 4 * ln 2 + Rabs c_q.
Proof.
  intros lnB q c_q X HlnB Hq HX.
  rewrite pp_inv_rho_eq_ln by exact HlnB.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HlnX : 0 <= ln (INR X)) by (apply ln_INR_nonneg; exact HX).
  pose proof (Rabs_pos c_q) as Hcq_nn.
  apply Rmax_lub.
  - pose proof (prime_prog_sum_le_two_mertens 1%Z (Z.to_nat q) X HX) as H1.
    pose proof (proj2 (mertens_first_theorem X HX)) as H2.
    lra.
  - assert (Hphi1 : 1 <= INR (phi_totient (Z.to_nat q))).
    { replace 1 with (INR 1) by reflexivity.
      apply le_INR. apply phi_totient_ge_1. lia. }
    assert (Hinv : / INR (phi_totient (Z.to_nat q)) <= 1).
    { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
    assert (Hdiv : ln (INR X) / INR (phi_totient (Z.to_nat q)) <= ln (INR X)).
    { unfold Rdiv; nra. }
    pose proof (Rle_abs c_q) as Hcle.
    lra.
Qed.

Theorem prime_cylinder_het_sum_terms_envelope :
  forall (lnB : R) (q : Z) (c_q : R) (X n : nat),
    lnB <> 0 -> (1 < q)%Z -> (1 <= X)%nat ->
    let x := prime_prog_sum 1%Z (Z.to_nat q) X in
    let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
    (x = y -> Rabs (prime_rem_q q c_q X) = 0) /\
    (0 < x -> 0 < y -> x <> y ->
       Rabs (prime_rem_q q c_q X) <=
         (2 * bvcyl_inv_rho (pp_cyl lnB X) + 4 * ln 2 + Rabs c_q) *
         exp (- sum_terms (het_prime_phase q c_q X) n)).
Proof.
  intros lnB q c_q X n HlnB Hq HX x y.
  assert (Hrem_eq : prime_rem_q q c_q X = x - y).
  { unfold prime_rem_q, prime_remainder, x, y; ring. }
  split.
  - intro Heq. rewrite Hrem_eq, Heq, Rminus_diag, Rabs_R0; reflexivity.
  - intros Hx Hy Hneq.
    rewrite Hrem_eq.
    destruct (two_unequal_het_diff_absorbs_sum_terms x y n Hx Hy Hneq)
      as [_ [_ [_ [Hbd _]]]].
    eapply Rle_trans; [exact Hbd |].
    apply Rmult_le_compat_r; [left; apply exp_pos |].
    exact (prime_cylinder_max_xy_bound lnB q c_q X HlnB Hq HX).
Qed.

(** ========================================================================= *)
(** 2. HETERODYNE ABSORPTION TRAJECTORY & BOTH MOVING-BASE WITNESSES          *)
(** ========================================================================= *)

Definition het_eff_sum_terms (q : Z) (c_q : R) (X_pos : nat) (n_sched : nat -> nat) (X : nat) : R :=
  if lt_dec X X_pos then 0 else sum_terms (het_prime_phase q c_q X) (n_sched X).

Definition het_absorbed_alpha (Qr lnB0 D c_q : R) (q : Z) (X_pos : nat) (n_sched : nat -> nat) (X : nat) : R :=
  (Qr / (Rabs lnB0 * D)) *
    (Rmax 0 ((1 / 2) * bvcyl_inv_rho (pp_cyl lnB0 X) - het_eff_sum_terms q c_q X_pos n_sched X) +
     ln (2 * bvcyl_inv_rho (pp_cyl lnB0 X) + 4 * ln 2 + Rabs c_q + 1)) + 1.

Definition het_absorbed_beta (Qr lnB0 Qb lnBb Mb D c_q : R) (q : Z) (X_pos : nat) (n_sched : nat -> nat) (X : nat) : R :=
  Mb + (Qb / lnBb) * ln (het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X).

Definition two_unequal_het_absorbs_beta (q : Z) (c_q beta : R) (X_pos : nat) (n_sched : nat -> nat) : Prop :=
  (1 <= X_pos)%nat /\
  (forall X : nat, (X_pos <= X)%nat ->
     let x := prime_prog_sum 1%Z (Z.to_nat q) X in
     let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
     x = y \/ (0 < x /\ 0 < y /\ x <> y)) /\
  (forall eps : R, 0 < eps ->
     exists C_a : R, 0 <= C_a /\
       forall X : nat, (X_pos <= X)%nat ->
         (1 - beta - eps) * ln (INR X) - C_a <=
           sum_terms (het_prime_phase q c_q X) (n_sched X)).

Theorem het_absorption_discharges_moving_base_witnesses_beta :
  forall (Qr lnB0 Qb lnBb Mr Mb D beta : R)
         (q : Z) (c_q : R) (X_pos : nat) (n_sched : nat -> nat),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    1 / 2 <= beta < 1 ->
    two_unequal_het_absorbs_beta q c_q beta X_pos n_sched ->
    let rho_h  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_h := het_absorbed_beta Qr lnB0 Qb lnBb Mb D c_q q X_pos n_sched in
    value_dial_bounded Mr D rho_h /\
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_h beta_h /\
    linear_base_drift_le Qb lnBb Mb (Qr * (beta - 1 / 2) / (Rabs lnB0 * D)) beta_h /\
    (1 / 2 < beta ->
       forall L : R, 0 < L < D / (Qr * (beta - 1 / 2)) ->
         prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_h) /\
    (beta = 1 / 2 ->
       sublog_base_drift Qb lnBb Mb beta_h /\
       prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_h).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D beta q c_q X_pos n_sched
         HQr HlnB0 HQb HlnBb HD Hq Hbeta [HXpos [Hsplit Habs_beta]] rho_h beta_h.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (C := 4 * ln 2 + Rabs c_q + 1).
  assert (HC_ge1 : 1 <= C) by (unfold C; pose proof (Rabs_pos c_q); lra).
  set (Kinv := Qr / (Rabs lnB0 * D)).
  assert (HKinv_pos : 0 < Kinv) by (unfold Kinv; apply Rdiv_lt_0_compat; nra).
  assert (Ha_ge1 : forall X : nat, (1 <= X)%nat ->
    1 <= het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X).
  { intros X HX.
    unfold het_absorbed_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    assert (Hrm_nn : 0 <= Rmax 0 ((1 / 2) * ln (INR X) - het_eff_sum_terms q c_q X_pos n_sched X))
      by apply Rmax_l.
    assert (Harg_ge1 : 1 <= 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    assert (Hln_arg_nn : 0 <= ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)).
    { rewrite <- ln_1.
      destruct Harg_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    fold Kinv. nra. }
  assert (Hcalpha_eq : forall X : nat, (1 <= X)%nat ->
    calpha Qb lnBb Mb (beta_h X) = het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X).
  { intros X HX.
    unfold calpha, geo, beta_h, het_absorbed_beta.
    replace (lnBb * (Mb + Qb / lnBb * ln (het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X) - Mb) / Qb)
      with (ln (het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X)) by (field; lra).
    apply exp_ln. pose proof (Ha_ge1 X HX); lra. }
  assert (Horient : forall X : nat, lnB0 * (rho_h X - Mr) = Rabs lnB0 * D).
  { intro X. unfold rho_h, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle].
    - rewrite (Rabs_pos_eq lnB0 ltac:(lra)). ring.
    - rewrite (Rabs_left1 lnB0 Hle). ring. }
  assert (Hval : value_dial_bounded Mr D rho_h).
  { split; [lra |]. intros X _. unfold rho_h, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0) as [_ | _].
    - replace (Mr + D - Mr) with D by ring. rewrite Rabs_pos_eq by lra. lra.
    - replace (Mr - D - Mr) with (- D) by ring. rewrite Rabs_Ropp, Rabs_pos_eq by lra. lra. }
  assert (Hgain : prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_h beta_h).
  { intros X HX.
    unfold sbp_moving_base_mag, geo.
    rewrite Hcalpha_eq by exact HX.
    replace (lnB0 * het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X * (rho_h X - Mr) / Qr)
      with (het_absorbed_alpha Qr lnB0 D c_q q X_pos n_sched X * (lnB0 * (rho_h X - Mr)) / Qr)
      by (unfold Rdiv; ring).
    rewrite Horient.
    unfold het_absorbed_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    assert (Harg_pos : 0 < 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    set (Rterm := Rmax 0 ((1 / 2) * ln (INR X) - het_eff_sum_terms q c_q X_pos n_sched X)).
    replace (((Qr / (Rabs lnB0 * D)) *
              (Rterm + ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)) + 1) *
             (Rabs lnB0 * D) / Qr)
      with (ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1) + Rterm + Rabs lnB0 * D / Qr)
      by (field; lra).
    assert (Hadd_pos : 0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
    destruct (lt_dec X X_pos) as [Hlt | HgeX].
    - pose proof (prime_cylinder_mertens_remainder_bound lnB0 q c_q X HlnB0 Hq HX) as Hrem.
      rewrite pp_inv_rho_eq_ln in Hrem by exact HlnB0.
      assert (HRterm : Rterm = (1 / 2) * ln (INR X)).
      { unfold Rterm, het_eff_sum_terms.
        destruct (lt_dec X X_pos); [| contradiction].
        replace ((1 / 2) * ln (INR X) - 0) with ((1 / 2) * ln (INR X)) by ring.
        apply Rmax_right; lra. }
      rewrite HRterm.
      apply Rle_trans with ((2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1) * exp ((1 / 2) * ln (INR X))).
      + apply Rmult_le_compat_r; [left; apply exp_pos | lra].
      + rewrite <- (exp_ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)) at 1 by exact Harg_pos.
        rewrite <- exp_plus.
        left; apply exp_increasing; lra.
    - assert (HXge : (X_pos <= X)%nat) by lia.
      pose proof (Hsplit X HXge) as Hs.
      pose proof (prime_cylinder_het_sum_terms_envelope lnB0 q c_q X (n_sched X) HlnB0 Hq HX) as [Heq0 Henv].
      rewrite pp_inv_rho_eq_ln in Henv by exact HlnB0.
      destruct Hs as [Hxy | [Hx_pos [Hy_pos Hneq]]].
      + rewrite (Heq0 Hxy), Rmult_0_l; left; apply exp_pos.
      + assert (HRterm_ge : (1 / 2) * ln (INR X) - sum_terms (het_prime_phase q c_q X) (n_sched X) <= Rterm).
        { unfold Rterm, het_eff_sum_terms.
          destruct (lt_dec X X_pos); [lia | apply Rmax_r]. }
        apply Rle_trans with
          ((2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1) *
           exp (- sum_terms (het_prime_phase q c_q X) (n_sched X)) *
           exp ((1 / 2) * ln (INR X))).
        * apply Rmult_le_compat_r; [left; apply exp_pos |].
          eapply Rle_trans; [exact (Henv Hx_pos Hy_pos Hneq) |].
          apply Rmult_le_compat_r; [left; apply exp_pos | lra].
        * rewrite Rmult_assoc, <- exp_plus.
          rewrite <- (exp_ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)) at 1 by exact Harg_pos.
          rewrite <- exp_plus.
          left; apply exp_increasing; lra. }
  set (rate := Qr * (beta - 1 / 2) / (Rabs lnB0 * D)).
  assert (Hrate_nn : 0 <= rate).
  { unfold rate, Rdiv. apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; nra]. }
  assert (Hdrift : linear_base_drift_le Qb lnBb Mb rate beta_h).
  { intros delta Hdelta.
    set (eps := (Rabs lnB0 * D / Qr) * (delta / 2)).
    assert (Heps : 0 < eps)
      by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | lra]).
    destruct (Habs_beta eps Heps) as [C_a [HC_a Hst]].
    assert (Hfac_ge1 : 1 <= 2 / eps + C).
    { assert (H2e : 0 < 2 / eps) by (apply Rdiv_lt_0_compat; lra). lra. }
    assert (Hln_fac_nn : 0 <= ln (2 / eps + C)).
    { rewrite <- ln_1.
      destruct Hfac_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    set (C_tail := Kinv * (C_a + ln (2 / eps + C)) + 1).
    assert (HC_tail_nn : 0 <= C_tail) by (unfold C_tail; nra).
    set (C_pref := nat_prefix_max (fun X => calpha Qb lnBb Mb (beta_h X)) X_pos).
    set (C_d := Rmax C_pref C_tail).
    exists C_d; split; [eapply Rle_trans; [exact HC_tail_nn | unfold C_d; apply Rmax_r] |].
    intros X HX.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    destruct (lt_dec X X_pos) as [Hlt | HgeX].
    - assert (Hp_le : calpha Qb lnBb Mb (beta_h X) <= C_pref)
        by (unfold C_pref; apply (nat_prefix_max_ge (fun X => calpha Qb lnBb Mb (beta_h X)) X_pos X Hlt)).
      assert (HCp_le : C_pref <= C_d) by (unfold C_d; apply Rmax_l).
      assert (Hterm_nn : 0 <= (rate + delta) * ln (INR X)) by (apply Rmult_le_pos; lra).
      lra.
    - assert (HXge : (X_pos <= X)%nat) by lia.
      rewrite Hcalpha_eq by exact HX.
      unfold het_absorbed_alpha, het_eff_sum_terms.
      destruct (lt_dec X X_pos); [lia |].
      rewrite pp_inv_rho_eq_ln by exact HlnB0.
      pose proof (Hst X HXge) as Hs.
      assert (Hrm_le : Rmax 0 ((1 / 2) * ln (INR X) - sum_terms (het_prime_phase q c_q X) (n_sched X)) <=
                       (beta - 1 / 2 + eps) * ln (INR X) + C_a).
      { apply Rmax_lub; [nra | lra]. }
      pose proof (ln_affine_sublinear C eps (ln (INR X)) HC_ge1 Heps HlnX) as Hla.
      replace (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
        with (2 * ln (INR X) + C) by (unfold C; ring).
      fold Kinv.
      assert (Hstep : Kinv * (Rmax 0 ((1 / 2) * ln (INR X) - sum_terms (het_prime_phase q c_q X) (n_sched X)) +
                              ln (2 * ln (INR X) + C)) + 1 <=
                      Kinv * ((beta - 1 / 2 + 2 * eps) * ln (INR X) + (C_a + ln (2 / eps + C))) + 1)
        by nra.
      eapply Rle_trans; [exact Hstep |].
      replace (Kinv * ((beta - 1 / 2 + 2 * eps) * ln (INR X) + (C_a + ln (2 / eps + C))) + 1)
        with ((rate + delta) * ln (INR X) + C_tail)
        by (unfold C_tail, Kinv, rate, eps; field; lra).
      assert (HCt_le : C_tail <= C_d) by (unfold C_d; apply Rmax_r).
      lra. }
  split; [exact Hval | split; [exact Hgain | split; [exact Hdrift | split]]].
  - intros Hb_gt L [HL_pos HL_lt].
    apply (linear_drift_below_rate_implies_prime_line_outside_intercept
             lnB0 Qb lnBb Mb rate L beta_h HlnB0 Hrate_nn HL_pos).
    + assert (Hmul_pos : 0 < Rabs lnB0 * D * L)
        by (repeat apply Rmult_lt_0_compat; lra).
      apply (Rmult_lt_reg_l (Rabs lnB0 * D * L)); [exact Hmul_pos |].
      replace (Rabs lnB0 * D * L * rate) with (Qr * (beta - 1 / 2) * L)
        by (unfold rate; field; lra).
      replace (Rabs lnB0 * D * L * / (Rabs lnB0 * L)) with D by (field; lra).
      apply (Rmult_lt_compat_l (Qr * (beta - 1 / 2))) in HL_lt; [| nra].
      replace (Qr * (beta - 1 / 2) * (D / (Qr * (beta - 1 / 2)))) with D in HL_lt
        by (field; lra).
      exact HL_lt.
    + exact Hdrift.
  - intros Hbeq.
    assert (Hsub : sublog_base_drift Qb lnBb Mb beta_h).
    { unfold sublog_base_drift.
      replace 0 with rate by (unfold rate; rewrite Hbeq; field; lra).
      exact Hdrift. }
    split; [exact Hsub |].
    exact (proj2 (prime_line_escapes_all_intercepts_iff_sublog_drift
                    lnB0 Qb lnBb Mb beta_h HlnB0) Hsub).
Qed.

(** ========================================================================= *)
(** 3. QUASI-ERH & FULL ERH CLOSURES VIA TWO-UNEQUAL HETERODYNE ABSORPTION    *)
(** ========================================================================= *)

Theorem two_unequal_het_absorption_closes_quasi_erh :
  forall (q : Z) (phi : Z -> R) (c_q beta : R) (X_pos : nat) (n_sched : nat -> nat),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    two_unequal_het_absorbs_beta q c_q beta X_pos n_sched ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros q phi c_q beta X_pos n_sched Hq Hprim Hbeta Habs.
  destruct (het_absorption_discharges_moving_base_witnesses_beta
              1 1 1 1 0 0 1 beta q c_q X_pos n_sched
              ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Hq Hbeta Habs)
    as [Hval [Hgain [Hdrift _]]].
  apply (moving_base_quasi_erh_closure 1 1 1 1 0 0 1
           (1 * (beta - 1 / 2) / (Rabs 1 * 1)) beta q phi c_q
           (prime_cyl_mertens_rho 1 0 1)
           (het_absorbed_beta 1 1 1 1 0 1 c_q q X_pos n_sched)
           Hq Hprim ltac:(lra) ltac:(lra) ltac:(lra) Hbeta).
  - rewrite Rabs_pos_eq by lra; lra.
  - rewrite Rabs_pos_eq by lra; lra.
  - exact Hval.
  - exact Hgain.
  - exact Hdrift.
Qed.

Theorem two_unequal_het_absorption_closes_full_erh :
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
     forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intro Hall.
  apply (prime_line_escape_closes_full_erh 1 1 1 1 0 0 1 ltac:(lra) ltac:(lra) ltac:(lra)).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [X_pos [n_sched Habs]]].
  destruct (het_absorption_discharges_moving_base_witnesses_beta
              1 1 1 1 0 0 1 (1 / 2) q c_q X_pos n_sched
              ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Hq ltac:(lra) Habs)
    as [Hval [Hgain [_ [_ Hfull]]]].
  destruct (Hfull eq_refl) as [_ Hesc].
  exists c_q,
         (prime_cyl_mertens_rho 1 0 1),
         (het_absorbed_beta 1 1 1 1 0 1 c_q q X_pos n_sched).
  exact (conj Hval (conj Hgain Hesc)).
Qed.
