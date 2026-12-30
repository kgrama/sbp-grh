(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09P_SBP8Polar8SNR.v — Standalone SBP8 & Rebaseable Polar8 Relative-Error
 *  and SQNR Theorems (No Block Encoding).
 *
 *  Directly builds on:
 *    - [P09J_SuperblockScale]  ([cfg_sbp8], [cfg_polar8], [uop_msb], [uop_one],
 *                               [uop_phase_mod], [uop_r_mid])
 *    - [P09N_SBP8TrainFinite]  ([SBP8_MSB_Z], [SBP8_TOP_Z], [is_finite_sbp8])
 *
 *  Key properties (standalone 8-bit words, ZERO per-block max scale):
 *    1. Exact SBP log-step worst-case relative error:
 *         |delta| <= eps / 2  ->  |exp delta - 1| <= exp (eps / 2) - 1.
 *    2. Standalone SBP8 finite span directly from [cfg_sbp8] and [SBP8_TOP_Z]:
 *         positive finite window [128, 253] = 126 levels, span = 125 steps
 *         (exp (125 * eps) dynamic range, zero block header).
 *    3. Exact Polar complex relative squared error identity (no approximation):
 *         |exp(dr + i*(th+dt)) - exp(i*th)|^2 = (exp dr - 1)^2 + 4*exp dr*sin^2(dt/2),
 *       and worst-case upper bound for |dr| <= eps_r/2, |dt| <= dth/2.
 *    4. Linear-scale SQNR formulas (12 / eps^2 for SBP, 12 / (eps_r^2 + dth^2)
 *       for Polar), with exact rebase scaling:
 *         - SBP8 radial rebase (eps |-> alpha * eps): SNR scales by 1 / alpha^2.
 *         - Polar8 radial rebase (eps_r |-> alpha * eps_r) with fixed 16-angle
 *           phase step dth = 2*PI / 16 = PI / 8: strictly monotone in alpha,
 *           strictly bounded by the phase ceiling 12 / dth^2 = 768 / PI^2.
 *         - Polar8 full (radial + angular) rebase (alpha, beta):
 *             SNR(alpha*eps_r, beta*dth) = 12 / (alpha^2*eps_r^2 + beta^2*dth^2),
 *           which lifts the phase ceiling when beta < 1.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Ranalysis1 MVT.
From SBP Require Import P09J_SuperblockScale P09N_SBP8TrainFinite.

Open Scope R_scope.

(* ========================================================================= *)
(* 1. Exact Worst-Case Multiplicative / Relative Error for Log Step eps      *)
(* ========================================================================= *)

Lemma Rabs_le_inv_local : forall x y : R,
  Rabs x <= y -> - y <= x <= y.
Proof.
  intros x y H. unfold Rabs in H. destruct (Rcase_abs x); lra.
Qed.

Lemma exp_sub_1_le_half_step : forall eps delta : R,
  0 < eps ->
  Rabs delta <= eps / 2 ->
  Rabs (exp delta - 1) <= exp (eps / 2) - 1.
Proof.
  intros eps delta Heps Hdel.
  assert (Hbd : - (eps / 2) <= delta <= eps / 2) by (apply Rabs_le_inv_local; exact Hdel).
  assert (Hexp_pos : 0 < exp (eps / 2)) by apply exp_pos.
  assert (Hhi : exp delta - 1 <= exp (eps / 2) - 1).
  { destruct (proj2 Hbd) as [Hlt | ->];
      [pose proof (exp_increasing delta (eps / 2) Hlt); lra | lra]. }
  assert (Hlo : 1 - exp delta <= exp (eps / 2) - 1).
  { assert (Hge : exp (- (eps / 2)) <= exp delta).
    { destruct (proj1 Hbd) as [Hlt | <-];
        [left; apply exp_increasing; exact Hlt | lra]. }
    assert (Hsym : 1 - exp (- (eps / 2)) <= exp (eps / 2) - 1).
    { rewrite exp_Ropp.
      apply (Rmult_le_reg_r (exp (eps / 2))); [exact Hexp_pos |].
      replace ((1 - / exp (eps / 2)) * exp (eps / 2))
        with (exp (eps / 2) - 1) by (field; lra).
      pose proof (Rle_0_sqr (exp (eps / 2) - 1)) as Hsq. unfold Rsqr in Hsq.
      lra. }
    lra. }
  apply Rabs_le; lra.
Qed.

(** Rebased log step: replacing base B with B^alpha multiplies eps = ln B / Q by alpha. *)
Definition rebase_step (alpha eps : R) : R := alpha * eps.

Lemma rebase_step_pos : forall alpha eps : R,
  0 < alpha -> 0 < eps -> 0 < rebase_step alpha eps.
Proof.
  intros alpha eps Ha He. unfold rebase_step; nra.
Qed.

(** Exact relative-error bound under base rebase (no block scale). *)
Theorem sbp_rebase_relative_error_bound : forall alpha eps delta : R,
  0 < alpha -> 0 < eps ->
  Rabs delta <= rebase_step alpha eps / 2 ->
  Rabs (exp delta - 1) <= exp (alpha * eps / 2) - 1.
Proof.
  intros alpha eps delta Ha He Hdel.
  unfold rebase_step in Hdel.
  exact (exp_sub_1_le_half_step (alpha * eps) delta (ltac:(nra)) Hdel).
Qed.

(* ========================================================================= *)
(* 2. Standalone SBP8 Finite Window & Dynamic Range (From P07J + P07N)       *)
(* ========================================================================= *)

Definition sbp8_pos_levels : Z := (SBP8_TOP_Z - uop_msb cfg_sbp8 + 1)%Z.
Definition sbp8_pos_span   : Z := (SBP8_TOP_Z - uop_msb cfg_sbp8)%Z.

Theorem sbp8_standalone_geometry :
  uop_msb cfg_sbp8 = 128%Z /\
  uop_one cfg_sbp8 = 192%Z /\
  sbp8_pos_levels = 126%Z /\
  sbp8_pos_span = 125%Z /\
  uop_phase_mod cfg_polar8 = 16%Z /\
  uop_r_mid cfg_polar8 = 8%Z.
Proof.
  unfold sbp8_pos_levels, sbp8_pos_span, cfg_sbp8, cfg_polar8, SBP8_TOP_Z.
  simpl. repeat split; reflexivity.
Qed.

(** Dynamic range ratio between largest and smallest finite positive SBP8 word
    (253 vs 128) is identically exp(125 * eps), with zero block header. *)
Theorem sbp8_dynamic_range_exact : forall eps : R,
  let d_min := IZR (uop_msb cfg_sbp8 - uop_one cfg_sbp8) in
  let d_max := IZR (SBP8_TOP_Z - uop_one cfg_sbp8) in
  exp (d_max * eps) / exp (d_min * eps) = exp (125 * eps).
Proof.
  intros eps d_min d_max.
  unfold d_min, d_max, cfg_sbp8, SBP8_TOP_Z; cbn [uop_msb uop_one].
  unfold Rdiv. rewrite <- exp_Ropp, <- exp_plus.
  f_equal. change (128 - 192)%Z with (-64)%Z. change (253 - 192)%Z with 61%Z.
  rewrite !IZR_NEG || idtac. simpl. lra.
Qed.

(** Rebased SBP8 dynamic range ratio: exp(125 * alpha * eps). *)
Theorem sbp8_rebased_dynamic_range_exact : forall alpha eps : R,
  let d_min := IZR (uop_msb cfg_sbp8 - uop_one cfg_sbp8) in
  let d_max := IZR (SBP8_TOP_Z - uop_one cfg_sbp8) in
  exp (d_max * rebase_step alpha eps) / exp (d_min * rebase_step alpha eps) =
    exp (125 * alpha * eps).
Proof.
  intros alpha eps d_min d_max.
  unfold d_min, d_max, rebase_step.
  rewrite (sbp8_dynamic_range_exact (alpha * eps)).
  f_equal. ring.
Qed.

(* ========================================================================= *)
(* 3. Exact Polar Complex Relative Squared Error Identity & Upper Bound      *)
(* ========================================================================= *)

Definition c_rel_err2 (dr dt : R) : R :=
  (exp dr * cos dt - 1) * (exp dr * cos dt - 1) +
  (exp dr * sin dt) * (exp dr * sin dt).

(** Exact polar squared relative error (rotation-invariant in base angle theta):
      |exp(dr + i*dt) - 1|^2 = (exp dr - 1)^2 + 4 * exp dr * sin^2(dt / 2). *)
Theorem polar_rel_err2_exact : forall dr dt : R,
  c_rel_err2 dr dt =
    (exp dr - 1) * (exp dr - 1) + 4 * exp dr * (sin (dt / 2) * sin (dt / 2)).
Proof.
  intros dr dt. unfold c_rel_err2.
  assert (Hsc : cos dt * cos dt + sin dt * sin dt = 1)
    by (rewrite Rplus_comm; exact (sin2_cos2 dt)).
  assert (Hcos_half : cos dt = 1 - 2 * (sin (dt / 2) * sin (dt / 2))).
  { replace dt with (dt / 2 + dt / 2) at 1 by field.
    rewrite cos_plus.
    pose proof (sin2_cos2 (dt / 2)) as H2.
    unfold Rsqr in H2. lra. }
  transitivity (exp dr * exp dr * (cos dt * cos dt + sin dt * sin dt) - 2 * exp dr * cos dt + 1);
    [ring |].
  rewrite Hsc, Hcos_half. ring.
Qed.

Lemma sin_half_abs_le : forall x : R,
  Rabs (sin x) <= Rabs x.
Proof.
  intros x.
  destruct (Rtotal_order x 0) as [Hlt | [-> | Hgt]].
  - destruct (MVT_cor2 sin cos x 0 Hlt (fun c _ => derivable_pt_lim_sin c)) as [c [Hd _]].
    rewrite sin_0 in Hd.
    replace (sin x) with (- cos c * (0 - x)) by lra.
    rewrite Rabs_mult, Rabs_Ropp.
    pose proof (COS_bound c).
    assert (Hc : Rabs (cos c) <= 1) by (apply Rabs_le; lra).
    replace (Rabs (0 - x)) with (Rabs x) by (rewrite Rabs_minus_sym; f_equal; ring).
    pose proof (Rabs_pos x); nra.
  - rewrite sin_0, Rabs_R0; lra.
  - destruct (MVT_cor2 sin cos 0 x Hgt (fun c _ => derivable_pt_lim_sin c)) as [c [Hd _]].
    rewrite sin_0 in Hd.
    replace (sin x) with (cos c * x) by lra.
    rewrite Rabs_mult.
    pose proof (COS_bound c).
    assert (Hc : Rabs (cos c) <= 1) by (apply Rabs_le; lra).
    pose proof (Rabs_pos x); nra.
Qed.

(** Exact worst-case polar relative squared error bound for |dr| <= eps_r / 2,
    |dt| <= dth / 2 (valid for ANY rebase factor alpha > 0 and phase step dth > 0). *)
Theorem polar_rel_err2_bound : forall eps_r dth dr dt : R,
  0 < eps_r -> 0 < dth ->
  Rabs dr <= eps_r / 2 ->
  Rabs dt <= dth / 2 ->
  c_rel_err2 dr dt <=
    (exp (eps_r / 2) - 1) * (exp (eps_r / 2) - 1) +
    exp (eps_r / 2) * (dth * dth / 4).
Proof.
  intros eps_r dth dr dt Hr Hd Hdr Hdt.
  rewrite polar_rel_err2_exact.
  pose proof (exp_sub_1_le_half_step eps_r dr Hr Hdr) as Hrad.
  assert (Hrad_sq : (exp dr - 1) * (exp dr - 1) <= (exp (eps_r / 2) - 1) * (exp (eps_r / 2) - 1)).
  { assert (H1 : 0 <= exp (eps_r / 2) - 1) by (pose proof (exp_increasing 0 (eps_r / 2) ltac:(lra)); rewrite exp_0 in *; lra).
    assert (H2 : Rabs (exp dr - 1) * Rabs (exp dr - 1) <= (exp (eps_r / 2) - 1) * (exp (eps_r / 2) - 1))
      by (apply Rmult_le_compat; try apply Rabs_pos; exact Hrad).
    pose proof (Rle_0_sqr (exp dr - 1)) as Hsq0. unfold Rsqr in Hsq0.
    rewrite <- Rabs_mult, Rabs_pos_eq in H2 by lra. exact H2. }
  assert (Hexp_dr : exp dr <= exp (eps_r / 2)).
  { pose proof (proj2 (Rabs_le_inv_local _ _ Hdr)) as Hhi.
    destruct Hhi as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | lra]. }
  assert (Hsin_sq : 4 * (sin (dt / 2) * sin (dt / 2)) <= dth * dth / 4).
  { pose proof (sin_half_abs_le (dt / 2)) as Hs.
    assert (Hdt2 : Rabs (dt / 2) <= dth / 4).
    { unfold Rdiv. rewrite Rabs_mult, Rabs_pos_eq with (x := / 2) by lra. lra. }
    assert (Hs2 : Rabs (sin (dt / 2)) <= dth / 4) by lra.
    assert (Hsq : Rabs (sin (dt / 2)) * Rabs (sin (dt / 2)) <= (dth / 4) * (dth / 4))
      by (apply Rmult_le_compat; try apply Rabs_pos; exact Hs2).
    rewrite <- Rabs_mult, Rabs_pos_eq in Hsq by nra.
    lra. }
  assert (Hang : 4 * exp dr * (sin (dt / 2) * sin (dt / 2)) <= exp (eps_r / 2) * (dth * dth / 4)).
  { replace (4 * exp dr * (sin (dt / 2) * sin (dt / 2)))
      with (exp dr * (4 * (sin (dt / 2) * sin (dt / 2)))) by ring.
    apply Rmult_le_compat; [left; apply exp_pos | nra | exact Hexp_dr | exact Hsin_sq]. }
  lra.
Qed.

(* ========================================================================= *)
(* 4. Linear-Scale SQNR Formulas & Polar Rebase Laws                         *)
(* ========================================================================= *)

(** Uniform-offset SQNR (linear ratio):
      - SBP standalone log word:   SNR(eps) = 12 / eps^2
      - Polar standalone complex:  SNR(eps_r, dth) = 12 / (eps_r^2 + dth^2) *)
Definition sbp_sqnr (eps : R) : R := 12 / (eps * eps).
Definition polar_sqnr (eps_r dth : R) : R := 12 / (eps_r * eps_r + dth * dth).

(** Exact Polar8 phase step from [P09J_SuperblockScale.cfg_polar8]:
      uop_phase_mod cfg_polar8 = 16  =>  dth = 2*PI / 16 = PI / 8. *)
Definition polar8_phase_step : R := 2 * PI / IZR (uop_phase_mod cfg_polar8).

Lemma polar8_phase_step_eq : polar8_phase_step = PI / 8.
Proof.
  unfold polar8_phase_step, cfg_polar8; cbn [uop_phase_mod].
  field.
Qed.

Lemma polar8_phase_step_pos : 0 < polar8_phase_step.
Proof.
  rewrite polar8_phase_step_eq. pose proof PI_RGT_0. lra.
Qed.

(** SBP8 rebase law: rebasing step eps |-> alpha * eps scales SQNR by exactly 1 / alpha^2. *)
Theorem sbp_sqnr_rebase_exact : forall alpha eps : R,
  0 < alpha -> 0 < eps ->
  sbp_sqnr (rebase_step alpha eps) = sbp_sqnr eps / (alpha * alpha).
Proof.
  intros alpha eps Ha He.
  unfold sbp_sqnr, rebase_step.
  field; split; lra.
Qed.

(** Polar8 radial-only rebase monotonicity: tightening radial step (smaller alpha)
    strictly increases complex SQNR even with fixed 16-angle phase step. *)
Theorem polar8_radial_rebase_monotone : forall a1 a2 eps_r : R,
  0 < a1 -> a1 < a2 -> 0 < eps_r ->
  polar_sqnr (rebase_step a2 eps_r) polar8_phase_step <
  polar_sqnr (rebase_step a1 eps_r) polar8_phase_step.
Proof.
  intros a1 a2 eps_r Ha1 Ha12 He.
  pose proof polar8_phase_step_pos as Hdth.
  unfold polar_sqnr, rebase_step, Rdiv.
  apply Rmult_lt_compat_l; [lra |].
  assert (Hp1 : 0 < a1 * eps_r) by nra.
  assert (Hp2 : 0 < a2 * eps_r) by nra.
  assert (H12 : a1 * eps_r < a2 * eps_r) by nra.
  assert (Hsq : a1 * eps_r * (a1 * eps_r) < a2 * eps_r * (a2 * eps_r))
    by (eapply Rlt_trans; [apply Rmult_lt_compat_l; [exact Hp1 | exact H12]
                         | apply Rmult_lt_compat_r; [exact Hp2 | exact H12]]).
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; nra | lra].
Qed.

(** Polar8 phase ceiling (with fixed 16-angle phase step, no angular rebase):
      for ALL radial rebase factors alpha > 0 and ALL eps_r > 0,
        polar_sqnr (alpha * eps_r) (PI / 8) < 768 / PI^2  (~18.91 dB). *)
Theorem polar8_fixed_phase_ceiling : forall alpha eps_r : R,
  0 < alpha -> 0 < eps_r ->
  polar_sqnr (rebase_step alpha eps_r) polar8_phase_step < 768 / (PI * PI).
Proof.
  intros alpha eps_r Ha He.
  rewrite polar8_phase_step_eq.
  pose proof PI_RGT_0 as Hpi.
  unfold polar_sqnr, rebase_step.
  replace (768 / (PI * PI)) with (12 / ((PI / 8) * (PI / 8))) by (field; lra).
  unfold Rdiv.
  apply Rmult_lt_compat_l; [lra |].
  assert (Hp : 0 < alpha * eps_r) by nra.
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; nra | nra].
Qed.

(** Polar8 FULL rebase (radial alpha AND angular window beta):
    rebasing both axes scales SQNR smoothly and breaks through the fixed-phase ceiling
    whenever beta < 1 (exact identity for simultaneous rebase alpha = beta). *)
Theorem polar_simultaneous_rebase_sqnr_exact : forall alpha eps_r dth : R,
  0 < alpha -> 0 < eps_r -> 0 < dth ->
  polar_sqnr (rebase_step alpha eps_r) (rebase_step alpha dth) =
    polar_sqnr eps_r dth / (alpha * alpha).
Proof.
  intros alpha eps_r dth Ha He Hd.
  unfold polar_sqnr, rebase_step.
  assert (Hden1 : 0 < eps_r * eps_r + dth * dth) by nra.
  assert (Hden2 : 0 < alpha * alpha) by nra.
  assert (Hden3 : 0 < alpha * eps_r * (alpha * eps_r) + alpha * dth * (alpha * dth)).
  { replace (alpha * eps_r * (alpha * eps_r) + alpha * dth * (alpha * dth))
      with ((alpha * alpha) * (eps_r * eps_r + dth * dth)) by ring.
    nra. }
  field; repeat split; lra.
Qed.

Theorem polar8_full_rebase_exceeds_fixed_ceiling : forall alpha beta eps_r : R,
  0 < alpha -> 0 < beta -> beta < 1 -> 0 < eps_r ->
  alpha * eps_r * (alpha * eps_r) < (1 - beta * beta) * (polar8_phase_step * polar8_phase_step) ->
  768 / (PI * PI) <
    polar_sqnr (rebase_step alpha eps_r) (rebase_step beta polar8_phase_step).
Proof.
  intros alpha beta eps_r Ha Hb Hb1 He Hdom.
  pose proof PI_RGT_0 as Hpi.
  unfold polar_sqnr, rebase_step.
  rewrite polar8_phase_step_eq in *.
  replace (768 / (PI * PI)) with (12 / ((PI / 8) * (PI / 8))) by (field; lra).
  unfold Rdiv.
  apply Rmult_lt_compat_l; [lra |].
  assert (Hp : 0 < alpha * eps_r) by nra.
  assert (Hb_pos : 0 < beta * (PI / 8)) by nra.
  assert (Hd_pos : 0 < PI / 8) by lra.
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; nra |].
  nra.
Qed.
