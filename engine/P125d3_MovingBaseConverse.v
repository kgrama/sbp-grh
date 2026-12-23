(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d3_MovingBaseConverse.v — Converse: ~RH Forces Linear-in-ln(X) Base Drift.
 *
 *  Proves non-vacuity of the moving-base SBP condition in
 *  [P125d1_MovingBaseCore]: assuming [~ riemann_hypothesis], any bounded
 *  value-dial encoding of the prime remainder must exhibit linear-in-[ln X]
 *  base drift along infinitely many [X], thereby refuting [sublog_base_drift].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import PeanoNat ZArith Reals Lra Lia.
From SBP Require Import N06_RebaseLine N26_ComplexPrimitiveLine
                        P00F_TwoReadings P108a_RiemannStripEta
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P125d1_MovingBaseCore.

Open Scope R_scope.

(** ========================================================================= *)
(** CONVERSE: ~RH FORCES LINEAR-IN-ln(X) BASE DRIFT (NON-VACUITY)             *)
(** ========================================================================= *)

Theorem not_rh_forces_linear_base_drift :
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
      let slope := (theta - 1 / 2) * Qr / (Rabs lnB0 * D) in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\
         slope * ln (INR X) < calpha Qb lnBb Mb (beta_c X)) /\
      ~ sublog_base_drift Qb lnBb Mb beta_c.
Proof.
  intro Hnrh.
  destruct (not_rh_forces_universal_prime_oscillation Hnrh) as [theta [Hth Hosc]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HD [HDnn Hval] Hgain slope.
  set (K := Rabs lnB0 * D / Qr).
  assert (HK_pos : 0 < K).
  { unfold K. apply Rdiv_lt_0_compat; [| exact HQr].
    apply Rmult_lt_0_compat; [apply Rabs_pos_lt; exact HlnB0 | exact HD]. }
  assert (Hslope_pos : 0 < slope).
  { unfold slope. apply Rdiv_lt_0_compat; [| apply Rmult_lt_0_compat; [apply Rabs_pos_lt; exact HlnB0 | exact HD]].
    apply Rmult_lt_0_compat; lra. }
  assert (HKslope : K * slope = theta - 1 / 2).
  { unfold K, slope. field. pose proof (Rabs_pos_lt lnB0 HlnB0); lra. }
  split.
  - intro X0.
    destruct (Hosc q phi c_q Hq Hprim 1 ltac:(lra) (Nat.max 2 X0)) as [X [HX Hgt]].
    assert (HX1 : (1 <= X)%nat) by lia.
    assert (HX2 : (2 <= X)%nat) by lia.
    exists X; split; [lia |].
    pose proof (Hgain X HX1) as Hg.
    unfold sbp_moving_base_mag, geo in Hg.
    pose proof (moving_base_log_exponent_bound Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c X HQr HDnn (Hval X HX1)) as Hb.
    fold K in Hb.
    assert (Hexp_lt : exp ((theta - 1 / 2) * ln (INR X)) <
                      exp (K * calpha Qb lnBb Mb (beta_c X))).
    { apply Rlt_le_trans with (Rabs (prime_rem_q q c_q X) * exp ((1 / 2) * ln (INR X))).
      - rewrite Rmult_1_l in Hgt.
        replace ((theta - 1 / 2) * ln (INR X))
          with ((theta - 1) * ln (INR X) + (1 / 2) * ln (INR X)) by lra.
        rewrite exp_plus.
        apply Rmult_lt_compat_r; [apply exp_pos | exact Hgt].
      - apply Rle_trans with (exp (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr)); [exact Hg |].
        destruct Hb as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
    assert (Hlin_lt : (theta - 1 / 2) * ln (INR X) < K * calpha Qb lnBb Mb (beta_c X)).
    { rewrite <- (ln_exp ((theta - 1 / 2) * ln (INR X))).
      rewrite <- (ln_exp (K * calpha Qb lnBb Mb (beta_c X))).
      apply ln_increasing; [apply exp_pos | exact Hexp_lt]. }
    apply (Rmult_lt_reg_l K); [exact HK_pos |].
    replace (K * (slope * ln (INR X))) with (K * slope * ln (INR X)) by ring.
    rewrite HKslope; exact Hlin_lt.
  - intro Hsub.
    destruct (Hsub (slope / 2) ltac:(lra)) as [C_d [HCd Hcal]].
    destruct (Hosc q phi c_q Hq Hprim (exp (K * C_d)) ltac:(left; apply exp_pos) 2%nat)
      as [X [HX2 Hgt]].
    assert (HX1 : (1 <= X)%nat) by lia.
    pose proof (ln_INR_pos X HX2) as Hln_pos.
    pose proof (Hgain X HX1) as Hg.
    unfold sbp_moving_base_mag, geo in Hg.
    pose proof (moving_base_log_exponent_bound Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c X HQr HDnn (Hval X HX1)) as Hb.
    fold K in Hb.
    pose proof (Hcal X HX1) as Hc.
    assert (Hexp_lt : exp (K * C_d + (theta - 1 / 2) * ln (INR X)) <
                      exp (K * calpha Qb lnBb Mb (beta_c X))).
    { apply Rlt_le_trans with (Rabs (prime_rem_q q c_q X) * exp ((1 / 2) * ln (INR X))).
      - replace (K * C_d + (theta - 1 / 2) * ln (INR X))
          with ((K * C_d + (theta - 1) * ln (INR X)) + (1 / 2) * ln (INR X)) by lra.
        rewrite !exp_plus.
        apply Rmult_lt_compat_r; [apply exp_pos | exact Hgt].
      - apply Rle_trans with (exp (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr)); [exact Hg |].
        destruct Hb as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
    assert (Hlin_lt : K * C_d + (theta - 1 / 2) * ln (INR X) < K * calpha Qb lnBb Mb (beta_c X)).
    { rewrite <- (ln_exp (K * C_d + (theta - 1 / 2) * ln (INR X))).
      rewrite <- (ln_exp (K * calpha Qb lnBb Mb (beta_c X))).
      apply ln_increasing; [apply exp_pos | exact Hexp_lt]. }
    assert (Hlin_le : K * calpha Qb lnBb Mb (beta_c X) <=
                      K * C_d + (theta - 1 / 2) / 2 * ln (INR X)).
    { apply Rle_trans with (K * ((0 + slope / 2) * ln (INR X) + C_d));
        [apply Rmult_le_compat_l; [lra | exact Hc] |].
      replace (K * ((0 + slope / 2) * ln (INR X) + C_d))
        with (K * C_d + (K * slope) / 2 * ln (INR X)) by (field; lra).
      rewrite HKslope; lra. }
    nra.
Qed.
