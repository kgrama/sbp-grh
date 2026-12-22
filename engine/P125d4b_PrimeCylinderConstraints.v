(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d4b_PrimeCylinderConstraints.v — Unconditional Prime-Cylinder Mertens
 *   Constraints on Both Moving-Base Witnesses.
 *
 *  Uses the SBP prime-position cylinder ([P02b_PrimePositionCylinder]),
 *  Mertens' First Theorem ([N15_VonMangoldtLineChebyshev]), and Abel-summed
 *  prime remainders ([P85n1_PrimeAbelCancel]) to constrain BOTH moving-base
 *  witnesses BEFORE [P125d5_MovingBaseUniversalWitness]:
 *    1. [prime_cylinder_mertens_remainder_bound]: unconditional bound
 *       [|prime_rem_q q c_q X| <= 2 * bvcyl_inv_rho (pp_cyl lnB X) + 4 * ln 2 + |c_q|].
 *    2. [linear_drift_below_rate_implies_prime_line_outside_intercept]:
 *       any base-drift rate strictly below [/(|lnB0| * L)] forces the prime
 *       line outside intercept [L].
 *    3. [prime_cylinder_constrains_both_moving_base_witnesses]: explicit
 *       canonical trajectory [(prime_cyl_mertens_rho, prime_cyl_mertens_beta)]
 *       that unconditionally discharges Witness 1 ([prime_gain_on_moving_base])
 *       for all [X >= 1] AND unconditionally discharges Witness 2
 *       ([prime_line_outside_intercept ... L]) for every [0 < L < 2 * D / Qr].
 *
 *  Scope note: [L_wall = 2 * D / Qr] ([beta = 1]) is the exact unconditional
 *  Mertens/Chebyshev prime-cylinder wall. Crossing [L > 2 * D / Qr]
 *  (Quasi-ERH) or escaping all [L > 0] (full ERH + Hilbert-Polya) remains
 *  conditional on discharging the stronger witness beyond [L_wall].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine
                        N15_VonMangoldtLine N15_VonMangoldtLineChebyshev
                        P00F_TwoReadings P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85n1_PrimeAbelCancel P87ap_LandauRightHalfZeroFree
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P125d1_MovingBaseCore P125d4_PrimeLineInterceptFilter.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNCONDITIONAL PRIME-CYLINDER MERTENS BOUND ON prime_rem_q              *)
(** ========================================================================= *)

Lemma phi_totient_ge_1 : forall q_n : nat,
  (1 <= q_n)%nat -> (1 <= phi_totient q_n)%nat.
Proof.
  intros q_n Hq.
  unfold phi_totient.
  assert (Hin : In 1%nat (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n))).
  { apply filter_In; split.
    - apply in_seq; lia.
    - cbn [Nat.gcd]. rewrite Nat.mod_1_r. reflexivity. }
  destruct (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n)) as [| x xs].
  - contradiction.
  - cbn [length]; lia.
Qed.

Lemma prime_prog_sum_le_two_mertens : forall (d : Z) (q X : nat),
  (1 <= X)%nat -> prime_prog_sum d q X <= 2 * mertens_sum X.
Proof.
  intros d q X HX.
  unfold prime_prog_sum, mertens_sum.
  rewrite <- Rsum_l_map_scale.
  apply Rsum_l_map_le.
  intros n Hn.
  apply in_seq in Hn.
  rewrite prime_prog_term_eq.
  pose proof (prime_prog_coeff_nonneg d q n) as Hc_nn.
  pose proof (prime_prog_coeff_le_2_vm d q n) as Hc_le.
  pose proof (von_mangoldt_nonneg n) as Hvm.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  assert (Hinv_n : 0 < / INR n) by (apply Rinv_0_lt_compat; exact HnR).
  assert (Hinv_X : 0 < / INR X) by (apply Rinv_0_lt_compat; exact HXR).
  unfold Rdiv; nra.
Qed.

Theorem prime_cylinder_mertens_remainder_bound :
  forall (lnB : R) (q : Z) (c_q : R) (X : nat),
    lnB <> 0 -> (1 < q)%Z -> (1 <= X)%nat ->
    Rabs (prime_rem_q q c_q X) <=
      2 * bvcyl_inv_rho (pp_cyl lnB X) + 4 * ln 2 + Rabs c_q.
Proof.
  intros lnB q c_q X HlnB Hq HX.
  rewrite pp_inv_rho_eq_ln by exact HlnB.
  unfold prime_rem_q, prime_remainder.
  set (A := prime_prog_sum 1%Z (Z.to_nat q) X).
  set (B := ln (INR X) / INR (phi_totient (Z.to_nat q))).
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HlnX : 0 <= ln (INR X)) by (apply ln_INR_nonneg; exact HX).
  assert (HA_nn : 0 <= A) by (unfold A; apply prime_prog_sum_nonneg).
  assert (HA_le : A <= 2 * ln (INR X) + 4 * ln 2).
  { unfold A.
    pose proof (prime_prog_sum_le_two_mertens 1%Z (Z.to_nat q) X HX) as H1.
    pose proof (proj2 (mertens_first_theorem X HX)) as H2.
    lra. }
  assert (Hphi1 : 1 <= INR (phi_totient (Z.to_nat q))).
  { replace 1 with (INR 1) by reflexivity.
    apply le_INR. apply phi_totient_ge_1. lia. }
  assert (HB_nn : 0 <= B).
  { unfold B, Rdiv. apply Rmult_le_pos; [exact HlnX | left; apply Rinv_0_lt_compat; lra]. }
  assert (HB_le : B <= ln (INR X)).
  { unfold B, Rdiv.
    assert (Hinv : / INR (phi_totient (Z.to_nat q)) <= 1).
    { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
    nra. }
  assert (HAB : Rabs (A - B) <= 2 * ln (INR X) + 4 * ln 2).
  { apply Rabs_le; lra. }
  replace (A - B - c_q) with ((A - B) + (- c_q)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp. lra.
Qed.

(** ========================================================================= *)
(** 2. LOG-LINEAR ABSORPTION & RATE-TO-INTERCEPT LEMMA                        *)
(** ========================================================================= *)

Lemma ln_affine_sublinear : forall (C eps u : R),
  1 <= C -> 0 < eps -> 0 <= u ->
  ln (2 * u + C) <= eps * u + ln (2 / eps + C).
Proof.
  intros C eps u HC Heps Hu.
  assert (Hlhs_pos : 0 < 2 * u + C) by lra.
  assert (H2e_pos : 0 < 2 / eps) by (apply Rdiv_lt_0_compat; lra).
  assert (Hfac_pos : 0 < 2 / eps + C) by lra.
  assert (Hprod_le : 2 * u + C <= (2 / eps + C) * exp (eps * u)).
  { pose proof (exp_ineq1_le (eps * u)) as Hexp.
    apply Rle_trans with ((2 / eps + C) * (1 + eps * u)); [| nra].
    replace ((2 / eps + C) * (1 + eps * u))
      with (2 * u + C + 2 / eps + C * eps * u) by (field; lra).
    assert (Hceu : 0 <= C * eps * u)
      by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact Hu]).
    lra. }
  replace (eps * u + ln (2 / eps + C))
    with (ln ((2 / eps + C) * exp (eps * u))).
  - destruct Hprod_le as [Hlt | Heq];
      [left; apply ln_increasing; [exact Hlhs_pos | exact Hlt]
      | right; f_equal; exact Heq].
  - rewrite ln_mult by (try exact Hfac_pos; apply exp_pos).
    rewrite ln_exp; ring.
Qed.

Theorem linear_drift_below_rate_implies_prime_line_outside_intercept :
  forall (lnB0 Qb lnBb Mb rate L : R) (beta_c : nat -> R),
    lnB0 <> 0 -> 0 <= rate -> 0 < L ->
    rate < / (Rabs lnB0 * L) ->
    linear_base_drift_le Qb lnBb Mb rate beta_c ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c.
Proof.
  intros lnB0 Qb lnBb Mb rate L beta_c HlnB0 Hrate HL Hlt_rate Hdrift.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  set (delta := (/ (Rabs lnB0 * L) - rate) / 2).
  assert (Hdelta : 0 < delta) by (unfold delta; lra).
  destruct (Hdrift delta Hdelta) as [C_d [HCd Hcal]].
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
  { apply Rle_trans with ((rate + 2 * delta) * ln (INR X)); [lra |].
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
(** 3. CANONICAL PRIME-CYLINDER MERTENS TRAJECTORY (BOTH WITNESSES TO WALL)   *)
(** ========================================================================= *)

Definition prime_cyl_mertens_alpha (Qr lnB0 D c_q : R) (X : nat) : R :=
  (Qr / (Rabs lnB0 * D)) *
    ((1 / 2) * bvcyl_inv_rho (pp_cyl lnB0 X) +
     ln (2 * bvcyl_inv_rho (pp_cyl lnB0 X) + 4 * ln 2 + Rabs c_q + 1)) + 1.

Definition prime_cyl_mertens_beta (Qr lnB0 Qb lnBb Mb D c_q : R) (X : nat) : R :=
  Mb + (Qb / lnBb) * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X).

Definition prime_cyl_mertens_rho (lnB0 Mr D : R) (_ : nat) : R :=
  if Rlt_le_dec 0 lnB0 then Mr + D else Mr - D.

Theorem prime_cylinder_constrains_both_moving_base_witnesses :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (q : Z) (c_q : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    let rho_pc  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    value_dial_bounded Mr D rho_pc /\
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc /\
    linear_base_drift_le Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) beta_pc /\
    (forall L : R, 0 < L < 2 * D / Qr ->
       prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_pc).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq rho_pc beta_pc.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (C := 4 * ln 2 + Rabs c_q + 1).
  assert (HC_ge1 : 1 <= C) by (unfold C; pose proof (Rabs_pos c_q); lra).
  set (Kinv := Qr / (Rabs lnB0 * D)).
  assert (HKinv_pos : 0 < Kinv) by (unfold Kinv; apply Rdiv_lt_0_compat; nra).
  assert (Ha_ge1 : forall X : nat, (1 <= X)%nat -> 1 <= prime_cyl_mertens_alpha Qr lnB0 D c_q X).
  { intros X HX.
    unfold prime_cyl_mertens_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    assert (Harg_ge1 : 1 <= 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    assert (Hln_arg_nn : 0 <= ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)).
    { rewrite <- ln_1.
      destruct Harg_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    fold Kinv. nra. }
  assert (Hcalpha_eq : forall X : nat, (1 <= X)%nat ->
    calpha Qb lnBb Mb (beta_pc X) = prime_cyl_mertens_alpha Qr lnB0 D c_q X).
  { intros X HX.
    unfold calpha, geo, beta_pc, prime_cyl_mertens_beta.
    replace (lnBb * (Mb + Qb / lnBb * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X) - Mb) / Qb)
      with (ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X)) by (field; lra).
    apply exp_ln. pose proof (Ha_ge1 X HX); lra. }
  assert (Horient : forall X : nat, lnB0 * (rho_pc X - Mr) = Rabs lnB0 * D).
  { intro X. unfold rho_pc, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle].
    - rewrite (Rabs_pos_eq lnB0 ltac:(lra)). ring.
    - rewrite (Rabs_left1 lnB0 Hle). ring. }
  assert (Hval : value_dial_bounded Mr D rho_pc).
  { split; [lra |]. intros X _. unfold rho_pc, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0) as [_ | _].
    - replace (Mr + D - Mr) with D by ring. rewrite Rabs_pos_eq by lra. lra.
    - replace (Mr - D - Mr) with (- D) by ring. rewrite Rabs_Ropp, Rabs_pos_eq by lra. lra. }
  assert (Hgain : prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc).
  { intros X HX.
    unfold sbp_moving_base_mag, geo.
    rewrite Hcalpha_eq by exact HX.
    replace (lnB0 * prime_cyl_mertens_alpha Qr lnB0 D c_q X * (rho_pc X - Mr) / Qr)
      with (prime_cyl_mertens_alpha Qr lnB0 D c_q X * (lnB0 * (rho_pc X - Mr)) / Qr)
      by (unfold Rdiv; ring).
    rewrite Horient.
    unfold prime_cyl_mertens_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (prime_cylinder_mertens_remainder_bound lnB0 q c_q X HlnB0 Hq HX) as Hrem.
    rewrite pp_inv_rho_eq_ln in Hrem by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    assert (Harg_pos : 0 < 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    replace (((Qr / (Rabs lnB0 * D)) *
              ((1 / 2) * ln (INR X) + ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)) + 1) *
             (Rabs lnB0 * D) / Qr)
      with (ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1) +
            (1 / 2) * ln (INR X) + Rabs lnB0 * D / Qr)
      by (field; lra).
    apply Rle_trans with ((2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1) * exp ((1 / 2) * ln (INR X))).
    - apply Rmult_le_compat_r; [left; apply exp_pos | lra].
    - rewrite <- (exp_ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)) at 1 by exact Harg_pos.
      rewrite <- exp_plus.
      assert (Hadd_pos : 0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
      left; apply exp_increasing; lra. }
  assert (Hdrift : linear_base_drift_le Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) beta_pc).
  { intros delta Hdelta.
    set (eps := (Rabs lnB0 * D / Qr) * delta).
    assert (Heps : 0 < eps)
      by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hdelta]).
    assert (Hfac_ge1 : 1 <= 2 / eps + C).
    { assert (H2e : 0 < 2 / eps) by (apply Rdiv_lt_0_compat; lra). lra. }
    assert (Hln_fac_nn : 0 <= ln (2 / eps + C)).
    { rewrite <- ln_1.
      destruct Hfac_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    exists (Kinv * ln (2 / eps + C) + 1); split; [nra |].
    intros X HX.
    rewrite Hcalpha_eq by exact HX.
    unfold prime_cyl_mertens_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    pose proof (ln_affine_sublinear C eps (ln (INR X)) HC_ge1 Heps HlnX) as Hsub.
    replace (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      with (2 * ln (INR X) + C) by (unfold C; ring).
    fold Kinv.
    apply Rle_trans with (Kinv * ((1 / 2) * ln (INR X) + (eps * ln (INR X) + ln (2 / eps + C))) + 1);
      [nra |].
    right; unfold Kinv, eps; field; lra. }
  split; [exact Hval | split; [exact Hgain | split; [exact Hdrift |]]].
  intros L [HL_pos HL_lt].
  apply (linear_drift_below_rate_implies_prime_line_outside_intercept
           lnB0 Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) L beta_pc HlnB0).
  - left; apply Rdiv_lt_0_compat; nra.
  - exact HL_pos.
  - assert (Hmul_pos : 0 < 2 * Rabs lnB0 * D * L)
      by (repeat apply Rmult_lt_0_compat; lra).
    apply (Rmult_lt_reg_l (2 * Rabs lnB0 * D * L)); [exact Hmul_pos |].
    replace (2 * Rabs lnB0 * D * L * (Qr / (2 * Rabs lnB0 * D))) with (Qr * L) by (field; lra).
    replace (2 * Rabs lnB0 * D * L * / (Rabs lnB0 * L)) with (2 * D) by (field; lra).
    apply (Rmult_lt_compat_l Qr) in HL_lt; [| exact HQr].
    replace (Qr * (2 * D / Qr)) with (2 * D) in HL_lt by (field; lra).
    exact HL_lt.
  - exact Hdrift.
Qed.

(** ========================================================================= *)
(** 4. TWO-SIDED BASE-GROWTH & BASE-SHRINK CORRIDOR AROUND B = 1              *)
(** ========================================================================= *)

Definition sbp_eff_base_grow (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R :=
  exp (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)).

Definition sbp_eff_base_shrink (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R :=
  exp (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))).

Theorem sbp_base_grow_shrink_mirror_laws :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    0 < sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
    sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X < 1 /\
    1 < sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X /\
    sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X *
      sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X = 1 /\
    sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X =
      / sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X /\
    sbp_eff_base_grow (- lnB0) Qb lnBb Mb beta_c X =
      sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X /\
    sbp_eff_base_shrink (- lnB0) Qb lnBb Mb beta_c X =
      sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X.
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  assert (Hpos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
  unfold sbp_eff_base_grow, sbp_eff_base_shrink.
  repeat split.
  - apply exp_pos.
  - rewrite <- exp_0. apply exp_increasing; lra.
  - rewrite <- exp_0. apply exp_increasing; lra.
  - rewrite <- exp_plus.
    replace (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) +
             Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) with 0 by ring.
    apply exp_0.
  - apply exp_Ropp.
  - rewrite Rabs_Ropp; reflexivity.
  - rewrite Rabs_Ropp; reflexivity.
Qed.

Theorem sbp_base_corridor_pointwise_iff :
  forall (lnB0 Qb lnBb Mb L : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 -> 0 < L -> (2 <= X)%nat ->
    L <= Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X)
    <->
    (exp (- (/ L * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
     sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (/ L * ln (INR X))).
Proof.
  intros lnB0 Qb lnBb Mb L beta_c X HlnB0 HL HX2.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  pose proof (ln_INR_pos X HX2) as HlnX.
  assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) by nra.
  rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
  unfold sbp_eff_base_grow, sbp_eff_base_shrink.
  split.
  - intro Hrho.
    assert (Hle : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <= / L * ln (INR X)).
    { apply (Rmult_le_compat_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) in Hrho; [| lra].
      unfold Rdiv in Hrho; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in Hrho by lra.
      apply (Rmult_le_reg_l L); [exact HL |].
      replace (L * (/ L * ln (INR X))) with (ln (INR X)) by (field; lra).
      lra. }
    split.
    + destruct Hle as [Hlt | Heq];
        [left; apply exp_increasing; lra | right; f_equal; lra].
    + destruct Hle as [Hlt | Heq];
        [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq].
  - intros [_ Hgrow].
    assert (Hle : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <= / L * ln (INR X)).
    { rewrite <- (ln_exp (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))).
      rewrite <- (ln_exp (/ L * ln (INR X))).
      destruct Hgrow as [Hlt | Heq];
        [left; apply ln_increasing; [apply exp_pos | exact Hlt]
        | right; f_equal; exact Heq]. }
    apply (Rmult_le_reg_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))); [exact Hden_pos |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    apply (Rmult_le_compat_l L) in Hle; [| lra].
    replace (L * (/ L * ln (INR X))) with (ln (INR X)) in Hle by (field; lra).
    exact Hle.
Qed.

Theorem sbp_base_corridor_iff_prime_line_intercept :
  forall (lnB0 Qb lnBb Mb L : R) (beta_c : nat -> R),
    lnB0 <> 0 -> 0 < L ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c
    <->
    (exists X0 : nat, (2 <= X0)%nat /\
       forall X : nat, (X0 <= X)%nat ->
         exp (- (/ L * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
         sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (/ L * ln (INR X))).
Proof.
  intros lnB0 Qb lnBb Mb L beta_c HlnB0 HL; split;
    intros [X0 [HX0 H]]; exists X0; split; try exact HX0; intros X HX.
  - exact (proj1 (sbp_base_corridor_pointwise_iff lnB0 Qb lnBb Mb L beta_c X HlnB0 HL ltac:(lia))
             (H X HX)).
  - exact (proj2 (sbp_base_corridor_pointwise_iff lnB0 Qb lnBb Mb L beta_c X HlnB0 HL ltac:(lia))
             (H X HX)).
Qed.

Theorem sbp_subpower_base_corridor_iff_escape :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c
    <->
    (forall delta : R, 0 < delta ->
       exists X0 : nat, (2 <= X0)%nat /\
         forall X : nat, (X0 <= X)%nat ->
           exp (- (delta * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
           sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (delta * ln (INR X))).
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0; split.
  - intros Hesc delta Hdelta.
    assert (HL : 0 < / delta) by (apply Rinv_0_lt_compat; exact Hdelta).
    pose proof (proj1 (sbp_base_corridor_iff_prime_line_intercept
                         lnB0 Qb lnBb Mb (/ delta) beta_c HlnB0 HL)
                  (Hesc (/ delta) HL)) as [X0 [HX0 Hbd]].
    rewrite Rinv_inv in Hbd.
    exists X0; split; [exact HX0 | exact Hbd].
  - intros Hall L HL.
    assert (Hd : 0 < / L) by (apply Rinv_0_lt_compat; exact HL).
    apply (proj2 (sbp_base_corridor_iff_prime_line_intercept
                    lnB0 Qb lnBb Mb L beta_c HlnB0 HL)).
    exact (Hall (/ L) Hd).
Qed.

Theorem prime_cylinder_unconditional_base_corridor :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (q : Z) (c_q : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    let rho_pc  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    value_dial_bounded Mr D rho_pc /\
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc /\
    (forall delta : R, 0 < delta ->
       exists X0 : nat, (2 <= X0)%nat /\
         forall X : nat, (X0 <= X)%nat ->
           exp (- ((Qr / (2 * D) + delta) * ln (INR X))) <=
             sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X /\
           sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X <=
             exp ((Qr / (2 * D) + delta) * ln (INR X))).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq rho_pc beta_pc.
  destruct (prime_cylinder_constrains_both_moving_base_witnesses
              Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq)
    as [Hval [Hgain [_ Hout]]].
  split; [exact Hval | split; [exact Hgain |]].
  intros delta Hdelta.
  set (r := Qr / (2 * D) + delta).
  assert (Hr_pos : 0 < r).
  { unfold r. assert (Hbase : 0 < Qr / (2 * D)) by (apply Rdiv_lt_0_compat; lra). lra. }
  set (L := / r).
  assert (HL_pos : 0 < L) by (unfold L; apply Rinv_0_lt_compat; exact Hr_pos).
  assert (HL_lt : L < 2 * D / Qr).
  { apply (Rmult_lt_reg_l (Qr * r)); [nra |].
    replace (Qr * r * L) with Qr by (unfold L; field; lra).
    replace (Qr * r * (2 * D / Qr)) with (Qr + 2 * D * delta) by (unfold r; field; lra).
    nra. }
  pose proof (proj1 (sbp_base_corridor_iff_prime_line_intercept
                       lnB0 Qb lnBb Mb L beta_pc HlnB0 HL_pos)
                (Hout L (conj HL_pos HL_lt))) as [X0 [HX0 Hbd]].
  unfold L in Hbd; rewrite Rinv_inv in Hbd.
  exists X0; split; [exact HX0 | exact Hbd].
Qed.
