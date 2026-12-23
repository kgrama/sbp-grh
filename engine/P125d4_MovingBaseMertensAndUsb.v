(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d4_MovingBaseMertensAndUsb.v — Minimal Moving-Base Corridor,
 *   Unconditional Mertens Wall & P120 Universal Solver Carriers.
 *
 *  Minimal consolidated core replacing the redundant P125d4/4b/4c/5/6/7 wrapper
 *  layers identified by Memristor-CNN structural deduplication:
 *    1. Two-sided effective base corridor around [B = 1]
 *       ([sbp_eff_base_grow], [sbp_eff_base_shrink],
 *       [sbp_base_grow_shrink_mirror_laws],
 *       [sbp_subpower_base_corridor_iff_sublog_drift]).
 *    2. Unconditional prime-cylinder Mertens remainder bound and canonical
 *       corridor ([prime_cylinder_mertens_remainder_bound],
 *       [prime_cylinder_unconditional_mertens_corridor]) establishing the
 *       exact outer critical-strip wall at [Qr / (2 * D)].
 *    3. Minimal [P120.UniversalSolverBase] carriers ([moving_base_gain_usb],
 *       [moving_base_drift_usb]) with unconditional projective boundedness
 *       [|kuttaka_rebase_val| <= 1], exact [DomainAffineWitness] equivalences,
 *       and constructive [<->] equivalence with [P120b.erh_prime_usb].
 *
 *  Scope note: [prime_cylinder_unconditional_mertens_corridor] establishes the
 *  exact unconditional outer wall [Qr / (2 * D)]. Sub-logarithmic drift
 *  (equivalently [P120b.erh_prime_usb] witnesses) remains conditional; this
 *  module does NOT prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine
                        N15_VonMangoldtLine N15_VonMangoldtLineChebyshev
                        P00F_TwoReadings P00R_CylinderEquivalence
                        P00R_CylinderEquivalenceCore P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85n1_PrimeAbelCancel P87ap_LandauRightHalfZeroFree
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P108w_PrimeBlowupFilterErh
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF
                        P116j_UnforcedNsErhEmbodiment
                        P120_UniversalSolverWitness
                        P120b_UniversalWitness_OpenAiAnalyticErhNs
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TWO-SIDED MOVING-BASE CORRIDOR AROUND B = 1                            *)
(** ========================================================================= *)

Fixpoint nat_prefix_max (f : nat -> R) (N : nat) : R :=
  match N with
  | O => 0
  | S k => Rmax (nat_prefix_max f k) (f k)
  end.

Lemma nat_prefix_max_nonneg : forall (f : nat -> R) (N : nat),
  0 <= nat_prefix_max f N.
Proof.
  intros f N; induction N as [| k IH]; cbn [nat_prefix_max]; [lra |].
  eapply Rle_trans; [exact IH | apply Rmax_l].
Qed.

Lemma nat_prefix_max_ge : forall (f : nat -> R) (N X : nat),
  (X < N)%nat -> f X <= nat_prefix_max f N.
Proof.
  intros f N; induction N as [| k IH]; intros X HX; [lia |].
  cbn [nat_prefix_max].
  destruct (Nat.eq_dec X k) as [-> | Hne]; [apply Rmax_r |].
  eapply Rle_trans; [apply IH; lia | apply Rmax_l].
Qed.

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

Lemma linear_drift_implies_base_corridor :
  forall (lnB0 Qb lnBb Mb rate delta : R) (beta_c : nat -> R),
    lnB0 <> 0 -> 0 < delta ->
    linear_base_drift_le Qb lnBb Mb rate beta_c ->
    exists X0 : nat, (2 <= X0)%nat /\
      forall X : nat, (X0 <= X)%nat ->
        exp (- ((Rabs lnB0 * rate + delta) * ln (INR X))) <=
          sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
        sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <=
          exp ((Rabs lnB0 * rate + delta) * ln (INR X)).
Proof.
  intros lnB0 Qb lnBb Mb rate delta beta_c HlnB0 Hdelta Hdrift.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  set (delta' := delta / (2 * Rabs lnB0)).
  assert (Hd' : 0 < delta') by (unfold delta'; apply Rdiv_lt_0_compat; lra).
  destruct (Hdrift delta' Hd') as [C_d [HCd Hcal]].
  set (u := up (exp (C_d / delta'))).
  destruct (archimed (exp (C_d / delta'))) as [Hu_gt _].
  fold u in Hu_gt.
  assert (Hu_pos_R : 0 < IZR u) by (eapply Rlt_trans; [apply exp_pos | exact Hu_gt]).
  assert (Hu_pos : (0 < u)%Z) by (apply lt_IZR; cbn [IZR]; exact Hu_pos_R).
  set (X0 := Nat.max 2%nat (Z.to_nat u)).
  exists X0; split; [unfold X0; lia |].
  intros X HX.
  assert (HX1 : (1 <= X)%nat) by (unfold X0 in HX; lia).
  assert (Hu_le_X : (Z.to_nat u <= X)%nat) by (unfold X0 in HX; lia).
  assert (Hexp_lt_X : exp (C_d / delta') < INR X).
  { apply Rlt_le_trans with (IZR u); [exact Hu_gt |].
    rewrite <- (Z2Nat.id u) by lia.
    rewrite <- INR_IZR_INZ.
    apply le_INR; exact Hu_le_X. }
  assert (Hcd_lt : C_d / delta' < ln (INR X)).
  { rewrite <- (ln_exp (C_d / delta')).
    apply ln_increasing; [apply exp_pos | exact Hexp_lt_X]. }
  assert (HCd_lt_dln : C_d < delta' * ln (INR X)).
  { apply (Rmult_lt_compat_l delta') in Hcd_lt; [| exact Hd'].
    replace (delta' * (C_d / delta')) with C_d in Hcd_lt by (field; lra).
    exact Hcd_lt. }
  pose proof (Hcal X HX1) as Hc.
  assert (Hmul_le : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <=
                    (Rabs lnB0 * rate + delta) * ln (INR X)).
  { assert (H1 : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <=
                 Rabs lnB0 * ((rate + 2 * delta') * ln (INR X))) by nra.
    apply Rle_trans with (Rabs lnB0 * ((rate + 2 * delta') * ln (INR X))); [exact H1 |].
    right; unfold delta'; field; lra. }
  unfold sbp_eff_base_grow, sbp_eff_base_shrink.
  split.
  - destruct Hmul_le as [Hlt | Heq];
      [left; apply exp_increasing; lra | right; f_equal; lra].
  - destruct Hmul_le as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq].
Qed.

Theorem sbp_subpower_base_corridor_iff_sublog_drift :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    (sublog_base_drift Qb lnBb Mb beta_c <->
     (forall delta : R, 0 < delta ->
        exists X0 : nat, (2 <= X0)%nat /\
          forall X : nat, (X0 <= X)%nat ->
            exp (- (delta * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
            sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (delta * ln (INR X)))).
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  split.
  - intros Hsub delta Hdelta.
    destruct (linear_drift_implies_base_corridor lnB0 Qb lnBb Mb 0 delta beta_c
                HlnB0 Hdelta Hsub) as [X0 [HX0 Hbd]].
    replace (Rabs lnB0 * 0 + delta) with delta in Hbd by ring.
    exists X0; split; [exact HX0 | exact Hbd].
  - intros Hcorr delta Hdelta.
    set (delta_b := Rabs lnB0 * delta).
    assert (Hdb : 0 < delta_b) by (unfold delta_b; nra).
    destruct (Hcorr delta_b Hdb) as [X0 [HX0 Hbd]].
    set (C_d := nat_prefix_max (fun X => calpha Qb lnBb Mb (beta_c X)) X0).
    exists C_d; split; [apply nat_prefix_max_nonneg |].
    intros X HX.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    assert (HCd : 0 <= C_d) by apply nat_prefix_max_nonneg.
    destruct (lt_dec X X0) as [Hlt | Hge].
    + assert (Hp : calpha Qb lnBb Mb (beta_c X) <= C_d)
        by (unfold C_d; apply (nat_prefix_max_ge (fun X => calpha Qb lnBb Mb (beta_c X)) X0 X Hlt)).
      nra.
    + destruct (Hbd X ltac:(lia)) as [_ Hgrow].
      unfold sbp_eff_base_grow in Hgrow.
      assert (Hmul_le : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <= delta_b * ln (INR X)).
      { rewrite <- (ln_exp (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))).
        rewrite <- (ln_exp (delta_b * ln (INR X))).
        destruct Hgrow as [Hlt | Heq];
          [left; apply ln_increasing; [apply exp_pos | exact Hlt]
          | right; f_equal; exact Heq]. }
      unfold delta_b in Hmul_le.
      assert (Hcal_le : calpha Qb lnBb Mb (beta_c X) <= delta * ln (INR X)) by nra.
      lra.
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL PRIME-CYLINDER MERTENS CORRIDOR (WALL = Qr / (2 * D))    *)
(** ========================================================================= *)

Lemma phi_totient_ge_1 : forall q_n : nat,
  (1 <= q_n)%nat -> (1 <= phi_totient q_n)%nat.
Proof.
  intros q_n Hq; unfold phi_totient.
  assert (Hin : In 1%nat (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n))).
  { apply filter_In; split; [apply in_seq; lia |].
    cbn [Nat.gcd]; rewrite Nat.mod_1_r; reflexivity. }
  destruct (filter (fun a => Nat.eqb (Nat.gcd a q_n) 1) (seq 1 q_n)); [contradiction |].
  cbn [length]; lia.
Qed.

Lemma prime_prog_sum_le_two_mertens : forall (d : Z) (q X : nat),
  (1 <= X)%nat -> prime_prog_sum d q X <= 2 * mertens_sum X.
Proof.
  intros d q X HX; unfold prime_prog_sum, mertens_sum.
  rewrite <- Rsum_l_map_scale.
  apply Rsum_l_map_le.
  intros n Hn; apply in_seq in Hn.
  rewrite prime_prog_term_eq.
  pose proof (prime_prog_coeff_nonneg d q n).
  pose proof (prime_prog_coeff_le_2_vm d q n).
  pose proof (von_mangoldt_nonneg n).
  assert (0 < / INR n) by (apply Rinv_0_lt_compat; apply lt_0_INR; lia).
  assert (0 < / INR X) by (apply Rinv_0_lt_compat; apply lt_0_INR; lia).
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
    pose proof (prime_prog_sum_le_two_mertens 1%Z (Z.to_nat q) X HX).
    pose proof (proj2 (mertens_first_theorem X HX)).
    lra. }
  assert (Hphi1 : 1 <= INR (phi_totient (Z.to_nat q))).
  { replace 1 with (INR 1) by reflexivity.
    apply le_INR, phi_totient_ge_1; lia. }
  assert (HB_nn : 0 <= B).
  { unfold B, Rdiv. apply Rmult_le_pos; [exact HlnX | left; apply Rinv_0_lt_compat; lra]. }
  assert (HB_le : B <= ln (INR X)).
  { unfold B, Rdiv.
    assert (/ INR (phi_totient (Z.to_nat q)) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
    nra. }
  assert (Rabs (A - B) <= 2 * ln (INR X) + 4 * ln 2) by (apply Rabs_le; lra).
  replace (A - B - c_q) with ((A - B) + (- c_q)) by ring.
  eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
Qed.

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
    assert (0 <= C * eps * u) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact Hu]).
    lra. }
  replace (eps * u + ln (2 / eps + C)) with (ln ((2 / eps + C) * exp (eps * u))).
  - destruct Hprod_le as [Hlt | Heq];
      [left; apply ln_increasing; [exact Hlhs_pos | exact Hlt] | right; f_equal; exact Heq].
  - rewrite ln_mult by (try exact Hfac_pos; apply exp_pos).
    rewrite ln_exp; ring.
Qed.

Definition prime_cyl_mertens_alpha (Qr lnB0 D c_q : R) (X : nat) : R :=
  (Qr / (Rabs lnB0 * D)) *
    ((1 / 2) * bvcyl_inv_rho (pp_cyl lnB0 X) +
     ln (2 * bvcyl_inv_rho (pp_cyl lnB0 X) + 4 * ln 2 + Rabs c_q + 1)) + 1.

Definition prime_cyl_mertens_beta (Qr lnB0 Qb lnBb Mb D c_q : R) (X : nat) : R :=
  Mb + (Qb / lnBb) * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X).

Definition prime_cyl_mertens_rho (lnB0 Mr D : R) (_ : nat) : R :=
  if Rlt_le_dec 0 lnB0 then Mr + D else Mr - D.

Theorem prime_cylinder_unconditional_mertens_corridor :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (q : Z) (c_q : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    let rho_pc  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    value_dial_bounded Mr D rho_pc /\
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc /\
    linear_base_drift_le Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) beta_pc /\
    (forall delta : R, 0 < delta ->
       exists X0 : nat, (2 <= X0)%nat /\
         forall X : nat, (X0 <= X)%nat ->
           exp (- ((Qr / (2 * D) + delta) * ln (INR X))) <=
             sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X /\
           sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X <=
             exp ((Qr / (2 * D) + delta) * ln (INR X))).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq rho_pc beta_pc.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (C := 4 * ln 2 + Rabs c_q + 1).
  assert (HC_ge1 : 1 <= C) by (unfold C; pose proof (Rabs_pos c_q); lra).
  set (Kinv := Qr / (Rabs lnB0 * D)).
  assert (HKinv_pos : 0 < Kinv) by (unfold Kinv; apply Rdiv_lt_0_compat; nra).
  assert (Ha_ge1 : forall X : nat, (1 <= X)%nat -> 1 <= prime_cyl_mertens_alpha Qr lnB0 D c_q X).
  { intros X HX; unfold prime_cyl_mertens_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX).
    assert (Harg_ge1 : 1 <= 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    assert (Hln_arg_nn : 0 <= ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)).
    { rewrite <- ln_1; destruct Harg_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    fold Kinv; nra. }
  assert (Hcalpha_eq : forall X : nat, (1 <= X)%nat ->
    calpha Qb lnBb Mb (beta_pc X) = prime_cyl_mertens_alpha Qr lnB0 D c_q X).
  { intros X HX; unfold calpha, geo, beta_pc, prime_cyl_mertens_beta.
    replace (lnBb * (Mb + Qb / lnBb * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X) - Mb) / Qb)
      with (ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X)) by (field; lra).
    apply exp_ln; pose proof (Ha_ge1 X HX); lra. }
  assert (Horient : forall X : nat, lnB0 * (rho_pc X - Mr) = Rabs lnB0 * D).
  { intro X; unfold rho_pc, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle];
      [rewrite (Rabs_pos_eq lnB0 ltac:(lra)) | rewrite (Rabs_left1 lnB0 Hle)]; ring. }
  assert (Hval : value_dial_bounded Mr D rho_pc).
  { split; [lra |]; intros X _; unfold rho_pc, prime_cyl_mertens_rho.
    destruct (Rlt_le_dec 0 lnB0).
    - replace (Mr + D - Mr) with D by ring; rewrite Rabs_pos_eq by lra; lra.
    - replace (Mr - D - Mr) with (- D) by ring; rewrite Rabs_Ropp, Rabs_pos_eq by lra; lra. }
  assert (Hgain : prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc).
  { intros X HX; unfold sbp_moving_base_mag, geo.
    rewrite Hcalpha_eq by exact HX.
    replace (lnB0 * prime_cyl_mertens_alpha Qr lnB0 D c_q X * (rho_pc X - Mr) / Qr)
      with (prime_cyl_mertens_alpha Qr lnB0 D c_q X * (lnB0 * (rho_pc X - Mr)) / Qr)
      by (unfold Rdiv; ring).
    rewrite Horient; unfold prime_cyl_mertens_alpha.
    rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (prime_cylinder_mertens_remainder_bound lnB0 q c_q X HlnB0 Hq HX) as Hrem.
    rewrite pp_inv_rho_eq_ln in Hrem by exact HlnB0.
    pose proof (ln_INR_nonneg X HX).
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
      assert (0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
      left; apply exp_increasing; lra. }
  assert (Hdrift : linear_base_drift_le Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) beta_pc).
  { intros delta Hdelta.
    set (eps := (Rabs lnB0 * D / Qr) * delta).
    assert (Heps : 0 < eps)
      by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hdelta]).
    assert (Hfac_ge1 : 1 <= 2 / eps + C).
    { assert (0 < 2 / eps) by (apply Rdiv_lt_0_compat; lra); lra. }
    assert (Hln_fac_nn : 0 <= ln (2 / eps + C)).
    { rewrite <- ln_1; destruct Hfac_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    exists (Kinv * ln (2 / eps + C) + 1); split; [nra |].
    intros X HX; rewrite Hcalpha_eq by exact HX.
    unfold prime_cyl_mertens_alpha; rewrite pp_inv_rho_eq_ln by exact HlnB0.
    pose proof (ln_INR_nonneg X HX) as HlnX.
    pose proof (ln_affine_sublinear C eps (ln (INR X)) HC_ge1 Heps HlnX) as Hsub.
    replace (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      with (2 * ln (INR X) + C) by (unfold C; ring).
    fold Kinv.
    apply Rle_trans with (Kinv * ((1 / 2) * ln (INR X) + (eps * ln (INR X) + ln (2 / eps + C))) + 1);
      [nra |].
    right; unfold Kinv, eps; field; lra. }
  split; [exact Hval | split; [exact Hgain | split; [exact Hdrift |]]].
  intros delta Hdelta.
  destruct (linear_drift_implies_base_corridor
              lnB0 Qb lnBb Mb (Qr / (2 * Rabs lnB0 * D)) delta beta_pc HlnB0 Hdelta Hdrift)
    as [X0 [HX0 Hbd]].
  replace (Rabs lnB0 * (Qr / (2 * Rabs lnB0 * D)) + delta)
    with (Qr / (2 * D) + delta) in Hbd by (field; lra).
  exists X0; split; [exact HX0 | exact Hbd].
Qed.

(** ========================================================================= *)
(** 3. MINIMAL P120 UNIVERSAL SOLVER CARRIERS & <-> WITH P120b.erh_prime_usb  *)
(** ========================================================================= *)

Lemma sbp_moving_base_mag_pos :
  forall (Qr lnB0 Qb lnBb Mr Mb : R) (rho_c beta_c : nat -> R) (X : nat),
    0 < sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X.
Proof.
  intros; unfold sbp_moving_base_mag, geo; apply exp_pos.
Qed.

Definition moving_base_complex_cyl (Qr lnB0 Qb lnBb Mr Mb : R)
    (rho_c theta_c beta_c : nat -> R) (X : nat) : cyl_val :=
  cyl_finite (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr) (theta_c X).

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

Lemma moving_base_drift_usb_nondeg :
  forall (Qb lnBb Mb delta C_d : R) (beta_c : nat -> R) (X : nat),
    ~ (calpha Qb lnBb Mb (beta_c X) + 1 = 0 /\ delta * ln (INR X) + C_d + 1 = 0).
Proof.
  intros Qb lnBb Mb delta C_d beta_c X [HP _].
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)); lra.
Qed.

Definition moving_base_drift_usb (Qr lnB0 Qb lnBb Mb delta C_d : R)
    (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
    (beta_c : nat -> R) : UniversalSolverBase :=
  mk_usb
    Qr (Rabs lnB0) HQr (Rabs_pos_lt lnB0 HlnB0)
    nat
    (moving_base_complex_cyl Qr lnB0 Qb lnBb 0 Mb (fun _ => 0) (fun _ => 0) beta_c)
    (1 / 2) 0 1 1 1 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra)
    (fun X => calpha Qb lnBb Mb (beta_c X) + 1)
    (fun X => delta * ln (INR X) + C_d + 1)
    (moving_base_drift_usb_nondeg Qb lnBb Mb delta C_d beta_c).

Theorem moving_base_usb_projective_bounded :
  forall (Qr lnB0 Qb lnBb Mr Mb delta C_d : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (rho_c theta_c beta_c : nat -> R),
    let Ug := moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c in
    let Ud := moving_base_drift_usb Qr lnB0 Qb lnBb Mb delta C_d HQr HlnB0 beta_c in
    (forall X : nat, Rabs (kuttaka_rebase_val (usb_P Ug X) (usb_Q_den Ug X)) <= 1) /\
    (forall X : nat, Rabs (kuttaka_rebase_val (usb_P Ud X) (usb_Q_den Ud X)) <= 1).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb delta C_d HQr HlnB0 q c_q rho_c theta_c beta_c Ug Ud.
  split.
  - exact (proj1 (usb_projective_always_bounded Ug)).
  - exact (proj1 (usb_projective_always_bounded Ud)).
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
  intros Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c; split.
  - intros W X HX.
    pose proof (daw_affine _ _ W X HX) as Haff.
    cbn [usb_P usb_Q_den moving_base_gain_usb] in Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    assert (Hg_nn : 0 <= prime_erh_gain q c_q X)
      by (unfold prime_erh_gain; apply Rmult_le_pos; [apply Rabs_pos | left; apply exp_pos]).
    pose proof (sbp_moving_base_mag_pos Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) as Hm_pos.
    rewrite (Rabs_pos_eq (prime_erh_gain q c_q X) Hg_nn),
            (Rabs_pos_eq (sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) ltac:(lra)) in Haff.
    destruct (Rle_lt_dec (prime_erh_gain q c_q X)
                         (sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X))
      as [Hle | _]; [exact Hle | discriminate].
  - intro Hgain; apply daw_of_le; intros X HX.
    cbn [usb_P usb_Q_den moving_base_gain_usb].
    assert (0 <= prime_erh_gain q c_q X)
      by (unfold prime_erh_gain; apply Rmult_le_pos; [apply Rabs_pos | left; apply exp_pos]).
    pose proof (sbp_moving_base_mag_pos Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X).
    repeat split; [assumption | assumption | exact (Hgain X HX)].
Qed.

Theorem moving_base_drift_daw_iff :
  forall (Qr lnB0 Qb lnBb Mb delta C_d : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (beta_c : nat -> R),
    0 < delta -> 0 <= C_d ->
    DomainAffineWitness
      (moving_base_drift_usb Qr lnB0 Qb lnBb Mb delta C_d HQr HlnB0 beta_c)
      (fun X => (1 <= X)%nat)
    <->
    (forall X : nat, (1 <= X)%nat ->
       calpha Qb lnBb Mb (beta_c X) <= delta * ln (INR X) + C_d).
Proof.
  intros Qr lnB0 Qb lnBb Mb delta C_d HQr HlnB0 beta_c Hd HCd; split.
  - intros W X HX.
    pose proof (daw_affine _ _ W X HX) as Haff.
    cbn [usb_P usb_Q_den moving_base_drift_usb] in Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)).
    pose proof (ln_INR_nonneg X HX).
    assert (HP_nn : 0 <= calpha Qb lnBb Mb (beta_c X) + 1) by lra.
    assert (HQ_nn : 0 <= delta * ln (INR X) + C_d + 1) by nra.
    rewrite (Rabs_pos_eq _ HP_nn), (Rabs_pos_eq _ HQ_nn) in Haff.
    destruct (Rle_lt_dec (calpha Qb lnBb Mb (beta_c X) + 1)
                         (delta * ln (INR X) + C_d + 1)) as [Hle | _]; [lra | discriminate].
  - intro Hbd; apply daw_of_le; intros X HX.
    cbn [usb_P usb_Q_den moving_base_drift_usb].
    pose proof (calpha_pos Qb lnBb Mb (beta_c X)).
    pose proof (ln_INR_nonneg X HX).
    pose proof (Hbd X HX).
    repeat split; nra.
Qed.

Theorem moving_base_sublog_usb_iff_p120b_erh_usb :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (HQr : 0 < Qr) (HlnB0 : lnB0 <> 0)
         (q : Z) (c_q : R) (theta_c : nat -> R),
    0 < Qb -> lnBb <> 0 -> 0 < D ->
    (exists (rho_c beta_c : nat -> R),
       value_dial_bounded Mr D rho_c /\
       DomainAffineWitness
         (moving_base_gain_usb Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 q c_q rho_c theta_c beta_c)
         (fun X => (1 <= X)%nat) /\
       (forall delta : R, 0 < delta ->
          exists C_d : R, 0 <= C_d /\
            DomainAffineWitness
              (moving_base_drift_usb Qr lnB0 Qb lnBb Mb delta C_d HQr HlnB0 beta_c)
              (fun X => (1 <= X)%nat)))
    <->
    (forall eps : R, 0 < eps ->
       exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
         DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 q c_q theta_c HQb HlnBb HD.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  split.
  - intros [rho_c [beta_c [Hval [Wg Wd]]]] eps Heps.
    pose proof (proj1 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                         q c_q rho_c theta_c beta_c) Wg) as Hgain.
    assert (Hsub : sublog_base_drift Qb lnBb Mb beta_c).
    { intros delta Hdelta.
      destruct (Wd delta Hdelta) as [C_d [HCd W]].
      exists C_d; split; [exact HCd |].
      intros X HX.
      pose proof (proj1 (moving_base_drift_daw_iff Qr lnB0 Qb lnBb Mb delta C_d
                           HQr HlnB0 beta_c Hdelta HCd) W X HX).
      lra. }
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
    { intro X; rewrite <- ln_1.
      pose proof (Rmax_l 1 (prime_erh_gain q c_q X)) as Hge1.
      destruct Hge1 as [Hlt | Heq]; [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    assert (Ha_ge1 : forall X : nat, 1 <= a_of X)
      by (intro X; unfold a_of; pose proof (Hln_rmax_nn X); nra).
    assert (Hcalpha_eq : forall X : nat, calpha Qb lnBb Mb (beta_c X) = a_of X).
    { intro X; unfold calpha, geo, beta_c.
      replace (lnBb * (Mb + Qb / lnBb * ln (a_of X) - Mb) / Qb) with (ln (a_of X)) by (field; lra).
      apply exp_ln; pose proof (Ha_ge1 X); lra. }
    assert (Horient : forall X : nat, lnB0 * (rho_c X - Mr) = Rabs lnB0 * D).
    { intro X; unfold rho_c; destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle];
        [rewrite (Rabs_pos_eq lnB0 ltac:(lra)) | rewrite (Rabs_left1 lnB0 Hle)]; ring. }
    assert (Hval : value_dial_bounded Mr D rho_c).
    { split; [lra |]; intros X _; unfold rho_c; destruct (Rlt_le_dec 0 lnB0).
      - replace (Mr + D - Mr) with D by ring; rewrite Rabs_pos_eq by lra; lra.
      - replace (Mr - D - Mr) with (- D) by ring; rewrite Rabs_Ropp, Rabs_pos_eq by lra; lra. }
    assert (Hgain : prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c).
    { intros X HX.
      change (prime_erh_gain q c_q X <= sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X).
      unfold sbp_moving_base_mag, geo; rewrite Hcalpha_eq.
      replace (lnB0 * a_of X * (rho_c X - Mr) / Qr)
        with (a_of X * (lnB0 * (rho_c X - Mr)) / Qr) by (unfold Rdiv; ring).
      rewrite Horient.
      replace (a_of X * (Rabs lnB0 * D) / Qr)
        with (ln (Rmax 1 (prime_erh_gain q c_q X)) + Rabs lnB0 * D / Qr)
        by (unfold a_of, Kinv; field; lra).
      apply Rle_trans with (Rmax 1 (prime_erh_gain q c_q X)); [apply Rmax_r |].
      rewrite <- (exp_ln (Rmax 1 (prime_erh_gain q c_q X))) at 1.
      - assert (0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
        left; apply exp_increasing; lra.
      - pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra. }
    exists rho_c, beta_c; split; [exact Hval | split].
    + exact (proj2 (moving_base_gain_daw_iff Qr lnB0 Qb lnBb Mr Mb HQr HlnB0
                      q c_q rho_c theta_c beta_c) Hgain).
    + intros delta Hdelta.
      set (eps := (Rabs lnB0 * D / Qr) * delta).
      assert (Heps : 0 < eps)
        by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hdelta]).
      destruct (Hp120 eps Heps) as [nu [lam1 [C_S [Hnu [Hlam [HCS W]]]]]].
      pose proof (proj1 (erh_prime_usb_witness_iff_omega q c_q eps nu lam1 C_S Hnu Hlam HCS) W) as Hom.
      set (M := Rmax 1 (nu * lam1 / C_S)).
      assert (HM1 : 1 <= M) by (unfold M; apply Rmax_l).
      assert (HlnM_nn : 0 <= ln M).
      { rewrite <- ln_1; destruct HM1 as [Hlt | Heq];
          [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
      set (C_d := Kinv * ln M + 1).
      assert (HCd : 0 <= C_d) by (unfold C_d; nra).
      exists C_d; split; [exact HCd |].
      apply (proj2 (moving_base_drift_daw_iff Qr lnB0 Qb lnBb Mb delta C_d
                      HQr HlnB0 beta_c Hdelta HCd)).
      intros X HX; rewrite Hcalpha_eq.
      pose proof (ln_INR_nonneg X HX) as HlnX.
      assert (Hgain_eps_le : prime_erh_gain_eps q c_q eps X <= nu * lam1 / C_S).
      { pose proof (Hom X HX) as Hx.
        destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
        rewrite <- Hsqs, <- (prime_unforced_sqrt q c_q eps X).
        apply sqrt_le_1_alt; exact Hx. }
      assert (Hexp_ge1 : 1 <= exp (eps * ln (INR X))).
      { rewrite <- exp_0; assert (Hn : 0 <= eps * ln (INR X)) by nra.
        destruct Hn as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
      assert (Hrmax_le : Rmax 1 (prime_erh_gain q c_q X) <= M * exp (eps * ln (INR X))).
      { apply Rmax_lub; [nra |].
        replace (prime_erh_gain q c_q X)
          with (prime_erh_gain_eps q c_q eps X * exp (eps * ln (INR X))).
        - apply Rmult_le_compat_r; [left; apply exp_pos |].
          eapply Rle_trans; [exact Hgain_eps_le | unfold M; apply Rmax_r].
        - unfold prime_erh_gain, prime_erh_gain_eps, prime_rem_q.
          rewrite Rmult_assoc, <- exp_plus; f_equal; f_equal; ring. }
      assert (Hln_le : ln (Rmax 1 (prime_erh_gain q c_q X)) <= ln M + eps * ln (INR X)).
      { rewrite <- (ln_exp (eps * ln (INR X))).
        rewrite <- ln_mult by (try lra; apply exp_pos).
        assert (Hp1 : 0 < Rmax 1 (prime_erh_gain q c_q X))
          by (pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra).
        destruct Hrmax_le as [Hlt | Heq];
          [left; apply ln_increasing; [exact Hp1 | exact Hlt] | right; f_equal; exact Heq]. }
      unfold a_of, C_d.
      apply Rle_trans with (Kinv * (ln M + eps * ln (INR X)) + 1); [nra |].
      right; unfold Kinv, eps; field; lra.
Qed.

(** ========================================================================= *)
(** 4. OPPOSITE-DIRECTION BASE-GROW & BASE-SHRINK USB DISCHARGE DICHOTOMY     *)
(** ========================================================================= *)

Lemma exp_pair_nondeg : forall a b : R, ~ (exp a = 0 /\ exp b = 0).
Proof.
  intros a b [Ha _].
  pose proof (exp_pos a); lra.
Qed.

Definition base_grow_usb (lnB0 Qb lnBb Mb r : R) (beta_c : nat -> R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun X => cyl_finite (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) 0)
    (fun X => sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X)
    (fun X => exp (r * ln (INR X)))
    (fun X => exp_pair_nondeg (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) (r * ln (INR X))).

Definition base_shrink_usb (lnB0 Qb lnBb Mb r : R) (beta_c : nat -> R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun X => cyl_finite (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) 0)
    (fun X => sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X)
    (fun X => exp (- (r * ln (INR X))))
    (fun X => exp_pair_nondeg (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) (- (r * ln (INR X)))).

Definition base_shrink_corridor_usb (lnB0 Qb lnBb Mb r : R) (beta_c : nat -> R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun X => cyl_finite (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))) 0)
    (fun X => exp (- (r * ln (INR X))))
    (fun X => sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X)
    (fun X => exp_pair_nondeg (- (r * ln (INR X))) (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)))).

Theorem base_grow_and_shrink_usb_unconditional_at_wall :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (q : Z) (c_q delta : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z -> 0 < delta ->
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    let r := Qr / (2 * D) + delta in
    exists X0 : nat, (2 <= X0)%nat /\
      DomainAffineWitness (base_grow_usb lnB0 Qb lnBb Mb r beta_pc) (fun X => (X0 <= X)%nat) /\
      DomainAffineWitness (base_shrink_corridor_usb lnB0 Qb lnBb Mb r beta_pc) (fun X => (X0 <= X)%nat).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q delta HQr HlnB0 HQb HlnBb HD Hq Hdelta beta_pc r.
  destruct (prime_cylinder_unconditional_mertens_corridor
              Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq)
    as [_ [_ [_ Hcorr]]].
  destruct (Hcorr delta Hdelta) as [X0 [HX0 Hbd]].
  exists X0; split; [exact HX0 | split].
  - apply daw_of_le; intros X HX.
    cbn [base_grow_usb mk_std_usb usb_P usb_Q_den].
    destruct (Hbd X HX) as [_ Hgrow].
    unfold sbp_eff_base_grow in *.
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hgrow].
  - apply daw_of_le; intros X HX.
    cbn [base_shrink_corridor_usb mk_std_usb usb_P usb_Q_den].
    destruct (Hbd X HX) as [Hsh _].
    unfold sbp_eff_base_shrink in *.
    repeat split; [left; apply exp_pos | apply exp_pos | exact Hsh].
Qed.

Theorem base_grow_and_shrink_usb_dichotomy_below_wall :
  forall (Qr lnB0 Qb lnBb Mb D c_q r : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D ->
    0 < r <= Qr / (2 * D) ->
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    let Ug  := base_grow_usb lnB0 Qb lnBb Mb r beta_pc in
    let Us  := base_shrink_usb lnB0 Qb lnBb Mb r beta_pc in
    let Usc := base_shrink_corridor_usb lnB0 Qb lnBb Mb r beta_pc in
    (DomainAffineWitness Us (fun X => (2 <= X)%nat) /\
     (forall X : nat, (2 <= X)%nat ->
        sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X <= exp (- (r * ln (INR X))) /\
        exp (r * ln (INR X)) <= sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X)) /\
    (forall X : nat, (2 <= X)%nat ->
       kuttaka_rebase_is_affine (usb_P Ug X) (usb_Q_den Ug X) = false /\
       kuttaka_rebase_is_affine (usb_P Usc X) (usb_Q_den Usc X) = false /\
       Rabs (kuttaka_rebase_val (usb_P Ug X) (usb_Q_den Ug X)) <= 1 /\
       Rabs (kuttaka_rebase_val (usb_P Usc X) (usb_Q_den Usc X)) <= 1) /\
    (forall X0 : nat,
       ~ DomainAffineWitness Ug (fun X => (X0 <= X)%nat) /\
       ~ DomainAffineWitness Usc (fun X => (X0 <= X)%nat)).
Proof.
  intros Qr lnB0 Qb lnBb Mb D c_q r HQr HlnB0 HQb HlnBb HD Hr beta_pc Ug Us Usc.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hstrict : forall X : nat, (2 <= X)%nat ->
    r * ln (INR X) < Rabs lnB0 * calpha Qb lnBb Mb (beta_pc X)).
  { intros X HX2.
    pose proof (ln_INR_pos X HX2) as HlnX.
    assert (Harg_ge1 : 1 <= 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)
      by (pose proof (Rabs_pos c_q); lra).
    assert (Hln_arg_nn : 0 <= ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)).
    { rewrite <- ln_1; destruct Harg_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    assert (Halpha_gt : (Qr / (2 * Rabs lnB0 * D)) * ln (INR X) <
                        prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { unfold prime_cyl_mertens_alpha.
      rewrite pp_inv_rho_eq_ln by exact HlnB0.
      rewrite Rmult_plus_distr_l.
      assert (HKinv_pos : 0 < Qr / (Rabs lnB0 * D)) by (apply Rdiv_lt_0_compat; nra).
      assert (0 <= Qr / (Rabs lnB0 * D) * ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1))
        by (apply Rmult_le_pos; [lra | exact Hln_arg_nn]).
      replace (Qr / (Rabs lnB0 * D) * (1 / 2 * ln (INR X)))
        with (Qr / (2 * Rabs lnB0 * D) * ln (INR X)) by (field; lra).
      lra. }
    assert (Halpha_pos : 0 < prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { assert (0 < (Qr / (2 * Rabs lnB0 * D)) * ln (INR X))
        by (apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact HlnX]).
      lra. }
    assert (Hcalpha_eq : calpha Qb lnBb Mb (beta_pc X) =
                         prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { unfold calpha, geo, beta_pc, prime_cyl_mertens_beta.
      replace (lnBb * (Mb + Qb / lnBb * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X) - Mb) / Qb)
        with (ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X)) by (field; lra).
      apply exp_ln; exact Halpha_pos. }
    rewrite Hcalpha_eq.
    apply Rle_lt_trans with (Rabs lnB0 * ((Qr / (2 * Rabs lnB0 * D)) * ln (INR X))).
    - replace (Rabs lnB0 * ((Qr / (2 * Rabs lnB0 * D)) * ln (INR X)))
        with ((Qr / (2 * D)) * ln (INR X)) by (field; lra).
      nra.
    - apply Rmult_lt_compat_l; [exact Habs | exact Halpha_gt]. }
  assert (Hunst : forall X : nat, (2 <= X)%nat ->
    kuttaka_rebase_is_affine (usb_P Ug X) (usb_Q_den Ug X) = false /\
    kuttaka_rebase_is_affine (usb_P Usc X) (usb_Q_den Usc X) = false /\
    Rabs (kuttaka_rebase_val (usb_P Ug X) (usb_Q_den Ug X)) <= 1 /\
    Rabs (kuttaka_rebase_val (usb_P Usc X) (usb_Q_den Usc X)) <= 1).
  { intros X HX2.
    pose proof (Hstrict X HX2) as Hlt.
    assert (Hg_lt : exp (r * ln (INR X)) < sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X)
      by (unfold sbp_eff_base_grow; apply exp_increasing; exact Hlt).
    assert (Hs_lt : sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X < exp (- (r * ln (INR X))))
      by (unfold sbp_eff_base_shrink; apply exp_increasing; lra).
    repeat split.
    - unfold Ug; cbn [base_grow_usb mk_std_usb usb_P usb_Q_den].
      unfold kuttaka_rebase_is_affine.
      rewrite (Rabs_pos_eq (sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X)
                  ltac:(unfold sbp_eff_base_grow; left; apply exp_pos)).
      rewrite (Rabs_pos_eq (exp (r * ln (INR X))) ltac:(left; apply exp_pos)).
      destruct (Rle_lt_dec (sbp_eff_base_grow lnB0 Qb lnBb Mb beta_pc X) (exp (r * ln (INR X))));
        [lra | reflexivity].
    - unfold Usc; cbn [base_shrink_corridor_usb mk_std_usb usb_P usb_Q_den].
      unfold kuttaka_rebase_is_affine.
      rewrite (Rabs_pos_eq (exp (- (r * ln (INR X)))) ltac:(left; apply exp_pos)).
      rewrite (Rabs_pos_eq (sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X)
                  ltac:(unfold sbp_eff_base_shrink; left; apply exp_pos)).
      destruct (Rle_lt_dec (exp (- (r * ln (INR X)))) (sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_pc X));
        [lra | reflexivity].
    - exact (proj1 (usb_projective_always_bounded Ug) X).
    - exact (proj1 (usb_projective_always_bounded Usc) X). }
  split.
  - split.
    + apply daw_of_le; intros X HX2.
      cbn [base_shrink_usb mk_std_usb usb_P usb_Q_den].
      pose proof (Hstrict X HX2) as Hlt.
      unfold sbp_eff_base_shrink.
      repeat split; [left; apply exp_pos | apply exp_pos | left; apply exp_increasing; lra].
    + intros X HX2; pose proof (Hstrict X HX2) as Hlt;
        unfold sbp_eff_base_shrink, sbp_eff_base_grow;
        split; left; apply exp_increasing; lra.
  - split; [exact Hunst |].
    intro X0; split.
    + intro Wg.
      set (X := Nat.max 2%nat X0).
      pose proof (daw_affine _ _ Wg X ltac:(unfold X; lia)) as Ht.
      pose proof (proj1 (Hunst X ltac:(unfold X; lia))) as Hf.
      rewrite Hf in Ht; discriminate.
    + intro Wsc.
      set (X := Nat.max 2%nat X0).
      pose proof (daw_affine _ _ Wsc X ltac:(unfold X; lia)) as Ht.
      pose proof (proj1 (proj2 (Hunst X ltac:(unfold X; lia)))) as Hf.
      rewrite Hf in Ht; discriminate.
Qed.

Theorem base_grow_shrink_dual_discharge_implies_eq :
  forall (lnB0 Qb lnBb Mb r : R) (beta_c : nat -> R) (X : nat),
    let Ug := base_grow_usb lnB0 Qb lnBb Mb r beta_c in
    let Us := base_shrink_usb lnB0 Qb lnBb Mb r beta_c in
    kuttaka_rebase_is_affine (usb_P Ug X) (usb_Q_den Ug X) = true ->
    kuttaka_rebase_is_affine (usb_P Us X) (usb_Q_den Us X) = true ->
    sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X = exp (r * ln (INR X)).
Proof.
  intros lnB0 Qb lnBb Mb r beta_c X Ug Us Hgrow Hshrink.
  unfold Ug in Hgrow; cbn [base_grow_usb mk_std_usb usb_P usb_Q_den] in Hgrow.
  unfold Us in Hshrink; cbn [base_shrink_usb mk_std_usb usb_P usb_Q_den] in Hshrink.
  unfold kuttaka_rebase_is_affine in Hgrow, Hshrink.
  rewrite (Rabs_pos_eq (sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X)
              ltac:(unfold sbp_eff_base_grow; left; apply exp_pos)) in Hgrow.
  rewrite (Rabs_pos_eq (exp (r * ln (INR X))) ltac:(left; apply exp_pos)) in Hgrow.
  rewrite (Rabs_pos_eq (sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X)
              ltac:(unfold sbp_eff_base_shrink; left; apply exp_pos)) in Hshrink.
  rewrite (Rabs_pos_eq (exp (- (r * ln (INR X)))) ltac:(left; apply exp_pos)) in Hshrink.
  destruct (Rle_lt_dec (sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X) (exp (r * ln (INR X))))
    as [Hle1 | _]; [| discriminate].
  destruct (Rle_lt_dec (sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X) (exp (- (r * ln (INR X)))))
    as [Hle2 | _]; [| discriminate].
  unfold sbp_eff_base_grow, sbp_eff_base_shrink in Hle1, Hle2.
  assert (He1 : Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) <= r * ln (INR X)).
  { rewrite <- (ln_exp (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X))).
    rewrite <- (ln_exp (r * ln (INR X))).
    destruct Hle1 as [Hlt | Heq];
      [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; f_equal; exact Heq]. }
  assert (He2 : - (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)) <= - (r * ln (INR X))).
  { rewrite <- (ln_exp (- (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X)))).
    rewrite <- (ln_exp (- (r * ln (INR X)))).
    destruct Hle2 as [Hlt | Heq];
      [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; f_equal; exact Heq]. }
  unfold sbp_eff_base_grow; f_equal; lra.
Qed.
