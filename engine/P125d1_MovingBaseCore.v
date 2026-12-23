(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d1_MovingBaseCore.v — Moving-Base SBP Trajectory Definitions,
 *   Base-Orientation Symmetry, and Beta-Decay Bound.
 *
 *  Core definitions and lemmas on the continuous SBP (value, base) line
 *  [P00M2_RebaseSphereClosureContinuous] and [N06_RebaseLine], supporting
 *  both orientations [B_0 > 1] ([lnB0 > 0]) and [0 < B_0 < 1] ([lnB0 < 0])
 *  symmetrically:
 *    1. [sbp_moving_base_mag], [value_dial_bounded], [linear_base_drift_le],
 *       [sublog_base_drift], [prime_gain_on_moving_base].
 *    2. [sbp_moving_base_eq_rcyl_cmag]: exact link to [rcyl_cmag].
 *    3. [sbp_moving_base_inv_orientation]: orientation-reversal invariance
 *       swapping [lnB0 -> -lnB0] and reflecting [rho_c -> 2 * Mr - rho_c].
 *    4. [moving_base_drift_implies_beta_decay]: bounded value dial plus
 *       linear-in-[ln X] base-drift cap implies beta-decay of the prime remainder.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine P00F_TwoReadings
                        P00M2_RebaseSphereClosureContinuous
                        P85n1_PrimeAbelCancel P87ap_LandauRightHalfZeroFree
                        P108q1_RamanujanCfStepCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. MOVING-BASE SBP TRAJECTORY DEFINITIONS                                 *)
(** ========================================================================= *)

(** Decoded magnitude on the coupled continuous (value, base) line.
    Works uniformly for [lnB0 > 0] ([B_0 > 1]) and [lnB0 < 0] ([0 < B_0 < 1]). *)
Definition sbp_moving_base_mag (Qr lnB0 Qb lnBb Mr Mb : R)
    (rho_c beta_c : nat -> R) (X : nat) : R :=
  geo Qr (lnB0 * calpha Qb lnBb Mb (beta_c X)) (rho_c X - Mr).

(** Value dial stays inside a finite window of half-width [D] around [Mr]. *)
Definition value_dial_bounded (Mr D : R) (rho_c : nat -> R) : Prop :=
  0 <= D /\ forall X : nat, (1 <= X)%nat -> Rabs (rho_c X - Mr) <= D.

(** Asymptotic upper bound [alpha(beta_c X) <= (rate + delta) * ln X + C_d]
    for every [delta > 0]. Setting [rate = 0] defines sub-logarithmic drift. *)
Definition linear_base_drift_le (Qb lnBb Mb rate : R) (beta_c : nat -> R) : Prop :=
  forall delta : R, 0 < delta ->
    exists C_d : R, 0 <= C_d /\
      forall X : nat, (1 <= X)%nat ->
        calpha Qb lnBb Mb (beta_c X) <= (rate + delta) * ln (INR X) + C_d.

Definition sublog_base_drift (Qb lnBb Mb : R) (beta_c : nat -> R) : Prop :=
  linear_base_drift_le Qb lnBb Mb 0 beta_c.

(** Scaled Abelianized prime-remainder gain encoded on the moving-base line. *)
Definition prime_gain_on_moving_base (Qr lnB0 Qb lnBb Mr Mb : R)
    (q : Z) (c_q : R) (rho_c beta_c : nat -> R) : Prop :=
  forall X : nat, (1 <= X)%nat ->
    Rabs (prime_rem_q q c_q X) * exp ((1 / 2) * ln (INR X)) <=
      sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X.

(** ========================================================================= *)
(** 2. LINK TO P00M2 CONTINUOUS CYLINDER & BASE < 1 ORIENTATION SYMMETRY      *)
(** ========================================================================= *)

Theorem sbp_moving_base_eq_rcyl_cmag :
  forall (Qr lnB0 Qb lnBb Mr Mb : R) (rho_c beta_c : nat -> R) (X : nat),
    0 < Qr -> 0 < lnB0 -> 0 < Qb -> 0 < lnBb ->
    sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X =
      rcyl_cmag Qr lnB0 Qb lnBb Mr Mb (rho_c X) (beta_c X).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X HQr HlnB0 HQb HlnBb.
  unfold sbp_moving_base_mag.
  symmetry.
  exact (rcyl_cmag_is_geo Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 (rho_c X) (beta_c X)).
Qed.

(** Reversing the base orientation ([B_0 > 1] <-> [0 < B_0 < 1], i.e.
    [lnB0 -> -lnB0]) while reflecting the value dial across [Mr] leaves
    both the decoded magnitude and the value-dial bound strictly invariant. *)
Theorem sbp_moving_base_inv_orientation :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (rho_c beta_c : nat -> R),
    let rho_ref := fun X => 2 * Mr - rho_c X in
    (forall X : nat,
       sbp_moving_base_mag Qr (- lnB0) Qb lnBb Mr Mb rho_ref beta_c X =
         sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_c beta_c X) /\
    (value_dial_bounded Mr D rho_c -> value_dial_bounded Mr D rho_ref).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c rho_ref.
  split.
  - intro X. unfold sbp_moving_base_mag, geo, rho_ref. f_equal. unfold Rdiv; ring.
  - intros [HD Hbd]. split; [exact HD |].
    intros X HX. unfold rho_ref.
    replace (2 * Mr - rho_c X - Mr) with (- (rho_c X - Mr)) by ring.
    rewrite Rabs_Ropp. exact (Hbd X HX).
Qed.

(** ========================================================================= *)
(** 3. MOVING-BASE DRIFT => BETA-DECAY BOUND ON PRIME REMAINDER               *)
(** ========================================================================= *)

Lemma ln_INR_nonneg : forall X : nat, (1 <= X)%nat -> 0 <= ln (INR X).
Proof.
  intros X HX.
  rewrite <- ln_1.
  destruct (Nat.eq_dec X 1%nat) as [-> | Hne].
  - simpl; lra.
  - left; apply ln_increasing; [lra |].
    replace 1 with (INR 1) by reflexivity.
    apply lt_INR; lia.
Qed.

Lemma ln_INR_pos : forall X : nat, (2 <= X)%nat -> 0 < ln (INR X).
Proof.
  intros X HX.
  rewrite <- ln_1.
  apply ln_increasing; [lra |].
  replace 1 with (INR 1) by reflexivity.
  apply lt_INR; lia.
Qed.

Lemma moving_base_log_exponent_bound :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (rho_c beta_c : nat -> R) (X : nat),
    0 < Qr ->
    0 <= D ->
    Rabs (rho_c X - Mr) <= D ->
    lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr <=
      (Rabs lnB0 * D / Qr) * calpha Qb lnBb Mb (beta_c X).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c X HQr HD Hr.
  pose proof (calpha_pos Qb lnBb Mb (beta_c X)) as Ha.
  assert (Hprod : lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) <=
                  Rabs lnB0 * D * calpha Qb lnBb Mb (beta_c X)).
  { apply Rle_trans with (Rabs (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr)));
      [apply Rle_abs |].
    rewrite !Rabs_mult.
    rewrite (Rabs_pos_eq (calpha Qb lnBb Mb (beta_c X))) by lra.
    replace (Rabs lnB0 * D * calpha Qb lnBb Mb (beta_c X))
      with (Rabs lnB0 * calpha Qb lnBb Mb (beta_c X) * D) by ring.
    apply Rmult_le_compat_l; [| exact Hr].
    apply Rmult_le_pos; [apply Rabs_pos | lra]. }
  apply (Rmult_le_reg_r Qr); [exact HQr |].
  replace (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr * Qr)
    with (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr)) by (field; lra).
  replace (Rabs lnB0 * D / Qr * calpha Qb lnBb Mb (beta_c X) * Qr)
    with (Rabs lnB0 * D * calpha Qb lnBb Mb (beta_c X)) by (field; lra).
  exact Hprod.
Qed.

Theorem moving_base_drift_implies_beta_decay :
  forall (Qr lnB0 Qb lnBb Mr Mb D rate beta : R)
         (q : Z) (c_q : R) (rho_c beta_c : nat -> R),
    0 < Qr ->
    lnB0 <> 0 ->
    0 < Qb ->
    1 / 2 <= beta < 1 ->
    0 <= rate ->
    (Rabs lnB0 * D / Qr) * rate <= beta - 1 / 2 ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    linear_base_drift_le Qb lnBb Mb rate beta_c ->
    forall eps : R, 0 < eps ->
      exists C0 : R, 0 <= C0 /\
        forall X : nat, (1 <= X)%nat ->
          Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
            C0 * exp ((beta - 1 + eps) * ln (INR X)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D rate beta q c_q rho_c beta_c
         HQr HlnB0 HQb Hbeta Hrate Hslope [HD Hval] Hgain Hdrift eps Heps.
  destruct (Req_dec D 0) as [HD0 | HDnz].
  - exists 1; split; [lra |].
    intros X HX.
    pose proof (Hgain X HX) as Hg.
    unfold sbp_moving_base_mag, geo in Hg.
    assert (Hexp0 : lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr <= 0).
    { pose proof (moving_base_log_exponent_bound Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c X HQr HD (Hval X HX)) as Hb.
      rewrite HD0 in Hb.
      replace (Rabs lnB0 * 0 / Qr * calpha Qb lnBb Mb (beta_c X)) with 0 in Hb by (field; lra).
      exact Hb. }
    assert (Hle1 : Rabs (prime_rem_q q c_q X) * exp ((1 / 2) * ln (INR X)) <= 1).
    { apply Rle_trans with (exp (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr)); [exact Hg |].
      rewrite <- exp_0. destruct Hexp0 as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
    pose proof (ln_INR_nonneg X HX) as Hln.
    apply (Rmult_le_reg_r (exp ((1 / 2) * ln (INR X)))); [apply exp_pos |].
    apply Rle_trans with (exp 0); [rewrite exp_0; exact Hle1 |].
    rewrite Rmult_1_l, <- exp_plus.
    assert (Hge0 : 0 <= (beta - 1 + eps) * ln (INR X) + 1 / 2 * ln (INR X)) by nra.
    destruct Hge0 as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq].
  - assert (HD_pos : 0 < D) by lra.
    set (K := Rabs lnB0 * D / Qr).
    assert (HK_pos : 0 < K).
    { unfold K. apply Rdiv_lt_0_compat; [| exact HQr].
      apply Rmult_lt_0_compat; [apply Rabs_pos_lt; exact HlnB0 | exact HD_pos]. }
    destruct (Hdrift (eps / K) (Rdiv_lt_0_compat eps K Heps HK_pos)) as [C_d [HCd Hcal]].
    exists (exp (K * C_d)); split; [left; apply exp_pos |].
    intros X HX.
    pose proof (Hgain X HX) as Hg.
    unfold sbp_moving_base_mag, geo in Hg.
    pose proof (ln_INR_nonneg X HX) as Hln.
    pose proof (moving_base_log_exponent_bound Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c X HQr HD (Hval X HX)) as Hb.
    fold K in Hb.
    pose proof (Hcal X HX) as Hc.
    assert (Hex : lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr <=
                  K * C_d + (beta - 1 / 2 + eps) * ln (INR X)).
    { apply Rle_trans with (K * calpha Qb lnBb Mb (beta_c X)); [exact Hb |].
      apply Rle_trans with (K * ((rate + eps / K) * ln (INR X) + C_d));
        [apply Rmult_le_compat_l; [lra | exact Hc] |].
      replace (K * ((rate + eps / K) * ln (INR X) + C_d))
        with (K * C_d + (K * rate + eps) * ln (INR X)) by (field; lra).
      fold K in Hslope; nra. }
    apply (Rmult_le_reg_r (exp ((1 / 2) * ln (INR X)))); [apply exp_pos |].
    change (Rabs (prime_rem_q q c_q X) * exp ((1 / 2) * ln (INR X)) <=
            exp (K * C_d) * exp ((beta - 1 + eps) * ln (INR X)) * exp ((1 / 2) * ln (INR X))).
    apply Rle_trans with (exp (lnB0 * calpha Qb lnBb Mb (beta_c X) * (rho_c X - Mr) / Qr)); [exact Hg |].
    rewrite (Rmult_assoc (exp (K * C_d))), <- exp_plus, <- exp_plus.
    replace (K * C_d + ((beta - 1 + eps) * ln (INR X) + (1 / 2) * ln (INR X)))
      with (K * C_d + (beta - 1 / 2 + eps) * ln (INR X)) by lra.
    destruct Hex as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq].
Qed.
