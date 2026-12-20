(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N03_PhaseCircleLine.v — The 1D Wrapped Angular Phase Circle S^1_theta.
    A Wt-bit cyclic SBP number line (Wt >= 2, Qt = 2^(Wt-2), Ht = 2^(Wt-1),
    Ft = 2^Wt) with virtual real-axis mirror between Ft - 1 and 0:
      - Midpoint phase angle: cyl_ang Wt t = 2*pi * ((t mod Ft) + 1/2) / Ft
      - Complex conjugate (theta |-> -theta)   : Wt-bit NOT (`not_sign Wt`)
      - Complex negation  (theta |-> theta+pi) : 1-bit MSB NOT (`not_msb Wt`)
      - Imag reflection   (theta |-> pi-theta) : (Wt-1)-bit sub-MSB NOT (`not_mult Wt`)
      - Quarter-turn +90  (theta |-> theta+pi/2): `(t + Qt) mod Ft`, order 4

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        N01_SignMirrorLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. PHASE CIRCLE TOPOLOGY & QUARTER-TURN ALGEBRA                           *)
(** ========================================================================= *)

Section PhaseCircleTopology.

  Variable Wt : Z.
  Hypothesis HWt : 2 <= Wt.

  Definition Qt : Z := 2 ^ (Wt - 2).
  Definition Ht : Z := 2 ^ (Wt - 1).
  Definition Ft : Z := 2 ^ Wt.

  Lemma Qt_pos : 0 < Qt.
  Proof using HWt. unfold Qt. apply Z.pow_pos_nonneg; lia. Qed.

  Lemma Ht_is_2Qt : Ht = 2 * Qt.
  Proof using HWt.
    unfold Ht, Qt.
    replace (Wt - 1) with (Z.succ (Wt - 2)) by lia.
    rewrite Z.pow_succ_r by lia. ring.
  Qed.

  Lemma Ft_is_4Qt : Ft = 4 * Qt.
  Proof using HWt.
    unfold Ft, Qt.
    replace Wt with ((Wt - 2) + 2) at 1 by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. ring.
  Qed.

  Lemma Ft_is_2Ht : Ft = 2 * Ht.
  Proof using HWt. pose proof Ht_is_2Qt. pose proof Ft_is_4Qt. lia. Qed.

  Definition is_phase_code (t : Z) : Prop := 0 <= t < Ft.

  Theorem phase_real_axis_virtual : forall t,
    (2 * t + 1) mod Ft <> 0 /\ Z.odd (2 * t + 1) = true.
  Proof.
    intros t. pose proof Qt_pos. pose proof Ft_is_4Qt.
    split.
    - intros Hmod. apply Z.mod_divide in Hmod; [| lia].
      destruct Hmod as [k Hk]. lia.
    - rewrite Z.odd_add, Z.odd_mul. reflexivity.
  Qed.

  Definition phase_rot90 (t : Z) : Z := (t + Qt) mod Ft.

  Theorem phase_rot90_laws : forall t,
    0 <= t < Ft ->
    phase_rot90 (phase_rot90 t) = not_msb Wt t /\
    phase_rot90 (phase_rot90 (phase_rot90 (phase_rot90 t))) = t /\
    not_mult Wt (phase_rot90 t) = phase_rot90 (not_sign Wt t).
  Proof.
    intros t Ht_b.
    pose proof Qt_pos as HQ. pose proof Ht_is_2Qt as HH. pose proof Ft_is_4Qt as HF.
    assert (Hstep : forall x, 0 <= x < Ft -> (x + Ht) mod Ft = not_msb Wt x).
    { intros x Hx. unfold not_msb, Ht in *.
      destruct (Z.ltb_spec x (2 ^ (Wt - 1))) as [Hlt | Hge].
      - rewrite Z.mod_small by lia.
        replace (x + 2 ^ (Wt - 1)) with (2 ^ (Wt - 1) + x) by ring.
        apply add_pow2_is_lxor; lia.
      - set (u := x - 2 ^ (Wt - 1)).
        assert (Hu : 0 <= u < 2 ^ (Wt - 1)) by (unfold u; lia).
        assert (Hxu : x = Z.lxor (2 ^ (Wt - 1)) u)
          by (replace x with (2 ^ (Wt - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
        replace (x + 2 ^ (Wt - 1)) with (u + 1 * Ft) by (unfold u; lia).
        rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
        rewrite Hxu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
    assert (Hsq : phase_rot90 (phase_rot90 t) = not_msb Wt t).
    { unfold phase_rot90. rewrite Zplus_mod_idemp_l.
      replace (t + Qt + Qt) with (t + Ht) by lia. apply Hstep; exact Ht_b. }
    assert (Hmsb_b : 0 <= not_msb Wt t < Ft).
    { rewrite <- Hsq. unfold phase_rot90. apply Z.mod_pos_bound; lia. }
    split; [exact Hsq | split].
    - rewrite Hsq. unfold phase_rot90. rewrite Zplus_mod_idemp_l.
      replace (not_msb Wt t + Qt + Qt) with (not_msb Wt t + Ht) by lia.
      rewrite Hstep by exact Hmsb_b.
      destruct (sbp_not_klein_four_group Wt t ltac:(lia)) as (_ & _ & Hinv & _).
      exact Hinv.
    - unfold phase_rot90, Qt, Ft in *.
      apply quarter_shift_conjugates_not_sign_to_not_mult; lia.
  Qed.

End PhaseCircleTopology.

(** ========================================================================= *)
(** 2. EXACT 0-ULP RADIAN SEMANTICS ON S^1_theta                              *)
(** ========================================================================= *)

Section PhaseCircleSemantics.

  Local Open Scope R_scope.

  Variable Wt : Z.
  Hypothesis HWt : (2 <= Wt)%Z.

  Definition cyl_ang (t : Z) : R :=
    2 * PI * (IZR (t mod Ft Wt) + / 2) / IZR (Ft Wt).

  Lemma Ft_R_pos : 0 < IZR (Ft Wt).
  Proof using HWt.
    apply IZR_lt. pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt). lia.
  Qed.

  Theorem phase_not_conj_trig : forall t,
    (0 <= t < Ft Wt)%Z ->
    cos (cyl_ang (not_sign Wt t)) = cos (cyl_ang t) /\
    sin (cyl_ang (not_sign Wt t)) = - sin (cyl_ang t).
  Proof.
    intros t Ht_c. pose proof Ft_R_pos as HFpos. unfold Ft in Ht_c.
    unfold not_sign.
    assert (Hsn : sbp_not Wt t = (Ft Wt - 1 - t)%Z)
      by (unfold Ft; apply sbp_not_is_complement; lia).
    rewrite Hsn. unfold cyl_ang.
    rewrite (Z.mod_small (Ft Wt - 1 - t) (Ft Wt)) by (unfold Ft; lia).
    rewrite (Z.mod_small t (Ft Wt)) by (unfold Ft; lia).
    set (a := 2 * PI * (IZR t + / 2) / IZR (Ft Wt)).
    assert (Hang : 2 * PI * (IZR (Ft Wt - 1 - t) + / 2) / IZR (Ft Wt) = - a + 2 * INR 1 * PI).
    { unfold a. cbn [INR]. rewrite !minus_IZR. field. lra. }
    rewrite Hang, cos_period, sin_period, cos_neg, sin_neg. split; reflexivity.
  Qed.

  Theorem phase_rot90_trig : forall t,
    (0 <= t < Ft Wt)%Z ->
    cos (cyl_ang (phase_rot90 Wt t)) = - sin (cyl_ang t) /\
    sin (cyl_ang (phase_rot90 Wt t)) = cos (cyl_ang t).
  Proof.
    intros t Ht_c.
    pose proof Ft_R_pos as HFpos.
    pose proof (Qt_pos Wt HWt) as HQp.
    pose proof (Ft_is_4Qt Wt HWt) as HF4.
    unfold phase_rot90, cyl_ang.
    rewrite Z.mod_mod by lia.
    rewrite (Z.mod_small t (Ft Wt)) by lia.
    set (a := 2 * PI * (IZR t + / 2) / IZR (Ft Wt)).
    assert (Hcos90 : cos (a + PI / 2) = - sin a)
      by (rewrite cos_plus, cos_PI2, sin_PI2; ring).
    assert (Hsin90 : sin (a + PI / 2) = cos a)
      by (rewrite sin_plus, cos_PI2, sin_PI2; ring).
    destruct (Z.ltb_spec (t + Qt Wt) (Ft Wt)) as [Hlt | Hge].
    - rewrite (Z.mod_small (t + Qt Wt) (Ft Wt)) by lia.
      assert (Hang : 2 * PI * (IZR (t + Qt Wt) + / 2) / IZR (Ft Wt) = a + PI / 2).
      { unfold a. rewrite HF4, plus_IZR, mult_IZR.
        assert (HQr : 0 < IZR (Qt Wt)) by (apply IZR_lt; lia). field. lra. }
      rewrite Hang, Hcos90, Hsin90. split; reflexivity.
    - replace (t + Qt Wt)%Z with ((t + Qt Wt - Ft Wt) + 1 * Ft Wt)%Z by ring.
      rewrite Z.mod_add by lia.
      rewrite (Z.mod_small (t + Qt Wt - Ft Wt) (Ft Wt)) by lia.
      assert (Hang : 2 * PI * (IZR (t + Qt Wt - Ft Wt) + / 2) / IZR (Ft Wt) =
                     (a + PI / 2 - 2 * PI)).
      { unfold a. rewrite HF4, minus_IZR, plus_IZR, !mult_IZR.
        assert (HQr : 0 < IZR (Qt Wt)) by (apply IZR_lt; lia). field. lra. }
      rewrite Hang.
      pose proof (cos_period (a + PI / 2 - 2 * PI) 1) as Hcp.
      pose proof (sin_period (a + PI / 2 - 2 * PI) 1) as Hsp.
      cbn [INR] in Hcp, Hsp.
      replace (a + PI / 2 - 2 * PI + 2 * 1 * PI) with (a + PI / 2) in Hcp, Hsp by ring.
      rewrite <- Hcp, <- Hsp, Hcos90, Hsin90. split; reflexivity.
  Qed.

  Theorem phase_not_neg_trig : forall t,
    (0 <= t < Ft Wt)%Z ->
    cos (cyl_ang (not_msb Wt t)) = - cos (cyl_ang t) /\
    sin (cyl_ang (not_msb Wt t)) = - sin (cyl_ang t).
  Proof.
    intros t Ht_c.
    destruct (phase_rot90_laws Wt HWt t Ht_c) as [Hsq _].
    rewrite <- Hsq.
    assert (Ht1 : (0 <= phase_rot90 Wt t < Ft Wt)%Z).
    { unfold phase_rot90. apply Z.mod_pos_bound.
      pose proof (Qt_pos Wt HWt); pose proof (Ft_is_4Qt Wt HWt); lia. }
    destruct (phase_rot90_trig (phase_rot90 Wt t) Ht1) as [Hc2 Hs2].
    destruct (phase_rot90_trig t Ht_c) as [Hc1 Hs1].
    rewrite Hc2, Hs2, Hc1, Hs1. split; ring.
  Qed.

  Theorem phase_not_imag_trig : forall t,
    (0 <= t < Ft Wt)%Z ->
    cos (cyl_ang (not_mult Wt t)) = - cos (cyl_ang t) /\
    sin (cyl_ang (not_mult Wt t)) = sin (cyl_ang t).
  Proof.
    intros t Ht_c.
    assert (Hm : not_mult Wt t = not_sign Wt (not_msb Wt t)).
    { unfold not_mult, not_sign, not_msb, sbp_not.
      rewrite <- (ones_xor_prev_is_msb Wt ltac:(lia)).
      apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
      destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.ones (Wt - 1)) i), (Z.testbit t i);
      reflexivity. }
    rewrite Hm.
    assert (Ht_neg : (0 <= not_msb Wt t < Ft Wt)%Z).
    { destruct (phase_rot90_laws Wt HWt t Ht_c) as [Hsq _].
      rewrite <- Hsq. unfold phase_rot90. apply Z.mod_pos_bound.
      pose proof (Qt_pos Wt HWt); pose proof (Ft_is_4Qt Wt HWt); lia. }
    destruct (phase_not_conj_trig (not_msb Wt t) Ht_neg) as [Hc1 Hs1].
    destruct (phase_not_neg_trig t Ht_c) as [Hc2 Hs2].
    rewrite Hc1, Hs1, Hc2, Hs2. split; ring.
  Qed.

End PhaseCircleSemantics.
