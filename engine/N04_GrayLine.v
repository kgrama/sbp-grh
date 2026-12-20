(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N04_GrayLine.v — The 1D Gray-Coded Number Line & Cyclic Gray Circle.
    Individual 1D Gray-code symmetry and 1-bit adjacency foundation (split from
    P00K_GrayPolarCylinder) for composition onto any line, plane, or cylinder:
      - `not_sign W`  in Gray space = 1-bit MSB flip (`not_msb W`)
      - `not_msb  W`  in Gray space = 2-bit top flip (`gray_flip_top2 W`)
      - `not_mult W`  in Gray space = 1-bit sub-MSB flip (`gray_flip_submsb W`)
      - `gray_circle_1bit_step`: every +1 step mod 2^W changes exactly 1 bit,
        including wraparound 2^W - 1 -> 0.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00C_Integers P00D_GrayAdder N01_SignMirrorLine.

Section GrayBitSymmetries.
  Open Scope Z_scope.

  Lemma testbit_high_0 : forall W x i,
    0 <= W -> 0 <= x < 2 ^ W -> W <= i ->
    Z.testbit x i = false.
  Proof.
    intros W x i HW [Hx0 HxW] Hi.
    destruct (Z.eq_dec x 0) as [-> | Hnz].
    - apply Z.testbit_0_l.
    - apply Z.bits_above_log2; [lia |].
      apply Z.lt_le_trans with W; [apply Z.log2_lt_pow2; lia | exact Hi].
  Qed.

  Lemma not_sign_bit_low : forall W x i,
    0 <= W -> 0 <= i < W ->
    Z.testbit (not_sign W x) i = negb (Z.testbit x i).
  Proof.
    intros W x i HW Hi. unfold not_sign, sbp_not.
    rewrite Z.lxor_spec, Z.ones_spec_low by lia.
    destruct (Z.testbit x i); reflexivity.
  Qed.

  Lemma not_sign_bit_high : forall W x i,
    0 <= W -> 0 <= x < 2 ^ W -> W <= i ->
    Z.testbit (not_sign W x) i = false.
  Proof.
    intros W x i HW Hx Hi. unfold not_sign, sbp_not.
    rewrite Z.lxor_spec, Z.ones_spec_high by lia.
    rewrite testbit_high_0 with (W := W) by lia.
    reflexivity.
  Qed.

  Theorem gray_not_sign_is_msb_flip : forall W x,
    1 <= W -> 0 <= x < 2 ^ W ->
    gray_encode (not_sign W x) = not_msb W (gray_encode x).
  Proof.
    intros W x HW Hx.
    unfold gray_encode, not_msb.
    apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite !Z.lxor_spec, !Z.shiftr_spec by lia.
    destruct (Z.ltb_spec i (W - 1)) as [Hlt | Hge].
    - rewrite !not_sign_bit_low by lia.
      rewrite Z.pow2_bits_false by lia.
      destruct (Z.testbit x i), (Z.testbit x (i + 1)); reflexivity.
    - destruct (Z.eq_dec i (W - 1)) as [-> | Hgt].
      + rewrite not_sign_bit_low by lia.
        rewrite (not_sign_bit_high W x (W - 1 + 1) ltac:(lia) Hx ltac:(lia)).
        rewrite (testbit_high_0 W x (W - 1 + 1) ltac:(lia) Hx ltac:(lia)).
        rewrite Z.pow2_bits_true by lia.
        destruct (Z.testbit x (W - 1)); reflexivity.
      + rewrite (not_sign_bit_high W x i ltac:(lia) Hx ltac:(lia)).
        rewrite (not_sign_bit_high W x (i + 1) ltac:(lia) Hx ltac:(lia)).
        rewrite (testbit_high_0 W x i ltac:(lia) Hx ltac:(lia)).
        rewrite (testbit_high_0 W x (i + 1) ltac:(lia) Hx ltac:(lia)).
        rewrite Z.pow2_bits_false by lia.
        reflexivity.
  Qed.

  Definition gray_flip_top2 (W g : Z) : Z :=
    Z.lxor (2 ^ (W - 1) + 2 ^ (W - 2)) g.

  Theorem gray_not_msb_is_top2_flip : forall W x,
    2 <= W ->
    gray_encode (not_msb W x) = gray_flip_top2 W (gray_encode x).
  Proof.
    intros W x HW.
    unfold gray_encode, not_msb, gray_flip_top2.
    assert (Hpow_xor : 2 ^ (W - 1) + 2 ^ (W - 2) = Z.lxor (2 ^ (W - 1)) (2 ^ (W - 2))).
    { apply add_pow2_is_lxor; [lia |].
      split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
    rewrite Hpow_xor.
    apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite !Z.lxor_spec, !Z.shiftr_spec, !Z.lxor_spec by lia.
    destruct (Z.eq_dec i (W - 1)) as [-> | H1].
    - rewrite Z.pow2_bits_true by lia.
      rewrite Z.pow2_bits_false by lia.
      rewrite Z.pow2_bits_false by lia.
      destruct (Z.testbit x (W - 1)), (Z.testbit x (W - 1 + 1)); reflexivity.
    - destruct (Z.eq_dec i (W - 2)) as [-> | H2].
      + replace (W - 2 + 1) with (W - 1) by lia.
        rewrite !Z.pow2_bits_true by lia.
        rewrite Z.pow2_bits_false by lia.
        destruct (Z.testbit x (W - 2)), (Z.testbit x (W - 1)); reflexivity.
      + rewrite !Z.pow2_bits_false by lia.
        destruct (Z.testbit x i), (Z.testbit x (i + 1)); reflexivity.
  Qed.

  Definition gray_flip_submsb (W g : Z) : Z :=
    Z.lxor (2 ^ (W - 2)) g.

  Theorem gray_not_mult_is_submsb_flip : forall W x,
    2 <= W -> 0 <= x < 2 ^ W ->
    gray_encode (not_mult W x) = gray_flip_submsb W (gray_encode x).
  Proof.
    intros W x HW Hx.
    assert (Hm : not_mult W x = not_sign W (not_msb W x)).
    { unfold not_mult, not_sign, not_msb, sbp_not.
      rewrite <- (ones_xor_prev_is_msb W ltac:(lia)).
      apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
      destruct (Z.testbit (Z.ones W) i), (Z.testbit (Z.ones (W - 1)) i), (Z.testbit x i);
      reflexivity. }
    assert (Hmsb_rng : 0 <= not_msb W x < 2 ^ W).
    { unfold not_msb.
      assert (HF : 2 ^ W = 2 * 2 ^ (W - 1)).
      { replace W with (Z.succ (W - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. ring. }
      destruct (Z.ltb_spec x (2 ^ (W - 1))) as [Hlt | Hge].
      - rewrite <- add_pow2_is_lxor by lia. lia.
      - set (u := x - 2 ^ (W - 1)).
        assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u; lia).
        assert (Hxu : x = Z.lxor (2 ^ (W - 1)) u)
          by (replace x with (2 ^ (W - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
        rewrite Hxu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. lia. }
    rewrite Hm.
    rewrite gray_not_sign_is_msb_flip by lia.
    rewrite gray_not_msb_is_top2_flip by lia.
    unfold not_msb, gray_flip_top2, gray_flip_submsb.
    assert (Hpow_xor : 2 ^ (W - 1) + 2 ^ (W - 2) = Z.lxor (2 ^ (W - 1)) (2 ^ (W - 2))).
    { apply add_pow2_is_lxor; [lia |].
      split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
    rewrite Hpow_xor, <- Z.lxor_assoc, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
    reflexivity.
  Qed.

  Lemma gray_encode_max : forall W,
    1 <= W -> gray_encode (2 ^ W - 1) = 2 ^ (W - 1).
  Proof.
    intros W HW.
    replace (2 ^ W - 1) with (not_sign W 0)
      by (unfold not_sign; rewrite sbp_not_is_complement by (pose proof (Z.pow_pos_nonneg 2 W ltac:(lia)); lia); lia).
    rewrite gray_not_sign_is_msb_flip by (pose proof (Z.pow_pos_nonneg 2 W ltac:(lia)); lia).
    unfold not_msb, gray_encode.
    change (Z.shiftr 0 1) with 0. rewrite Z.lxor_0_l, Z.lxor_0_r. reflexivity.
  Qed.

  Theorem gray_circle_1bit_step : forall W t,
    1 <= W -> 0 <= t < 2 ^ W ->
    let t_next := (t + 1) mod (2 ^ W) in
    let d := Z.lxor (gray_encode t) (gray_encode t_next) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros W t HW [Ht0 HtW] t_next d.
    destruct (Z.eq_dec t (2 ^ W - 1)) as [-> | Hne].
    - assert (Htn : t_next = 0).
      { unfold t_next. replace (2 ^ W - 1 + 1) with (2 ^ W) by ring.
        apply Z_mod_same_full. }
      unfold d. rewrite Htn, gray_encode_max by lia.
      change (gray_encode 0) with 0. rewrite Z.lxor_0_r.
      split; [pose proof (Z.pow_pos_nonneg 2 (W - 1) ltac:(lia)); lia |].
      replace (2 ^ (W - 1) - 1) with (Z.ones (W - 1)) by (rewrite Z.ones_equiv; reflexivity).
      apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.ltb_spec i (W - 1)) as [Hik | Hik].
      + rewrite Z.pow2_bits_false; [reflexivity | lia].
      + rewrite Z.ones_spec_high by lia. destruct (Z.testbit (2 ^ (W - 1)) i); reflexivity.
    - assert (Htn : t_next = t + 1) by (unfold t_next; apply Z.mod_small; lia).
      unfold d. rewrite Htn. apply gray_encode_1bit_step. exact Ht0.
  Qed.

End GrayBitSymmetries.
