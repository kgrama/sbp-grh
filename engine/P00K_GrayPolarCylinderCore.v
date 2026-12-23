(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00K_GrayPolarCylinderCore.v — Core Gray-Coded SBP Polar Mirror Cylinder
    and Bit-Plane Helpers, composed from N04_GrayLine and
    P00J_PolarMirrorCylinder (L_rho x S^1_theta).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00H_SignMirrorPlane P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder.
From SBP Require Export N04_GrayLine.

(** ========================================================================= *)
(** 1. BIT-PLANE, HALF-SPACE, AND PACKING HELPERS                             *)
(** ========================================================================= *)

Section GrayPolarBitHelpers.
  Open Scope Z_scope.

  (** Helper: any power of two has exact Hamming weight 1. *)
  Lemma pow2_is_1bit : forall k,
    0 <= k ->
    2 ^ k <> 0 /\ Z.land (2 ^ k) (2 ^ k - 1) = 0.
  Proof.
    intros k Hk.
    pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk) as Hpos.
    split; [lia |].
    replace (2 ^ k - 1) with (Z.ones k) by (rewrite Z.ones_equiv; reflexivity).
    apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z.ltb_spec i k) as [Hik | Hik].
    - rewrite Z.pow2_bits_false by lia. reflexivity.
    - rewrite Z.ones_spec_high by lia.
      destruct (Z.testbit (2 ^ k) i); reflexivity.
  Qed.

  (** Helper: two distinct powers of two occupy disjoint bit-planes and have
      exact Hamming weight 2 (clearing the lowest set bit leaves 2 ^ k). *)
  Lemma pow2_pair_disjoint_and_2bit : forall j k,
    0 <= j < k ->
    Z.land (2 ^ k) (2 ^ j) = 0 /\
    Z.lxor (2 ^ k) (2 ^ j) = 2 ^ k + 2 ^ j /\
    Z.land (2 ^ k + 2 ^ j) (2 ^ k + 2 ^ j - 1) = 2 ^ k.
  Proof.
    intros j k Hjk.
    pose proof (Z.pow_pos_nonneg 2 j ltac:(lia) ltac:(lia)) as Hpj.
    pose proof (Z.pow_lt_mono_r 2 j k ltac:(lia) ltac:(lia) ltac:(lia)) as Hlt.
    assert (Hadd : 2 ^ k + 2 ^ j = Z.lxor (2 ^ k) (2 ^ j)).
    { apply add_pow2_is_lxor; lia. }
    assert (Hsub : 2 ^ k + 2 ^ j - 1 = Z.lxor (2 ^ k) (Z.ones j)).
    { replace (2 ^ k + 2 ^ j - 1) with (2 ^ k + Z.ones j)
        by (rewrite Z.ones_equiv; lia).
      apply add_pow2_is_lxor; [lia | rewrite Z.ones_equiv; lia]. }
    split; [| split].
    - apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.eq_dec i k) as [-> | Hik].
      + rewrite (Z.pow2_bits_false j k) by lia.
        destruct (Z.testbit (2 ^ k) k); reflexivity.
      + rewrite (Z.pow2_bits_false k i) by lia. reflexivity.
    - symmetry. exact Hadd.
    - rewrite Hsub, Hadd.
      apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, !Z.lxor_spec.
      destruct (Z.eq_dec i k) as [-> | Hik].
      + rewrite (Z.pow2_bits_true k) by lia.
        rewrite (Z.pow2_bits_false j k) by lia.
        rewrite Z.ones_spec_high by lia.
        reflexivity.
      + rewrite (Z.pow2_bits_false k i) by lia. simpl.
        destruct (Z.ltb_spec i j) as [Hij | Hij].
        * rewrite (Z.pow2_bits_false j i) by lia. reflexivity.
        * rewrite Z.ones_spec_high by lia.
          destruct (Z.testbit (2 ^ j) i); reflexivity.
  Qed.

  (** Helper: MSB flip range, half-space swap, and exact XOR delta. *)
  Lemma not_msb_range_and_swap : forall W g,
    1 <= W -> 0 <= g < 2 ^ W ->
    0 <= not_msb W g < 2 ^ W /\
    (g < 2 ^ (W - 1) <-> 2 ^ (W - 1) <= not_msb W g) /\
    (2 ^ (W - 1) <= g <-> not_msb W g < 2 ^ (W - 1)) /\
    Z.lxor g (not_msb W g) = 2 ^ (W - 1).
  Proof.
    intros W g HW Hg.
    assert (HF : 2 ^ W = 2 * 2 ^ (W - 1))
      by (replace W with (Z.succ (W - 1)) at 1 by lia;
          rewrite Z.pow_succ_r by lia; ring).
    assert (Hxor : Z.lxor g (not_msb W g) = 2 ^ (W - 1)).
    { unfold not_msb.
      rewrite (Z.lxor_comm (2 ^ (W - 1)) g), <- Z.lxor_assoc,
              Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity. }
    unfold not_msb in *.
    destruct (Z.ltb_spec g (2 ^ (W - 1))) as [Hlt | Hge].
    - assert (Hres : Z.lxor (2 ^ (W - 1)) g = 2 ^ (W - 1) + g)
        by (symmetry; apply add_pow2_is_lxor; lia).
      repeat split; try exact Hxor; rewrite Hres; lia.
    - set (u := g - 2 ^ (W - 1)).
      assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u; lia).
      assert (Hgu : g = Z.lxor (2 ^ (W - 1)) u)
        by (replace g with (2 ^ (W - 1) + u) by (unfold u; lia);
            apply add_pow2_is_lxor; lia).
      assert (Hres : Z.lxor (2 ^ (W - 1)) g = u).
      { rewrite Hgu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
      repeat split; try exact Hxor; rewrite Hres; unfold u in *; lia.
  Qed.

  (** Helper: Gray encoding preserves the MSB half-space (sign/disk/hemisphere). *)
  Lemma gray_encode_preserves_half : forall W x,
    1 <= W -> 0 <= x < 2 ^ W ->
    (gray_encode x < 2 ^ (W - 1) <-> x < 2 ^ (W - 1)) /\
    (2 ^ (W - 1) <= gray_encode x <-> 2 ^ (W - 1) <= x).
  Proof.
    intros W x HW Hx.
    assert (Hg_rng : 0 <= gray_encode x < 2 ^ W)
      by (apply gray_encode_bound; lia).
    assert (HF : 2 ^ W = 2 * 2 ^ (W - 1))
      by (replace W with (Z.succ (W - 1)) at 1 by lia;
          rewrite Z.pow_succ_r by lia; ring).
    assert (Hmsb_bit : Z.testbit (gray_encode x) (W - 1) = Z.testbit x (W - 1)).
    { unfold gray_encode. rewrite Z.lxor_spec, Z.shiftr_spec by lia.
      replace (W - 1 + 1) with W by lia.
      rewrite (testbit_high_0 W x W ltac:(lia) Hx ltac:(lia)).
      destruct (Z.testbit x (W - 1)); reflexivity. }
    assert (Hbit_half : forall y, 0 <= y < 2 ^ W ->
      (Z.testbit y (W - 1) = false <-> y < 2 ^ (W - 1))).
    { intros y Hy. split.
      - intros Hbf.
        destruct (Z.ltb_spec y (2 ^ (W - 1))) as [Hlt | Hge]; [exact Hlt |].
        set (u := y - 2 ^ (W - 1)).
        assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u; lia).
        assert (Hyu : y = Z.lxor (2 ^ (W - 1)) u)
          by (replace y with (2 ^ (W - 1) + u) by (unfold u; lia);
              apply add_pow2_is_lxor; lia).
        rewrite Hyu, Z.lxor_spec, Z.pow2_bits_true in Hbf by lia.
        rewrite (testbit_high_0 (W - 1) u (W - 1) ltac:(lia) Hu ltac:(lia)) in Hbf.
        discriminate.
      - intros Hlt.
        apply (testbit_high_0 (W - 1) y (W - 1) ltac:(lia)); lia. }
    split.
    - rewrite <- (Hbit_half (gray_encode x) Hg_rng),
              <- (Hbit_half x Hx), Hmsb_bit.
      tauto.
    - split; intros Hge;
        destruct (Z.ltb_spec (gray_encode x) (2 ^ (W - 1))) as [Hgl | Hgg];
        destruct (Z.ltb_spec x (2 ^ (W - 1))) as [Hxl | Hxg];
        try lia.
      + apply (proj2 (Hbit_half x Hx)) in Hxl.
        rewrite <- Hmsb_bit in Hxl.
        apply (proj1 (Hbit_half (gray_encode x) Hg_rng)) in Hxl. lia.
      + apply (proj2 (Hbit_half (gray_encode x) Hg_rng)) in Hgl.
        rewrite Hmsb_bit in Hgl.
        apply (proj1 (Hbit_half x Hx)) in Hgl. lia.
  Qed.

  (** Helper: packed polar word expressed as disjoint shift-XOR. *)
  Lemma pack_polar_as_lxor : forall Wt a b,
    0 <= Wt -> 0 <= a -> 0 <= b < Ft Wt ->
    pack_polar Wt (a, b) = Z.lxor (Z.shiftl a Wt) b.
  Proof.
    intros Wt a b HWt Ha Hb.
    unfold pack_polar, Ft in *; simpl.
    rewrite Z.shiftl_mul_pow2 by lia.
    apply Z.add_nocarry_lxor. apply Z.bits_inj. intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z.ltb_spec i Wt) as [Hlt | Hge].
    - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
    - rewrite (testbit_high_0 Wt b i ltac:(lia) Hb ltac:(lia)).
      destruct (Z.testbit (a * 2 ^ Wt) i); reflexivity.
  Qed.

End GrayPolarBitHelpers.

(** ========================================================================= *)
(** 2. GRAY POLAR CYLINDER ENCODING, SYMMETRIES, AND 2-BIT RECIPROCAL         *)
(** ========================================================================= *)

Section GrayPolarCylinder.
  Open Scope Z_scope.

  Variables Wr_n Wt_n : nat.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition cyl_gray_encode (p : pt) : pt :=
    (gray_encode (fst p), gray_encode (snd p)).

  Definition cyl_gray_decode (g : pt) : pt :=
    (gray_decode Wr_n (fst g), gray_decode Wt_n (snd g)).

  Theorem cyl_gray_decode_encode : forall p,
    is_cyl_code Wr Wt p ->
    cyl_gray_decode (cyl_gray_encode p) = p.
  Proof.
    intros [r t] [Hr Ht].
    unfold cyl_gray_decode, cyl_gray_encode, is_rad_code, is_phase_code, Fr, Ft in *; simpl in *.
    rewrite !gray_decode_encode by assumption.
    reflexivity.
  Qed.

  Theorem cyl_gray_encode_in_range : forall p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (cyl_gray_encode p).
  Proof.
    intros [r t] [Hr Ht].
    unfold cyl_gray_encode, is_cyl_code, is_rad_code, is_phase_code, Fr, Ft in *; simpl in *.
    split; apply gray_encode_bound; lia.
  Qed.

  Definition gcyl_rad   (g : pt) : pt := (not_msb Wr (fst g), snd g).
  Definition gcyl_conj  (g : pt) : pt := (fst g, not_msb Wt (snd g)).
  Definition gcyl_recip (g : pt) : pt := (not_msb Wr (fst g), not_msb Wt (snd g)).
  Definition gcyl_neg   (g : pt) : pt := (fst g, gray_flip_top2 Wt (snd g)).
  Definition gcyl_imag  (g : pt) : pt := (fst g, gray_flip_submsb Wt (snd g)).

  Theorem cyl_gray_symmetries_exact : forall p,
    is_cyl_code Wr Wt p ->
    cyl_gray_encode (cyl_not_rad Wr p)      = gcyl_rad   (cyl_gray_encode p) /\
    cyl_gray_encode (cyl_not_conj Wt p)     = gcyl_conj  (cyl_gray_encode p) /\
    cyl_gray_encode (cyl_not_recip Wr Wt p) = gcyl_recip (cyl_gray_encode p) /\
    cyl_gray_encode (cyl_not_neg Wt p)      = gcyl_neg   (cyl_gray_encode p) /\
    cyl_gray_encode (cyl_not_imag Wt p)     = gcyl_imag  (cyl_gray_encode p).
  Proof.
    intros [r t] [Hr Ht].
    unfold is_rad_code, is_phase_code, Fr, Ft in *; simpl in *.
    unfold cyl_gray_encode, cyl_not_rad, cyl_not_conj, cyl_not_recip,
           cyl_not_neg, cyl_not_imag,
           gcyl_rad, gcyl_conj, gcyl_recip, gcyl_neg, gcyl_imag; simpl.
    rewrite (gray_not_sign_is_msb_flip Wr r ltac:(lia) Hr).
    rewrite (gray_not_sign_is_msb_flip Wt t ltac:(lia) Ht).
    rewrite (gray_not_msb_is_top2_flip Wt t HWt).
    rewrite (gray_not_mult_is_submsb_flip Wt t HWt Ht).
    repeat split; reflexivity.
  Qed.

  Theorem packed_gray_recip_is_2bit_xor : forall p,
    is_cyl_code Wr Wt p ->
    Z.lxor (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) (pack_polar Wt (cyl_gray_encode p)) =
      pack_polar Wt (cyl_gray_encode (cyl_not_recip Wr Wt p)).
  Proof.
    intros [r t] [Hr Ht].
    pose proof (cyl_gray_symmetries_exact (r, t) (conj Hr Ht)) as (_ & _ & Hrec & _).
    rewrite Hrec.
    destruct (cyl_gray_encode_in_range (r, t) (conj Hr Ht)) as [Hgr Hgt].
    unfold cyl_gray_encode, gcyl_recip, is_rad_code, is_phase_code, Ft, Fr in *; simpl in *.
    set (gr := gray_encode r) in *.
    set (gt := gray_encode t) in *.
    destruct (not_msb_range_and_swap Wr gr ltac:(lia) Hgr) as (Hgr_msb & _).
    destruct (not_msb_range_and_swap Wt gt ltac:(lia) Hgt) as (Hgt_msb & _).
    assert (Hmask : 2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1) =
                    Z.lxor (2 ^ (Wr + Wt - 1)) (2 ^ (Wt - 1))).
    { apply add_pow2_is_lxor; [lia |].
      split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
    rewrite !pack_polar_as_lxor by (unfold Ft; lia).
    unfold not_msb.
    rewrite Hmask, Z.shiftl_lxor.
    assert (Hsh : Z.shiftl (2 ^ (Wr - 1)) Wt = 2 ^ (Wr + Wt - 1)).
    { rewrite Z.shiftl_mul_pow2 by lia.
      rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite Hsh.
    apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
    destruct (Z.testbit (2 ^ (Wr + Wt - 1)) i),
             (Z.testbit (2 ^ (Wt - 1)) i),
             (Z.testbit (Z.shiftl gr Wt) i),
             (Z.testbit gt i); reflexivity.
  Qed.

End GrayPolarCylinder.

Open Scope Z_scope.
Example p00k_gray_polar32_check :
  let p := (0x8000, 0x0000) in
  let g := cyl_gray_encode p in
  g = (0xC000, 0x0000) /\
  cyl_gray_decode 16%nat 16%nat g = p /\
  Z.lxor 0x80008000 (pack_polar 16 g) = pack_polar 16 (cyl_gray_encode (cyl_not_recip 16 16 p)) /\
  Z.lxor (gray_encode 0xFFFF) (gray_encode 0x0000) = 0x8000 /\
  Z.lxor (gray_encode 0x7FFF) (gray_encode 0x8000) = 0x8000.
Proof. repeat split; cbv; reflexivity. Qed.
