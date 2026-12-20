(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00K_GrayPolarCylinder.v — The Gray-Coded SBP Polar Mirror Cylinder,
    composed from N04_GrayLine and P00J_PolarMirrorCylinder (L_rho x S^1_theta).

    All 1D Gray symmetry & cyclic adjacency theorems live in N04_GrayLine.v;
    this file lifts them directly onto the 2-line Polar Mirror Cylinder.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00H_SignMirrorPlane P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder.
From SBP Require Export N04_GrayLine.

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
    unfold cyl_gray_encode, gcyl_recip, pack_polar, not_msb,
           is_rad_code, is_phase_code, Ft, Fr in *; simpl in *.
    set (gr := gray_encode r) in *.
    set (gt := gray_encode t) in *.
    assert (Hmask : 2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1) = Z.lxor (2 ^ (Wr + Wt - 1)) (2 ^ (Wt - 1))).
    { apply add_pow2_is_lxor; [lia |].
      split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
    assert (Hpack_xor : forall a b, 0 <= a -> 0 <= b < 2 ^ Wt ->
      a * 2 ^ Wt + b = Z.lxor (Z.shiftl a Wt) b).
    { intros a b Ha Hb. rewrite Z.shiftl_mul_pow2 by lia.
      apply Z.add_nocarry_lxor. apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.ltb_spec i Wt) as [Hlt | Hge].
      - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
      - rewrite (testbit_high_0 Wt b i ltac:(lia) Hb ltac:(lia)).
        destruct (Z.testbit (a * 2 ^ Wt) i); reflexivity. }
    assert (Hgr_msb_rng : 0 <= Z.lxor (2 ^ (Wr - 1)) gr < 2 ^ Wr).
    { assert (HF : 2 ^ Wr = 2 * 2 ^ (Wr - 1))
        by (replace Wr with (Z.succ (Wr - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; ring).
      destruct (Z.ltb_spec gr (2 ^ (Wr - 1))) as [Hlt | Hge].
      - rewrite <- add_pow2_is_lxor by lia. lia.
      - set (u := gr - 2 ^ (Wr - 1)).
        assert (Hu : 0 <= u < 2 ^ (Wr - 1)) by (unfold u; lia).
        assert (Hgu : gr = Z.lxor (2 ^ (Wr - 1)) u)
          by (replace gr with (2 ^ (Wr - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
        rewrite Hgu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. lia. }
    assert (Hgt_msb_rng : 0 <= Z.lxor (2 ^ (Wt - 1)) gt < 2 ^ Wt).
    { assert (HF : 2 ^ Wt = 2 * 2 ^ (Wt - 1))
        by (replace Wt with (Z.succ (Wt - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; ring).
      destruct (Z.ltb_spec gt (2 ^ (Wt - 1))) as [Hlt | Hge].
      - rewrite <- add_pow2_is_lxor by lia. lia.
      - set (u := gt - 2 ^ (Wt - 1)).
        assert (Hu : 0 <= u < 2 ^ (Wt - 1)) by (unfold u; lia).
        assert (Hgu : gt = Z.lxor (2 ^ (Wt - 1)) u)
          by (replace gt with (2 ^ (Wt - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
        rewrite Hgu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. lia. }
    rewrite Hmask.
    rewrite !Hpack_xor by lia.
    rewrite Z.shiftl_lxor.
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
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** 2. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE GRAY POLAR CYLINDER        *)
(** ========================================================================= *)

Section GrayPolarCylinderMirrorInterceptBounds.
  Open Scope Z_scope.

  Variables Wr_n Wt_n : nat.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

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
  Lemma pack_polar_as_lxor : forall a b,
    0 <= a -> 0 <= b < Ft Wt ->
    pack_polar Wt (a, b) = Z.lxor (Z.shiftl a Wt) b.
  Proof.
    intros a b Ha Hb.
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

  (** 2.1 Gray radial mirror intercept (MSB 1-bit flip across virtual unit circle). *)

  Theorem gcyl_radial_mirror_intercept_bounds : forall p,
    is_cyl_code Wr Wt p ->
    let g     := cyl_gray_encode p in
    let g_rad := gcyl_rad Wr_n g in
    let p_dec := cyl_gray_decode Wr_n Wt_n g in
    let p_rad := cyl_gray_decode Wr_n Wt_n g_rad in
    let dr_g  := Z.lxor (fst g) (fst g_rad) in
    (* Exact Gray Hamming-1 / single-bit MSB flip on the radial coordinate *)
    g_rad = cyl_gray_encode (cyl_not_rad Wr p) /\
    dr_g = 2 ^ (Wr - 1) /\
    dr_g <> 0 /\
    Z.land dr_g (dr_g - 1) = 0 /\
    snd g_rad = snd g /\
    Z.lxor (pack_polar Wt g) (pack_polar Wt g_rad) = 2 ^ (Wr + Wt - 1) /\
    (* Exact binary-decoded radial intercept separation >= 1 and reflection symmetry *)
    p_dec = p /\
    p_rad = cyl_not_rad Wr p /\
    2 * fst p_dec - cyl_rad_intercept2 Wr <> 0 /\
    1 <= Z.abs (2 * fst p_dec - cyl_rad_intercept2 Wr) /\
    fst p_dec + fst p_rad = cyl_rad_intercept2 Wr /\
    2 * fst p_rad - cyl_rad_intercept2 Wr = - (2 * fst p_dec - cyl_rad_intercept2 Wr) /\
    Z.abs (2 * fst p_rad - cyl_rad_intercept2 Wr) =
      Z.abs (2 * fst p_dec - cyl_rad_intercept2 Wr) /\
    (* Gray radial MSB directly separates disk vs. exterior across the unit-circle intercept *)
    (is_cyl_disk Wr Wt p ->
       0 <= fst g < Hr Wr /\
       Hr Wr <= fst g_rad < Fr Wr /\
       -(2 * Hr Wr - 5) <= 2 * fst p_dec - cyl_rad_intercept2 Wr <= -1) /\
    (is_cyl_exterior Wr Wt p ->
       Hr Wr <= fst g < Fr Wr /\
       0 <= fst g_rad < Hr Wr /\
       1 <= 2 * fst p_dec - cyl_rad_intercept2 Wr <= 2 * Hr Wr - 5) /\
    (* Direct unit-circle seam crossing (Hr - 1 <-> Hr) is the exact radial MSB 1-bit flip *)
    Z.lxor (gray_encode (Hr Wr - 1)) (gray_encode (Hr Wr)) = 2 ^ (Wr - 1).
  Proof.
    intros [r t] [Hr_c Ht_c] g g_rad p_dec p_rad dr_g.
    pose proof (Hr_ge_4 Wr HWr) as H4.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    pose proof (cyl_gray_symmetries_exact Wr_n Wt_n HWr HWt (r, t) (conj Hr_c Ht_c))
      as (Hsym_rad & _).
    pose proof (cyl_gray_encode_in_range Wr_n Wt_n HWr HWt (r, t) (conj Hr_c Ht_c))
      as [Hgr_c Hgt_c].
    assert (Hrad_code : is_cyl_code Wr Wt (cyl_not_rad Wr (r, t))).
    { unfold is_cyl_code, is_rad_code, is_phase_code, cyl_not_rad, not_sign, Fr in *; simpl in *.
      split; [apply sbp_not_preserves_word_range; lia | exact Ht_c]. }
    assert (Hpdec : p_dec = (r, t))
      by (unfold p_dec, g; apply cyl_gray_decode_encode; exact (conj Hr_c Ht_c)).
    assert (Hprad : p_rad = cyl_not_rad Wr (r, t))
      by (unfold p_rad, g_rad, g; rewrite <- Hsym_rad;
          apply cyl_gray_decode_encode; exact Hrad_code).
    destruct (not_msb_range_and_swap Wr (gray_encode r) ltac:(lia) Hgr_c)
      as (Hgr_rad_rng & Hgr_swap1 & Hgr_swap2 & Hdr_eq).
    destruct (pow2_is_1bit (Wr - 1) ltac:(lia)) as [H1nz H1land].
    destruct (gray_encode_preserves_half Wr r ltac:(lia) Hr_c) as [Hhalf1 Hhalf2].
    pose proof (cyl_radial_mirror_intercept_bounds Wr Wt HWr (r, t))
      as (Hne & Habs & Hdisk_b & Hext_b).
    assert (Hpack_diff : Z.lxor (pack_polar Wt g) (pack_polar Wt g_rad) = 2 ^ (Wr + Wt - 1)).
    { unfold g, g_rad, cyl_gray_encode, gcyl_rad; simpl.
      rewrite !pack_polar_as_lxor
        by (unfold Wr, Wt, cyl_gray_encode, is_rad_code, is_phase_code, Fr, Ft in *; simpl in *; lia).
      assert (Hsh : Z.shiftl (2 ^ (Wr - 1)) Wt = 2 ^ (Wr + Wt - 1)).
      { rewrite Z.shiftl_mul_pow2 by lia.
        rewrite <- Z.pow_add_r by lia. f_equal. lia. }
      rewrite <- Hsh, <- Hdr_eq, Z.shiftl_lxor.
      fold Wr.
      apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
      destruct (Z.testbit (Z.shiftl (gray_encode r) Wt) i),
               (Z.testbit (Z.shiftl (not_msb Wr (gray_encode r)) Wt) i),
               (Z.testbit (gray_encode t) i); reflexivity. }
    assert (Hsum_rad : r + fst (cyl_not_rad Wr (r, t)) = cyl_rad_intercept2 Wr).
    { unfold cyl_not_rad, not_sign, cyl_rad_intercept2, is_rad_code, Fr, full in *; simpl in *.
      rewrite (sbp_not_is_complement Wr r) by lia. lia. }
    assert (Hseam : Z.lxor (gray_encode (Hr Wr - 1)) (gray_encode (Hr Wr)) = 2 ^ (Wr - 1)).
    { replace (Hr Wr) with (not_sign Wr (Hr Wr - 1)) at 2.
      - rewrite (gray_not_sign_is_msb_flip Wr (Hr Wr - 1) ltac:(lia)).
        + apply (proj2 (proj2 (proj2 (not_msb_range_and_swap Wr (gray_encode (Hr Wr - 1))
                    ltac:(lia) (gray_encode_bound Wr (Hr Wr - 1) ltac:(lia) ltac:(unfold Fr, full in *; lia)))))).
        + unfold Fr, full in *; lia.
      - unfold not_sign, Fr, full in *.
        rewrite (sbp_not_is_complement Wr (Hr Wr - 1)) by lia. lia. }
    assert (Hdr_g : dr_g = 2 ^ (Wr - 1))
      by (unfold dr_g, g, g_rad, cyl_gray_encode, gcyl_rad; simpl; fold Wr; exact Hdr_eq).
    split; [symmetry; exact Hsym_rad |].
    split; [exact Hdr_g |].
    split; [rewrite Hdr_g; exact H1nz |].
    split; [rewrite Hdr_g; exact H1land |].
    split; [reflexivity |].
    split; [exact Hpack_diff |].
    split; [exact Hpdec |].
    split; [exact Hprad |].
    rewrite Hpdec, Hprad. unfold cyl_not_rad in *; simp_pt.
    split; [exact Hne |].
    split; [exact Habs |].
    split; [exact Hsum_rad |].
    split; [rewrite <- Hsum_rad; ring |].
    split.
    - replace (2 * not_sign Wr r - cyl_rad_intercept2 Wr)
        with (- (2 * r - cyl_rad_intercept2 Wr)) by (rewrite <- Hsum_rad; ring).
      apply Z.abs_opp.
    - split; [| split].
      + intros Hdisk.
        destruct (Hdisk_b Hdisk) as (Hr_b & Hd_b & _).
        unfold g, g_rad, cyl_gray_encode, gcyl_rad, is_rad_code, Hr, Fr in *; simp_pt; fold Wr.
        split; [split; [exact (proj1 Hgr_c) | apply (proj2 Hhalf1); lia] |].
        split; [split; [apply (proj1 Hgr_swap1); apply (proj2 Hhalf1); lia | exact (proj2 Hgr_rad_rng)] | exact Hd_b].
      + intros Hext.
        destruct (Hext_b Hext) as (Hr_b & He_b & _).
        unfold g, g_rad, cyl_gray_encode, gcyl_rad, is_rad_code, Hr, Fr in *; simp_pt; fold Wr.
        split; [split; [apply (proj2 Hhalf2); lia | exact (proj2 Hgr_c)] |].
        split; [split; [exact (proj1 Hgr_rad_rng) | apply (proj1 Hgr_swap2); apply (proj2 Hhalf2); lia] | exact He_b].
      + exact Hseam.
  Qed.

  (** 2.2 Gray phase mirror intercept (conjugation, negation, imaginary-axis,
      and real-axis wrap-seam bounds on the Gray phase circle). *)

  Theorem gcyl_phase_mirror_intercept_bounds : forall p,
    is_cyl_code Wr Wt p ->
    let g      := cyl_gray_encode p in
    let g_conj := gcyl_conj Wt_n g in
    let g_neg  := gcyl_neg Wt_n g in
    let g_imag := gcyl_imag Wt_n g in
    let p_dec  := cyl_gray_decode Wr_n Wt_n g in
    let p_conj := cyl_gray_decode Wr_n Wt_n g_conj in
    let dt_conj := Z.lxor (snd g) (snd g_conj) in
    let dt_neg  := Z.lxor (snd g) (snd g_neg) in
    let dt_imag := Z.lxor (snd g) (snd g_imag) in
    (* Exact Hamming transition bounds across the phase mirrors *)
    g_conj = cyl_gray_encode (cyl_not_conj Wt p) /\
    dt_conj = 2 ^ (Wt - 1) /\
    dt_conj <> 0 /\
    Z.land dt_conj (dt_conj - 1) = 0 /\
    fst g_conj = fst g /\
    Z.lxor (pack_polar Wt g) (pack_polar Wt g_conj) = 2 ^ (Wt - 1) /\
    g_neg = cyl_gray_encode (cyl_not_neg Wt p) /\
    dt_neg = 2 ^ (Wt - 1) + 2 ^ (Wt - 2) /\
    dt_neg <> 0 /\
    Z.land dt_neg (dt_neg - 1) = 2 ^ (Wt - 1) /\
    g_imag = cyl_gray_encode (cyl_not_imag Wt p) /\
    dt_imag = 2 ^ (Wt - 2) /\
    dt_imag <> 0 /\
    Z.land dt_imag (dt_imag - 1) = 0 /\
    (* Real-axis wrap-seam crossing (Ft - 1 -> 0) is the exact phase MSB 1-bit flip *)
    Z.lxor (gray_encode (Ft Wt - 1)) (gray_encode 0) = 2 ^ (Wt - 1) /\
    (* Decoded phase offset & virtual real-axis intercept bounds *)
    p_dec = p /\
    p_conj = cyl_not_conj Wt p /\
    2 * snd p_dec - cyl_phase_intercept2 Wt <> 0 /\
    1 <= Z.abs (2 * snd p_dec - cyl_phase_intercept2 Wt) <= cyl_phase_intercept2 Wt /\
    1 <= 2 * snd p_dec + 1 <= 2 * Ft Wt - 1 /\
    (2 * snd p_dec + 1) mod Ft Wt <> 0 /\
    snd p_dec + snd p_conj = cyl_phase_intercept2 Wt /\
    2 * snd p_conj - cyl_phase_intercept2 Wt = - (2 * snd p_dec - cyl_phase_intercept2 Wt) /\
    (* Gray phase MSB directly separates upper vs. lower half-circle *)
    (is_cyl_upper_half Wr Wt p ->
       0 <= snd g < Ht Wt /\
       Ht Wt <= snd g_conj < Ft Wt /\
       - cyl_phase_intercept2 Wt <= 2 * snd p_dec - cyl_phase_intercept2 Wt <= -1) /\
    (is_cyl_lower_half Wr Wt p ->
       Ht Wt <= snd g < Ft Wt /\
       0 <= snd g_conj < Ht Wt /\
       1 <= 2 * snd p_dec - cyl_phase_intercept2 Wt <= cyl_phase_intercept2 Wt).
  Proof.
    intros [r t] [Hr_c Ht_c] g g_conj g_neg g_imag p_dec p_conj dt_conj dt_neg dt_imag.
    pose proof (cyl_gray_symmetries_exact Wr_n Wt_n HWr HWt (r, t) (conj Hr_c Ht_c))
      as (_ & Hsym_conj & _ & Hsym_neg & Hsym_imag).
    pose proof (cyl_gray_encode_in_range Wr_n Wt_n HWr HWt (r, t) (conj Hr_c Ht_c))
      as [Hgr_c Hgt_c].
    assert (Hconj_code : is_cyl_code Wr Wt (cyl_not_conj Wt (r, t))).
    { unfold is_cyl_code, is_rad_code, is_phase_code, cyl_not_conj, not_sign, Ft in *; simpl in *.
      split; [exact Hr_c | apply sbp_not_preserves_word_range; lia]. }
    assert (Hpdec : p_dec = (r, t))
      by (unfold p_dec, g; apply cyl_gray_decode_encode; exact (conj Hr_c Ht_c)).
    assert (Hpconj : p_conj = cyl_not_conj Wt (r, t))
      by (unfold p_conj, g_conj, g; rewrite <- Hsym_conj;
          apply cyl_gray_decode_encode; exact Hconj_code).
    destruct (not_msb_range_and_swap Wt (gray_encode t) ltac:(lia) Hgt_c)
      as (Hgt_conj_rng & Hgt_swap1 & Hgt_swap2 & Hdt_conj).
    destruct (pow2_is_1bit (Wt - 1) ltac:(lia)) as [H1t_nz H1t_land].
    destruct (pow2_is_1bit (Wt - 2) ltac:(lia)) as [H2t_nz H2t_land].
    destruct (pow2_pair_disjoint_and_2bit (Wt - 2) (Wt - 1) ltac:(lia))
      as (_ & _ & Htop2_land).
    destruct (gray_encode_preserves_half Wt t ltac:(lia) Ht_c) as [Hhalf1 Hhalf2].
    assert (Hdt_neg : dt_neg = 2 ^ (Wt - 1) + 2 ^ (Wt - 2)).
    { unfold dt_neg, g, g_neg, cyl_gray_encode, gcyl_neg, gray_flip_top2; simpl; fold Wt.
      rewrite (Z.lxor_comm (2 ^ (Wt - 1) + 2 ^ (Wt - 2)) (gray_encode t)),
              <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity. }
    assert (Hdt_neg_nz : dt_neg <> 0).
    { rewrite Hdt_neg.
      pose proof (Z.pow_pos_nonneg 2 (Wt - 1) ltac:(lia) ltac:(lia)).
      pose proof (Z.pow_pos_nonneg 2 (Wt - 2) ltac:(lia) ltac:(lia)).
      lia. }
    assert (Hdt_imag : dt_imag = 2 ^ (Wt - 2)).
    { unfold dt_imag, g, g_imag, cyl_gray_encode, gcyl_imag, gray_flip_submsb; simpl; fold Wt.
      rewrite (Z.lxor_comm (2 ^ (Wt - 2)) (gray_encode t)),
              <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity. }
    assert (Hpack_diff : Z.lxor (pack_polar Wt g) (pack_polar Wt g_conj) = 2 ^ (Wt - 1)).
    { unfold g, g_conj, cyl_gray_encode, gcyl_conj; simpl.
      rewrite !pack_polar_as_lxor
        by (unfold Wr, Wt, cyl_gray_encode, is_rad_code, is_phase_code, Fr, Ft in *; simpl in *; lia).
      rewrite <- Hdt_conj.
      fold Wt.
      apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
      destruct (Z.testbit (Z.shiftl (gray_encode r) Wt) i),
               (Z.testbit (gray_encode t) i),
               (Z.testbit (not_msb Wt (gray_encode t)) i); reflexivity. }
    assert (Hwrap : Z.lxor (gray_encode (Ft Wt - 1)) (gray_encode 0) = 2 ^ (Wt - 1)).
    { unfold Ft. rewrite gray_encode_max by lia.
      change (gray_encode 0) with 0. rewrite Z.lxor_0_r. reflexivity. }
    pose proof (cyl_phase_mirror_intercept_bounds Wr Wt HWt (r, t))
      as (Hne & _ & Hcode_b).
    destruct (Hcode_b (conj Hr_c Ht_c))
      as (Hsum_t & Hrefl_t & Habs_t & Hodd_t & Hmod_t & _ & _ & Hup_b & Hlo_b).
    assert (Hdt_conj_eq : dt_conj = 2 ^ (Wt - 1))
      by (unfold dt_conj, g, g_conj, cyl_gray_encode, gcyl_conj; simpl; fold Wt; exact Hdt_conj).
    split; [symmetry; exact Hsym_conj |].
    split; [exact Hdt_conj_eq |].
    split; [rewrite Hdt_conj_eq; exact H1t_nz |].
    split; [rewrite Hdt_conj_eq; exact H1t_land |].
    split; [reflexivity |].
    split; [exact Hpack_diff |].
    split; [symmetry; exact Hsym_neg |].
    split; [exact Hdt_neg |].
    split; [exact Hdt_neg_nz |].
    split; [rewrite Hdt_neg; exact Htop2_land |].
    split; [symmetry; exact Hsym_imag |].
    split; [exact Hdt_imag |].
    split; [rewrite Hdt_imag; exact H2t_nz |].
    split; [rewrite Hdt_imag; exact H2t_land |].
    split; [exact Hwrap |].
    split; [exact Hpdec |].
    split; [exact Hpconj |].
    rewrite Hpdec, Hpconj. simp_pt.
    split; [exact Hne |].
    split; [exact Habs_t |].
    split; [exact Hodd_t |].
    split; [exact Hmod_t |].
    split; [exact Hsum_t |].
    split; [exact Hrefl_t |].
    split.
    - intros Hup.
      pose proof (Hup_b Hup) as Hub.
      destruct Hup as [_ Ht_up].
      unfold g, g_conj, cyl_gray_encode, gcyl_conj, is_phase_code, Ht, Ft in *; simp_pt; fold Wt.
      split; [split; [exact (proj1 Hgt_c) | apply (proj2 Hhalf1); lia] |].
      split; [split; [apply (proj1 Hgt_swap1); apply (proj2 Hhalf1); lia | exact (proj2 Hgt_conj_rng)] | exact Hub].
    - intros Hlo.
      pose proof (Hlo_b Hlo) as Hlb.
      destruct Hlo as [_ Ht_lo].
      unfold g, g_conj, cyl_gray_encode, gcyl_conj, is_phase_code, Ht, Ft in *; simp_pt; fold Wt.
      split; [split; [apply (proj2 Hhalf2); lia | exact (proj2 Hgt_c)] |].
      split; [split; [exact (proj1 Hgt_conj_rng) | apply (proj1 Hgt_swap2); apply (proj2 Hhalf2); lia] | exact Hlb].
  Qed.

  (** 2.3 Distinctness & bit-plane orthogonality of Gray radial vs. phase
      mirror intercepts. *)

  Theorem gcyl_mirror_intercepts_distinct_and_orthogonal :
    (* Orthogonal packed Gray bit-planes: radial MSB vs. phase MSB *)
    let mr := 2 ^ (Wr + Wt - 1) in
    let mt := 2 ^ (Wt - 1) in
    Z.land mr mt = 0 /\
    mt < mr /\
    mr <> mt /\
    Z.lxor mr mt = mr + mt /\
    Z.land (mr + mt) (mr + mt - 1) = mr /\
    (* Coordinate-level orthogonality on Gray points *)
    (forall g,
       snd (gcyl_rad Wr_n g) = snd g /\
       fst (gcyl_conj Wt_n g) = fst g) /\
    (* Strict distinctness of mirror images on every encoded cylinder point *)
    (forall p,
       is_cyl_code Wr Wt p ->
       let g := cyl_gray_encode p in
       gcyl_rad Wr_n g <> g /\
       gcyl_conj Wt_n g <> g /\
       gcyl_rad Wr_n g <> gcyl_conj Wt_n g /\
       gcyl_recip Wr_n Wt_n g <> g /\
       gcyl_recip Wr_n Wt_n g <> gcyl_rad Wr_n g /\
       gcyl_recip Wr_n Wt_n g <> gcyl_conj Wt_n g /\
       pack_polar Wt (gcyl_rad Wr_n g) <> pack_polar Wt (gcyl_conj Wt_n g)) /\
    (* Decoded intercept constants *)
    (-1 < cyl_rad_intercept2 Wr) /\
    (Wr <> Wt -> cyl_rad_intercept2 Wr <> cyl_phase_intercept2 Wt).
  Proof.
    intros mr mt.
    destruct (pow2_pair_disjoint_and_2bit (Wt - 1) (Wr + Wt - 1) ltac:(lia))
      as (Hdisj & Hxor & H2bit).
    pose proof (Z.pow_lt_mono_r 2 (Wt - 1) (Wr + Wt - 1) ltac:(lia) ltac:(lia) ltac:(lia))
      as Hlt.
    pose proof (cyl_mirror_intercepts_distinct_and_orthogonal Wr Wt HWr HWt)
      as (_ & _ & Hrad_pos & Hneq_int).
    split; [exact Hdisj |].
    split; [exact Hlt |].
    split; [lia |].
    split; [exact Hxor |].
    split; [exact H2bit |].
    split; [intros [gr gt]; split; reflexivity |].
    split; [| split; [exact Hrad_pos | exact Hneq_int]].
    intros p Hp g.
    pose proof (cyl_gray_encode_in_range Wr_n Wt_n HWr HWt p Hp) as [Hgr Hgt].
    destruct (not_msb_range_and_swap Wr (fst g) ltac:(lia) Hgr)
      as (_ & _ & _ & Hdr).
    destruct (not_msb_range_and_swap Wt (snd g) ltac:(lia) Hgt)
      as (_ & _ & _ & Hdt).
    pose proof (Z.pow_pos_nonneg 2 (Wr - 1) ltac:(lia) ltac:(lia)) as Hpr.
    pose proof (Z.pow_pos_nonneg 2 (Wt - 1) ltac:(lia) ltac:(lia)) as Hpt.
    assert (Hr_ne : not_msb Wr (fst g) <> fst g).
    { intro Heq. rewrite Heq, Z.lxor_nilpotent in Hdr. lia. }
    assert (Ht_ne : not_msb Wt (snd g) <> snd g).
    { intro Heq. rewrite Heq, Z.lxor_nilpotent in Hdt. lia. }
    destruct (gcyl_radial_mirror_intercept_bounds p Hp)
      as (_ & _ & _ & _ & _ & Hpk_rad & _).
    destruct (gcyl_phase_mirror_intercept_bounds p Hp)
      as (_ & _ & _ & _ & _ & Hpk_conj & _).
    unfold gcyl_rad, gcyl_conj, gcyl_recip in *.
    repeat split.
    - intro Heq. apply Hr_ne. exact (f_equal fst Heq).
    - intro Heq. apply Ht_ne. exact (f_equal snd Heq).
    - intro Heq. apply Hr_ne. exact (f_equal fst Heq).
    - intro Heq. apply Hr_ne. exact (f_equal fst Heq).
    - intro Heq. apply Ht_ne. exact (f_equal snd Heq).
    - intro Heq. apply Hr_ne. exact (f_equal fst Heq).
    - intro Heq. unfold g in Heq. rewrite Heq in Hpk_rad. rewrite Hpk_rad in Hpk_conj. lia.
  Qed.

  (** 2.4 Combined Gray finite-cylinder intercept sandwich bounds. *)

  Theorem gcyl_finite_intercept_sandwich_bounds : forall p,
    is_cyl_finite Wr Wt p ->
    let g     := cyl_gray_encode p in
    let g_rec := gcyl_recip Wr_n Wt_n g in
    let p_dec := cyl_gray_decode Wr_n Wt_n g in
    let p_rec := cyl_gray_decode Wr_n Wt_n g_rec in
    let dr    := Z.abs (2 * fst p_dec - cyl_rad_intercept2 Wr) in
    let dt    := Z.abs (2 * snd p_dec - cyl_phase_intercept2 Wt) in
    (* Gray-domain & packed bounds *)
    is_cyl_code Wr Wt g /\
    is_cyl_code Wr Wt g_rec /\
    0 <= pack_polar Wt g < 2 ^ (Wr + Wt) /\
    0 <= pack_polar Wt g_rec < 2 ^ (Wr + Wt) /\
    Z.lxor (pack_polar Wt g) (pack_polar Wt g_rec) = 2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1) /\
    (* Decoded finite-cylinder coordinate & intercept sandwich bounds *)
    p_dec = p /\
    p_rec = cyl_not_recip Wr Wt p /\
    is_cyl_finite Wr Wt p_rec /\
    2 <= fst p_dec <= 2 * Hr Wr - 3 /\
    0 <= snd p_dec <= Ft Wt - 1 /\
    1 <= dr <= 2 * Hr Wr - 5 /\
    1 <= dt <= Ft Wt - 1 /\
    1 <= 2 * snd p_dec + 1 <= 2 * Ft Wt - 1 /\
    2 <= dr + dt <= (2 * Hr Wr - 5) + (Ft Wt - 1) /\
    Z.abs (2 * fst p_rec - cyl_rad_intercept2 Wr) = dr /\
    Z.abs (2 * snd p_rec - cyl_phase_intercept2 Wt) = dt.
  Proof.
    intros p Hfin g g_rec p_dec p_rec dr dt.
    assert (Hcode : is_cyl_code Wr Wt p).
    { destruct p as [r t]. destruct Hfin as [Hfr Ht_c].
      pose proof (Hr_ge_4 Wr HWr) as H4.
      pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
      unfold is_rad_finite in Hfr.
      apply (proj1 (is_finite_line_bounds (Hr Wr) r H4)) in Hfr.
      unfold is_cyl_code, is_rad_code, is_phase_code, Fr, full in *; simpl in *.
      split; [lia | exact Ht_c]. }
    pose proof (cyl_not_preserves_finite_and_swaps_disk Wr Wt p HWr HWt Hfin)
      as (_ & _ & Hfin_rec & _).
    assert (Hrec_code : is_cyl_code Wr Wt (cyl_not_recip Wr Wt p)).
    { destruct p as [r t]. destruct Hcode as [Hr_c Ht_c].
      unfold is_cyl_code, is_rad_code, is_phase_code, cyl_not_recip, not_sign, Fr, Ft in *; simpl in *.
      split; apply sbp_not_preserves_word_range; lia. }
    pose proof (cyl_gray_symmetries_exact Wr_n Wt_n HWr HWt p Hcode)
      as (_ & _ & Hsym_rec & _).
    pose proof (cyl_gray_encode_in_range Wr_n Wt_n HWr HWt p Hcode) as Hg_code.
    assert (Hgrec_code : is_cyl_code Wr Wt g_rec).
    { unfold g_rec, g. rewrite <- Hsym_rec.
      apply cyl_gray_encode_in_range; assumption. }
    destruct (unpack_pack_polar Wr Wt HWr HWt g Hg_code) as [Hpk_g _].
    destruct (unpack_pack_polar Wr Wt HWr HWt g_rec Hgrec_code) as [Hpk_grec _].
    assert (Hpk_xor : Z.lxor (pack_polar Wt g) (pack_polar Wt g_rec) =
                      2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)).
    { pose proof (packed_gray_recip_is_2bit_xor Wr_n Wt_n HWr HWt p Hcode) as Hpx.
      rewrite Hsym_rec in Hpx.
      change (Z.of_nat Wr_n) with Wr in Hpx.
      change (Z.of_nat Wt_n) with Wt in Hpx.
      fold g g_rec in Hpx.
      rewrite <- Hpx.
      rewrite (Z.lxor_comm (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) (pack_polar Wt g)),
              <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
      reflexivity. }
    assert (Hpdec : p_dec = p)
      by (unfold p_dec, g; apply cyl_gray_decode_encode; assumption).
    assert (Hprec : p_rec = cyl_not_recip Wr Wt p)
      by (unfold p_rec, g_rec, g; rewrite <- Hsym_rec;
          apply cyl_gray_decode_encode; assumption).
    pose proof (cyl_finite_intercept_sandwich_bounds Wr Wt HWr HWt p Hfin)
      as (Hr_b & Ht_b & Hdr_b & Hdt_b & Hodd_b & Hsum_b & Hrec_r & Hrec_t).
    split; [exact Hg_code |].
    split; [exact Hgrec_code |].
    split; [exact Hpk_g |].
    split; [exact Hpk_grec |].
    split; [exact Hpk_xor |].
    split; [exact Hpdec |].
    split; [exact Hprec |].
    unfold dr, dt.
    rewrite Hpdec, Hprec.
    split; [exact Hfin_rec |].
    split; [exact Hr_b |].
    split; [exact Ht_b |].
    split; [exact Hdr_b |].
    split; [exact Hdt_b |].
    split; [exact Hodd_b |].
    split; [exact Hsum_b |].
    split; [exact Hrec_r | exact Hrec_t].
  Qed.

End GrayPolarCylinderMirrorInterceptBounds.
