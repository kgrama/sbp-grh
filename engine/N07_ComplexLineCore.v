(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N07_ComplexLineCore.v — Topology & Bitwise Symmetry Group of L_C.

    Core discrete foundation for the 1D SBP complex number line [N07_ComplexLine]:
      1. Single-Line Topology, Virtual Unit-Circle Mirror & Spiral Order:
         - Packing `w = rho * 2^Wt + theta` (`cx_word`, `cx_rho`, `cx_theta`)
         - Partition into disk, exterior, and `4*Ft` sentinel rings
         - Virtual unit-circle mirror at `Hc - 1/2` (`cx_unit_circle_mirror_virtual`)
         - Monotone magnitude ordering & spiral carry (`cx_order_by_mag`, `cx_spiral_step`)
      2. Single-Word Bitwise Complex Symmetry Group (Zero Carry Chain):
         - Pure 1D bitmask XOR ops `cx_recip`, `cx_conj`, `cx_rad`, `cx_neg`, `cx_imag`
         - Top-2-bit quarter-turn `cx_rot90`
         - Commuting `(Z2)^3` Boolean group (`cx_not_boolean_group8`) and field laws

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        N01_SignMirrorLine N02_RadialLogLine N03_PhaseCircleLine
                        N04_GrayLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SINGLE-LINE COMPLEX TOPOLOGY, VIRTUAL UNIT CIRCLE & SPIRAL STEPPING    *)
(** ========================================================================= *)

Section ComplexLineTopology.

  Variables Wr Wt : Z.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition Wc : Z := Wr + Wt.
  Definition Hc : Z := 2 ^ (Wc - 1).
  Definition Fc : Z := 2 ^ Wc.

  Definition cx_word  (r t : Z) : Z := r * Ft Wt + t.
  Definition cx_rho   (w : Z)   : Z := w / Ft Wt.
  Definition cx_theta (w : Z)   : Z := w mod Ft Wt.

  Lemma Ft_pos_cx : 0 < Ft Wt.
  Proof using HWt. pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt). lia. Qed.

  Lemma Fc_is_Fr_Ft : Fc = Fr Wr * Ft Wt.
  Proof using HWr HWt. unfold Fc, Wc, Fr, Ft. apply Z.pow_add_r; lia. Qed.

  Lemma Hc_is_Hr_Ft : Hc = Hr Wr * Ft Wt.
  Proof using HWr HWt.
    unfold Hc, Wc, Hr, Ft.
    replace (Wr + Wt - 1) with ((Wr - 1) + Wt) by lia.
    apply Z.pow_add_r; lia.
  Qed.

  Lemma Fc_is_2Hc : Fc = 2 * Hc.
  Proof using HWr HWt.
    rewrite Fc_is_Fr_Ft, Hc_is_Hr_Ft.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr. unfold full in Hfr. lia.
  Qed.

  Lemma Hc_ge_4 : 4 <= Hc.
  Proof using HWr HWt.
    rewrite Hc_is_Hr_Ft. pose proof (Hr_ge_4 Wr HWr). pose proof Ft_pos_cx. nia.
  Qed.

  (** Exact single-word decomposition & round-trip. *)
  Theorem cx_word_decompose : forall w,
    w = cx_word (cx_rho w) (cx_theta w) /\
    0 <= cx_theta w < Ft Wt.
  Proof.
    intros w. pose proof Ft_pos_cx as HFt.
    unfold cx_word, cx_rho, cx_theta.
    split; [pose proof (Z.div_mod w (Ft Wt) ltac:(lia)); nia
           | apply Z.mod_pos_bound; exact HFt].
  Qed.

  Theorem cx_word_roundtrip : forall r t,
    0 <= t < Ft Wt ->
    cx_rho (cx_word r t) = r /\ cx_theta (cx_word r t) = t.
  Proof.
    intros r t Ht. pose proof Ft_pos_cx as HFt.
    unfold cx_word, cx_rho, cx_theta. split.
    - rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
    - rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small; lia.
  Qed.

  (** Code classes on the 1D complex number line L_C:
        - disk     : 2*Ft <= w <= Hc - 1         (0 < |z| < 1, MSB = 0)
        - exterior : Hc <= w <= Fc - 2*Ft - 1    (|z| > 1, MSB = 1)
        - sentinel : w < 2*Ft or Fc - 2*Ft <= w  (0, -inf, +inf, NaN rings) *)
  Definition is_cx_code     (w : Z) : Prop := 0 <= w < Fc.
  Definition is_cx_disk     (w : Z) : Prop := 2 * Ft Wt <= w <= Hc - 1.
  Definition is_cx_exterior (w : Z) : Prop := Hc <= w <= Fc - 2 * Ft Wt - 1.
  Definition is_cx_finite   (w : Z) : Prop := is_cx_disk w \/ is_cx_exterior w.
  Definition is_cx_sentinel (w : Z) : Prop :=
    is_cx_code w /\ (w < 2 * Ft Wt \/ Fc - 2 * Ft Wt <= w).

  Theorem cx_line_partition : forall w,
    is_cx_code w ->
    is_cx_sentinel w \/ is_cx_disk w \/ is_cx_exterior w.
  Proof.
    intros w Hw.
    unfold is_cx_code, is_cx_sentinel, is_cx_disk, is_cx_exterior in *.
    destruct (Z.ltb_spec w (2 * Ft Wt)); [left; split; [exact Hw | left; lia] |].
    destruct (Z.ltb_spec w Hc); [right; left; lia |].
    destruct (Z.ltb_spec w (Fc - 2 * Ft Wt)); [right; right; lia |].
    left; split; [exact Hw | right; lia].
  Qed.

  Theorem cx_classes_disjoint : forall w,
    ~ (is_cx_disk w /\ is_cx_exterior w) /\
    ~ (is_cx_finite w /\ is_cx_sentinel w).
  Proof.
    intros w.
    pose proof (Hr_ge_4 Wr HWr). pose proof Ft_pos_cx.
    pose proof Hc_is_Hr_Ft. pose proof Fc_is_2Hc.
    assert (H4 : 4 * Ft Wt <= Hc) by nia.
    unfold is_cx_finite, is_cx_disk, is_cx_exterior, is_cx_sentinel.
    split; [lia | intros [[Ha | Ha] [_ [Hb | Hb]]]; lia].
  Qed.

  Theorem cx_state_accounting :
    let disk_card := (Hr Wr - 2) * Ft Wt in
    let ext_card  := (Hr Wr - 2) * Ft Wt in
    let sent_card := 4 * Ft Wt in
    0 < disk_card /\
    disk_card = (Hc - 1) - 2 * Ft Wt + 1 /\
    ext_card = (Fc - 2 * Ft Wt - 1) - Hc + 1 /\
    disk_card + ext_card + sent_card = Fc.
  Proof.
    pose proof (Hr_ge_4 Wr HWr).
    pose proof Ft_pos_cx.
    pose proof Fc_is_Fr_Ft as Hfc.
    pose proof Hc_is_Hr_Ft as Hhc.
    pose proof Fc_is_2Hc as H2h.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr. unfold full in Hfr.
    repeat split; nia.
  Qed.

  (** Equivalence between 1D code intervals and radial/phase field bounds. *)
  Theorem cx_code_iff_fields : forall w,
    is_cx_code w <->
      is_rad_code Wr (cx_rho w) /\ is_phase_code Wt (cx_theta w).
  Proof.
    intros w. pose proof Ft_pos_cx as HFt. pose proof Fc_is_Fr_Ft as Hfc.
    destruct (cx_word_decompose w) as [Hw Ht].
    unfold is_cx_code, is_rad_code, is_phase_code, cx_word in *.
    split.
    - intros Hrng. split; [| exact Ht]. split.
      + destruct (Z.ltb_spec (cx_rho w) 0); [nia | lia].
      + destruct (Z.ltb_spec (cx_rho w) (Fr Wr)); [lia | nia].
    - intros [Hr_b _]. nia.
  Qed.

  Theorem cx_disk_exterior_iff_rad : forall w,
    (is_cx_disk w <-> is_rad_disk Wr (cx_rho w)) /\
    (is_cx_exterior w <-> is_rad_exterior Wr (cx_rho w)).
  Proof.
    intros w. pose proof Ft_pos_cx as HFt.
    pose proof Hc_is_Hr_Ft as Hhc. pose proof Fc_is_Fr_Ft as Hfc.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr.
    destruct (cx_word_decompose w) as [Hw Ht].
    unfold is_cx_disk, is_cx_exterior, is_rad_disk, is_rad_exterior,
           is_finite_neg, is_finite_pos, cx_word, full in *.
    split; split; nia.
  Qed.

  (** Virtual Unit-Circle Mirror Theorem:
      On L_C, the central virtual mirror at Hc - 1/2 carries no code
      (`disp2 Hc w` is always odd), separating |z| < 1 (MSB = 0) from |z| > 1 (MSB = 1). *)
  Theorem cx_unit_circle_mirror_virtual : forall w,
    disp2 Hc w <> 0 /\ Z.odd (disp2 Hc w) = true /\
    (is_cx_disk w -> w < Hc) /\
    (is_cx_exterior w -> Hc <= w).
  Proof.
    intros w. unfold disp2, full, is_cx_disk, is_cx_exterior.
    assert (Ew : 2 * w - (2 * Hc - 1) = 2 * (w - Hc) + 1) by ring.
    rewrite Ew. repeat split; try lia.
    rewrite Z.odd_add, Z.odd_mul. reflexivity.
  Qed.

  (** Monotone Magnitude Ordering: unsigned `<` on L_C orders by |z| first! *)
  Theorem cx_order_by_mag : forall w1 w2,
    cx_rho w1 < cx_rho w2 -> w1 < w2.
  Proof.
    intros w1 w2 Hlt.
    destruct (cx_word_decompose w1) as [H1 Ht1].
    destruct (cx_word_decompose w2) as [H2 Ht2].
    unfold cx_word in *. nia.
  Qed.

  (** Logarithmic Spiral Stepping Theorem:
      Stepping `w |-> w + 1` on L_C advances phase by +1 along the current
      constant-|z| circle, and at wraparound `theta = Ft - 1` carries cleanly
      into the next outward radial ring `(rho + 1, 0)`! *)
  Theorem cx_spiral_step : forall w,
    (cx_theta w < Ft Wt - 1 ->
       cx_rho (w + 1) = cx_rho w /\ cx_theta (w + 1) = cx_theta w + 1) /\
    (cx_theta w = Ft Wt - 1 ->
       cx_rho (w + 1) = cx_rho w + 1 /\ cx_theta (w + 1) = 0).
  Proof.
    intros w.
    destruct (cx_word_decompose w) as [Hw Ht].
    pose proof Ft_pos_cx as HFt.
    split; intros Hth.
    - assert (Hw1 : w + 1 = cx_word (cx_rho w) (cx_theta w + 1))
        by (unfold cx_word in *; lia).
      rewrite Hw1. apply cx_word_roundtrip; lia.
    - assert (Hw1 : w + 1 = cx_word (cx_rho w + 1) 0)
        by (unfold cx_word in *; lia).
      rewrite Hw1. apply cx_word_roundtrip; lia.
  Qed.

End ComplexLineTopology.

(** ========================================================================= *)
(** 2. SINGLE-WORD BITWISE COMPLEX SYMMETRY GROUP (ZERO CARRY CHAIN)          *)
(** ========================================================================= *)

Definition cx_recip (Wr Wt w : Z) : Z := sbp_not (Wr + Wt) w.
Definition cx_conj  (Wt w : Z)    : Z := Z.lxor (Z.ones Wt) w.
Definition cx_rad   (Wr Wt w : Z) : Z := Z.lxor (Z.shiftl (Z.ones Wr) Wt) w.
Definition cx_neg   (Wt w : Z)    : Z := Z.lxor (2 ^ (Wt - 1)) w.
Definition cx_imag  (Wt w : Z)    : Z := Z.lxor (Z.ones (Wt - 1)) w.
Definition cx_rot90 (Wt w : Z)    : Z :=
  cx_word Wt (cx_rho Wt w) (phase_rot90 Wt (cx_theta Wt w)).

Lemma shiftl_ones_xor_low_ones : forall Wr Wt,
  0 <= Wr -> 0 <= Wt ->
  Z.lxor (Z.shiftl (Z.ones Wr) Wt) (Z.ones Wt) = Z.ones (Wr + Wt).
Proof.
  intros Wr Wt HWr HWt. apply Z.bits_inj. intro i.
  destruct (Z.ltb_spec i 0) as [Hi | Hi];
    [rewrite !Z.testbit_neg_r by lia; reflexivity |].
  rewrite Z.lxor_spec.
  destruct (Z.ltb_spec i Wt) as [Hlt | Hge].
  - rewrite Z.shiftl_spec_low by lia.
    rewrite !Z.ones_spec_low by lia. reflexivity.
  - rewrite Z.shiftl_spec_high by lia.
    rewrite (Z.ones_spec_high Wt i) by lia.
    destruct (Z.ltb_spec i (Wr + Wt)) as [Hmid | Hhi].
    + rewrite !Z.ones_spec_low by lia. reflexivity.
    + rewrite !Z.ones_spec_high by lia. reflexivity.
Qed.

(** Commuting (Z2)^3 Complex Bitwise Symmetry Group on ALL integers `w : Z`! *)
Theorem cx_not_boolean_group8 : forall Wr Wt w,
  1 <= Wr -> 1 <= Wt ->
  cx_recip Wr Wt (cx_recip Wr Wt w) = w /\
  cx_conj  Wt (cx_conj  Wt w) = w /\
  cx_rad   Wr Wt (cx_rad   Wr Wt w) = w /\
  cx_neg   Wt (cx_neg   Wt w) = w /\
  cx_imag  Wt (cx_imag  Wt w) = w /\
  cx_rad   Wr Wt (cx_conj  Wt w) = cx_recip Wr Wt w /\
  cx_conj  Wt (cx_rad   Wr Wt w) = cx_recip Wr Wt w /\
  cx_conj  Wt (cx_neg   Wt w) = cx_imag Wt w /\
  cx_neg   Wt (cx_conj  Wt w) = cx_imag Wt w /\
  cx_conj  Wt (cx_imag  Wt w) = cx_neg Wt w.
Proof.
  intros Wr Wt w HWr HWt.
  unfold cx_recip, cx_conj, cx_rad, cx_neg, cx_imag, sbp_not.
  repeat split.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, shiftl_ones_xor_low_ones by lia; reflexivity.
  - rewrite <- Z.lxor_assoc, (Z.lxor_comm (Z.ones Wt)),
            shiftl_ones_xor_low_ones by lia; reflexivity.
  - rewrite <- Z.lxor_assoc, <- (ones_xor_prev_is_msb Wt HWt).
    apply Z.bits_inj; intro i; rewrite !Z.lxor_spec.
    destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.ones (Wt - 1)) i), (Z.testbit w i);
    reflexivity.
  - rewrite <- Z.lxor_assoc, <- (ones_xor_prev_is_msb Wt HWt).
    apply Z.bits_inj; intro i; rewrite !Z.lxor_spec.
    destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.ones (Wt - 1)) i), (Z.testbit w i);
    reflexivity.
  - rewrite <- Z.lxor_assoc, ones_xor_prev_is_msb by lia; reflexivity.
Qed.

Lemma lxor_lt_pow2 : forall W a b,
  0 <= W -> 0 <= a < 2 ^ W -> 0 <= b < 2 ^ W ->
  0 <= Z.lxor a b < 2 ^ W.
Proof.
  intros W a b HW Ha Hb.
  split; [apply Z.lxor_nonneg; lia |].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [-> | Hnz].
  - apply Z.pow_pos_nonneg; lia.
  - assert (Hnn : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
    assert (Hpos : 0 < Z.lxor a b) by lia.
    apply Z.log2_lt_pow2; [exact Hpos |].
    destruct (Z.ltb_spec (Z.log2 (Z.lxor a b)) W) as [Hlt | Hge]; [exact Hlt |].
    exfalso.
    pose proof (Z.bit_log2 (Z.lxor a b) Hpos) as Hbit.
    rewrite Z.lxor_spec in Hbit.
    rewrite (testbit_high_0 W a _ HW Ha Hge) in Hbit.
    rewrite (testbit_high_0 W b _ HW Hb Hge) in Hbit.
    discriminate.
Qed.

Lemma cx_lxor_low_fields : forall Wt m w,
  2 <= Wt -> 0 <= m < Ft Wt -> 0 <= w ->
  cx_rho Wt (Z.lxor m w) = cx_rho Wt w /\
  cx_theta Wt (Z.lxor m w) = Z.lxor m (cx_theta Wt w).
Proof.
  intros Wt m w HWt Hm Hw0.
  pose proof (Ft_pos_cx Wt HWt) as HFt.
  destruct (cx_word_decompose Wt HWt w) as [Hwd Hth].
  assert (Hr0 : 0 <= cx_rho Wt w).
  { unfold cx_word in Hwd. destruct (Z.ltb_spec (cx_rho Wt w) 0); [nia | lia]. }
  assert (Hpack : forall a b, 0 <= a -> 0 <= b < Ft Wt ->
    cx_word Wt a b = Z.lxor (Z.shiftl a Wt) b).
  { intros a b Ha Hb. unfold cx_word, Ft in *.
    rewrite Z.shiftl_mul_pow2 by lia.
    apply Z.add_nocarry_lxor. apply Z.bits_inj; intro i.
    destruct (Z.ltb_spec i 0) as [Hi | Hi];
      [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.land_spec, Z.testbit_0_l.
    destruct (Z.ltb_spec i Wt) as [Hlt | Hge].
    - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
    - rewrite (testbit_high_0 Wt b i ltac:(lia) Hb ltac:(lia)).
      destruct (Z.testbit (a * 2 ^ Wt) i); reflexivity. }
  assert (Hm_th_rng : 0 <= Z.lxor m (cx_theta Wt w) < Ft Wt)
    by (unfold Ft in *; apply lxor_lt_pow2; lia).
  assert (Heq : Z.lxor m w = cx_word Wt (cx_rho Wt w) (Z.lxor m (cx_theta Wt w))).
  { rewrite Hwd at 1. rewrite !Hpack by assumption.
    apply Z.bits_inj; intro i. rewrite !Z.lxor_spec.
    destruct (Z.testbit m i), (Z.testbit (Z.shiftl (cx_rho Wt w) Wt) i),
             (Z.testbit (cx_theta Wt w) i); reflexivity. }
  rewrite Heq. apply cx_word_roundtrip; lia.
Qed.

(** Field-level action of every single-word complex symmetry on `(cx_rho, cx_theta)`. *)
Theorem cx_symmetries_fields : forall Wr Wt w,
  3 <= Wr -> 2 <= Wt -> is_cx_code Wr Wt w ->
  (cx_rho Wt (cx_recip Wr Wt w) = not_sign Wr (cx_rho Wt w) /\
   cx_theta Wt (cx_recip Wr Wt w) = not_sign Wt (cx_theta Wt w)) /\
  (cx_rho Wt (cx_conj Wt w) = cx_rho Wt w /\
   cx_theta Wt (cx_conj Wt w) = not_sign Wt (cx_theta Wt w)) /\
  (cx_rho Wt (cx_rad Wr Wt w) = not_sign Wr (cx_rho Wt w) /\
   cx_theta Wt (cx_rad Wr Wt w) = cx_theta Wt w) /\
  (cx_rho Wt (cx_neg Wt w) = cx_rho Wt w /\
   cx_theta Wt (cx_neg Wt w) = not_msb Wt (cx_theta Wt w)) /\
  (cx_rho Wt (cx_imag Wt w) = cx_rho Wt w /\
   cx_theta Wt (cx_imag Wt w) = not_mult Wt (cx_theta Wt w)).
Proof.
  intros Wr Wt w HWr HWt Hw.
  pose proof (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [Hr_c Ht_c].
  unfold is_rad_code, is_phase_code, Fr, Ft in Hr_c, Ht_c.
  unfold is_cx_code, Fc, Wc in Hw.
  assert (HFt_pos : 0 < Ft Wt) by (apply Ft_pos_cx; lia).
  assert (Hones_Wt : 0 <= Z.ones Wt < Ft Wt)
    by (rewrite Z.ones_equiv; unfold Ft; lia).
  assert (Hpow_msb : 0 <= 2 ^ (Wt - 1) < Ft Wt).
  { unfold Ft. pose proof (Ft_is_2Ht Wt HWt) as H2. unfold Ft, Ht in H2.
    pose proof (Qt_pos Wt HWt). pose proof (Ht_is_2Qt Wt HWt). unfold Ht in *. lia. }
  assert (Hones_sub : 0 <= Z.ones (Wt - 1) < Ft Wt).
  { rewrite Z.ones_equiv. unfold Ft.
    pose proof (Ft_is_2Ht Wt HWt) as H2. unfold Ft, Ht in H2.
    pose proof (Qt_pos Wt HWt). pose proof (Ht_is_2Qt Wt HWt). unfold Ht in *. lia. }
  assert (Hrecip : cx_rho Wt (cx_recip Wr Wt w) = not_sign Wr (cx_rho Wt w) /\
                   cx_theta Wt (cx_recip Wr Wt w) = not_sign Wt (cx_theta Wt w)).
  { unfold cx_recip.
    rewrite (sbp_not_is_complement (Wr + Wt) w) by lia.
    destruct (cx_word_decompose Wt HWt w) as [Hwd _].
    assert (Hns_r : not_sign Wr (cx_rho Wt w) = 2 ^ Wr - 1 - cx_rho Wt w)
      by (unfold not_sign; apply sbp_not_is_complement; lia).
    assert (Hns_t : not_sign Wt (cx_theta Wt w) = 2 ^ Wt - 1 - cx_theta Wt w)
      by (unfold not_sign; apply sbp_not_is_complement; lia).
    assert (Hpow_add : 2 ^ (Wr + Wt) = 2 ^ Wr * 2 ^ Wt) by (apply Z.pow_add_r; lia).
    assert (Heq : 2 ^ (Wr + Wt) - 1 - w =
                  cx_word Wt (not_sign Wr (cx_rho Wt w)) (not_sign Wt (cx_theta Wt w))).
    { rewrite Hwd at 1. unfold cx_word, Ft in *. rewrite Hns_r, Hns_t, Hpow_add. ring. }
    rewrite Heq. apply cx_word_roundtrip; [lia | unfold Ft; lia]. }
  assert (Hconj : cx_rho Wt (cx_conj Wt w) = cx_rho Wt w /\
                  cx_theta Wt (cx_conj Wt w) = not_sign Wt (cx_theta Wt w)).
  { unfold cx_conj, not_sign, sbp_not. apply cx_lxor_low_fields; lia. }
  assert (Hrad : cx_rho Wt (cx_rad Wr Wt w) = not_sign Wr (cx_rho Wt w) /\
                 cx_theta Wt (cx_rad Wr Wt w) = cx_theta Wt w).
  { destruct (cx_not_boolean_group8 Wr Wt w ltac:(lia) ltac:(lia))
      as (_ & Hci & _ & _ & _ & Hrc & _).
    assert (Hr_eq : cx_rad Wr Wt w = cx_conj Wt (cx_recip Wr Wt w)).
    { unfold cx_rad, cx_conj, cx_recip, sbp_not.
      rewrite <- Z.lxor_assoc, <- (shiftl_ones_xor_low_ones Wr Wt ltac:(lia) ltac:(lia)).
      apply Z.bits_inj; intro i; rewrite !Z.lxor_spec.
      destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.shiftl (Z.ones Wr) Wt) i),
               (Z.testbit w i); reflexivity. }
    rewrite Hr_eq.
    assert (Hrec_nn : 0 <= cx_recip Wr Wt w)
      by (unfold cx_recip; pose proof (sbp_not_preserves_word_range (Wr + Wt) w ltac:(lia) Hw); lia).
    destruct (cx_lxor_low_fields Wt (Z.ones Wt) (cx_recip Wr Wt w) HWt Hones_Wt Hrec_nn) as [Hr1 Ht1].
    unfold cx_conj. rewrite Hr1, Ht1, (proj1 Hrecip), (proj2 Hrecip).
    split; [reflexivity |].
    unfold not_sign, sbp_not.
    rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity. }
  assert (Hneg : cx_rho Wt (cx_neg Wt w) = cx_rho Wt w /\
                 cx_theta Wt (cx_neg Wt w) = not_msb Wt (cx_theta Wt w)).
  { unfold cx_neg, not_msb. apply cx_lxor_low_fields; lia. }
  assert (Himag : cx_rho Wt (cx_imag Wt w) = cx_rho Wt w /\
                  cx_theta Wt (cx_imag Wt w) = not_mult Wt (cx_theta Wt w)).
  { unfold cx_imag, not_mult, sbp_not. apply cx_lxor_low_fields; lia. }
  repeat split; tauto.
Qed.

Theorem cx_rot90_laws : forall Wt w,
  2 <= Wt -> 0 <= w ->
  cx_rot90 Wt (cx_rot90 Wt w) = cx_neg Wt w /\
  cx_rot90 Wt (cx_rot90 Wt (cx_rot90 Wt (cx_rot90 Wt w))) = w /\
  cx_imag Wt (cx_rot90 Wt w) = cx_rot90 Wt (cx_conj Wt w).
Proof.
  intros Wt w HWt Hw0.
  pose proof (Ft_pos_cx Wt HWt) as HFt.
  destruct (cx_word_decompose Wt HWt w) as [Hwd Hth].
  destruct (phase_rot90_laws Wt HWt (cx_theta Wt w) Hth) as (Hsq & H4 & Hconj_rot).
  assert (Hr90_b : 0 <= phase_rot90 Wt (cx_theta Wt w) < Ft Wt)
    by (unfold phase_rot90; apply Z.mod_pos_bound; exact HFt).
  assert (Hr90_fields : cx_rho Wt (cx_rot90 Wt w) = cx_rho Wt w /\
                        cx_theta Wt (cx_rot90 Wt w) = phase_rot90 Wt (cx_theta Wt w))
    by (unfold cx_rot90; apply cx_word_roundtrip; assumption).
  assert (Hr0 : 0 <= cx_rho Wt w)
    by (unfold cx_word in Hwd; destruct (Z.ltb_spec (cx_rho Wt w) 0); [nia | lia]).
  assert (Hrot_nn : 0 <= cx_rot90 Wt w)
    by (unfold cx_rot90, cx_word; nia).
  assert (Hpow_msb : 0 <= 2 ^ (Wt - 1) < Ft Wt).
  { unfold Ft. pose proof (Ft_is_2Ht Wt HWt) as H2. unfold Ft, Ht in H2.
    pose proof (Qt_pos Wt HWt). pose proof (Ht_is_2Qt Wt HWt). unfold Ht in *. lia. }
  assert (Hones_Wt : 0 <= Z.ones Wt < Ft Wt) by (rewrite Z.ones_equiv; unfold Ft; lia).
  assert (Hones_sub : 0 <= Z.ones (Wt - 1) < Ft Wt).
  { rewrite Z.ones_equiv. unfold Ft.
    pose proof (Ft_is_2Ht Wt HWt) as H2. unfold Ft, Ht in H2.
    pose proof (Qt_pos Wt HWt). pose proof (Ht_is_2Qt Wt HWt). unfold Ht in *. lia. }
  assert (Hsq_all : forall u, 0 <= u -> cx_rot90 Wt (cx_rot90 Wt u) = cx_neg Wt u).
  { intros u Hu0.
    destruct (cx_word_decompose Wt HWt u) as [_ Huth].
    destruct (phase_rot90_laws Wt HWt (cx_theta Wt u) Huth) as [Husq _].
    assert (Hur90_b : 0 <= phase_rot90 Wt (cx_theta Wt u) < Ft Wt)
      by (unfold phase_rot90; apply Z.mod_pos_bound; exact HFt).
    destruct (cx_word_roundtrip Wt HWt (cx_rho Wt u) _ Hur90_b) as [Hur Hut].
    unfold cx_rot90 at 1. unfold cx_rot90 at 1 2. rewrite Hur, Hut, Husq.
    destruct (cx_word_decompose Wt HWt (cx_neg Wt u)) as [Hnw _].
    destruct (cx_lxor_low_fields Wt (2 ^ (Wt - 1)) u HWt Hpow_msb Hu0) as [Hnr Hnt].
    unfold cx_neg, not_msb in *. rewrite Hnw, Hnr, Hnt. reflexivity. }
  split; [apply Hsq_all; exact Hw0 | split].
  - rewrite (Hsq_all w Hw0).
    assert (Hneg_nn : 0 <= cx_neg Wt w) by (unfold cx_neg; apply Z.lxor_nonneg; lia).
    rewrite (Hsq_all _ Hneg_nn).
    unfold cx_neg. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  - destruct (cx_word_decompose Wt HWt (cx_imag Wt (cx_rot90 Wt w))) as [Hiw _].
    destruct (cx_lxor_low_fields Wt (Z.ones (Wt - 1)) (cx_rot90 Wt w) HWt Hones_sub Hrot_nn) as [Hir Hit].
    destruct (cx_lxor_low_fields Wt (Z.ones Wt) w HWt Hones_Wt Hw0) as [Hcr Hct].
    unfold cx_imag, cx_conj, not_mult, not_sign, sbp_not in *.
    rewrite Hiw, Hir, Hit, (proj1 Hr90_fields), (proj2 Hr90_fields), Hconj_rot.
    unfold cx_rot90. rewrite Hcr, Hct. reflexivity.
Qed.
