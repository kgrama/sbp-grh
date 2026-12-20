(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N01_SignMirrorLine.v — The 1D SBP Number Line with Virtual Sign &
    Multiplicative Mirrors and its Klein Four-Group of Bitwise NOT Inversions.

    Individual 1D number-line foundation (split from P00H/P00I) for composition
    into planes (P00H, P00I), cylinders (P00J), and rebase structures (P00M).

    On a W-bit SBP number line (half = 2^(W-1), quarter = 2^(W-2), full = 2^W):
      - not_sign W c = Z.lxor (Z.ones W) c         (NOT all W bits [W-1:0])
      - not_mult W c = Z.lxor (Z.ones (W - 1)) c   (NOT sub-MSB bits [W-2:0], keep MSB)
      - not_msb  W c = Z.lxor (2 ^ (W - 1)) c      (NOT MSB [W-1] only = not_sign o not_mult)

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00C_Integers
                        P00E_NumberLineOps P00F_TwoReadings.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. BITWISE NOT ON A W-BIT SBP LINE (ZERO CARRY CHAIN)                     *)
(** ========================================================================= *)

Definition sbp_not (W c : Z) : Z := Z.lxor (Z.ones W) c.

Theorem sbp_not_involutive : forall W c,
  sbp_not W (sbp_not W c) = c.
Proof.
  intros W c. unfold sbp_not.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l.
  reflexivity.
Qed.

Theorem sbp_not_bit : forall W c i,
  0 <= i < W ->
  Z.testbit (sbp_not W c) i = negb (Z.testbit c i).
Proof.
  intros W c i Hi. unfold sbp_not.
  rewrite Z.lxor_spec, Z.ones_spec_low by lia.
  destruct (Z.testbit c i); reflexivity.
Qed.

Theorem sbp_not_high_bit : forall W c i,
  0 <= W -> W <= i ->
  Z.testbit (sbp_not W c) i = Z.testbit c i.
Proof.
  intros W c i HW Hi. unfold sbp_not.
  rewrite Z.lxor_spec, Z.ones_spec_high by lia.
  destruct (Z.testbit c i); reflexivity.
Qed.

Theorem sbp_not_is_complement : forall W c,
  0 <= W -> 0 <= c < 2 ^ W ->
  sbp_not W c = (2 ^ W - 1) - c.
Proof.
  intros W c HW Hc. unfold sbp_not.
  rewrite Z.ones_equiv.
  symmetry. apply ones_sub_is_lxor; assumption.
Qed.

Theorem sbp_not_preserves_word_range : forall W c,
  0 <= W -> 0 <= c < 2 ^ W ->
  0 <= sbp_not W c < 2 ^ W.
Proof.
  intros W c HW Hc.
  rewrite sbp_not_is_complement by assumption.
  lia.
Qed.

Theorem sbp_neg_is_guarded_not : forall W H c,
  2 <= W -> H = 2 ^ (W - 1) ->
  0 <= c < full H -> c <> c_zero -> c <> c_nan H ->
  sbp_neg H c = sbp_not W c.
Proof.
  intros W H c HW HH Hc H0 Hn.
  assert (Hfull : full H = 2 ^ W).
  { unfold full. rewrite HH.
    replace W with (Z.succ (W - 1)) at 2 by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  rewrite (neg_off_sentinels H c H0 Hn).
  rewrite sbp_not_is_complement by lia.
  lia.
Qed.

(** ========================================================================= *)
(** 2. FINITE LINE BOUNDS & MSB SIGN CLASSIFICATION                           *)
(** ========================================================================= *)

Definition is_finite_line (half c : Z) : Prop :=
  is_finite_neg half c \/ is_finite_pos half c.

Lemma is_finite_line_bounds : forall half c,
  4 <= half ->
  (is_finite_line half c <-> 2 <= c <= full half - 3).
Proof.
  intros half c Hh.
  unfold is_finite_line, is_finite_neg, is_finite_pos, full.
  lia.
Qed.

Lemma line_pos_neg_iff_msb : forall half c,
  4 <= half -> is_finite_line half c ->
  (is_finite_pos half c <-> sign_by_position half c = true) /\
  (is_finite_neg half c <-> sign_by_position half c = false).
Proof.
  intros half c Hh Hfin.
  apply (proj1 (is_finite_line_bounds half c Hh)) in Hfin.
  unfold is_finite_pos, is_finite_neg, sign_by_position, full in *.
  destruct (Z.leb_spec half c) as [Hge | Hlt].
  - split; split; intros Hc; try reflexivity; try discriminate; destruct Hc || idtac; lia.
  - split; split; intros Hc; try reflexivity; try discriminate; destruct Hc || idtac; lia.
Qed.

(** ========================================================================= *)
(** 3. KLEIN FOUR-GROUP OF BITWISE NOT INVERSIONS ON ONE SBP LINE             *)
(** ========================================================================= *)

Definition not_sign (W c : Z) : Z := sbp_not W c.
Definition not_mult (W c : Z) : Z := sbp_not (W - 1) c.
Definition not_msb  (W c : Z) : Z := Z.lxor (2 ^ (W - 1)) c.

Lemma ones_xor_prev_is_msb : forall W,
  1 <= W -> Z.lxor (Z.ones W) (Z.ones (W - 1)) = 2 ^ (W - 1).
Proof.
  intros W HW. apply Z.bits_inj. intros i.
  destruct (Z.ltb_spec i 0) as [Hi | Hi];
    [rewrite !Z.testbit_neg_r by lia; reflexivity |].
  rewrite Z.lxor_spec.
  destruct (Z.ltb_spec i (W - 1)) as [Hlow | Hge].
  - rewrite !Z.ones_spec_low by lia.
    rewrite Z.pow2_bits_false by lia. reflexivity.
  - destruct (Z.eq_dec i (W - 1)) as [-> | Hhi].
    + rewrite Z.ones_spec_low by lia.
      rewrite Z.ones_spec_high by lia.
      rewrite Z.pow2_bits_true by lia. reflexivity.
    + rewrite !Z.ones_spec_high by lia.
      rewrite Z.pow2_bits_false by lia. reflexivity.
Qed.

Theorem sbp_not_klein_four_group : forall W c,
  1 <= W ->
  not_sign W (not_sign W c) = c /\
  not_mult W (not_mult W c) = c /\
  not_msb W (not_msb W c) = c /\
  not_sign W (not_mult W c) = not_msb W c /\
  not_mult W (not_sign W c) = not_msb W c.
Proof.
  intros W c HW.
  unfold not_sign, not_mult, not_msb, sbp_not.
  repeat split.
  - apply sbp_not_involutive.
  - apply sbp_not_involutive.
  - rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity.
  - rewrite <- Z.lxor_assoc, ones_xor_prev_is_msb by lia; reflexivity.
  - rewrite <- Z.lxor_assoc, (Z.lxor_comm (Z.ones (W - 1))), ones_xor_prev_is_msb by lia; reflexivity.
Qed.

Theorem not_mult_bits_and_sign_invariance : forall W c i,
  1 <= W -> 0 <= i < W - 1 ->
  Z.testbit (not_mult W c) i = negb (Z.testbit c i) /\
  Z.testbit (not_mult W c) (W - 1) = Z.testbit c (W - 1).
Proof.
  intros W c i HW Hi. unfold not_mult.
  split.
  - apply sbp_not_bit; lia.
  - apply sbp_not_high_bit; lia.
Qed.

Theorem not_mult_arithmetic_on_halves : forall I L W c,
  2 <= I -> 2 <= L -> W = I + L ->
  let H := W.msb I L in
  (0 <= c < H ->
     not_mult W c = (H - 1) - c /\
     not_mult W c = (2 * W.neg_one I L + 1) - c /\
     0 <= not_mult W c < H) /\
  (H <= c < W.full I L ->
     not_mult W c = (3 * H - 1) - c /\
     not_mult W c = (2 * W.one I L - 1) - c /\
     H <= not_mult W c < W.full I L).
Proof.
  intros I L W c HI HL HW H.
  assert (HH : H = 2 ^ (W - 1))
    by (unfold H; rewrite W.msb_is_the_top_bit by lia; f_equal; lia).
  pose proof (W.full_split I L HI) as Hfs.
  pose proof (W.half_split I HI) as Hhs.
  pose proof (W.span_split I HI) as Hss.
  assert (H2one : 2 * W.one I L = 3 * H).
  { unfold W.one, W.word, W.idx_one, H, W.msb. rewrite Hhs. ring. }
  assert (H2neg : 2 * W.neg_one I L + 1 = H - 1).
  { unfold W.neg_one. rewrite Hfs. fold H. lia. }
  split; intros Hc.
  - assert (Hm : not_mult W c = (H - 1) - c).
    { unfold not_mult. rewrite sbp_not_is_complement by lia. lia. }
    rewrite Hm. repeat split; lia.
  - set (u := c - H).
    assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u; lia).
    assert (Hc_xor : c = Z.lxor (2 ^ (W - 1)) u).
    { replace c with (2 ^ (W - 1) + u) by (unfold u; lia).
      apply add_pow2_is_lxor; lia. }
    assert (Hm_u : sbp_not (W - 1) u = (2 ^ (W - 1) - 1) - u)
      by (apply sbp_not_is_complement; lia).
    assert (Hm : not_mult W c = 2 ^ (W - 1) + ((2 ^ (W - 1) - 1) - u)).
    { unfold not_mult, sbp_not in *.
      rewrite Hc_xor.
      replace (Z.lxor (Z.ones (W - 1)) (Z.lxor (2 ^ (W - 1)) u))
        with (Z.lxor (2 ^ (W - 1)) (Z.lxor (Z.ones (W - 1)) u))
        by (rewrite <- !Z.lxor_assoc, (Z.lxor_comm (Z.ones (W - 1)) (2 ^ (W - 1))); reflexivity).
      rewrite Hm_u. symmetry. apply add_pow2_is_lxor; lia. }
    unfold u in Hm. rewrite <- HH in Hm.
    rewrite Hm. repeat split; lia.
Qed.

Theorem not_mult_flanks_and_interior : forall I L W,
  2 <= I -> 2 <= L -> W = I + L ->
  let H := W.msb I L in
  not_mult W (W.one I L - 1) = W.one I L /\
  not_mult W (W.one I L) = W.one I L - 1 /\
  not_mult W (W.neg_one I L) = W.neg_one I L + 1 /\
  not_mult W (W.neg_one I L + 1) = W.neg_one I L /\
  (forall c, H + 2 <= c <= W.top I L ->
     H + 2 <= not_mult W c <= W.top I L) /\
  (forall c, 2 <= c <= H - 3 ->
     2 <= not_mult W c <= H - 3).
Proof.
  intros I L W HI HL HW H.
  pose proof (W.one_is_a_finite_positive I L HI HL) as Hone.
  pose proof (W.neg_one_is_a_finite_negative I L HI HL) as Hnone.
  pose proof (W.rdx_ge_4 L HL) as Hr.
  pose proof (W.quarter_ge_1 I HI) as Hq.
  pose proof (W.full_split I L HI) as Hfs.
  assert (Hon_gap : W.one I L - H = W.quarter I * W.rdx L)
    by (unfold W.one, H, W.msb, W.word, W.idx_one; ring).
  assert (H4q : 4 <= W.quarter I * W.rdx L) by nia.
  destruct (not_mult_arithmetic_on_halves I L W (W.one I L - 1) HI HL HW) as [_ Hp1].
  destruct (not_mult_arithmetic_on_halves I L W (W.one I L) HI HL HW) as [_ Hp2].
  destruct (not_mult_arithmetic_on_halves I L W (W.neg_one I L) HI HL HW) as [Hn1 _].
  destruct (not_mult_arithmetic_on_halves I L W (W.neg_one I L + 1) HI HL HW) as [Hn2 _].
  unfold H, W.top in *.
  destruct (Hp1 ltac:(lia)) as [_ [E1 _]].
  destruct (Hp2 ltac:(lia)) as [_ [E2 _]].
  destruct (Hn1 ltac:(lia)) as [_ [E3 _]].
  destruct (Hn2 ltac:(lia)) as [_ [E4 _]].
  split; [lia | split; [lia | split; [lia | split; [lia | split]]]].
  - intros c Hc.
    destruct (not_mult_arithmetic_on_halves I L W c HI HL HW) as [_ Hpc].
    destruct (Hpc ltac:(unfold W.top in *; lia)) as [Ec _]. lia.
  - intros c Hc.
    destruct (not_mult_arithmetic_on_halves I L W c HI HL HW) as [Hnc _].
    destruct (Hnc ltac:(lia)) as [Ec _]. lia.
Qed.

Section VirtualMultMirrorValue.
  Local Open Scope R_scope.

  Definition val_mid (I L w : Z) : R :=
    exp ((IZR (w - W.one I L) + / 2) / IZR (W.rdx L)).

  Theorem not_mult_is_exact_reciprocal : forall I L W c,
    (2 <= I)%Z -> (2 <= L)%Z -> W = (I + L)%Z ->
    (W.msb I L <= c < W.full I L)%Z ->
    val_mid I L (not_mult W c) = / val_mid I L c /\
    W.val I L (not_mult W c) = exp (- / IZR (W.rdx L)) / W.val I L c.
  Proof.
    intros I L W c HI HL HW Hc.
    pose proof (W.rdx_R_pos L HL) as HR.
    destruct (not_mult_arithmetic_on_halves I L W c HI HL HW) as [_ Hpc].
    destruct (Hpc Hc) as [_ [Em _]].
    rewrite Em. split.
    - unfold val_mid. rewrite <- exp_Ropp. f_equal.
      replace (2 * W.one I L - 1 - c - W.one I L)%Z
        with (- (c - W.one I L) - 1)%Z by ring.
      rewrite minus_IZR, opp_IZR. field. lra.
    - unfold W.val, Rdiv at 2. rewrite <- exp_Ropp, <- exp_plus. f_equal.
      replace (2 * W.one I L - 1 - c - W.one I L)%Z
        with (-1 - (c - W.one I L))%Z by ring.
      rewrite minus_IZR. field. lra.
  Qed.
End VirtualMultMirrorValue.

Theorem quarter_shift_conjugates_not_sign_to_not_mult : forall W c,
  2 <= W -> 0 <= c < 2 ^ W ->
  let Q := 2 ^ (W - 2) in
  let F := 2 ^ W in
  not_mult W ((c + Q) mod F) = (not_sign W c + Q) mod F.
Proof.
  intros W c HW Hc Q F.
  assert (HQpos : 0 < Q) by (unfold Q; apply Z.pow_pos_nonneg; lia).
  assert (HH : 2 ^ (W - 1) = 2 * Q).
  { replace (W - 1) with (Z.succ (W - 2)) by lia.
    rewrite Z.pow_succ_r by lia. unfold Q; ring. }
  assert (HF : F = 4 * Q).
  { unfold F. replace W with ((W - 2) + 2) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 2) with 4. unfold Q; ring. }
  assert (Hns : not_sign W c = F - 1 - c)
    by (unfold not_sign; apply sbp_not_is_complement; lia).
  rewrite Hns.
  destruct (Z.ltb_spec c Q) as [Hc1 | Hc1].
  - rewrite (Z.mod_small (c + Q) F) by lia.
    unfold not_mult.
    rewrite sbp_not_is_complement by lia.
    replace (F - 1 - c + Q) with ((Q - 1 - c) + 1 * F) by lia.
    rewrite Z.mod_add by lia.
    rewrite Z.mod_small by lia. lia.
  - destruct (Z.ltb_spec c (3 * Q)) as [Hc2 | Hc2].
    + rewrite (Z.mod_small (c + Q) F) by lia.
      rewrite (Z.mod_small (F - 1 - c + Q) F) by lia.
      set (u := c + Q - 2 ^ (W - 1)).
      assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u; lia).
      assert (Hxor : c + Q = Z.lxor (2 ^ (W - 1)) u).
      { replace (c + Q) with (2 ^ (W - 1) + u) by (unfold u; lia).
        apply add_pow2_is_lxor; lia. }
      unfold not_mult, sbp_not.
      rewrite Hxor.
      replace (Z.lxor (Z.ones (W - 1)) (Z.lxor (2 ^ (W - 1)) u))
        with (Z.lxor (2 ^ (W - 1)) (sbp_not (W - 1) u))
        by (unfold sbp_not; rewrite <- !Z.lxor_assoc, (Z.lxor_comm (Z.ones (W - 1)) (2 ^ (W - 1))); reflexivity).
      rewrite sbp_not_is_complement by lia.
      rewrite <- add_pow2_is_lxor by lia.
      unfold u; lia.
    + replace (c + Q) with ((c - 3 * Q) + 1 * F) by lia.
      rewrite Z.mod_add by lia.
      rewrite (Z.mod_small (c - 3 * Q) F) by lia.
      rewrite (Z.mod_small (F - 1 - c + Q) F) by lia.
      unfold not_mult.
      rewrite sbp_not_is_complement by lia. lia.
Qed.

(** ========================================================================= *)
(** 4. 1D MIRROR AXIS, TOP-2-BIT 4-CHAMBER GROUP & SIGN-TO-MULT AXIS SEAM     *)
(** ========================================================================= *)

Inductive MirrorAxis := AxSign | AxMult.

Definition axis_not (W : Z) (k : MirrorAxis) (c : Z) : Z :=
  match k with
  | AxSign => not_sign W c
  | AxMult => not_mult W c
  end.

Definition line_chamber2 (W c : Z) : bool * bool :=
  (Z.testbit c (W - 1), Z.testbit c (W - 2)).

Theorem not_sign_and_mult_flip_chamber_bits : forall W c,
  2 <= W ->
  line_chamber2 W (not_sign W c) =
    (negb (fst (line_chamber2 W c)), negb (snd (line_chamber2 W c))) /\
  line_chamber2 W (not_mult W c) =
    (fst (line_chamber2 W c), negb (snd (line_chamber2 W c))) /\
  line_chamber2 W (not_msb W c) =
    (negb (fst (line_chamber2 W c)), snd (line_chamber2 W c)).
Proof.
  intros W c HW.
  unfold line_chamber2, not_sign, not_mult, not_msb; simpl.
  rewrite !(sbp_not_bit W c) by lia.
  rewrite (sbp_not_bit (W - 1) c (W - 2)) by lia.
  rewrite (sbp_not_high_bit (W - 1) c (W - 1)) by lia.
  rewrite !Z.lxor_spec, Z.pow2_bits_true, Z.pow2_bits_false by lia.
  destruct (Z.testbit c (W - 1)), (Z.testbit c (W - 2));
  repeat split; reflexivity.
Qed.

Definition line_not_group (W : Z) (s m : bool) (c : Z) : Z :=
  let c1 := if s then not_sign W c else c in
  if m then not_mult W c1 else c1.

Lemma line_not_group_transitive :
  forall W c (t1 t0 : bool),
  2 <= W ->
  exists s m : bool,
    line_chamber2 W (line_not_group W s m c) = (t1, t0).
Proof.
  intros W c t1 t0 HW.
  destruct (line_chamber2 W c) as [b1 b0] eqn:Ec.
  exists (xorb b1 t1), (xorb (xorb b0 (xorb b1 t1)) t0).
  unfold line_not_group.
  destruct (not_sign_and_mult_flip_chamber_bits W c HW) as [Hs [Hm _]].
  destruct (not_sign_and_mult_flip_chamber_bits W (not_sign W c) HW) as [_ [Hms _]].
  rewrite Ec in Hs, Hm; cbn [fst snd] in Hs, Hm.
  rewrite Hs in Hms; cbn [fst snd] in Hms.
  destruct b1, b0, t1, t0; simpl;
  rewrite ?Hms, ?Hs, ?Hm, ?Ec; reflexivity.
Qed.

Definition s2m_not_axis (r : Z -> Z) (H1 one2 c1 : Z) : Z :=
  if c1 <? H1 then (one2 - 1) - r ((H1 - 1) - c1)
  else one2 + r (c1 - H1).

Theorem s2m_not_axis_intertwines_not :
  forall (r : Z -> Z) W1 I2 L2 W2 c1,
  2 <= W1 -> 2 <= I2 -> 2 <= L2 -> W2 = I2 + L2 ->
  let H1 := 2 ^ (W1 - 1) in
  let H2 := W.msb I2 L2 in
  let one2 := W.one I2 L2 in
  0 <= c1 < 2 ^ W1 ->
  H2 <= s2m_not_axis r H1 one2 c1 < W.full I2 L2 ->
  s2m_not_axis r H1 one2 (not_sign W1 c1) =
    not_mult W2 (s2m_not_axis r H1 one2 c1).
Proof.
  intros r W1 I2 L2 W2 c1 HW1 HI2 HL2 HW2 H1 H2 one2 Hc1 Hrng.
  assert (H2H1 : 2 ^ W1 = 2 * H1).
  { replace W1 with (Z.succ (W1 - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. unfold H1; ring. }
  assert (Hns : not_sign W1 c1 = 2 * H1 - 1 - c1).
  { unfold not_sign. rewrite sbp_not_is_complement by lia. lia. }
  destruct (not_mult_arithmetic_on_halves I2 L2 W2 (s2m_not_axis r H1 one2 c1) HI2 HL2 HW2)
    as [_ Hpm].
  destruct (Hpm Hrng) as [_ [Em _]].
  rewrite Hns, Em.
  unfold s2m_not_axis, one2.
  destruct (Z.ltb_spec c1 H1) as [Hlt | Hge];
  destruct (Z.ltb_spec (2 * H1 - 1 - c1) H1) as [Hlt' | Hge']; try lia.
  - replace (2 * H1 - 1 - c1 - H1) with (H1 - 1 - c1) by ring. ring.
  - replace (H1 - 1 - (2 * H1 - 1 - c1)) with (c1 - H1) by ring. ring.
Qed.

(** ========================================================================= *)
(** 6. ZERO INVARIANCE & NEGATED ZERO IS NOT A NUMBER (NaN SENTINEL LAW)      *)
(** ========================================================================= *)

Theorem not_sign_zero_is_nan : forall W : Z,
  3 <= W ->
  let H := 2 ^ (W - 1) in
  not_sign W c_zero = c_nan H /\ ~ is_finite_line H (not_sign W c_zero) /\
  is_sentinel H (not_sign W c_zero) /\ not_sign W (not_sign W c_zero) = c_zero.
Proof.
  intros W HW H.
  assert (Hh : 4 <= H) by (unfold H; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  assert (Hfull : 2 ^ W = 2 * H) by (unfold H; replace W with (Z.succ (W - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; ring).
  assert (Hns0 : not_sign W c_zero = c_nan H).
  { unfold not_sign, sbp_not, c_zero, c_nan, full.
    rewrite Z.lxor_0_r, Z.ones_equiv, Hfull. reflexivity. }
  split; [exact Hns0 |]; rewrite Hns0.
  split; [intro Hf; apply (finite_not_sentinel H Hh _ Hf); unfold is_sentinel; right; right; right; reflexivity |].
  split; [unfold is_sentinel; right; right; right; reflexivity | rewrite <- Hns0; apply sbp_not_involutive].
Qed.

Theorem sbp_neg_fixpoints_iff : forall H c : Z,
  4 <= H -> is_code H c ->
  (sbp_neg H c = c <-> c = c_zero \/ c = c_nan H).
Proof.
  intros H c Hh Hc. split.
  - intros Heq. destruct (Z.eq_dec c c_zero) as [-> | H0]; [left; reflexivity |].
    destruct (Z.eq_dec c (c_nan H)) as [-> | Hn]; [right; reflexivity |].
    rewrite neg_off_sentinels in Heq by assumption. unfold full in Heq. lia.
  - intros [-> | ->]; [apply neg_zero_noop | apply neg_nan_noop; exact Hh].
Qed.

Theorem raw_complement_cannot_fix_zero : forall H (f : Z -> Z),
  4 <= H -> (forall c : Z, is_code H c -> f c = full H - 1 - c) ->
  f c_zero = c_nan H /\ f c_zero <> c_zero.
Proof.
  intros H f Hh Hf.
  rewrite (Hf c_zero ltac:(unfold is_code, c_zero, full; lia)).
  unfold c_zero, c_nan, full in *. split; lia.
Qed.

Theorem zero_sentinel_invariance_and_neg_zero_nan : forall W : Z,
  3 <= W ->
  let H := 2 ^ (W - 1) in
  sbp_neg H c_zero = c_zero /\
  (forall c : Z, is_code H c -> (sbp_neg H c = c <-> c = c_zero \/ c = c_nan H)) /\
  not_sign W c_zero = c_nan H /\ ~ is_finite_line H c_zero /\
  ~ is_finite_line H (sbp_neg H c_zero) /\ ~ is_finite_line H (not_sign W c_zero) /\
  (forall c : Z, is_finite_line H c ->
     is_finite_line H (sbp_neg H c) /\ sbp_neg H c = not_sign W c /\
     sbp_neg H c <> c_zero /\ sbp_neg H c <> c_nan H).
Proof.
  intros W HW H.
  assert (Hh : 4 <= H) by (unfold H; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  destruct (not_sign_zero_is_nan W HW) as [Hns0 [Hns_nf _]]; fold H in Hns0, Hns_nf.
  assert (H0_nf : ~ is_finite_line H c_zero)
    by (intro Hf; apply (finite_not_sentinel H Hh _ Hf); unfold is_sentinel; left; reflexivity).
  split; [exact (neg_zero_noop H) |].
  split; [intros c Hc; exact (sbp_neg_fixpoints_iff H c Hh Hc) |].
  split; [exact Hns0 |]; split; [exact H0_nf |].
  split; [rewrite neg_zero_noop; exact H0_nf |]; split; [exact Hns_nf |].
  intros c Hfin.
  assert (Hfin' : is_finite_line H (sbp_neg H c))
    by (destruct Hfin as [Hn | Hp]; [right; apply neg_maps_neg_to_pos | left; apply neg_maps_pos_to_neg]; assumption).
  assert (Hc_rng : 0 <= c < full H)
    by (destruct (proj1 (is_finite_line_bounds H c Hh) Hfin); unfold full in *; lia).
  assert (Hne0 : c <> c_zero) by (intro Heq; apply H0_nf; rewrite <- Heq; exact Hfin).
  assert (Hnen : c <> c_nan H)
    by (intro Heq; apply (finite_not_sentinel H Hh _ Hfin); unfold is_sentinel; right; right; right; exact Heq).
  split; [exact Hfin' |].
  split; [exact (sbp_neg_is_guarded_not W H c ltac:(lia) eq_refl Hc_rng Hne0 Hnen) |].
  split; intro Heq; apply (finite_not_sentinel H Hh _ Hfin'); unfold is_sentinel; [left | right; right; right]; exact Heq.
Qed.
