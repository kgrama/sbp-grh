(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00_NumberLine.v — The full-word SBP number line at any width.

    For a word of W bits, HALF = 2^(W-1) and FULL = 2^W, the line runs:

      0            zero, unsigned sentinel
      1            negative infinity          (all 0, lsb 1)
      2 .. HALF-1  finite negatives, magnitude decreasing with the code
      HALF-1       smallest negative          (all 1 except msb)
      --           virtual mirror at HALF - 1/2, the msb flip: no code sits
                   there (P74_Widths.v:40-49; io_base/sbp_rtl/constants.py
                   labels the msb weight SBP32_MIRROR_WEIGHT = 0x8000_0000)
      HALF         smallest positive          (msb 1, rest 0)
      HALF .. FULL-3  finite positives, magnitude increasing with the code
      FULL-3       largest positive
      FULL-2       positive infinity          (all 1, lsb 0)
      FULL-1       NaN, unsigned sentinel     (all 1)

    Negation is the one's complement c |-> FULL-1-c, which pairs -inf with +inf
    and the smallest negative with the smallest positive, and is a NOOP on the
    two unsigned sentinels 0 and NaN. This is the width-general form of
    P68_SBP64Theorems.v:42-45 (65535 - i, 0 and 65535 fixed). The SBP32
    instance, 511 - i with slot 0 and slot 511 reserved, is in
    P04_Layout.v (sbp32_index_reflection, sbp32_index_partition).

    The idx:lin split of the same word is a separate matter, section 5.
*)

From Stdlib Require Import ZArith Lia.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE LINE, PARAMETERIZED BY HALF = 2^(W-1)                              *)
(** ========================================================================= *)

Section Line.

Variable half : Z.
Hypothesis half_big : 4 <= half.

Definition full : Z := 2 * half.

(** The four sentinels. *)
Definition c_zero    : Z := 0.
Definition c_neg_inf : Z := 1.
Definition c_pos_inf : Z := full - 2.
Definition c_nan     : Z := full - 1.

(** The two codes adjacent to the virtual mirror. *)
Definition c_smallest_neg : Z := half - 1.
Definition c_smallest_pos : Z := half.
Definition c_largest_pos  : Z := full - 3.
Definition c_largest_neg  : Z := 2.

Definition is_code (c : Z) : Prop := 0 <= c < full.

Definition is_finite_neg (c : Z) : Prop := 2 <= c <= half - 1.
Definition is_finite_pos (c : Z) : Prop := half <= c <= full - 3.

Definition is_sentinel (c : Z) : Prop :=
  c = c_zero \/ c = c_neg_inf \/ c = c_pos_inf \/ c = c_nan.

(** Sign by position: a finite code is positive exactly when it is at or above
    the mirror. Zero and NaN carry no sign. *)
Definition sign_by_position (c : Z) : bool := half <=? c.

(** ** Every code is a sentinel, a finite negative, or a finite positive. *)
Theorem line_partition : forall c,
  is_code c ->
  is_sentinel c \/ is_finite_neg c \/ is_finite_pos c.
Proof.
  intros c Hc. unfold is_code in Hc.
  unfold is_sentinel, is_finite_neg, is_finite_pos.
  unfold c_zero, c_neg_inf, c_pos_inf, c_nan, full in *.
  lia.
Qed.

(** The three classes are disjoint. *)
Theorem finite_neg_not_pos : forall c, is_finite_neg c -> ~ is_finite_pos c.
Proof. intros c H. unfold is_finite_neg, is_finite_pos in *. lia. Qed.

Theorem finite_not_sentinel : forall c,
  is_finite_neg c \/ is_finite_pos c -> ~ is_sentinel c.
Proof.
  intros c H. unfold is_finite_neg, is_finite_pos, is_sentinel,
    c_zero, c_neg_inf, c_pos_inf, c_nan, full in *. lia.
Qed.

(** ** State accounting: 4 reserved codes (zero, -inf, +inf, NaN) and HALF-2
       finite codes on each side. The mirror consumes none, being virtual. *)
Theorem finite_neg_count : (half - 1) - 2 + 1 = half - 2.
Proof. lia. Qed.

Theorem finite_pos_count : (full - 3) - half + 1 = half - 2.
Proof. unfold full. lia. Qed.

Theorem state_count : 4 + (half - 2) + (half - 2) = full.
Proof. unfold full. lia. Qed.

Theorem halves_are_equal : (half - 1) - 2 + 1 = (full - 3) - half + 1.
Proof. unfold full. lia. Qed.

(** ========================================================================= *)
(** 2. NEGATION IS THE ONE'S COMPLEMENT, SENTINEL-SAFE                        *)
(** ========================================================================= *)

Definition sbp_neg (c : Z) : Z :=
  if c =? c_zero then c_zero
  else if c =? c_nan then c_nan
  else full - 1 - c.

(** The unsigned sentinels are fixpoints. *)
Theorem neg_zero_noop : sbp_neg c_zero = c_zero.
Proof. unfold sbp_neg. rewrite Z.eqb_refl. reflexivity. Qed.

Theorem neg_nan_noop : sbp_neg c_nan = c_nan.
Proof.
  unfold sbp_neg, c_nan, c_zero, full.
  destruct (2 * half - 1 =? 0) eqn:E; [apply Z.eqb_eq in E; lia |].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** The infinities are each other's reflection. *)
Theorem neg_inf_pairs : sbp_neg c_neg_inf = c_pos_inf.
Proof.
  unfold sbp_neg, c_neg_inf, c_zero, c_nan, c_pos_inf, full.
  destruct (1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (1 =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  lia.
Qed.

Theorem neg_pos_inf_pairs : sbp_neg c_pos_inf = c_neg_inf.
Proof.
  unfold sbp_neg, c_neg_inf, c_zero, c_nan, c_pos_inf, full.
  destruct (2 * half - 2 =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (2 * half - 2 =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  lia.
Qed.

(** The two codes flanking the virtual mirror are each other's reflection. *)
Theorem neg_smallest_pairs : sbp_neg c_smallest_neg = c_smallest_pos.
Proof.
  unfold sbp_neg, c_smallest_neg, c_smallest_pos, c_zero, c_nan, full.
  destruct (half - 1 =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (half - 1 =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  lia.
Qed.

(** Negation maps finite negatives onto finite positives and back. *)
Theorem neg_maps_neg_to_pos : forall c,
  is_finite_neg c -> is_finite_pos (sbp_neg c).
Proof.
  intros c H. unfold is_finite_neg in H. unfold sbp_neg, is_finite_pos,
    c_zero, c_nan, full in *.
  destruct (c =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (c =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  lia.
Qed.

Theorem neg_maps_pos_to_neg : forall c,
  is_finite_pos c -> is_finite_neg (sbp_neg c).
Proof.
  intros c H. unfold is_finite_pos in H. unfold sbp_neg, is_finite_neg,
    c_zero, c_nan, full in *.
  destruct (c =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (c =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  lia.
Qed.

(** Negation is involutive on every code, sentinels included. *)
Theorem neg_involutive : forall c,
  is_code c -> sbp_neg (sbp_neg c) = c.
Proof.
  intros c Hc. unfold is_code, full in Hc.
  unfold sbp_neg, c_zero, c_nan, full.
  destruct (c =? 0) eqn:E1.
  { apply Z.eqb_eq in E1. subst. rewrite Z.eqb_refl. reflexivity. }
  destruct (c =? 2 * half - 1) eqn:E2.
  { apply Z.eqb_eq in E2. subst.
    destruct (2 * half - 1 =? 0) eqn:E3; [apply Z.eqb_eq in E3; lia |].
    rewrite Z.eqb_refl. reflexivity. }
  apply Z.eqb_neq in E1. apply Z.eqb_neq in E2.
  destruct (2 * half - 1 - c =? 0) eqn:E3; [apply Z.eqb_eq in E3; lia |].
  destruct (2 * half - 1 - c =? 2 * half - 1) eqn:E4; [apply Z.eqb_eq in E4; lia |].
  lia.
Qed.

(** Off the two unsigned sentinels negation is the plain complement. *)
Theorem neg_off_sentinels : forall c,
  c <> c_zero -> c <> c_nan -> sbp_neg c = full - 1 - c.
Proof.
  intros c H0 Hn. unfold sbp_neg.
  destruct (Z.eqb_spec c c_zero); [contradiction|].
  destruct (Z.eqb_spec c c_nan); [contradiction|]. reflexivity.
Qed.

(** Sign flips on every finite code. *)
Theorem neg_flips_sign : forall c,
  is_finite_neg c \/ is_finite_pos c ->
  sign_by_position (sbp_neg c) = negb (sign_by_position c).
Proof.
  intros c H. unfold sign_by_position, sbp_neg, is_finite_neg, is_finite_pos,
    c_zero, c_nan, full in *.
  destruct (c =? 0) eqn:E1; [apply Z.eqb_eq in E1; lia |].
  destruct (c =? 2 * half - 1) eqn:E2; [apply Z.eqb_eq in E2; lia |].
  destruct (half <=? c) eqn:A; destruct (half <=? 2 * half - 1 - c) eqn:B;
    try (apply Z.leb_le in A); try (apply Z.leb_gt in A);
    try (apply Z.leb_le in B); try (apply Z.leb_gt in B);
    simpl; try reflexivity; lia.
Qed.

(** ========================================================================= *)
(** 3. ORDER ALONG THE LINE                                                   *)
(** ========================================================================= *)

(** The code order is the value order: every finite negative sits below the
    mirror, every finite positive at or above it, and the infinities bound the
    finite codes from both ends. *)
Theorem neg_below_mirror : forall c, is_finite_neg c -> c < half.
Proof. intros c H. unfold is_finite_neg in H. lia. Qed.

Theorem pos_at_or_above_mirror : forall c, is_finite_pos c -> half <= c.
Proof. intros c H. unfold is_finite_pos in H. lia. Qed.

Theorem neg_inf_is_least_signed : forall c,
  is_finite_neg c \/ is_finite_pos c -> c_neg_inf < c.
Proof.
  intros c H. unfold c_neg_inf, is_finite_neg, is_finite_pos in *. lia.
Qed.

Theorem pos_inf_is_greatest_signed : forall c,
  is_finite_neg c \/ is_finite_pos c -> c < c_pos_inf.
Proof.
  intros c H. unfold is_finite_neg, is_finite_pos, c_pos_inf in *.
  unfold full in *. lia.
Qed.

(** No code sits at the mirror: the smallest negative and the smallest positive
    are adjacent, so the axis lies at HALF - 1/2 (P74_Widths.v:40-42). *)
Theorem mirror_is_virtual : c_smallest_neg + 1 = c_smallest_pos.
Proof. unfold c_smallest_neg, c_smallest_pos. lia. Qed.

(** Twice the displacement from the virtual axis is an integer, and the
    complement negates it exactly. *)
Definition disp2 (c : Z) : Z := 2 * c - (full - 1).

Theorem disp2_complement : forall c, disp2 (full - 1 - c) = - disp2 c.
Proof. intros c. unfold disp2. ring. Qed.

Theorem disp2_flanking :
  disp2 c_smallest_neg = -1 /\ disp2 c_smallest_pos = 1.
Proof. unfold disp2, c_smallest_neg, c_smallest_pos, full. split; lia. Qed.

(** ========================================================================= *)
(** 4. WHEN AN OMUL RESULT LEAVES THE WORD                                    *)
(** ========================================================================= *)

(** OMUL about the mirror word HALF (P73_RTLShannon.v:67 before the mod). *)
Definition omul_raw (a b : Z) : Z := a + b - half.

(** The largest OMUL result that is still a finite positive code. *)
Theorem omul_fits_iff : forall a b,
  (omul_raw a b <= c_largest_pos <-> a + b <= 3 * half - 3).
Proof. intros a b. unfold omul_raw, c_largest_pos, full. lia. Qed.

(** Beyond that the raw result passes +inf, then NaN, then the word itself:
    the carry is real, not a wrap. *)
Theorem omul_exceeds_word : forall a b,
  full - 1 < omul_raw a b -> ~ is_code (omul_raw a b).
Proof. intros a b H. unfold is_code. lia. Qed.

(** Doubling a displacement d = c - HALF: the result stays a finite positive
    code exactly while 2*d <= HALF - 3. *)
Theorem square_fits_iff : forall c,
  (omul_raw c c <= c_largest_pos <-> 2 * (c - half) <= half - 3).
Proof. intros c. unfold omul_raw, c_largest_pos, full. lia. Qed.

End Line.

(** ========================================================================= *)
(** 5. THE LINE AT SBP16, AND THE idx:lin SPLIT                               *)
(** ========================================================================= *)

(** HALF = 2^15. *)
Definition H16 : Z := 32768.

Example sbp16_zero        : c_zero = 0.                    Proof. reflexivity. Qed.
Example sbp16_neg_inf     : c_neg_inf = 1.                 Proof. reflexivity. Qed.
Example sbp16_largest_neg : c_largest_neg = 2.             Proof. reflexivity. Qed.
Example sbp16_smallest_neg: c_smallest_neg H16 = 32767.    Proof. reflexivity. Qed.
Example sbp16_smallest_pos: c_smallest_pos H16 = 32768.    Proof. reflexivity. Qed.
Example sbp16_largest_pos : c_largest_pos H16 = 65533.     Proof. reflexivity. Qed.
Example sbp16_pos_inf     : c_pos_inf H16 = 65534.         Proof. reflexivity. Qed.
Example sbp16_nan         : c_nan H16 = 65535.             Proof. reflexivity. Qed.
Example sbp16_full        : full H16 = 65536.              Proof. reflexivity. Qed.

(** The virtual mirror of P74_Widths.v:47 is HALF. *)
Example sbp16_mirror_virtual : H16 = 32768. Proof. reflexivity. Qed.

(** One's complement pairs, checked on the hex patterns. *)
Example sbp16_neg_1     : sbp_neg H16 1 = 65534.     Proof. reflexivity. Qed.
Example sbp16_neg_2     : sbp_neg H16 2 = 65533.     Proof. reflexivity. Qed.
Example sbp16_neg_32767 : sbp_neg H16 32767 = 32768. Proof. reflexivity. Qed.
Example sbp16_neg_32768 : sbp_neg H16 32768 = 32767. Proof. reflexivity. Qed.

(** The axis is at 32767.5: twice the displacement is odd on every code. *)
Example sbp16_disp2_smallest_neg : disp2 H16 32767 = -1. Proof. reflexivity. Qed.
Example sbp16_disp2_smallest_pos : disp2 H16 32768 = 1.  Proof. reflexivity. Qed.
Example sbp16_neg_0     : sbp_neg H16 0 = 0.         Proof. reflexivity. Qed.
Example sbp16_neg_65535 : sbp_neg H16 65535 = 65535. Proof. reflexivity. Qed.

(** 0x8eff squared stays a finite positive code; 0xceff squared does not. *)
Example sbp16_8eff_raw : omul_raw H16 36607 36607 = 40446.
Proof. reflexivity. Qed.

Example sbp16_8eff_fits : omul_raw H16 36607 36607 <= c_largest_pos H16.
Proof. unfold omul_raw, c_largest_pos, full, H16. lia. Qed.

Example sbp16_ceff_raw : omul_raw H16 52991 52991 = 73214.
Proof. reflexivity. Qed.

(** 73214 = 0x11DFE is above NaN (65535): a 17th bit, carried out of the word. *)
Example sbp16_ceff_past_nan : c_nan H16 < omul_raw H16 52991 52991.
Proof. unfold c_nan, omul_raw, full, H16. lia. Qed.

Example sbp16_ceff_not_a_code : ~ is_code H16 (omul_raw H16 52991 52991).
Proof. unfold is_code, omul_raw, full, H16. lia. Qed.

(** How far past: 73214 - 65533 = 7681 codes above the largest positive. *)
Example sbp16_ceff_excess : omul_raw H16 52991 52991 - c_largest_pos H16 = 7681.
Proof. reflexivity. Qed.

(** ** idx:lin at the widths with an IEEE counterpart.

    SBP takes the IEEE exponent and mantissa widths where an IEEE format exists,
    with no sign bit, since sign is positional. The freed bit is placed
    differently at 16 and 32 in the current constants:

      binary16  1 + 5 + 10 = 16   SBP16  5 : 11   (P74_Widths.v:26-27)
      binary32  1 + 8 + 23 = 32   SBP32  9 : 23   (P74_Widths.v:31-32)
      binary64  1 + 11 + 52 = 64  SBP64  16 : 48  (P68_SBP64Theorems.v:13-14)

    SBP16 gives the freed bit to lin, SBP32 gives it to idx, SBP64 matches
    neither. Widths 6, 8 and 48 have no IEEE counterpart: SBP6 2:4, SBP8 3:5,
    SBP48 12:36 (P74_Widths.v:16-17,21-22,36-37). *)

Definition ieee16_exp : Z := 5.
Definition ieee16_man : Z := 10.
Definition ieee32_exp : Z := 8.
Definition ieee32_man : Z := 23.
Definition ieee64_exp : Z := 11.
Definition ieee64_man : Z := 52.

Example sbp16_vs_ieee16 : 1 + ieee16_exp + ieee16_man = 16 /\ 5 + 11 = 16.
Proof. split; reflexivity. Qed.

Example sbp32_vs_ieee32 : 1 + ieee32_exp + ieee32_man = 32 /\ 9 + 23 = 32.
Proof. split; reflexivity. Qed.

Example sbp64_vs_ieee64 : 1 + ieee64_exp + ieee64_man = 64 /\ 16 + 48 = 64.
Proof. split; reflexivity. Qed.

(** SBP16's index field keeps the binary16 exponent width. *)
Example sbp16_idx_is_ieee16_exp : ieee16_exp = 5. Proof. reflexivity. Qed.

(** SBP32's mantissa field keeps the binary32 mantissa width. *)
Example sbp32_lin_is_ieee32_man : ieee32_man = 23. Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 6. THE INDEX IS THE PIN: idx:lin VIEW OF THE SAME LINE                    *)
(** ========================================================================= *)

(** A word is idx * RADIX + lin, RADIX = 2^LIN (P74_Widths.v:13-38). The line of
    section 1 is the same line read through this split: the index carries the
    sentinels, the sign and the reflection; lin rides along inside the slot. *)

Section IdxLin.

Variable idx_bits lin_bits : Z.
Hypothesis idx_bits_ge : 2 <= idx_bits.
Hypothesis lin_bits_ge : 1 <= lin_bits.

Definition radix    : Z := 2 ^ lin_bits.
Definition idx_span : Z := 2 ^ idx_bits.
Definition word (i l : Z) : Z := i * radix + l.

Lemma radix_pos : 0 < radix.
Proof. unfold radix. apply Z.pow_pos_nonneg; lia. Qed.

Lemma idx_span_ge : 4 <= idx_span.
Proof.
  unfold idx_span. replace 4 with (2 ^ 2) by reflexivity.
  apply Z.pow_le_mono_r; lia.
Qed.

Definition full_idxlin : Z := idx_span * radix.

(** The sentinels in idx:lin form. *)
Definition w_zero    : Z := word 0 0.
Definition w_neg_inf : Z := word 0 1.
Definition w_pos_inf : Z := word (idx_span - 1) (radix - 2).
Definition w_nan     : Z := word (idx_span - 1) (radix - 1).

Theorem w_zero_is_0 : w_zero = 0.
Proof. unfold w_zero, word. ring. Qed.

Theorem w_neg_inf_is_1 : w_neg_inf = 1.
Proof. unfold w_neg_inf, word. ring. Qed.

Theorem w_pos_inf_is_full_minus_2 : w_pos_inf = full_idxlin - 2.
Proof. unfold w_pos_inf, word, full_idxlin. ring. Qed.

Theorem w_nan_is_full_minus_1 : w_nan = full_idxlin - 1.
Proof. unfold w_nan, word, full_idxlin. ring. Qed.

(** ** The one's complement splits into an index reflection and a lin
       reflection. The index reflection is P25:11 / P06:16 / SBP64:45. *)
Theorem ones_complement_splits : forall i l,
  full_idxlin - 1 - word i l = word (idx_span - 1 - i) (radix - 1 - l).
Proof. intros i l. unfold word, full_idxlin. ring. Qed.

(** The fields of a word, read back. *)
Definition w_idx (w : Z) : Z := w / radix.
Definition w_lin (w : Z) : Z := w mod radix.

Theorem word_fields : forall w, w = word (w_idx w) (w_lin w).
Proof.
  intros w. unfold word, w_idx, w_lin. pose proof radix_pos.
  pose proof (Z.div_mod w radix ltac:(lia)). nia.
Qed.

Theorem w_lin_bound : forall w, 0 <= w_lin w < radix.
Proof. intros w. apply Z.mod_pos_bound, radix_pos. Qed.

(** The complement reflects each field, read back from any word. *)
Theorem complement_fields : forall w,
  w_idx (full_idxlin - 1 - w) = idx_span - 1 - w_idx w /\
  w_lin (full_idxlin - 1 - w) = radix - 1 - w_lin w.
Proof.
  intros w. pose proof (w_lin_bound w) as Hm.
  assert (Hs : full_idxlin - 1 - w = word (idx_span - 1 - w_idx w) (radix - 1 - w_lin w)).
  { rewrite <- ones_complement_splits, <- word_fields. reflexivity. }
  unfold w_idx, w_lin in *. rewrite Hs. unfold word. split.
  - symmetry. apply Z.div_unique with (r := radix - 1 - w mod radix); [left; lia | ring].
  - symmetry. apply Z.mod_unique with (q := idx_span - 1 - w / radix); [left; lia | ring].
Qed.

(** Reflecting the index while carrying lin verbatim is not the complement:
    it differs by 2*lin - (RADIX-1), zero only at the slot midpoint. *)
Theorem index_only_reflection_gap : forall i l,
  word (idx_span - 1 - i) l - (full_idxlin - 1 - word i l) = 2 * l - (radix - 1).
Proof. intros i l. unfold word, full_idxlin. ring. Qed.

(** So carrying lin verbatim pairs the sentinels wrongly: the complement of
    -inf is +inf, index-only reflection of -inf keeps lin = 1. *)
Theorem complement_pairs_infinities :
  full_idxlin - 1 - w_neg_inf = w_pos_inf.
Proof.
  unfold w_neg_inf, w_pos_inf, word, full_idxlin. ring.
Qed.

Theorem index_only_misses_pos_inf :
  word (idx_span - 1) 1 - w_pos_inf = 3 - radix.
Proof. intros. unfold w_pos_inf, word. ring. Qed.

(** ** The multiplicative identity, encode(1.0), is NOT the sign axis: it sits
       in the middle of the positive half, index 3*idx_span/4 with lin 0
       (idx 384 of 512 at SBP32, the word 0xC000_0000;
       P00A_WordStructure.v one_is_three_quarters). *)
Definition idx_one : Z := 3 * idx_span / 4.
Definition w_one   : Z := word idx_one 0.

(** The sign axis is the msb flip, idx_span/2 slots up. *)
Definition idx_axis : Z := idx_span / 2.

(** ** Code order is value order: an unsigned compare on the whole word orders
       the line, with no sign input (contrast P16_Ordering.v:9-12). *)
Theorem order_by_index : forall i1 l1 i2 l2,
  0 <= l1 < radix -> 0 <= l2 < radix ->
  i1 < i2 -> word i1 l1 < word i2 l2.
Proof.
  intros i1 l1 i2 l2 H1 H2 Hlt. unfold word.
  pose proof radix_pos. nia.
Qed.

Theorem order_within_slot : forall i l1 l2,
  l1 < l2 -> word i l1 < word i l2.
Proof. intros i l1 l2 Hlt. unfold word. lia. Qed.

Theorem order_is_lexicographic : forall i1 l1 i2 l2,
  0 <= l1 < radix -> 0 <= l2 < radix ->
  word i1 l1 < word i2 l2 -> i1 < i2 \/ (i1 = i2 /\ l1 < l2).
Proof.
  intros i1 l1 i2 l2 H1 H2 Hlt. unfold word in Hlt.
  pose proof radix_pos.
  destruct (Z.lt_trichotomy i1 i2) as [Hc | [Hc | Hc]]; [left; exact Hc | | ]; nia.
Qed.

End IdxLin.

(** ========================================================================= *)
(** 7. THE REPO'S CONSTANTS AGAINST THE LINE                                  *)
(** ========================================================================= *)

(** 1.0 is the word 0xC0..0 at every width (P00A_WordStructure.v section 6);
    the sign axis is the msb flip. *)
Example sbp32_axis    : idx_axis 9 = 256. Proof. reflexivity. Qed.

(** The identity is a positive code: its index is above the sign axis. *)
Example sbp32_one_is_positive : (idx_axis 9 <=? idx_one 9) = true.
Proof. reflexivity. Qed.

Example sbp16_axis    : idx_axis 5 * 2048 = 32768. Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 8. ONEG: ONE'S COMPLEMENT VS 2*MIRROR - a                                  *)
(** ========================================================================= *)

(** The repo's word-level ONEG is 2*MIRROR - a (P73_RTLShannon.v:71,
    LinearSbp48AsImplemented.v:87, P36_LogBase.v:18, P68_SBP64Theorems.v:200).
    The line's negation is FULL-1-a. The two differ by a constant, so they
    agree for every a exactly when 2*MIRROR = FULL-1 -- impossible for an
    integer MIRROR, whatever width.

    Neither is the sign flip of a log word. ONEG negates the displacement, so
    under the log reading it is the reciprocal and under the linear overlay it
    is value negation; the sign flip of a
    log word is the index fold of section 6, which leaves lin in place. *)
Theorem oneg_vs_complement : forall mirror fullw a,
  (2 * mirror - a) - (fullw - 1 - a) = 2 * mirror - fullw + 1.
Proof. intros. ring. Qed.

(** FULL = 2^W is even, so FULL-1 is odd and 2*MIRROR is even: the gap is
    never zero at any width. *)
Theorem oneg_never_matches_complement : forall mirror k,
  2 * mirror <> 2 * k - 1.
Proof. intros mirror k. lia. Qed.

(** At W=32 with MIRROR = 0xC000_0000 the gap is 2*0xC0000000 - 2^32 + 1. *)
Example oneg_gap_32 : 2 * 3221225472 - 4294967296 + 1 = 2147483649.
Proof. reflexivity. Qed.

(** 2*MIRROR - a carries sentinels into the finite range: at W=16 with the
    0x8000 bias, -inf goes to NaN and NaN goes to -inf. *)
Example oneg16_neg_inf_to_nan : (2 * 32768 - 1) mod 65536 = 65535.
Proof. reflexivity. Qed.

Example oneg16_nan_to_neg_inf : (2 * 32768 - 65535) mod 65536 = 1.
Proof. reflexivity. Qed.

(** The complement does not: it pairs them. *)
Example complement16_neg_inf : 65535 - 1 = 65534. Proof. reflexivity. Qed.
Example complement16_nan     : 65535 - 65535 = 0.  Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 9. THE NAMED CODES OF THE RTL, AT SBP32 AND SBP64                         *)
(** ========================================================================= *)

(** The structural number line of io_base/sbp_rtl/constants.py, width by width.
    HALF is the msb weight; the axis is HALF - 1/2 and carries no code, so
    SMALLEST_NEG and SMALLEST_POS are adjacent. *)

Definition H32 : Z := 2147483648.

Example c32_zero         : c_zero = 0.                        Proof. reflexivity. Qed.
Example c32_neg_inf      : c_neg_inf = 1.                     Proof. reflexivity. Qed.
Example c32_largest_neg  : c_largest_neg = 2.                 Proof. reflexivity. Qed.
Example c32_smallest_neg : c_smallest_neg H32 = 2147483647.   Proof. reflexivity. Qed.
Example c32_smallest_pos : c_smallest_pos H32 = 2147483648.   Proof. reflexivity. Qed.
Example c32_largest_pos  : c_largest_pos H32 = 4294967293.    Proof. reflexivity. Qed.
Example c32_pos_inf      : c_pos_inf H32 = 4294967294.        Proof. reflexivity. Qed.
Example c32_nan          : c_nan H32 = 4294967295.            Proof. reflexivity. Qed.

(** The XNOR fold pairs every named code. *)
Example fold32_zero_nan  : sbp_neg H32 0 = 0 /\ sbp_neg H32 4294967295 = 4294967295.
Proof. split; reflexivity. Qed.

Example fold32_infinities : sbp_neg H32 1 = 4294967294 /\ sbp_neg H32 4294967294 = 1.
Proof. split; reflexivity. Qed.

Example fold32_largest : sbp_neg H32 2 = 4294967293 /\ sbp_neg H32 4294967293 = 2.
Proof. split; reflexivity. Qed.

Example fold32_smallest :
  sbp_neg H32 2147483647 = 2147483648 /\ sbp_neg H32 2147483648 = 2147483647.
Proof. split; reflexivity. Qed.

(** Codes per half and the total. *)
Example count32_neg_half : (c_smallest_neg H32) - c_largest_neg + 1 = 2147483646.
Proof. reflexivity. Qed.

Example count32_pos_half : (c_largest_pos H32) - (c_smallest_pos H32) + 1 = 2147483646.
Proof. reflexivity. Qed.

Example count32_total : 4 + 2147483646 + 2147483646 = 4294967296.
Proof. reflexivity. Qed.

(** Twice the displacement from the axis is odd on every code, +/-1 at the two
    codes flanking it. *)
Example disp2_32_smallest_neg : disp2 H32 2147483647 = -1. Proof. reflexivity. Qed.
Example disp2_32_smallest_pos : disp2 H32 2147483648 = 1.  Proof. reflexivity. Qed.
Example disp2_32_zero         : disp2 H32 0 = -4294967295. Proof. reflexivity. Qed.
Example disp2_32_nan          : disp2 H32 4294967295 = 4294967295. Proof. reflexivity. Qed.

Definition H64 : Z := 9223372036854775808.

Example c64_smallest_neg : c_smallest_neg H64 = 9223372036854775807.
Proof. reflexivity. Qed.
Example c64_smallest_pos : c_smallest_pos H64 = 9223372036854775808.
Proof. reflexivity. Qed.
Example c64_largest_pos  : c_largest_pos H64 = 18446744073709551613.
Proof. reflexivity. Qed.
Example c64_pos_inf      : c_pos_inf H64 = 18446744073709551614.
Proof. reflexivity. Qed.
Example c64_nan          : c_nan H64 = 18446744073709551615.
Proof. reflexivity. Qed.

Example fold64_smallest :
  sbp_neg H64 9223372036854775807 = 9223372036854775808 /\
  sbp_neg H64 9223372036854775808 = 9223372036854775807.
Proof. split; reflexivity. Qed.

Example fold64_infinities :
  sbp_neg H64 1 = 18446744073709551614 /\
  sbp_neg H64 18446744073709551614 = 1.
Proof. split; reflexivity. Qed.

Example count64_total :
  4 + 2 * (9223372036854775807 - 2 + 1) = 18446744073709551616.
Proof. reflexivity. Qed.
