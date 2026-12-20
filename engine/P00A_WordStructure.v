(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00A_WordStructure.v — the SBP word: two mirrors, geometric lin, IEEE range.

    A word of I + L bits is idx * 2^L + lin, idx in [0, 2^I), lin in [0, 2^L).
    No bit is a sign bit: sign is the position against the sign mirror.

    SIGN MIRROR. The axis sits at half the word, 2^(I+L-1) - 1/2: 0x7F.8 at 8
    bits, 0x7FFF.8 at 16, 0x7FFF_FFFF.8 at 32. No code sits on it. Negation is
    the one's complement FULL-1-w, which reflects every code across the axis.

    MULTIPLICATIVE MIRROR. 1.0 sits in the middle of the positive half:
    idx = half + quarter (quarter = 2^(I-2)) with lin = 0, the word 0xC0..0 at
    every width. -1.0 is its complement, 0x3F..F, the middle of the negative
    half. quarter idx slots lie below 1.0 and quarter - 3/2^L above it.

    VALUE. lin interpolates geometrically between idx anchors, base e:
    v(w) = e^((w - one) / 2^L) on the positive half, -v(FULL-1-w) on the
    negative half. One idx step is one factor of e. No bias constant enters:
    the word one is the origin of the displacement.

    RANGE AGAINST IEEE. Against an IEEE-style format with E = I - 1 exponent
    bits and M = L mantissa bits, measured (mpmath, 60 digits), every split
    from 3:5 to 14:2 and 9:23, 12:52 reaches the normal minimum and the
    maximum. The subnormal minimum is reached at:

      width   8    9    10   11   12   13   14   15   16
      from    5:3  5:4  5:5  6:5  6:6  6:7  6:8  6:9  7:9

    and at 9:23 and 12:52. Section 5 proves the instances 5:5, 4:6, 4:8, 5:7,
    6:10, 9:23 and 12:52.

    These are IEEE comparison splits. The SBP layouts are P04_Layout.v
    sbp_params, tabulated in P74_Widths.v: 3:5 at 8 bits, 5:11 at 16, 9:23 at
    32, 12:36 at 48, 16:48 at 64. Only 9:23 is both. Results at the other
    comparison splits are named by split (split_6_10_..., split_12_52_...);
    section 6 gives the words of every P74 layout, and P74_Widths.v
    widths_are_the_word_structure ties its constants to this file.

    Bounds on e use only exp_ineq1_le (1 + x <= e^x), which gives
    (1 + 1/n)^n <= e <= (n/(n-1))^n. Each numeric claim reduces to one integer
    comparison settled by vm_compute.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra.
From SBP Require Import P00_NumberLine.

Module W.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE WORD AND THE SIGN MIRROR                                           *)
(** ========================================================================= *)

Section Word.

Variables I L : Z.
Hypothesis HI : 2 <= I.
Hypothesis HL : 2 <= L.

Definition rdx : Z := 2 ^ L.
Definition half : Z := 2 ^ (I - 1).
Definition quarter : Z := 2 ^ (I - 2).
Definition span : Z := 2 ^ I.
Definition full : Z := span * rdx.
Definition msb : Z := half * rdx.
Definition top : Z := full - 3.
Definition word (i l : Z) : Z := i * rdx + l.

Lemma rdx_ge_4 : 4 <= rdx.
Proof using HL.
  unfold rdx. replace 4 with (2 ^ 2) by reflexivity.
  apply Z.pow_le_mono_r; [reflexivity | exact HL].
Qed.

Lemma half_ge_2 : 2 <= half.
Proof using HI.
  unfold half. replace 2 with (2 ^ 1) at 1 by reflexivity.
  apply Z.pow_le_mono_r; [reflexivity | clear - HI; lia].
Qed.

Lemma span_split : span = 2 * half.
Proof.
  unfold span, half. replace I with ((I - 1) + 1) at 1 by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.

Lemma half_split : half = 2 * quarter.
Proof using HI.
  unfold half, quarter. replace (I - 1) with ((I - 2) + 1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.

Lemma quarter_ge_1 : 1 <= quarter.
Proof using HI.
  unfold quarter. replace 1 with (2 ^ 0) at 1 by reflexivity.
  apply Z.pow_le_mono_r; [reflexivity | clear - HI; lia].
Qed.

Lemma full_split : full = 2 * msb.
Proof. unfold full, msb. rewrite span_split. ring. Qed.

(** The msb weight is 2^(I+L-1): 0x80 at 8 bits, 0x8000 at 16. *)
Theorem msb_is_the_top_bit : msb = 2 ^ (I + L - 1).
Proof.
  unfold msb, half, rdx. rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

(** The sign mirror is at full/2 - 1/2: twice it is full - 1, which is odd, so
    no code lands on it. *)
Theorem sign_mirror_virtual : forall w, 2 * w <> full - 1.
Proof. intros w. rewrite full_split. lia. Qed.

Theorem sign_mirror_between_codes : 2 * (msb - 1) < full - 1 < 2 * msb.
Proof. rewrite full_split. lia. Qed.

(** The codes either side: msb - 1 is idx half-1 with lin all ones, msb is idx
    half with lin zero. *)
Theorem sign_mirror_flanks :
  msb - 1 = word (half - 1) (rdx - 1) /\ msb = word half 0.
Proof. unfold word, msb. split; ring. Qed.

(** Negation is the one's complement: an involution that reflects twice the
    displacement from the axis, and flips both fields. *)
Theorem complement_involutive : forall w, full - 1 - (full - 1 - w) = w.
Proof. intros w. ring. Qed.

Theorem complement_reflects_axis : forall w,
  2 * (full - 1 - w) - (full - 1) = - (2 * w - (full - 1)).
Proof. intros w. ring. Qed.

Theorem complement_fields : forall i l,
  full - 1 - word i l = word (span - 1 - i) (rdx - 1 - l).
Proof. intros i l. unfold full, word. ring. Qed.

(** Finite negatives are 2 .. msb-1, finite positives msb .. full-3; the
    complement exchanges them. 0, 1, full-2, full-1 are zero, -inf, +inf, NaN. *)
Theorem complement_neg_to_pos : forall w,
  2 <= w <= msb - 1 -> msb <= full - 1 - w <= top.
Proof. intros w H. unfold top. rewrite full_split. lia. Qed.

Theorem complement_pos_to_neg : forall w,
  msb <= w <= top -> 2 <= full - 1 - w <= msb - 1.
Proof. intros w H. unfold top in *. rewrite full_split in *. lia. Qed.

(** ========================================================================= *)
(** 2. THE MULTIPLICATIVE MIRROR                                              *)
(** ========================================================================= *)

Definition idx_one : Z := half + quarter.
Definition one : Z := word idx_one 0.
Definition neg_one : Z := full - 1 - one.

(** 1.0 is quarter idx steps above the sign mirror, lin zero. *)
Theorem one_offset_from_sign_mirror : idx_one - half = quarter.
Proof. unfold idx_one. ring. Qed.

(** 1.0 is three quarters of the word: the middle of the positive half. *)
Theorem one_is_three_quarters : 4 * one = 3 * full.
Proof.
  pose proof half_split. unfold one, word, idx_one, full.
  rewrite span_split. rewrite H. ring.
Qed.

Theorem one_is_a_finite_positive : msb <= one <= top.
Proof.
  pose proof rdx_ge_4. pose proof quarter_ge_1. pose proof half_split.
  unfold one, word, idx_one, top. rewrite full_split. unfold msb.
  rewrite H1. nia.
Qed.

(** 1.0 here is P00_NumberLine.v's identity position w_one, and -1.0 is its
    negation on P00's line, sbp_neg about the msb weight. *)
Theorem one_is_the_lines_one : one = P00_NumberLine.w_one I L.
Proof using HI.
  pose proof half_split as Hh.
  unfold one, word, idx_one, P00_NumberLine.w_one, P00_NumberLine.word,
    P00_NumberLine.idx_one, P00_NumberLine.idx_span, P00_NumberLine.radix.
  unfold half, quarter, rdx in *.
  assert (H4 : 2 ^ I = 2 ^ (I - 2) * 2 ^ 2)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite H4. change (2 ^ 2) with 4.
  replace (3 * (2 ^ (I - 2) * 4)) with (3 * 2 ^ (I - 2) * 4) by ring.
  rewrite Z.div_mul by lia. rewrite Hh. ring.
Qed.

(** -1.0 is the complement: idx reflected, lin all ones; it is the middle of
    the negative half, so 1.0 and -1.0 sit at equal distance from the axis. *)
Theorem neg_one_fields : neg_one = word (span - 1 - idx_one) (rdx - 1).
Proof. unfold neg_one, one, word, full. ring. Qed.

Theorem neg_one_is_a_finite_negative : 2 <= neg_one <= msb - 1.
Proof.
  pose proof one_is_a_finite_positive.
  unfold neg_one. apply complement_pos_to_neg. exact H.
Qed.

Theorem neg_one_is_the_lines_negation : neg_one = P00_NumberLine.sbp_neg msb one.
Proof.
  pose proof one_is_a_finite_positive as Ho. pose proof full_split as Hf.
  pose proof rdx_ge_4. pose proof half_ge_2.
  assert (Hm : 4 <= msb) by (unfold msb; nia).
  unfold top in Ho.
  unfold neg_one, P00_NumberLine.sbp_neg, P00_NumberLine.c_zero,
    P00_NumberLine.c_nan, P00_NumberLine.full.
  destruct (Z.eqb_spec one 0); [lia |].
  destruct (Z.eqb_spec one (2 * msb - 1)); [lia |].
  lia.
Qed.

Theorem one_and_neg_one_flank_the_sign_mirror : one + neg_one = full - 1.
Proof. unfold neg_one. ring. Qed.

(** Displacements from 1.0, in codes: the smallest positive code is quarter
    idx steps below, the largest finite code (full-3) is half-1-quarter steps
    and rdx-3 codes above. *)
Theorem disp_smallest_pos : msb - one = - quarter * rdx.
Proof. unfold msb, one, word, idx_one. ring. Qed.

Theorem disp_largest_pos : top - one = (half - 1 - quarter) * rdx + (rdx - 3).
Proof.
  unfold top, one, word, idx_one. rewrite full_split. unfold msb. ring.
Qed.

(** ========================================================================= *)
(** 3. VALUE: GEOMETRIC lin, BASE e                                           *)
(** ========================================================================= *)

Open Scope R_scope.

Definition val (w : Z) : R := exp (IZR (w - one) / IZR rdx).

(** Signed value: positive half by position, negative half by complement. *)
Definition sval (w : Z) : R :=
  if (msb <=? w)%Z then val w else - val (full - 1 - w).

Lemma rdx_R_pos : 0 < IZR rdx.
Proof using HL. apply IZR_lt. pose proof rdx_ge_4 as H. clear - H. lia. Qed.

Theorem val_one : val one = 1.
Proof.
  unfold val. rewrite Z.sub_diag. unfold Rdiv. rewrite Rmult_0_l. apply exp_0.
Qed.

(** One idx step multiplies the value by e. *)
Theorem val_idx_step : forall w, val (w + rdx) = exp 1 * val w.
Proof.
  intros w. pose proof rdx_R_pos. unfold val. rewrite <- exp_plus. f_equal.
  replace (w + rdx - one)%Z with ((w - one) + rdx)%Z by ring.
  rewrite plus_IZR. field. lra.
Qed.

(** A position add about 1.0 is the product, a position subtract the
    quotient: exact, with no condition on lin. *)
Theorem val_mul : forall a b, val (a + b - one) = val a * val b.
Proof.
  intros a b. pose proof rdx_R_pos. unfold val. rewrite <- exp_plus. f_equal.
  replace (a + b - one - one)%Z with ((a - one) + (b - one))%Z by ring.
  rewrite plus_IZR. field. lra.
Qed.

Theorem val_div : forall a b, val (a - b + one) = val a / val b.
Proof.
  intros a b. pose proof rdx_R_pos. unfold val, Rdiv at 2.
  rewrite <- exp_Ropp, <- exp_plus. f_equal.
  replace (a - b + one - one)%Z with ((a - one) - (b - one))%Z by ring.
  rewrite minus_IZR. field. lra.
Qed.

Theorem val_strict_mono : forall a b, (a < b)%Z -> val a < val b.
Proof.
  intros a b Hab. pose proof rdx_R_pos. unfold val. apply exp_increasing.
  unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra |].
  apply IZR_lt. lia.
Qed.

Theorem val_smallest_pos : val msb = exp (- IZR quarter).
Proof.
  pose proof rdx_R_pos. unfold val. rewrite disp_smallest_pos. f_equal.
  rewrite mult_IZR, opp_IZR. field. lra.
Qed.

Theorem val_largest_pos :
  val top = exp (IZR (half - 1 - quarter)) * exp (IZR (rdx - 3) / IZR rdx).
Proof.
  pose proof rdx_R_pos. unfold val. rewrite disp_largest_pos.
  rewrite <- exp_plus. f_equal. rewrite plus_IZR, mult_IZR. field. lra.
Qed.

Theorem sval_one : sval one = 1.
Proof.
  pose proof one_is_a_finite_positive. unfold sval.
  destruct (Z.leb_spec msb one); [apply val_one | lia].
Qed.

Theorem sval_neg_one : sval neg_one = -1.
Proof.
  pose proof neg_one_is_a_finite_negative. unfold sval.
  destruct (Z.leb_spec msb neg_one); [lia |].
  replace (full - 1 - neg_one)%Z with one by (unfold neg_one; ring).
  rewrite val_one. reflexivity.
Qed.

(** The complement negates the signed value on every finite code. *)
Theorem sval_complement : forall w,
  (2 <= w <= top)%Z -> sval (full - 1 - w) = - sval w.
Proof.
  intros w Hw. pose proof full_split as Hf. unfold top in Hw. unfold sval.
  destruct (Z.leb_spec msb w); destruct (Z.leb_spec msb (full - 1 - w)).
  - lia.
  - replace (full - 1 - (full - 1 - w))%Z with w by ring. reflexivity.
  - ring.
  - lia.
Qed.

End Word.

(** ========================================================================= *)
(** 4. BOUNDS ON e, AS INTEGER COMPARISONS                                    *)
(** ========================================================================= *)

Open Scope R_scope.

Lemma exp_nat : forall (m : nat) x, exp (INR m * x) = exp x ^ m.
Proof.
  induction m as [| m IH]; intros x.
  - simpl. rewrite Rmult_0_l. apply exp_0.
  - rewrite S_INR. replace ((INR m + 1) * x) with (INR m * x + x) by ring.
    rewrite exp_plus, IH. simpl. ring.
Qed.

Lemma exp_INR : forall m : nat, exp (INR m) = exp 1 ^ m.
Proof. intros m. rewrite <- exp_nat. f_equal. ring. Qed.

Lemma exp_le_mono : forall x y, x <= y -> exp x <= exp y.
Proof.
  intros x y H. destruct (Rle_lt_or_eq_dec x y H) as [Hl | He].
  - left. apply exp_increasing. exact Hl.
  - subst. right. reflexivity.
Qed.

(** e >= (1 + 1/n)^n, from 1 + x <= e^x at x = 1/n. *)
Lemma e_ge_compound : forall n : nat, (0 < n)%nat -> (1 + / INR n) ^ n <= exp 1.
Proof.
  intros n Hn. assert (HnR : 0 < INR n) by (apply lt_0_INR; exact Hn).
  replace (exp 1) with (exp (INR n * / INR n)) by (f_equal; field; lra).
  rewrite exp_nat. apply pow_incr. split.
  - pose proof (Rinv_0_lt_compat _ HnR). lra.
  - apply exp_ineq1_le.
Qed.

(** If n^(nj) * A <= (n+1)^(nj) * B in Z, then A <= e^j * B. *)
Lemma exp_ge_ratio : forall (n j : nat) (A B : Z),
  (0 < n)%nat -> (0 <= B)%Z ->
  (Z.of_nat n ^ Z.of_nat (n * j) * A
     <= Z.of_nat (S n) ^ Z.of_nat (n * j) * B)%Z ->
  IZR A <= exp (INR j) * IZR B.
Proof.
  intros n j A B Hn HB Hc.
  set (r := 1 + / INR n).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; exact Hn).
  assert (HB' : 0 <= IZR B) by (apply IZR_le; exact HB).
  assert (Hr : r * INR n = INR (S n)) by (unfold r; rewrite S_INR; field; lra).
  assert (Hre : r ^ (n * j) <= exp (INR j)).
  { rewrite exp_INR, pow_mult. apply pow_incr. split.
    - apply pow_le. unfold r. pose proof (Rinv_0_lt_compat _ HnR). lra.
    - apply e_ge_compound. exact Hn. }
  assert (Hpow : INR n ^ (n * j) * (r ^ (n * j)) = INR (S n) ^ (n * j)).
  { rewrite <- Rpow_mult_distr, Rmult_comm, Hr. reflexivity. }
  assert (Hcheck : INR n ^ (n * j) * IZR A
                   <= INR n ^ (n * j) * (r ^ (n * j) * IZR B)).
  { rewrite <- Rmult_assoc, Hpow.
    rewrite !INR_IZR_INZ, !pow_IZR, <- !mult_IZR. apply IZR_le. exact Hc. }
  apply Rmult_le_reg_l in Hcheck; [| apply pow_lt; exact HnR].
  eapply Rle_trans; [exact Hcheck |].
  apply Rmult_le_compat_r; [exact HB' | exact Hre].
Qed.

Lemma exp_le_pow3 : forall m : nat, exp (INR m) <= 3 ^ m.
Proof.
  intros m. rewrite exp_INR. apply pow_incr.
  split; [left; apply exp_pos | apply exp_le_3].
Qed.

Lemma INR_Z2Nat : forall z, (0 <= z)%Z -> INR (Z.to_nat z) = IZR z.
Proof. intros z Hz. rewrite INR_IZR_INZ, Z2Nat.id by exact Hz. reflexivity. Qed.

Lemma exp_le_pow3_Z : forall z, (0 <= z)%Z -> exp (IZR z) <= IZR (3 ^ z).
Proof.
  intros z Hz. rewrite <- (INR_Z2Nat z Hz).
  replace (3 ^ z)%Z with (3 ^ Z.of_nat (Z.to_nat z))%Z
    by (rewrite Z2Nat.id by exact Hz; reflexivity).
  rewrite <- pow_IZR. apply exp_le_pow3.
Qed.

(** e <= (n/(n-1))^n, from 1 - 1/n <= e^(-1/n). *)
Lemma e_le_compound : forall n : nat, (2 <= n)%nat ->
  exp 1 <= (INR n / INR (n - 1)) ^ n.
Proof.
  intros n Hn.
  assert (HnR : 2 <= INR n) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hn).
  assert (Hm : INR (n - 1) = INR n - 1) by (rewrite minus_INR by lia; reflexivity).
  set (x := / INR n).
  assert (Hx : 0 < x <= 1 / 2).
  { unfold x. split; [apply Rinv_0_lt_compat; lra |].
    apply Rmult_le_reg_l with (INR n); [lra |].
    rewrite Rinv_r by lra. lra. }
  assert (Hup : exp x <= / (1 - x)).
  { pose proof (exp_ineq1_le (- x)) as H1.
    rewrite exp_Ropp in H1.
    replace (exp x) with (/ / exp x) by (apply Rinv_inv).
    apply Rinv_le_contravar; [lra | lra]. }
  replace (exp 1) with (exp (INR n * x)) by (f_equal; unfold x; field; lra).
  rewrite exp_nat. apply pow_incr. split; [left; apply exp_pos |].
  replace (INR n / INR (n - 1)) with (/ (1 - x)) by (rewrite Hm; unfold x; field; lra).
  exact Hup.
Qed.

(** If n^(nj) < (n-1)^(nj) * A in Z, then e^j < A. *)
Lemma exp_lt_ratio : forall (n j : nat) (A : Z),
  (2 <= n)%nat ->
  (Z.of_nat n ^ Z.of_nat (n * j) < Z.of_nat (n - 1) ^ Z.of_nat (n * j) * A)%Z ->
  exp (INR j) < IZR A.
Proof.
  intros n j A Hn Hc.
  assert (Hm0 : 0 < INR (n - 1)) by (apply lt_0_INR; lia).
  set (s := INR n / INR (n - 1)).
  assert (Hs : 0 <= s).
  { unfold s, Rdiv. apply Rmult_le_pos; [apply pos_INR |].
    left. apply Rinv_0_lt_compat. exact Hm0. }
  assert (Hse : exp (INR j) <= s ^ (n * j)).
  { rewrite exp_INR, pow_mult. apply pow_incr. split; [left; apply exp_pos |].
    apply e_le_compound. exact Hn. }
  assert (Hpow : INR (n - 1) ^ (n * j) * s ^ (n * j) = INR n ^ (n * j)).
  { rewrite <- Rpow_mult_distr. f_equal. unfold s. field. lra. }
  assert (Hcheck : INR (n - 1) ^ (n * j) * s ^ (n * j)
                   < INR (n - 1) ^ (n * j) * IZR A).
  { rewrite Hpow. rewrite !INR_IZR_INZ, !pow_IZR, <- mult_IZR.
    apply IZR_lt. exact Hc. }
  apply Rmult_lt_reg_l in Hcheck; [| apply pow_lt; exact Hm0].
  lra.
Qed.

(** ========================================================================= *)
(** 5. RANGE AGAINST AN IEEE-STYLE FORMAT                                     *)
(** ========================================================================= *)

(** The IEEE-style format with E = I-1 exponent bits and M = L mantissa bits:
    bias 2^(E-1) - 1, subnormal minimum 2^(1-bias-M), normal minimum
    2^(1-bias), maximum (2^(M+1) - 1) * 2^bias / 2^M. *)
Definition bias (I : Z) : Z := 2 ^ (I - 2) - 1.

Definition ieee_sub (I L : Z) : R := / IZR (2 ^ (bias I + L - 1)).
Definition ieee_norm (I : Z) : R := / IZR (2 ^ (bias I - 1)).

Definition ieee_max (I L : Z) : R :=
  IZR ((2 * rdx L - 1) * 2 ^ bias I) / IZR (rdx L).

(** The window covers the format down to the subnormal minimum, or down to
    the normal minimum, and up to the maximum. *)
Definition reaches_max (I L : Z) : Prop := ieee_max I L <= val I L (top I L).

Definition covers (I L : Z) : Prop :=
  val I L (msb I L) <= ieee_sub I L /\ reaches_max I L.

Definition covers_normal (I L : Z) : Prop :=
  val I L (msb I L) <= ieee_norm I /\ reaches_max I L.

(** Smallest positive at or below 2^-a, from e^quarter >= 2^a. *)
Lemma msb_le_from_check : forall (I L a : Z) (n : nat),
  (2 <= I)%Z -> (2 <= L)%Z -> (0 < n)%nat -> (0 <= a)%Z ->
  (Z.of_nat n ^ (Z.of_nat n * quarter I) * 2 ^ a
     <= Z.of_nat (S n) ^ (Z.of_nat n * quarter I))%Z ->
  val I L (msb I L) <= / IZR (2 ^ a).
Proof.
  intros I L a n HI HL Hn Ha Hc.
  pose proof (quarter_ge_1 I HI) as Hq.
  rewrite (val_smallest_pos I L) by lia.
  rewrite exp_Ropp. apply Rinv_le_contravar.
  - apply IZR_lt. apply Z.pow_pos_nonneg; lia.
  - pose proof (exp_ge_ratio n (Z.to_nat (quarter I)) (2 ^ a) 1 Hn ltac:(lia)) as H.
    rewrite INR_Z2Nat in H by lia. rewrite Rmult_1_r in H. apply H.
    rewrite Nat2Z.inj_mul, Z2Nat.id by lia. lia.
Qed.

(** Smallest positive above 2^-a, from e^quarter < 2^a. *)
Lemma msb_gt_from_check : forall (I L a : Z) (n : nat),
  (2 <= I)%Z -> (2 <= L)%Z -> (2 <= n)%nat -> (0 <= a)%Z ->
  (Z.of_nat n ^ (Z.of_nat n * quarter I)
     < Z.of_nat (n - 1) ^ (Z.of_nat n * quarter I) * 2 ^ a)%Z ->
  / IZR (2 ^ a) < val I L (msb I L).
Proof.
  intros I L a n HI HL Hn Ha Hc.
  pose proof (quarter_ge_1 I HI) as Hq.
  rewrite (val_smallest_pos I L) by lia.
  rewrite exp_Ropp. apply Rinv_lt_contravar.
  - apply Rmult_lt_0_compat; [apply exp_pos |].
    apply IZR_lt. apply Z.pow_pos_nonneg; lia.
  - rewrite <- (INR_Z2Nat (quarter I)) by lia. apply (exp_lt_ratio n); [exact Hn |].
    rewrite Nat2Z.inj_mul, Z2Nat.id by lia. exact Hc.
Qed.

(** Largest finite at or above the maximum, from
    e^(half-1-quarter) * (2R-3) >= (2R-1) * 2^bias. *)
Lemma max_from_check : forall (I L : Z) (n : nat),
  (2 <= I)%Z -> (2 <= L)%Z -> (0 < n)%nat -> (0 <= bias I)%Z ->
  (Z.of_nat n ^ (Z.of_nat n * (half I - 1 - quarter I))
     * ((2 * rdx L - 1) * 2 ^ bias I)
     <= Z.of_nat (S n) ^ (Z.of_nat n * (half I - 1 - quarter I))
        * (2 * rdx L - 3))%Z ->
  reaches_max I L.
Proof.
  intros I L n HI HL Hn Hb Hmax.
  pose proof (rdx_R_pos L HL) as Hr.
  pose proof (half_split I HI) as Hh. pose proof (quarter_ge_1 I HI) as Hq.
  unfold reaches_max. rewrite (val_largest_pos I L) by lia.
  apply Rle_trans with (exp (IZR (half I - 1 - quarter I))
                        * (1 + IZR (rdx L - 3) / IZR (rdx L))).
  2: { apply Rmult_le_compat_l; [left; apply exp_pos | apply exp_ineq1_le]. }
  replace (1 + IZR (rdx L - 3) / IZR (rdx L))
    with (IZR (2 * rdx L - 3) / IZR (rdx L))
    by (rewrite !minus_IZR, mult_IZR; field; lra).
  unfold ieee_max, Rdiv. rewrite <- Rmult_assoc.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hr |].
  pose proof (exp_ge_ratio n (Z.to_nat (half I - 1 - quarter I))
                ((2 * rdx L - 1) * 2 ^ bias I) (2 * rdx L - 3) Hn) as H.
  rewrite INR_Z2Nat in H by lia. apply H.
  - pose proof (rdx_ge_4 L HL). lia.
  - rewrite Nat2Z.inj_mul, Z2Nat.id by lia. exact Hmax.
Qed.

Ltac zle := apply Z.leb_le; vm_compute; reflexivity.
Ltac zlt := apply Z.ltb_lt; vm_compute; reflexivity.
Ltac zside := first [lia | zle | zlt].

(** ** 10 bits: 5:5 covers e4m5 including subnormals; 4:6 covers e3m6 down to
       the normal minimum and misses its subnormal minimum. *)
Theorem split_5_5_covers : covers 5 5.
Proof.
  split.
  - apply (msb_le_from_check 5 5 _ 10); zside.
  - apply (max_from_check 5 5 2); zside.
Qed.

Theorem split_4_6_covers_normal : covers_normal 4 6.
Proof.
  split.
  - apply (msb_le_from_check 4 6 _ 2); zside.
  - apply (max_from_check 4 6 2); zside.
Qed.

Theorem split_4_6_misses_subnormal : ieee_sub 4 6 < val 4 6 (msb 4 6).
Proof. apply (msb_gt_from_check 4 6 _ 3); zside. Qed.

(** ** 12 bits: 4:8 and 5:7 cover down to the normal minimum and miss the
       subnormal minimum. *)
Theorem split_4_8_covers_normal : covers_normal 4 8.
Proof.
  split.
  - apply (msb_le_from_check 4 8 _ 2); zside.
  - apply (max_from_check 4 8 2); zside.
Qed.

Theorem split_4_8_misses_subnormal : ieee_sub 4 8 < val 4 8 (msb 4 8).
Proof. apply (msb_gt_from_check 4 8 _ 2); zside. Qed.

Theorem split_5_7_covers_normal : covers_normal 5 7.
Proof.
  split.
  - apply (msb_le_from_check 5 7 _ 2); zside.
  - apply (max_from_check 5 7 2); zside.
Qed.

Theorem split_5_7_misses_subnormal : ieee_sub 5 7 < val 5 7 (msb 5 7).
Proof. apply (msb_gt_from_check 5 7 _ 5); zside. Qed.

(** ** 16 bits, 6:10 against f16 (the SBP16 layout is 5:11, P74): normal minimum and maximum, not the
       subnormal minimum. *)
Theorem split_6_10_covers_f16_normal : covers_normal 6 10.
Proof.
  split.
  - apply (msb_le_from_check 6 10 _ 2); zside.
  - apply (max_from_check 6 10 2); zside.
Qed.

Theorem split_6_10_misses_f16_subnormal : ieee_sub 6 10 < val 6 10 (msb 6 10).
Proof. apply (msb_gt_from_check 6 10 _ 14); zside. Qed.

(** ** 9:23 (the SBP32 layout) covers f32 and 12:52 covers f64, subnormals
       included. The SBP64 layout is 16:48 (P04). *)
Theorem sbp32_covers_f32 : covers 9 23.
Proof.
  split.
  - apply (msb_le_from_check 9 23 _ 2); zside.
  - apply (max_from_check 9 23 2); zside.
Qed.

Theorem split_12_52_covers_f64 : covers 12 52.
Proof.
  split.
  - apply (msb_le_from_check 12 52 _ 2); zside.
  - apply (max_from_check 12 52 2); zside.
Qed.

(** ========================================================================= *)
(** 6. THE WORDS AT EACH INSTANCE                                             *)
(** ========================================================================= *)

Open Scope Z_scope.

(** 1.0 is 0xC0..0 and -1.0 is 0x3F..F at every width; one idx step up is e. *)
Example sbp8_words : one 3 5 = 0xC0 /\ neg_one 3 5 = 0x3F /\ msb 3 5 = 0x80.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example sbp12_words :
  one 5 7 = 0xC00 /\ neg_one 5 7 = 0x3FF /\ msb 5 7 = 0x800.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example split_6_10_words :
  one 6 10 = 0xC000 /\ neg_one 6 10 = 0x3FFF /\
  one 6 10 + rdx 10 = 0xC400 /\ msb 6 10 = 0x8000 /\ top 6 10 = 0xFFFD.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example sbp32_words :
  one 9 23 = 0xC0000000 /\ neg_one 9 23 = 0x3FFFFFFF /\
  one 9 23 + rdx 23 = 0xC0800000.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example split_12_52_words :
  one 12 52 = 0xC000000000000000 /\
  neg_one 12 52 = 0x3FFFFFFFFFFFFFFF /\
  one 12 52 + rdx 52 = 0xC010000000000000.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The words of the P74 / P04 layouts that are not comparison splits. *)
Example sbp16_words :
  one 5 11 = 0xC000 /\ neg_one 5 11 = 0x3FFF /\
  one 5 11 + rdx 11 = 0xC800 /\ msb 5 11 = 0x8000 /\ top 5 11 = 0xFFFD.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example sbp48_words :
  one 12 36 = 0xC00000000000 /\ neg_one 12 36 = 0x3FFFFFFFFFFF /\
  one 12 36 + rdx 36 = 0xC01000000000 /\ msb 12 36 = 0x800000000000.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example sbp64_words :
  one 16 48 = 0xC000000000000000 /\
  neg_one 16 48 = 0x3FFFFFFFFFFFFFFF /\
  one 16 48 + rdx 48 = 0xC001000000000000.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The sign mirror at each width: twice it is full - 1. *)
Example sign_mirrors :
  full 6 10 - 1 = 2 * 0x7FFF + 1 /\
  full 9 23 - 1 = 2 * 0x7FFFFFFF + 1 /\
  full 12 52 - 1 = 2 * 0x7FFFFFFFFFFFFFFF + 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

End W.
