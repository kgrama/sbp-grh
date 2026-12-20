(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85s_HeterodyneSum.v — the sum x + y of two heterodyne operands.

    Operand x sits in base B_A at position a, operand y in base B_B at
    position b: x = e^(a lnA), y = e^(b lnB). The log of their sum splits
    into a linear term and one curve of the phase psi = a lnA - b lnB
    (P85_LogNoExpAddSub.v heterodyne_phase):

      ln (x + y) = a lnA + ln (1 + e^-psi)

    Proved here:
      sum_decomposition         the split, exact
      sum_matched_update        moving along da lnA = db lnB shifts the result
                                by da lnA exactly: no curve is evaluated
      sum_correction_range      0 < ln(1 + e^-psi) <= ln 2 for psi >= 0
      sum_correction_le_exp     ln(1 + e^-psi) <= e^-psi
      sum_absorbed_in_codes     past psi_abs = ln(2^(L+1) / lnB) the
                                correction is under half a code of a word
                                with L lin bits in base B: the result is the
                                dominant operand
      absorb_slots_decrease     psi_abs / lnB, the absorption gap in idx
                                slots, falls as lnB grows
      gap_split                 a gap of g codes is g / 2^L idx slots and
                                g mod 2^L lin codes
      gap_phase_split           its phase is Delta idx * lnB + Delta lin *
                                lnB / 2^L nepers
      lin_err_is_ln_cosh        ln(1 + e^-psi) - (ln 2 - psi/2) = ln cosh(psi/2)
      lin_err_bounds            0 <= that error <= psi^2/8 * e^(psi/2)
      lin_err_mono              the error grows with psi: the linear window
                                is an interval starting at gap 0
      linear_window_in_codes    psi^2 e^(psi/2) <= 4 lnB / 2^L puts the
                                linear form within half a code
      xor_prefix_gap            words agreeing above bit n (the XOR shifted
                                right by n is 0, clz >= W - n) are less than
                                2^n codes apart
      xor_correction_estimate   then the correction in codes is within
                                2^n / 4 of C - 2^n / 4, C = 2^L ln 2 / lnB:
                                the leading-zero count of a XOR b alone
                                estimates the sum's correction
      xor_ones_gap              a XOR b with its leading 1 at bit s + m, a run
                                of m ones down to bit s + 1 and a 0 at bit s
                                (shifted right by s it is 2^(m+1) - 2) puts
                                the gap in (2^s, 2^(s+m+1) - 2^s)
      xor_ones_sum_bracket      the sum correction for that gap lies between
                                its values at the two ends

    Measured gap range per (clz, leading ones) at SBP32 silver, 20000 f32
    pairs: max/min 1.7-2.9 for 1 one, 3.0-6.7 for 2, 7.0-14.1 for 3,
    13-29.6 for 4, 27-48.8 for 5; the proved ranges are 3, 7, 15, 31, 63.

    A code is one lin LSB of the word. A gap between two words of one layout
    is w_a - w_b in codes; a carry out of lin moves idx by one, so 2^L codes
    make one idx slot of lnB nepers.

    Absorption gap at L = 23 (SBP32), idx slots, mpmath 30 digits:
      base 2 24.53, e 16.64, 1/alpha 3.06, light-ms 1.12, light-min 0.57,
      Avogadro 0.23.

    Linear window (last gap with 2^L ln cosh(psi/2) / lnB <= 1/2) and sum
    absorption (first gap with 2^L ln(1 + e^-psi) / lnB <= 1/2), both exact
    criteria, mpmath 60 digits, gap as idx:lin = (g / 2^L):(g mod 2^L). The
    window starts at gap 0:0 in every row. P04 lin widths:

    SBP16 (L = 11)  lin window max     sum absorbs at
      plastic      0x0:0xaa           0x22:0xbb
      e            0x0:0x5a           0x8:0x28b
      1/alpha      0x0:0x28           0x1:0x2ef
      light-ms     0x0:0x19           0x0:0x3ab
      light-min    0x0:0x12           0x0:0x1bf
      Avogadro     0x0:0xc            0x0:0xa2

    SBP32 (L = 23)  lin window max     sum absorbs at
      plastic      0x0:0x2aab         0x3f:0x55df3c
      e            0x0:0x16a0         0x10:0x515920
      1/alpha      0x0:0xa33          0x3:0x7525e
      light-ms     0x0:0x65f          0x1:0xf1ff3
      light-min    0x0:0x4a8          0x0:0x4909b0
      Avogadro     0x0:0x30e          0x0:0x1d8801

    SBP48 (L = 36)  lin window max     sum absorbs at
      plastic      0x0:0xf1617        0x5f:0xb725fcc10
      e            0x0:0x80000        0x19:0xa57d76d15
      1/alpha      0x0:0x39b49        0x4:0xe37b1533d
      light-ms     0x0:0x240b5        0x1:0xd52bc8819
      light-min    0x0:0x1a575        0x0:0xf3c47fff9
      Avogadro     0x0:0x114c5        0x0:0x653124edb

    SBP64 (L = 48)  lin window max     sum absorbs at
      plastic      0x0:0x3c585e4      0x7d:0x4b858b096acc
      e            0x0:0x2000000      0x21:0xf6d6966f28b7
      1/alpha      0x0:0xe6d25b       0x6:0x9440f243e988
      light-ms     0x0:0x902d78       0x2:0x7e0585a83244
      light-min    0x0:0x695d58       0x1:0x4df1d9b79f4b
      Avogadro     0x0:0x453141       0x0:0x8c14a847fe54

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith Lia.
From SBP Require Import N15_VonMangoldtLine P85_LogNoExpAddSub.

Open Scope R_scope.

(** The sum correction as a function of the phase. *)
Definition corr_sum (psi : R) : R := ln (1 + exp (- psi)).

Section Heterodyne.

Variables lA lB : R.
Hypothesis HA : 0 < lA.
Hypothesis HB : 0 < lB.

Definition phase (a b : R) : R := heterodyne_phase a b lA lB.

Lemma phase_unfold : forall a b, phase a b = a * lA - b * lB.
Proof. intros. reflexivity. Qed.

Theorem sum_decomposition : forall a b,
  ln (exp (a * lA) + exp (b * lB)) = a * lA + corr_sum (phase a b).
Proof.
  intros a b. unfold corr_sum. rewrite phase_unfold.
  replace (exp (a * lA) + exp (b * lB))
    with (exp (a * lA) * (1 + exp (- (a * lA - b * lB)))).
  - rewrite ln_mult; [rewrite ln_exp; reflexivity | apply exp_pos |].
    pose proof (exp_pos (- (a * lA - b * lB))). lra.
  - rewrite Rmult_plus_distr_l, Rmult_1_r, <- exp_plus.
    f_equal. f_equal. ring.
Qed.

(** Along the matched trajectory the phase does not move, so the sum's log
    moves by the linear term alone. *)
Theorem sum_matched_update : forall a b da db,
  da * lA = db * lB ->
  ln (exp ((a + da) * lA) + exp ((b + db) * lB))
  = ln (exp (a * lA) + exp (b * lB)) + da * lA.
Proof.
  intros a b da db Hm.
  rewrite !sum_decomposition.
  replace (phase (a + da) (b + db)) with (phase a b)
    by (rewrite !phase_unfold; nra).
  ring.
Qed.

End Heterodyne.

(** ========================================================================= *)
(** THE CURVE IS BOUNDED AND DIES OFF                                         *)
(** ========================================================================= *)

Theorem sum_correction_range : forall psi,
  0 <= psi -> 0 < corr_sum psi <= ln 2.
Proof.
  intros psi Hp. unfold corr_sum.
  pose proof (exp_pos (- psi)) as He.
  assert (Hle : exp (- psi) <= 1).
  { rewrite <- exp_0. destruct (Req_dec psi 0) as [-> | Hn].
    - rewrite Ropp_0. right. reflexivity.
    - left. apply exp_increasing. lra. }
  split.
  - rewrite <- ln_1. apply ln_increasing; lra.
  - destruct (Req_dec (exp (- psi)) 1) as [E | E].
    + rewrite E. replace (1 + 1) with 2 by lra. right. reflexivity.
    + left. apply ln_increasing; lra.
Qed.

Theorem sum_correction_le_exp : forall psi, corr_sum psi <= exp (- psi).
Proof.
  intros psi. unfold corr_sum. apply ln_1_plus_le. left. apply exp_pos.
Qed.

(** The absorption threshold, in nepers, for L lin bits in base B. *)
Definition psi_abs (L : nat) (lB : R) : R := ln (2 ^ (S L) / lB).

(** Past the threshold the correction, measured in codes of a word with L lin
    bits in base B (2^L codes per factor B), is at most half a code. *)
Theorem sum_absorbed_in_codes : forall (L : nat) lB psi,
  0 < lB -> psi_abs L lB <= psi ->
  2 ^ L * corr_sum psi / lB <= 1 / 2.
Proof.
  intros L lB psi HB Hp.
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  assert (HP : 0 < 2 ^ S L) by (apply pow_lt; lra).
  assert (HK : 0 < 2 ^ S L / lB)
    by (apply Rdiv_lt_0_compat; [apply pow_lt; lra | exact HB]).
  assert (He : exp (- psi) <= lB / 2 ^ S L).
  { replace (lB / 2 ^ S L) with (exp (- psi_abs L lB)).
    - apply Rle_trans with (exp (- psi_abs L lB)); [| right; reflexivity].
      destruct (Rle_lt_or_eq_dec _ _ Hp) as [Hl | Heq].
      + left. apply exp_increasing. lra.
      + rewrite Heq. right. reflexivity.
    - unfold psi_abs. rewrite exp_Ropp, exp_ln by exact HK.
      field. split; lra. }
  pose proof (sum_correction_le_exp psi) as Hc.
  pose proof (sum_correction_range psi) as Hr.
  apply Rmult_le_reg_r with lB; [exact HB |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
  replace (2 ^ S L) with (2 * 2 ^ L) in He by reflexivity.
  apply Rle_trans with (2 ^ L * exp (- psi)).
  - apply Rmult_le_compat_l; [lra | exact Hc].
  - apply Rmult_le_reg_l with 2; [lra |].
    replace (2 * (2 ^ L * exp (- psi))) with ((2 * 2 ^ L) * exp (- psi)) by ring.
    replace (2 * (1 * / 2 * lB)) with lB by field.
    apply Rmult_le_reg_r with (/ (2 * 2 ^ L)); [apply Rinv_0_lt_compat; lra |].
    replace ((2 * 2 ^ L) * exp (- psi) * / (2 * 2 ^ L)) with (exp (- psi))
      by (field; lra).
    exact He.
Qed.

(** The absorption gap in idx slots, psi_abs / lnB, falls as the base grows:
    a larger base reaches the dominant-operand region in fewer slots. *)
Theorem absorb_slots_decrease : forall (L : nat) l1 l2,
  0 < l1 < l2 -> l2 <= 2 ^ S L ->
  psi_abs L l2 / l2 < psi_abs L l1 / l1.
Proof.
  intros L l1 l2 [H1 H12] Hk.
  assert (HP : 0 < 2 ^ S L) by (apply pow_lt; lra).
  assert (Hln : ln (2 ^ S L / l2) < ln (2 ^ S L / l1)).
  { apply ln_increasing.
    - apply Rdiv_lt_0_compat; lra.
    - unfold Rdiv. apply Rmult_lt_compat_l; [exact HP |].
      apply Rinv_lt_contravar; nra. }
  assert (H0 : 0 <= ln (2 ^ S L / l2)).
  { rewrite <- ln_1. destruct (Req_dec (2 ^ S L / l2) 1) as [E | E].
    - rewrite E. right. reflexivity.
    - left. apply ln_increasing; [lra |].
      apply Rmult_lt_reg_r with l2; [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra.
      assert (l2 < 2 ^ S L).
      { destruct (Req_dec l2 (2 ^ S L)) as [E2 | E2]; [| lra].
        exfalso. apply E. rewrite E2. field. lra. }
      lra. }
  unfold psi_abs, Rdiv at 1 3.
  apply Rle_lt_trans with (ln (2 ^ S L / l2) * / l1).
  - apply Rmult_le_compat_l; [exact H0 |].
    apply Rinv_le_contravar; lra.
  - apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; lra | exact Hln].
Qed.

(** ========================================================================= *)
(** GAPS IN CODES: THE IDX AND LIN FIELDS                                     *)
(** ========================================================================= *)

Section GapCodes.
Open Scope Z_scope.

Definition gap_idx (L g : Z) : Z := g / 2 ^ L.
Definition gap_lin (L g : Z) : Z := g mod 2 ^ L.

Theorem gap_split : forall L g, 0 <= L ->
  g = gap_idx L g * 2 ^ L + gap_lin L g /\ 0 <= gap_lin L g < 2 ^ L.
Proof.
  intros L g HL. unfold gap_idx, gap_lin.
  assert (H : 0 < 2 ^ L) by (apply Z.pow_pos_nonneg; lia).
  split; [rewrite Z.mul_comm; apply Z.div_mod; lia | apply Z.mod_pos_bound; exact H].
Qed.

(** The SBP32 rows of the table above. *)
Theorem sbp32_gaps_in_fields :
  gap_idx 23 2611 = 0 /\ gap_lin 23 2611 = 2611 /\
  gap_idx 23 25645662 = 3 /\ gap_lin 23 25645662 = 479838 /\
  gap_idx 23 1935361 = 0 /\ gap_lin 23 1935361 = 1935361 /\
  gap_idx 23 139548960 = 16 /\ gap_lin 23 139548960 = 5331232 /\
  gap_idx 23 534110012 = 63 /\ gap_lin 23 534110012 = 5627708.
Proof. repeat split; vm_compute; reflexivity. Qed.

End GapCodes.

(** The phase of a gap of g codes in base B. *)
Definition gap_phase (L : nat) (lB : R) (g : Z) : R := IZR g * lB / 2 ^ L.

Theorem gap_phase_split : forall (L : nat) lB g,
  gap_phase L lB g
  = IZR (gap_idx (Z.of_nat L) g) * lB
    + IZR (gap_lin (Z.of_nat L) g) * lB / 2 ^ L.
Proof.
  intros L lB g. unfold gap_phase.
  destruct (gap_split (Z.of_nat L) g ltac:(lia)) as [Hs _].
  assert (H2 : 2 ^ L = IZR (2 ^ Z.of_nat L)) by (rewrite <- pow_IZR; reflexivity).
  assert (Hp : 0 < 2 ^ L) by (apply pow_lt; lra).
  rewrite Hs at 1. rewrite plus_IZR, mult_IZR, <- H2. field. lra.
Qed.

(** ========================================================================= *)
(** THE LINEAR WINDOW                                                         *)
(** ========================================================================= *)

(** Near gap 0 the correction is ln 2 - psi/2; lin_err is what that misses. *)
Definition lin_err (psi : R) : R := corr_sum psi - (ln 2 - psi / 2).

Theorem lin_err_is_ln_cosh : forall psi, lin_err psi = ln (cosh (psi / 2)).
Proof.
  intros psi. unfold lin_err, corr_sum, cosh.
  pose proof (exp_pos (- psi)) as H1. pose proof (exp_pos (psi / 2)) as H2.
  assert (Hq : (exp (psi / 2) + exp (- (psi / 2))) / 2
               = (1 + exp (- psi)) * exp (psi / 2) * / 2).
  { rewrite Rmult_plus_distr_r, Rmult_1_l, <- exp_plus.
    replace (- psi + psi / 2) with (- (psi / 2)) by field. unfold Rdiv. ring. }
  rewrite Hq, ln_mult, ln_mult, ln_exp, ln_Rinv by
    (try apply Rinv_0_lt_compat; try apply Rmult_lt_0_compat; lra).
  ring.
Qed.

Definition ln_le_mono : forall x y, 0 < x -> x <= y -> ln x <= ln y :=
  N15_VonMangoldtLine.ln_le_compat.

Lemma cosh_at_least_1 : forall x, 1 <= cosh x.
Proof.
  intros x. unfold cosh. rewrite exp_Ropp.
  pose proof (exp_pos x) as Hu. set (u := exp x) in *.
  assert (Hv : 0 < / u) by (apply Rinv_0_lt_compat; lra).
  assert (Hd : u + / u - 2 = (u - 1) * (u - 1) * / u) by (field; lra).
  assert (0 <= (u - 1) * (u - 1) * / u)
    by (apply Rmult_le_pos; [apply Rle_0_sqr | lra]).
  lra.
Qed.

Lemma exp_ge_1 : forall x, 0 <= x -> 1 <= exp x.
Proof.
  intros x Hx. rewrite <- exp_0.
  destruct (Rle_lt_or_eq_dec _ _ Hx) as [H | <-];
    [left; apply exp_increasing; lra | right; reflexivity].
Qed.

Lemma cosh_mono : forall x y, 0 <= x <= y -> cosh x <= cosh y.
Proof.
  intros x y [Hx Hxy]. unfold cosh. rewrite !exp_Ropp.
  assert (Ha : 1 <= exp x) by (apply exp_ge_1; lra).
  assert (Hab : exp x <= exp y).
  { destruct (Rle_lt_or_eq_dec _ _ Hxy) as [H | <-];
      [left; apply exp_increasing; lra | right; reflexivity]. }
  set (a := exp x) in *. set (b := exp y) in *.
  assert (Hd : b + / b - (a + / a) = (b - a) * (a * b - 1) * / (a * b))
    by (field; lra).
  assert (0 <= (b - a) * (a * b - 1) * / (a * b)).
  { assert (Hb1 : 1 <= b) by lra.
    assert (Hab1 : 1 <= a * b).
    { replace 1 with (1 * 1) by ring. apply Rmult_le_compat; lra. }
    apply Rmult_le_pos; [apply Rmult_le_pos; lra |].
    left; apply Rinv_0_lt_compat; lra. }
  lra.
Qed.

Lemma cosh_minus_1_le : forall x, 0 <= x -> cosh x - 1 <= x * x / 2 * exp x.
Proof.
  intros x Hx. set (y := x / 2).
  assert (Hyy : exp y * exp y = exp x)
    by (rewrite <- exp_plus; f_equal; unfold y; field).
  assert (Hnn : exp (- y) * exp (- y) = exp (- x))
    by (rewrite <- exp_plus; f_equal; unfold y; field).
  assert (Hyn : exp y * exp (- y) = 1)
    by (rewrite <- exp_plus; replace (y + - y) with 0 by ring; apply exp_0).
  set (D := exp y - exp (- y)).
  assert (Hc : cosh x - 1 = D * D / 2).
  { unfold cosh, D.
    replace ((exp y - exp (- y)) * (exp y - exp (- y)))
      with (exp y * exp y - 2 * (exp y * exp (- y)) + exp (- y) * exp (- y))
      by ring.
    rewrite Hyy, Hnn, Hyn. field. }
  assert (Hey : 0 < exp y) by apply exp_pos.
  assert (H2y : exp y * exp (- (2 * y)) = exp (- y))
    by (rewrite <- exp_plus; f_equal; ring).
  assert (Hle1 : exp (- (2 * y)) <= 1).
  { rewrite <- exp_0. destruct (Req_dec y 0) as [E | E].
    - rewrite E. replace (- (2 * 0)) with 0 by ring. right. reflexivity.
    - left. apply exp_increasing. unfold y in *. lra. }
  pose proof (exp_ineq1_le (- (2 * y))) as Hlo.
  assert (HD : D = exp y * (1 - exp (- (2 * y)))) by (unfold D; rewrite <- H2y; ring).
  assert (HD0 : 0 <= D) by (rewrite HD; apply Rmult_le_pos; lra).
  assert (HD1 : D <= 2 * y * exp y).
  { rewrite HD. replace (2 * y * exp y) with (exp y * (2 * y)) by ring.
    apply Rmult_le_compat_l; lra. }
  assert (HDD : D * D <= (2 * y * exp y) * (2 * y * exp y))
    by (apply Rmult_le_compat; lra).
  rewrite Hc.
  replace ((2 * y * exp y) * (2 * y * exp y)) with (4 * y * y * (exp y * exp y))
    in HDD by ring.
  rewrite Hyy in HDD. unfold y in HDD. lra.
Qed.

Theorem lin_err_bounds : forall psi, 0 <= psi ->
  0 <= lin_err psi <= psi * psi / 8 * exp (psi / 2).
Proof.
  intros psi Hp. rewrite lin_err_is_ln_cosh.
  pose proof (cosh_at_least_1 (psi / 2)) as H1.
  split.
  - rewrite <- ln_1. apply ln_le_mono; lra.
  - pose proof (cosh_minus_1_le (psi / 2) ltac:(lra)) as Hc.
    pose proof (ln_1_plus_le (cosh (psi / 2) - 1) ltac:(lra)) as Hl.
    replace (1 + (cosh (psi / 2) - 1)) with (cosh (psi / 2)) in Hl by ring.
    replace (psi * psi / 8 * exp (psi / 2))
      with (psi / 2 * (psi / 2) / 2 * exp (psi / 2)) by field.
    lra.
Qed.

Theorem lin_err_mono : forall p q, 0 <= p <= q -> lin_err p <= lin_err q.
Proof.
  intros p q Hpq. rewrite !lin_err_is_ln_cosh.
  pose proof (cosh_at_least_1 (p / 2)).
  apply ln_le_mono; [lra | apply cosh_mono; lra].
Qed.

(** The linear form is within half a code of a word with L lin bits in
    base B once psi^2 e^(psi/2) <= 4 lnB / 2^L. *)
Theorem linear_window_in_codes : forall (L : nat) lB psi,
  0 < lB -> 0 <= psi ->
  psi * psi * exp (psi / 2) <= 4 * lB / 2 ^ L ->
  2 ^ L * Rabs (corr_sum psi - (ln 2 - psi / 2)) / lB <= 1 / 2.
Proof.
  intros L lB psi HB Hp Hw.
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  fold (lin_err psi).
  destruct (lin_err_bounds psi Hp) as [H0 Hu].
  rewrite Rabs_pos_eq by exact H0.
  assert (Hl : lin_err psi <= lB / (2 * 2 ^ L)).
  { apply Rle_trans with (psi * psi / 8 * exp (psi / 2)); [exact Hu |].
    apply Rmult_le_reg_l with 8; [lra |].
    replace (8 * (psi * psi / 8 * exp (psi / 2))) with (psi * psi * exp (psi / 2))
      by field.
    apply Rle_trans with (4 * lB / 2 ^ L); [exact Hw |].
    right. field. lra. }
  replace (2 ^ L * lin_err psi / lB) with (lin_err psi * (2 ^ L / lB)) by (field; lra).
  apply Rle_trans with (lB / (2 * 2 ^ L) * (2 ^ L / lB)).
  - apply Rmult_le_compat_r; [left; apply Rdiv_lt_0_compat; lra | exact Hl].
  - right. field. split; lra.
Qed.

(** ========================================================================= *)
(** THE CORRECTION FROM THE LEADING ZEROS OF a XOR b                          *)
(** ========================================================================= *)

(** Words that agree above bit n sit in one block of 2^n codes. *)
Theorem xor_prefix_gap : forall a b n,
  (0 <= a)%Z -> (0 <= b)%Z -> (0 <= n)%Z ->
  Z.shiftr (Z.lxor a b) n = 0%Z ->
  (Z.abs (a - b) < 2 ^ n)%Z.
Proof.
  intros a b n Ha Hb Hn Hx.
  rewrite Z.shiftr_lxor in Hx.
  apply (proj1 (Z.lxor_eq_0_iff (Z.shiftr a n) (Z.shiftr b n))) in Hx.
  rewrite !Z.shiftr_div_pow2 in Hx by exact Hn.
  assert (Hp : (0 < 2 ^ n)%Z) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod a (2 ^ n) ltac:(lia)) as Ea.
  pose proof (Z.div_mod b (2 ^ n) ltac:(lia)) as Eb.
  pose proof (Z.mod_pos_bound a (2 ^ n) Hp).
  pose proof (Z.mod_pos_bound b (2 ^ n) Hp).
  rewrite Hx in Ea. lia.
Qed.

(** For a gap below 2^n codes the correction in codes is in
    (C - 2^n / 2, C]: the upper end is gap 0, the lower end the linear form
    at the largest gap, which the curve never goes under (lin_err >= 0). *)
Theorem gap_correction_bracket : forall (L : nat) lB (g K : R),
  0 < lB -> 0 <= g < K ->
  2 ^ L * ln 2 / lB - K / 2 < 2 ^ L * corr_sum (g * lB / 2 ^ L) / lB
  <= 2 ^ L * ln 2 / lB.
Proof.
  intros L lB g K HB [Hg HK].
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  set (psi := g * lB / 2 ^ L).
  assert (Hp : 0 <= psi) by (unfold psi; apply Rmult_le_pos;
    [apply Rmult_le_pos; lra | left; apply Rinv_0_lt_compat; lra]).
  destruct (sum_correction_range psi Hp) as [_ Hhi].
  destruct (lin_err_bounds psi Hp) as [Hlo _]. unfold lin_err in Hlo.
  assert (Hk : 0 < 2 ^ L / lB) by (apply Rdiv_lt_0_compat; lra).
  split.
  - replace (2 ^ L * corr_sum psi / lB) with (2 ^ L / lB * corr_sum psi) by (field; lra).
    replace (2 ^ L * ln 2 / lB - K / 2) with (2 ^ L / lB * (ln 2 - psi / 2) + (g - K) / 2)
      by (unfold psi; field; split; lra).
    assert (2 ^ L / lB * (ln 2 - psi / 2) <= 2 ^ L / lB * corr_sum psi)
      by (apply Rmult_le_compat_l; lra).
    lra.
  - replace (2 ^ L * corr_sum psi / lB) with (2 ^ L / lB * corr_sum psi) by (field; lra).
    replace (2 ^ L * ln 2 / lB) with (2 ^ L / lB * ln 2) by (field; lra).
    apply Rmult_le_compat_l; lra.
Qed.

(** The XOR estimate: words agreeing above bit n give a correction within
    2^n / 4 codes of C - 2^n / 4. *)
Theorem xor_correction_estimate : forall (L : nat) lB a b n,
  0 < lB -> (0 <= a)%Z -> (0 <= b)%Z -> (0 <= n)%Z ->
  Z.shiftr (Z.lxor a b) n = 0%Z ->
  Rabs (2 ^ L * corr_sum (IZR (Z.abs (a - b)) * lB / 2 ^ L) / lB
        - (2 ^ L * ln 2 / lB - IZR (2 ^ n) / 4)) <= IZR (2 ^ n) / 4.
Proof.
  intros L lB a b n HB Ha Hb Hn Hx.
  pose proof (xor_prefix_gap a b n Ha Hb Hn Hx) as Hg.
  assert (Hg' : 0 <= IZR (Z.abs (a - b)) < IZR (2 ^ n)).
  { split; [apply IZR_le; lia | apply IZR_lt; exact Hg]. }
  destruct (gap_correction_bracket L lB _ _ HB Hg') as [Hl Hu].
  apply Rabs_le. lra.
Qed.

(** ========================================================================= *)
(** THE GAP FROM THE LEADING ONES OF a XOR b                                  *)
(** ========================================================================= *)

Section XorOnes.
Open Scope Z_scope.

Lemma land_lnot_nonneg_l : forall a b, 0 <= a -> 0 <= Z.land a (Z.lnot b).
Proof. intros a b Ha. apply Z.land_nonneg. left. exact Ha. Qed.

Lemma land_lnot_nonneg_r : forall a b, 0 <= b -> 0 <= Z.land (Z.lnot a) b.
Proof. intros a b Hb. apply Z.land_nonneg. right. exact Hb. Qed.

(** a = (a AND NOT b) + (a AND b), the two parts disjoint. *)
Lemma split_and_not : forall a b,
  a = Z.land a (Z.lnot b) + Z.land a b.
Proof.
  intros a b. rewrite Z.add_nocarry_lxor.
  - apply Z.bits_inj'. intros n Hn.
    rewrite Z.lxor_spec, !Z.land_spec, Z.lnot_spec by exact Hn.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, Z.lnot_spec, Z.bits_0 by exact Hn.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
Qed.

(** a XOR b = (a AND NOT b) + (NOT a AND b), disjoint. *)
Lemma xor_is_two_parts : forall a b,
  Z.lxor a b = Z.land a (Z.lnot b) + Z.land (Z.lnot a) b.
Proof.
  intros a b. rewrite Z.add_nocarry_lxor.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.lxor_spec, !Z.land_spec, !Z.lnot_spec by exact Hn.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, !Z.lnot_spec, Z.bits_0 by exact Hn.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
Qed.

(** The borrow part NOT a AND b sits inside a XOR b, so it is even when the
    XOR is. *)
Lemma borrow_even : forall a b,
  Z.odd (Z.lxor a b) = false -> Z.odd (Z.land (Z.lnot a) b) = false.
Proof.
  intros a b H. rewrite <- !Z.bit0_odd in *.
  rewrite Z.lxor_spec in H. rewrite Z.land_spec, Z.lnot_spec by lia.
  destruct (Z.testbit a 0), (Z.testbit b 0); simpl in *; congruence.
Qed.

(** Block level: H >= L with H XOR L = 2^(m+1) - 2 gives 2 <= H - L <= 2^(m+1) - 2. *)
Lemma block_gap : forall H Lw m,
  0 <= Lw <= H -> 1 <= m ->
  Z.lxor H Lw = 2 ^ (m + 1) - 2 ->
  2 <= H - Lw <= 2 ^ (m + 1) - 2.
Proof.
  intros H Lw m [HL HH] Hm Hx.
  set (u := Z.land H (Z.lnot Lw)). set (t := Z.land (Z.lnot H) Lw).
  assert (Hu : 0 <= u) by (apply land_lnot_nonneg_l; lia).
  assert (Ht : 0 <= t) by (apply land_lnot_nonneg_r; lia).
  pose proof (xor_is_two_parts H Lw) as Hd. fold u t in Hd.
  pose proof (split_and_not H Lw) as EH. fold u in EH.
  pose proof (split_and_not Lw H) as EL.
  assert (Hc : Z.land Lw (Z.lnot H) = t).
  { unfold t. apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec. apply Bool.andb_comm. }
  assert (Hc2 : Z.land Lw H = Z.land H Lw) by apply Z.land_comm.
  rewrite Hc, Hc2 in EL.
  assert (Hdiff : H - Lw = u - t) by lia.
  assert (Hev : t mod 2 = 0).
  { assert (Ho : Z.odd t = false).
    { unfold t. apply borrow_even. rewrite Hx.
      replace (2 ^ (m + 1) - 2) with (2 * (2 ^ m - 1))
        by (rewrite Z.pow_add_r by lia; ring).
      rewrite Z.odd_mul. reflexivity. }
    rewrite Zmod_odd, Ho. reflexivity. }
  assert (HP : 2 ^ m = 2 * 2 ^ (m - 1))
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  assert (HP1 : 0 < 2 ^ (m - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (HD : 2 ^ (m + 1) = 2 * 2 ^ m) by (rewrite Z.pow_add_r by lia; ring).
  pose proof (Z.div_mod t 2 ltac:(lia)) as Et.
  rewrite Hx in Hd. lia.
Qed.

(** Word level: a XOR b, shifted right by s, is 2^(m+1) - 2, i.e. the
    leading 1 at bit s + m, m ones down to bit s + 1 and a 0 at bit s. *)
Theorem xor_ones_gap : forall hi lo s m,
  0 <= lo < hi -> 0 <= s -> 1 <= m ->
  Z.shiftr (Z.lxor hi lo) s = 2 ^ (m + 1) - 2 ->
  2 ^ s < hi - lo < 2 ^ (s + m + 1) - 2 ^ s.
Proof.
  intros hi lo s m [Hlo Hlh] Hs Hm Hx.
  rewrite Z.shiftr_lxor, !Z.shiftr_div_pow2 in Hx by exact Hs.
  assert (Hp : 0 < 2 ^ s) by (apply Z.pow_pos_nonneg; lia).
  set (H := hi / 2 ^ s) in *. set (Lw := lo / 2 ^ s) in *.
  assert (HL0 : 0 <= Lw) by (apply Z.div_pos; lia).
  assert (HLH : Lw <= H) by (apply Z.div_le_mono; lia).
  destruct (block_gap H Lw m (conj HL0 HLH) Hm Hx) as [Hg1 Hg2].
  pose proof (Z.div_mod hi (2 ^ s) ltac:(lia)) as Eh.
  pose proof (Z.div_mod lo (2 ^ s) ltac:(lia)) as El.
  pose proof (Z.mod_pos_bound hi (2 ^ s) Hp).
  pose proof (Z.mod_pos_bound lo (2 ^ s) Hp).
  fold H in Eh. fold Lw in El.
  assert (Hlow : 2 * 2 ^ s <= (H - Lw) * 2 ^ s)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hup : (H - Lw) * 2 ^ s <= (2 ^ (m + 1) - 2) * 2 ^ s)
    by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hpw : 2 ^ (s + m + 1) = 2 ^ (m + 1) * 2 ^ s)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Hpw. nia.
Qed.

End XorOnes.

(** The sum correction falls as the gap grows. *)
Lemma corr_sum_antimono : forall p q, p <= q -> corr_sum q <= corr_sum p.
Proof.
  intros p q Hpq. unfold corr_sum.
  assert (He : exp (- q) <= exp (- p)).
  { destruct (Rle_lt_or_eq_dec _ _ Hpq) as [Hl | <-];
      [left; apply exp_increasing; lra | right; reflexivity]. }
  pose proof (exp_pos (- q)). apply ln_le_mono; lra.
Qed.

(** For the gap of xor_ones_gap the sum correction in codes lies between its
    values at the two ends of the gap range. *)
Theorem xor_ones_sum_bracket : forall (L : nat) lB hi lo s m,
  0 < lB -> (0 <= lo < hi)%Z -> (0 <= s)%Z -> (1 <= m)%Z ->
  Z.shiftr (Z.lxor hi lo) s = (2 ^ (m + 1) - 2)%Z ->
  let cs g := 2 ^ L * corr_sum (IZR g * lB / 2 ^ L) / lB in
  cs (2 ^ (s + m + 1) - 2 ^ s)%Z <= cs (hi - lo)%Z <= cs (2 ^ s)%Z.
Proof.
  intros L lB hi lo s m HB Hhl Hs Hm Hx cs.
  destruct (xor_ones_gap hi lo s m Hhl Hs Hm Hx) as [G1 G2].
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  assert (Hk : 0 < lB / 2 ^ L) by (apply Rdiv_lt_0_compat; lra).
  assert (Hc : 0 < 2 ^ L / lB) by (apply Rdiv_lt_0_compat; lra).
  assert (Hm1 : forall x y, (x <= y)%Z ->
    cs y <= cs x).
  { intros x y Hxy. unfold cs.
    set (X := IZR x * lB / 2 ^ L). set (Y := IZR y * lB / 2 ^ L).
    replace (2 ^ L * corr_sum Y / lB) with (2 ^ L / lB * corr_sum Y) by (field; lra).
    replace (2 ^ L * corr_sum X / lB) with (2 ^ L / lB * corr_sum X) by (field; lra).
    apply Rmult_le_compat_l; [lra |]. apply corr_sum_antimono.
    unfold X, Y, Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra |].
    apply Rmult_le_compat_r; [lra | apply IZR_le; exact Hxy]. }
  split; apply Hm1; lia.
Qed.
