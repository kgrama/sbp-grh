(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85d_HeterodyneDifference.v — the difference x - y of two heterodyne
      operands, by gap doubling.

    With x = e^(a lnA) > y = e^(b lnB) and phase psi = a lnA - b lnB > 0
    (P85s_HeterodyneSum.v):

      ln (x - y) = a lnA + ln (1 - e^-psi)

    ln(1 - e^-psi) has a pole as psi -> 0 (P85_LogNoExpAddSub.v h_sub_pole).
    The doubling identity

      1 - t^(2^n) = (1 - t) * prod_{k<n} (1 + t^(2^k))

    at t = e^-psi turns it into a finite sum of SUM corrections at the
    doubled gaps 2^k psi (each a shift of the position, each in (0, ln 2],
    P85s sum_correction_range) plus one leading term ln(1 - e^-(2^n psi)),
    which is within 2 e^-(2^n psi) of zero:

      ln(1 - e^-psi) = ln(1 - e^-(2^n psi)) - sum_{k<n} ln(1 + e^-(2^k psi))

    Proved here:
      diff_decomposition       the split, exact
      diff_matched_update      the matched trajectory shifts the result exactly
      product_identity         the doubling identity, any real t
      diff_as_sums             the log form at t = e^-psi, exact
      leading_term_small       |ln(1 - s)| <= 2 s for 0 <= s <= 1/2
      diff_reduces_to_sums     once e^-(2^n psi) <= eps <= 1/2 the difference
                               is minus the n sum corrections, within 2 eps
      leading_term_in_codes    once 2^n psi >= psi_abs the leading term is
                               within one code of a word with L lin bits in
                               base B
      doublings_decrease       the doublings needed for a gap of d codes,
                               log2 of 2^L psi_abs / (d lnB), fall as lnB grows
      diff_pole_bound          |ln(1 - e^-psi)| >= -ln psi: no linear window
                               at small gaps
      diff_absorbed_in_codes   past psi_abs (L + 1) the correction is under
                               half a code
      xor_ones_diff_bracket    for the gap range of P85s xor_ones_gap the
                               difference correction lies between its values
                               at the two ends; at m ones the range is a
                               factor up to 2^(m+1) - 1 in gap, so near the
                               pole the bracket is about ln(2^(m+1)) wide

    Gaps are in codes (lin LSBs) and split into idx:lin as in P85s gap_split:
    g = (g / 2^L) * 2^L + g mod 2^L.

    Doublings for a 1-code gap at L = 23 (SBP32), mpmath 30 digits:
      base 2 27.6, e 27.1, 1/alpha 24.6, light-ms 23.2, light-min 22.2,
      Avogadro 20.9.

    Difference absorption (first gap with 2^L |ln(1 - e^-psi)| / lnB <= 1/2,
    exact criterion) and the correction at a 1-code gap, both as
    idx:lin, mpmath 60 digits, P04 lin widths:

    SBP16 (L = 11)  diff absorbs at      |corr_diff| at g = 1
      plastic      0x22:0xbc            0x1f:0x503
      e            0x8:0x28c            0x7:0x4ff
      1/alpha      0x1:0x2f0            0x1:0x1ce
      light-ms     0x0:0x3ac            0x0:0x33b
      light-min    0x0:0x1c0            0x0:0x183
      Avogadro     0x0:0xa2             0x0:0x87

    SBP32 (L = 23)  diff absorbs at      |corr_diff| at g = 1
      plastic      0x3f:0x55df3d        0x3d:0x1a5b41
      e            0x10:0x515920        0xf:0x78a014
      1/alpha      0x3:0x7525e          0x2:0x754a1f
      light-ms     0x1:0xf1ff4          0x1:0x816e1
      light-min    0x0:0x4909b0         0x0:0x4547cc
      Avogadro     0x0:0x1d8801         0x0:0x1be931

    SBP48 (L = 36)  diff absorbs at      |corr_diff| at g = 1
      plastic      0x5f:0xb725fcc11     0x5d:0x401e063b0
      e            0x19:0xa57d76d16     0x18:0xf40b5ed98
      1/alpha      0x4:0xe37b1533e      0x4:0xbf6a981d2
      light-ms     0x1:0xd52bc8819      0x1:0xc719a368f
      light-min    0x0:0xf3c47fffa      0x0:0xec40b8859
      Avogadro     0x0:0x653124edc      0x0:0x61f384a62

    SBP64 (L = 48)  diff absorbs at      |corr_diff| at g = 1
      plastic      0x7d:0x4b858b096acd  0x7a:0xd47d94836236
      e            0x21:0xf6d6966f28b7  0x21:0x45647e7756e7
      1/alpha      0x6:0x9440f243e989   0x6:0x7030752d3ce3
      light-ms     0x2:0x7e0585a83245   0x2:0x6ff3608fa3e7
      light-min    0x1:0x4df1d9b79f4c   0x1:0x466e123d9dd6
      Avogadro     0x0:0x8c14a847fe55   0x0:0x88d708007784

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra Lia.
From SBP Require Import N15_VonMangoldtLine P85_LogNoExpAddSub.
From SBP Require Import P85s_HeterodyneSum.

Open Scope R_scope.

Definition corr_diff (psi : R) : R := ln (1 - exp (- psi)).

(** ========================================================================= *)
(** 1. THE SPLIT AND THE MATCHED TRAJECTORY                                   *)
(** ========================================================================= *)

Section Heterodyne.

Variables lA lB : R.
Hypothesis HA : 0 < lA.
Hypothesis HB : 0 < lB.

Theorem diff_decomposition : forall a b,
  0 < phase lA lB a b ->
  ln (exp (a * lA) - exp (b * lB)) = a * lA + corr_diff (phase lA lB a b).
Proof.
  intros a b Hp. unfold corr_diff. rewrite phase_unfold in *.
  pose proof (exp_neg_lt_1 _ Hp) as Hlt.
  replace (exp (a * lA) - exp (b * lB))
    with (exp (a * lA) * (1 - exp (- (a * lA - b * lB)))).
  - rewrite ln_mult; [rewrite ln_exp; reflexivity | apply exp_pos | lra].
  - rewrite Rmult_minus_distr_l, Rmult_1_r, <- exp_plus.
    f_equal. f_equal. ring.
Qed.

Theorem diff_matched_update : forall a b da db,
  0 < phase lA lB a b -> da * lA = db * lB ->
  ln (exp ((a + da) * lA) - exp ((b + db) * lB))
  = ln (exp (a * lA) - exp (b * lB)) + da * lA.
Proof.
  intros a b da db Hp Hm.
  assert (Hq : phase lA lB (a + da) (b + db) = phase lA lB a b)
    by (rewrite !phase_unfold; nra).
  rewrite (diff_decomposition (a + da) (b + db)) by (rewrite Hq; exact Hp).
  rewrite (diff_decomposition a b Hp), Hq. ring.
Qed.

End Heterodyne.

(** ========================================================================= *)
(** 2. THE DOUBLING IDENTITY                                                  *)
(** ========================================================================= *)

Fixpoint prod_up (t : R) (n : nat) : R :=
  match n with
  | O => 1
  | S k => prod_up t k * (1 + t ^ (Nat.pow 2 k))
  end.

Lemma pow_double : forall t k,
  t ^ (Nat.pow 2 (S k)) = t ^ (Nat.pow 2 k) * t ^ (Nat.pow 2 k).
Proof.
  intros t k. replace (Nat.pow 2 (S k)) with (Nat.pow 2 k + Nat.pow 2 k)%nat
    by (simpl; lia).
  apply pow_add.
Qed.

Theorem product_identity : forall t n,
  1 - t ^ (Nat.pow 2 n) = (1 - t) * prod_up t n.
Proof.
  intros t n. induction n as [| k IH].
  - simpl. ring.
  - cbn [prod_up]. rewrite pow_double.
    replace (1 - t ^ Nat.pow 2 k * t ^ Nat.pow 2 k)
      with ((1 - t ^ Nat.pow 2 k) * (1 + t ^ Nat.pow 2 k)) by ring.
    rewrite IH. ring.
Qed.

Lemma prod_up_pos : forall t n, 0 <= t -> 0 < prod_up t n.
Proof.
  intros t n Ht. induction n as [| k IH]; cbn [prod_up]; [lra |].
  apply Rmult_lt_0_compat; [exact IH |].
  pose proof (pow_le t (Nat.pow 2 k) Ht). lra.
Qed.

(** e^(-psi) raised to 2^k is e^(-(2^k psi)): squaring is a doubling of the
    gap, a shift of the position. *)
Lemma exp_pow : forall (m : nat) x, exp x ^ m = exp (INR m * x).
Proof.
  induction m as [| m IH]; intros x.
  - simpl. rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite S_INR. replace ((INR m + 1) * x) with (INR m * x + x) by ring.
    rewrite exp_plus, <- IH. simpl. ring.
Qed.

(** The sum corrections at the doubled gaps. *)
Fixpoint sum_terms (psi : R) (n : nat) : R :=
  match n with
  | O => 0
  | S k => sum_terms psi k + corr_sum (INR (Nat.pow 2 k) * psi)
  end.

Lemma ln_prod_up : forall psi n,
  ln (prod_up (exp (- psi)) n) = sum_terms psi n.
Proof.
  intros psi n. induction n as [| k IH].
  - simpl. apply ln_1.
  - cbn [prod_up sum_terms].
    pose proof (prod_up_pos (exp (- psi)) k ltac:(left; apply exp_pos)) as Hp.
    rewrite ln_mult; [| exact Hp |].
    + rewrite IH. unfold corr_sum. rewrite exp_pow.
      replace (INR (Nat.pow 2 k) * - psi) with (- (INR (Nat.pow 2 k) * psi))
        by ring.
      reflexivity.
    + pose proof (pow_le (exp (- psi)) (Nat.pow 2 k) ltac:(left; apply exp_pos)).
      lra.
Qed.

(** The difference correction is the leading term minus the n sum
    corrections at the doubled gaps. *)
Theorem diff_as_sums : forall psi n,
  0 < psi ->
  corr_diff psi
  = ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) - sum_terms psi n.
Proof.
  intros psi n Hp. unfold corr_diff.
  pose proof (exp_neg_lt_1 _ Hp) as Hlt.
  pose proof (exp_pos (- psi)) as Hpos.
  pose proof (product_identity (exp (- psi)) n) as Hid.
  rewrite exp_pow in Hid.
  replace (INR (Nat.pow 2 n) * - psi) with (- (INR (Nat.pow 2 n) * psi)) in Hid
    by ring.
  rewrite Hid.
  rewrite ln_mult; [| lra | apply prod_up_pos; lra].
  rewrite ln_prod_up. ring.
Qed.

(** ========================================================================= *)
(** 3. THE LEADING TERM AND THE ITERATION COUNT                               *)
(** ========================================================================= *)

Theorem leading_term_small : forall s,
  0 <= s <= 1 / 2 -> - (2 * s) <= ln (1 - s) <= 0.
Proof.
  intros s [H0 H1]. split.
  - assert (Hy : 0 < 1 - s) by lra.
    assert (Hinv : ln (/ (1 - s)) <= / (1 - s) - 1).
    { replace (/ (1 - s)) with (1 + (/ (1 - s) - 1)) at 1 by ring.
      apply ln_1_plus_le.
      apply Rle_trans with (/ 1 - 1); [rewrite Rinv_1; lra |].
      apply Rplus_le_compat_r. apply Rinv_le_contravar; lra. }
    rewrite ln_Rinv in Hinv by exact Hy.
    assert (Hb : / (1 - s) - 1 <= 2 * s).
    { apply Rmult_le_reg_r with (1 - s); [lra |].
      replace ((/ (1 - s) - 1) * (1 - s)) with s by (field; lra). nra. }
    lra.
  - rewrite <- ln_1.
    destruct (Req_dec s 0) as [-> | E].
    + replace (1 - 0) with 1 by ring. right. reflexivity.
    + left. apply ln_increasing; lra.
Qed.

(** Once the doubled gap pushes e^-(2^n psi) under eps <= 1/2, the
    difference correction is minus the n sum corrections, within 2 eps. *)
Theorem diff_reduces_to_sums : forall psi n eps,
  0 < psi -> exp (- (INR (Nat.pow 2 n) * psi)) <= eps <= 1 / 2 ->
  Rabs (corr_diff psi + sum_terms psi n) <= 2 * eps.
Proof.
  intros psi n eps Hp [He Hh].
  rewrite (diff_as_sums psi n Hp).
  replace (ln (1 - exp (- (INR (Nat.pow 2 n) * psi))) - sum_terms psi n
           + sum_terms psi n)
    with (ln (1 - exp (- (INR (Nat.pow 2 n) * psi)))) by ring.
  pose proof (exp_pos (- (INR (Nat.pow 2 n) * psi))) as Hs.
  destruct (leading_term_small (exp (- (INR (Nat.pow 2 n) * psi))))
    as [Hlo Hhi]; [lra |].
  rewrite Rabs_left1 by exact Hhi. lra.
Qed.

(** Every term of the sum is a bounded sum correction (P85s). *)
Theorem sum_terms_bounded : forall psi n,
  0 < psi -> 0 <= sum_terms psi n <= INR n * ln 2.
Proof.
  intros psi n Hp. induction n as [| k IH].
  - simpl. lra.
  - cbn [sum_terms]. rewrite S_INR.
    assert (Hk : 0 <= INR (Nat.pow 2 k) * psi)
      by (apply Rmult_le_pos; [apply pos_INR | lra]).
    pose proof (sum_correction_range _ Hk) as Hr. lra.
Qed.

(** Past the absorption threshold of P85s the leading term is within one code
    of a word with L lin bits in base B (lnB <= 2^L). *)
Theorem leading_term_in_codes : forall (L : nat) lB psi n,
  0 < lB -> lB <= 2 ^ L -> 0 < psi ->
  psi_abs L lB <= INR (Nat.pow 2 n) * psi ->
  2 ^ L * Rabs (ln (1 - exp (- (INR (Nat.pow 2 n) * psi)))) / lB <= 1.
Proof.
  intros L lB psi n HB HL Hp Ha.
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  set (s := exp (- (INR (Nat.pow 2 n) * psi))).
  assert (Hs : s <= lB / 2 ^ S L).
  { unfold s.
    assert (HK : 0 < 2 ^ S L / lB)
      by (apply Rdiv_lt_0_compat; [apply pow_lt; lra | exact HB]).
    replace (lB / 2 ^ S L) with (exp (- psi_abs L lB)).
    - destruct (Rle_lt_or_eq_dec _ _ Ha) as [Hl | Heq].
      + left. apply exp_increasing. lra.
      + rewrite Heq. right. reflexivity.
    - assert (HP2 : 0 < 2 ^ S L) by (apply pow_lt; lra).
      unfold psi_abs. rewrite exp_Ropp, exp_ln by exact HK.
      field; repeat split; apply Rgt_not_eq; lra. }
  replace (2 ^ S L) with (2 * 2 ^ L) in Hs by reflexivity.
  assert (Hhalf : lB / (2 * 2 ^ L) <= 1 / 2).
  { apply Rmult_le_reg_r with (2 * 2 ^ L); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
  pose proof (exp_pos (- (INR (Nat.pow 2 n) * psi))) as Hpos. fold s in Hpos.
  destruct (leading_term_small s) as [Hlo Hhi]; [lra |].
  rewrite Rabs_left1 by exact Hhi.
  apply Rmult_le_reg_r with lB; [exact HB |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r, Rmult_1_l.
  apply Rle_trans with (2 ^ L * (2 * s)); [apply Rmult_le_compat_l; lra |].
  apply Rle_trans with (2 ^ L * (2 * (lB / (2 * 2 ^ L)))).
  - apply Rmult_le_compat_l; lra.
  - right. field. lra.
Qed.

(** The doublings needed for a gap of d codes, log2 of 2^L psi_abs / (d lnB),
    fall as the base grows: the argument of the log is P85s's absorption gap
    in slots, scaled by 2^L / d. *)
Theorem doublings_decrease : forall (L : nat) d l1 l2,
  0 < d -> 0 < l1 < l2 -> l2 <= 2 ^ S L ->
  2 ^ L / d * (psi_abs L l2 / l2) < 2 ^ L / d * (psi_abs L l1 / l1).
Proof.
  intros L d l1 l2 Hd H12 Hk.
  apply Rmult_lt_compat_l.
  - apply Rdiv_lt_0_compat; [apply pow_lt; lra | exact Hd].
  - apply absorb_slots_decrease; assumption.
Qed.

(** ========================================================================= *)
(** 4. NO LINEAR WINDOW, AND ABSORPTION IN CODES                              *)
(** ========================================================================= *)

(** 1 - e^-psi <= psi, so the correction is at most ln psi: it grows without
    bound as the gap closes. *)
Theorem diff_pole_bound : forall psi, 0 < psi ->
  corr_diff psi <= ln psi /\ - ln psi <= Rabs (corr_diff psi).
Proof.
  intros psi Hp.
  assert (Hc : corr_diff psi <= ln psi).
  { unfold corr_diff. apply ln_le_mono.
    - pose proof (exp_neg_lt_1 psi Hp). lra.
    - pose proof (exp_ineq1_le (- psi)). lra. }
  split; [exact Hc |].
  pose proof (Rabs_Ropp (corr_diff psi)) as Ho. pose proof (Rle_abs (- corr_diff psi)) as Hr. lra.
Qed.

(** P85s's threshold one lin bit up puts the difference within half a code. *)
Theorem diff_absorbed_in_codes : forall (L : nat) lB psi,
  0 < lB -> lB <= 2 ^ S L -> 0 < psi -> psi_abs (S L) lB <= psi ->
  2 ^ L * Rabs (corr_diff psi) / lB <= 1 / 2.
Proof.
  intros L lB psi HB HL Hp Ha.
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  assert (H1 : INR (Nat.pow 2 0) * psi = psi) by (simpl; ring).
  pose proof (leading_term_in_codes (S L) lB psi 0 HB HL Hp
                ltac:(rewrite H1; exact Ha)) as H.
  rewrite H1 in H. fold (corr_diff psi) in H.
  replace (2 ^ S L) with (2 * 2 ^ L) in H by reflexivity.
  replace (2 * 2 ^ L * Rabs (corr_diff psi) / lB)
    with (2 * (2 ^ L * Rabs (corr_diff psi) / lB)) in H by (field; lra).
  lra.
Qed.

(** ========================================================================= *)
(** 5. THE DIFFERENCE FROM THE LEADING ONES OF a XOR b                        *)
(** ========================================================================= *)

(** The difference correction rises toward 0 as the gap grows. *)
Lemma corr_diff_mono : forall p q, 0 < p -> p <= q -> corr_diff p <= corr_diff q.
Proof.
  intros p q Hp Hpq. unfold corr_diff.
  assert (He : exp (- q) <= exp (- p)).
  { destruct (Rle_lt_or_eq_dec _ _ Hpq) as [Hl | <-];
      [left; apply exp_increasing; lra | right; reflexivity]. }
  pose proof (exp_neg_lt_1 p Hp). apply ln_le_mono; lra.
Qed.

Theorem xor_ones_diff_bracket : forall (L : nat) lB hi lo s m,
  0 < lB -> (0 <= lo < hi)%Z -> (0 <= s)%Z -> (1 <= m)%Z ->
  Z.shiftr (Z.lxor hi lo) s = (2 ^ (m + 1) - 2)%Z ->
  let cd g := 2 ^ L * corr_diff (IZR g * lB / 2 ^ L) / lB in
  cd (2 ^ s)%Z <= cd (hi - lo)%Z <= cd (2 ^ (s + m + 1) - 2 ^ s)%Z.
Proof.
  intros L lB hi lo s m HB Hhl Hs Hm Hx cd.
  destruct (xor_ones_gap hi lo s m Hhl Hs Hm Hx) as [G1 G2].
  assert (H2 : 0 < 2 ^ L) by (apply pow_lt; lra).
  assert (Hc : 0 < 2 ^ L / lB) by (apply Rdiv_lt_0_compat; lra).
  assert (Hm1 : forall x y, (0 < x)%Z -> (x <= y)%Z -> cd x <= cd y).
  { intros x y Hx0 Hxy. unfold cd.
    set (X := IZR x * lB / 2 ^ L). set (Y := IZR y * lB / 2 ^ L).
    replace (2 ^ L * corr_diff Y / lB) with (2 ^ L / lB * corr_diff Y) by (field; lra).
    replace (2 ^ L * corr_diff X / lB) with (2 ^ L / lB * corr_diff X) by (field; lra).
    apply Rmult_le_compat_l; [lra |]. apply corr_diff_mono.
    - unfold X. apply Rdiv_lt_0_compat; [| lra].
      apply Rmult_lt_0_compat; [apply IZR_lt; exact Hx0 | lra].
    - unfold X, Y, Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra |].
      apply Rmult_le_compat_r; [lra | apply IZR_le; exact Hxy]. }
  assert (Hp : (0 < 2 ^ s)%Z) by (apply Z.pow_pos_nonneg; lia).
  split; apply Hm1; lia.
Qed.
