(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P109a_EffectiveABCCutoff.v — Effective ABC Cutoff Deduction,
 *   SBP ABC Closure Bridge, and Computable Rational Ratio Comparison.
 *
 *  Ported from OpenAI Lean (`OAI/NumberTheory/ABC/Effective/Statement.lean`,
 *  `EffectiveBound.lean`, `OptimalMultiplier.lean`).
 *  Note: Keep large tower thresholds symbolic (real-valued function [H_thresh]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Lia Reals Rpower Lra List Bool.
From SBP Require Import N16_RadicalLine P03e_HalfSpacePolyhedron P109_ABC.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EFFECTIVE ABC LOG-RADICAL PARAMETER & RATIO DEDUCTION                  *)
(** ========================================================================= *)

Definition abc_eta (delta : R) : R := delta / (1 + 2 * delta).

Lemma abc_eta_bounds : forall delta : R,
  0 < delta -> 0 < abc_eta delta /\ abc_eta delta < 1 / 2.
Proof.
  intros delta Hd. unfold abc_eta. split.
  - apply Rdiv_lt_0_compat; lra.
  - apply (Rmult_lt_reg_r (1 + 2 * delta)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. lra.
Qed.

Definition abc_log_radical_bound (H_thresh : R -> R) : Prop :=
  forall eta : R, 0 < eta < 1 / 2 ->
    forall a b c : nat, abc_triple a b c ->
      H_thresh eta <= ln (INR c) ->
      (1 - eta) * ln (INR c) < ln (INR (rad (a * b * c)%nat)).

Definition abc_ratio (delta : R) (a b c : nat) : R :=
  INR c / Rpower (INR (rad (a * b * c)%nat)) (1 + delta).

Theorem abc_log_rad_implies_ratio_lt_1 :
  forall (H_thresh : R -> R) (delta : R) (a b c : nat),
  0 < delta ->
  abc_log_radical_bound H_thresh ->
  abc_triple a b c ->
  H_thresh (abc_eta delta) <= ln (INR c) ->
  abc_ratio delta a b c < 1.
Proof.
  intros H_thresh delta a b c Hd Hlog Htr Hhi.
  pose proof (abc_eta_bounds delta Hd) as Heta.
  pose proof (Hlog (abc_eta delta) Heta a b c Htr Hhi) as Hrad.
  destruct Htr as [Ha [Hb [Hsum _]]].
  assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
  assert (Hc_ge2 : (2 <= c)%nat) by lia.
  assert (Hln_c_pos : 0 < ln (INR c)).
  { rewrite <- ln_1. apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia]. }
  assert (Hprod_one_minus : 1 < (1 + delta) * (1 - abc_eta delta)).
  { unfold abc_eta.
    apply (Rmult_lt_reg_r (1 + 2 * delta)); [lra |].
    replace ((1 + delta) * (1 - delta / (1 + 2 * delta)) * (1 + 2 * delta))
      with ((1 + delta) * (1 + delta)) by (field; lra).
    nra. }
  assert (Hln_lt : ln (INR c) < (1 + delta) * ln (INR (rad (a * b * c)%nat))).
  { assert (H1 : ln (INR c) < (1 + delta) * (1 - abc_eta delta) * ln (INR c)) by nra.
    assert (H2 : (1 + delta) * ((1 - abc_eta delta) * ln (INR c)) <
                 (1 + delta) * ln (INR (rad (a * b * c)%nat)))
      by (apply Rmult_lt_compat_l; [lra | exact Hrad]).
    lra. }
  assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
  assert (Hpow_pos : 0 < Rpower (INR (rad (a * b * c)%nat)) (1 + delta)) by (unfold Rpower; apply exp_pos).
  unfold abc_ratio. apply (Rmult_lt_reg_r (Rpower (INR (rad (a * b * c)%nat)) (1 + delta))); [exact Hpow_pos |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
  rewrite <- (exp_ln (INR c) Hc_pos).
  unfold Rpower. apply exp_increasing. exact Hln_lt.
Qed.

Theorem abc_log_rad_implies_explicit_bound :
  forall (H_thresh : R -> R),
  (forall eta : R, 0 < eta < 1 / 2 -> 0 <= H_thresh eta) ->
  abc_log_radical_bound H_thresh ->
  forall delta : R, 0 < delta ->
    forall a b c : nat, abc_triple a b c ->
      INR c <= exp (H_thresh (abc_eta delta)) * Rpower (INR (rad (a * b * c)%nat)) (1 + delta).
Proof.
  intros H_thresh Hnn Hlog delta Hd a b c Htr.
  pose proof (abc_eta_bounds delta Hd) as Heta.
  pose proof (Hnn (abc_eta delta) Heta) as Hthresh_nn.
  assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
  assert (Hrad_ge1 : 1 <= INR (rad (a * b * c)%nat))
    by (replace 1 with (INR 1) by reflexivity; apply le_INR, rad_pos).
  assert (Hpow_ge1 : 1 <= Rpower (INR (rad (a * b * c)%nat)) (1 + delta)).
  { unfold Rpower. rewrite <- exp_0 at 1.
    assert (Hln0 : 0 <= ln (INR (rad (a * b * c)%nat))).
    { rewrite <- ln_1. destruct Hrad_ge1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Harg : 0 <= (1 + delta) * ln (INR (rad (a * b * c)%nat))) by nra.
    destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite <- Heq; right; reflexivity]. }
  assert (Hpow_pos : 0 < Rpower (INR (rad (a * b * c)%nat)) (1 + delta)) by lra.
  destruct (Rle_lt_dec (H_thresh (abc_eta delta)) (ln (INR c))) as [Hhi | Hlo].
  - pose proof (abc_log_rad_implies_ratio_lt_1 H_thresh delta a b c Hd Hlog Htr Hhi) as Hlt1.
    unfold abc_ratio in Hlt1.
    apply (Rmult_lt_compat_r (Rpower (INR (rad (a * b * c)%nat)) (1 + delta))) in Hlt1; [| exact Hpow_pos].
    unfold Rdiv in Hlt1. rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l in Hlt1 by lra.
    assert (Hexp_ge1 : 1 <= exp (H_thresh (abc_eta delta))).
    { rewrite <- exp_0. destruct Hthresh_nn as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
    nra.
  - destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    assert (Hc_le_exp : INR c <= exp (H_thresh (abc_eta delta))).
    { rewrite <- (exp_ln (INR c) Hc_pos). left. apply exp_increasing. exact Hlo. }
    nra.
Qed.

Theorem abc_log_rad_closes_sbp_abc :
  forall (H_thresh : R -> R),
  (forall eta : R, 0 < eta < 1 / 2 -> 0 <= H_thresh eta) ->
  abc_log_radical_bound H_thresh ->
  abc_conjecture.
Proof.
  intros H_thresh Hnn Hlog eps Heps.
  exists (exp (H_thresh (abc_eta eps))). split; [apply exp_pos |].
  intros a b c Htr.
  exact (abc_log_rad_implies_explicit_bound H_thresh Hnn Hlog eps Heps a b c Htr).
Qed.

(** ========================================================================= *)
(** 2. COMPUTABLE RATIONAL COMPARISON & FINITE SEARCH WINNERS                 *)
(** ========================================================================= *)

Definition abc_power_code (p q : nat) (t : nat * nat * nat) : nat * nat :=
  let '(a, b, c) := t in
  (c ^ q, (rad (a * b * c)%nat) ^ (p + q))%nat.

Definition abc_compare_le (p q : nat) (t1 t2 : nat * nat * nat) : bool :=
  let '(n1, d1) := abc_power_code p q t1 in
  let '(n2, d2) := abc_power_code p q t2 in
  Nat.leb (n1 * d2) (n2 * d1).

Lemma exp_INR_mul_eq_pow : forall (u : R) (k : nat),
  exp (INR k * u) = exp u ^ k.
Proof.
  intros u k. induction k as [| k' IH].
  - change (INR 0) with 0. rewrite Rmult_0_l, exp_0; reflexivity.
  - destruct k' as [| k''].
    + change (INR 1) with 1. rewrite Rmult_1_l; simpl; ring.
    + rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, exp_plus, IH.
      simpl; ring.
Qed.

Lemma Rpower_nat_pow_plus_div : forall (x : R) (p q : nat),
  0 < x -> (1 <= q)%nat ->
  Rpower (Rpower x (1 + INR p / INR q)) (INR q) = x ^ (p + q).
Proof.
  intros x p q Hx Hq.
  unfold Rpower.
  rewrite ln_exp.
  assert (HqR : 0 < INR q) by (apply lt_0_INR; lia).
  replace (INR q * ((1 + INR p / INR q) * ln x)) with (INR (p + q) * ln x)
    by (rewrite plus_INR; field; lra).
  rewrite exp_INR_mul_eq_pow, exp_ln by exact Hx.
  reflexivity.
Qed.

Lemma abc_ratio_pow_q : forall (p q a b c : nat),
  (1 <= q)%nat -> (1 <= c)%nat ->
  (abc_ratio (INR p / INR q) a b c) ^ q =
  INR (c ^ q) / INR ((rad (a * b * c)%nat) ^ (p + q)).
Proof.
  intros p q a b c Hq Hc.
  unfold abc_ratio.
  assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
  set (D := Rpower (INR (rad (a * b * c)%nat)) (1 + INR p / INR q)).
  assert (HD_pos : 0 < D) by (unfold D, Rpower; apply exp_pos).
  rewrite Rpow_mult_distr || (unfold Rdiv; rewrite Rpow_mult_distr).
  replace ((/ D) ^ q) with (/ (D ^ q)).
  - rewrite <- pow_INR. f_equal. f_equal.
    rewrite pow_INR.
    unfold D.
    replace (Rpower (INR (rad (a * b * c)%nat)) (1 + INR p / INR q) ^ q)
      with (Rpower (Rpower (INR (rad (a * b * c)%nat)) (1 + INR p / INR q)) (INR q)).
    + exact (Rpower_nat_pow_plus_div _ p q Hrad_pos Hq).
    + unfold Rpower. rewrite ln_exp, exp_INR_mul_eq_pow. reflexivity.
  - generalize D. clear. intros x. induction q as [| k IH]; simpl; [rewrite Rinv_1; reflexivity |].
    rewrite Rinv_mult, IH; reflexivity.
Qed.

Lemma pow_lt_mono_local : forall (x y : R) (q : nat),
  0 <= x -> x < y -> (1 <= q)%nat -> x ^ q < y ^ q.
Proof.
  intros x y q Hx Hxy Hq. induction q as [| k IH]; [lia |].
  destruct k as [| k']; simpl; [lra |].
  assert (Hpow_nn : 0 <= x ^ S k') by (apply pow_le; exact Hx).
  assert (Hy_pos : 0 < y) by lra.
  assert (Hpow_y_pos : 0 < y ^ S k') by (apply pow_lt; exact Hy_pos).
  pose proof (IH ltac:(lia)) as Hrec.
  apply Rle_lt_trans with (x * y ^ S k').
  - apply Rmult_le_compat_l; [exact Hx | left; exact Hrec].
  - apply Rmult_lt_compat_r; [exact Hpow_y_pos | exact Hxy].
Qed.

Theorem abc_compare_le_iff :
  forall (p q : nat) (t1 t2 : nat * nat * nat),
  (1 <= p)%nat -> (1 <= q)%nat ->
  let '(a1, b1, c1) := t1 in
  let '(a2, b2, c2) := t2 in
  (1 <= c1)%nat -> (1 <= c2)%nat ->
  (abc_compare_le p q t1 t2 = true <->
   abc_ratio (INR p / INR q) a1 b1 c1 <= abc_ratio (INR p / INR q) a2 b2 c2).
Proof.
  intros p q [[a1 b1] c1] [[a2 b2] c2] Hp Hq Hc1 Hc2.
  unfold abc_compare_le, abc_power_code.
  rewrite Nat.leb_le.
  assert (Hd1_nat : (1 <= rad (a1 * b1 * c1) ^ (p + q))%nat)
    by (pose proof (rad_pos (a1 * b1 * c1)); assert ((rad (a1 * b1 * c1) ^ (p + q))%nat <> 0%nat) by (apply Nat.pow_nonzero; lia); lia).
  assert (Hd2_nat : (1 <= rad (a2 * b2 * c2) ^ (p + q))%nat)
    by (pose proof (rad_pos (a2 * b2 * c2)); assert ((rad (a2 * b2 * c2) ^ (p + q))%nat <> 0%nat) by (apply Nat.pow_nonzero; lia); lia).
  assert (Hd1 : 0 < INR (rad (a1 * b1 * c1) ^ (p + q))) by (apply lt_0_INR; lia).
  assert (Hd2 : 0 < INR (rad (a2 * b2 * c2) ^ (p + q))) by (apply lt_0_INR; lia).
  assert (Hr1_nn : 0 <= abc_ratio (INR p / INR q) a1 b1 c1).
  { unfold abc_ratio, Rdiv. apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; unfold Rpower; apply exp_pos]. }
  assert (Hr2_nn : 0 <= abc_ratio (INR p / INR q) a2 b2 c2).
  { unfold abc_ratio, Rdiv. apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; unfold Rpower; apply exp_pos]. }
  split; intro H.
  - apply le_INR in H. rewrite !mult_INR in H.
    assert (Hpow : (abc_ratio (INR p / INR q) a1 b1 c1) ^ q <=
                   (abc_ratio (INR p / INR q) a2 b2 c2) ^ q).
    { rewrite !abc_ratio_pow_q by assumption.
      apply (Rmult_le_reg_r (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))));
        [nra |].
      unfold Rdiv.
      replace (INR (c1 ^ q) * / INR (rad (a1 * b1 * c1) ^ (p + q)) *
               (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))))
        with (INR (c1 ^ q) * INR (rad (a2 * b2 * c2) ^ (p + q))) by (field; lra).
      replace (INR (c2 ^ q) * / INR (rad (a2 * b2 * c2) ^ (p + q)) *
               (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))))
        with (INR (c2 ^ q) * INR (rad (a1 * b1 * c1) ^ (p + q))) by (field; lra).
      exact H. }
    destruct (Rle_lt_dec (abc_ratio (INR p / INR q) a1 b1 c1)
                         (abc_ratio (INR p / INR q) a2 b2 c2)) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    assert (Hpow_gt : (abc_ratio (INR p / INR q) a2 b2 c2) ^ q <
                      (abc_ratio (INR p / INR q) a1 b1 c1) ^ q)
      by (apply pow_lt_mono_local; [exact Hr2_nn | exact Hgt | exact Hq]).
    lra.
  - apply INR_le. rewrite !mult_INR.
    assert (Hpow : (abc_ratio (INR p / INR q) a1 b1 c1) ^ q <=
                   (abc_ratio (INR p / INR q) a2 b2 c2) ^ q)
      by (apply pow_incr; split; assumption).
    rewrite !abc_ratio_pow_q in Hpow by assumption.
    apply (Rmult_le_compat_r (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))))
      in Hpow; [| nra].
    unfold Rdiv in Hpow.
    replace (INR (c1 ^ q) * / INR (rad (a1 * b1 * c1) ^ (p + q)) *
             (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))))
      with (INR (c1 ^ q) * INR (rad (a2 * b2 * c2) ^ (p + q))) in Hpow by (field; lra).
    replace (INR (c2 ^ q) * / INR (rad (a2 * b2 * c2) ^ (p + q)) *
             (INR (rad (a1 * b1 * c1) ^ (p + q)) * INR (rad (a2 * b2 * c2) ^ (p + q))))
      with (INR (c2 ^ q) * INR (rad (a1 * b1 * c1) ^ (p + q))) in Hpow by (field; lra).
    exact Hpow.
Qed.

Definition is_abc_triple_b (t : nat * nat * nat) : bool :=
  let '(a, b, c) := t in
  (1 <=? a) && (1 <=? b) && (a + b =? c) && (Nat.gcd a b =? 1).

Lemma is_abc_triple_b_iff : forall a b c : nat,
  is_abc_triple_b (a, b, c) = true <-> abc_triple a b c.
Proof.
  intros a b c. unfold is_abc_triple_b, abc_triple.
  rewrite !Bool.andb_true_iff, !Nat.leb_le, !Nat.eqb_eq.
  lia.
Qed.

Definition abc_candidates (N : nat) : list (nat * nat * nat) :=
  let r := seq 1 N in
  filter is_abc_triple_b
    (flat_map (fun a => map (fun b => (a, b, (a + b)%nat)) r) r).

Definition abc_winners (p q N : nat) : list (nat * nat * nat) :=
  let cs := abc_candidates N in
  filter (fun t => forallb (fun u => abc_compare_le p q u t) cs) cs.

Theorem abc_winners_sound : forall (p q N : nat) (a b c : nat),
  (1 <= p)%nat -> (1 <= q)%nat ->
  In (a, b, c) (abc_winners p q N) ->
  abc_triple a b c /\
  forall u1 u2 u3 : nat,
    In (u1, u2, u3) (abc_candidates N) ->
    abc_ratio (INR p / INR q) u1 u2 u3 <= abc_ratio (INR p / INR q) a b c.
Proof.
  intros p q N a b c Hp Hq Hin.
  unfold abc_winners in Hin. rewrite filter_In in Hin.
  destruct Hin as [Hcand Hall].
  unfold abc_candidates in Hcand at 1. rewrite filter_In in Hcand.
  destruct Hcand as [_ Htrb].
  apply is_abc_triple_b_iff in Htrb.
  split; [exact Htrb |].
  intros u1 u2 u3 Hu.
  rewrite forallb_forall in Hall.
  pose proof (Hall (u1, u2, u3) Hu) as Hcmp.
  assert (Hu_tr : abc_triple u1 u2 u3).
  { unfold abc_candidates in Hu. rewrite filter_In in Hu.
    apply is_abc_triple_b_iff. exact (proj2 Hu). }
  destruct Hu_tr as [Hu1 [Hu2 [Husum _]]].
  destruct Htrb as [Ha [Hb [Hsum _]]].
  exact (proj1 (abc_compare_le_iff p q (u1, u2, u3) (a, b, c) Hp Hq ltac:(lia) ltac:(lia)) Hcmp).
Qed.
