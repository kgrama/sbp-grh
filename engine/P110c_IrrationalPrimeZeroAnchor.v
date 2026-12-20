(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* ============================================================================
 * P110c_IrrationalPrimeZeroAnchor.v — Effective e Irrationality, (pi, e)
 * Four-Arithmetic Irrationality Bridge, and Prime-Zero Collision Anchor
 *
 * ZERO admits. ZERO custom axioms (only Stdlib.Logic.Classical).
 * ZERO Parameters. ZERO vm_compute.
 *
 * Section 1: Unconditional Fourier factorial-series proof that [exp 1] is
 *   irrational, together with the explicit effective Diophantine gap
 *     [1 / INR (fact (S (Nat.max q 2))) < Rabs (exp 1 - IZR p / INR q)].
 * Section 2: Unconditional sum-or-difference irrationality of [(PI, exp 1)],
 *   non-quadratic sum-or-product irrationality, and conditional simultaneous
 *   four-arithmetic irrationality ([PI + exp 1], [PI - exp 1], [PI * exp 1],
 *   [PI / exp 1]) under linear-bilinear Z-independence of [(PI, exp 1)].
 * Section 3: Embedding the irrationality gap into [RigidCollisionStructure]
 *   ([P03g]), [prime_erh_gain] ([P108o]), and [ErhPrimeGainUpperFrontier]
 *   ([P108p]) for anchored ERH / RH / Hilbert-Polya closure.
 * ============================================================================ *)

From Stdlib Require Import Reals Lra Lia ZArith List.
From Stdlib Require Import Classical.
Import ListNotations.

From SBP Require Import
  N01_SignMirrorLine
  N05_ContinuousLine
  N13c_RamanujanExpPadeLine
  N26_ComplexPrimitiveLine
  N29_CurveLine
  P00R_CylinderEquivalence
  P03g_RigidCollisionStructure
  P85f1_ComplexSeriesCore
  P87ad1_GraySpectralPinpoint
  P108a1_EtaStripRealMirror
  P108a_RiemannStripEta
  P108e_GrhLayerContracts
  P108g_ErhComparisonBridge
  P108h_CfKuttakaSpectralOp
  P108i_OneSidedLandauPositivity
  P108j_OpenAiAnalyticPort
  P108n_HilbertPolyaCircleClosure
  P108o_ZeroToPrimeOscillation
  P108p_ErhUnifiedFrontier
  P110b_PiRothPrefixBridge.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Unconditional Fourier Effective Irrationality Bound for exp 1
 * ============================================================================ *)

Lemma fact_ge_1 : forall k : nat, (1 <= fact k)%nat.
Proof.
  induction k as [| k' IH].
  - cbn [fact]; lia.
  - change (fact (S k')) with (S k' * fact k')%nat; nia.
Qed.

Lemma fact_div_fact_nat :
  forall j n : nat,
    (j <= n)%nat ->
    exists c : nat, (1 <= c)%nat /\ fact n = (c * fact j)%nat.
Proof.
  intros j n; induction n as [| n' IH]; intro Hjn.
  - assert (j = 0%nat) by lia; subst j; exists 1%nat; cbn [fact]; lia.
  - destruct (Nat.eq_dec j (S n')) as [-> | Hneq].
    + exists 1%nat; lia.
    + assert (Hle : (j <= n')%nat) by lia.
      destruct (IH Hle) as [c [Hc Hfac]].
      exists (S n' * c)%nat; split; [nia |].
      change (fact (S n')) with (S n' * fact n')%nat; rewrite Hfac; ring.
Qed.

Lemma le_divides_fact :
  forall q n : nat,
    (1 <= q <= n)%nat ->
    exists d : nat, (1 <= d)%nat /\ fact n = (d * q)%nat.
Proof.
  intros q n; induction n as [| n' IH]; intros [Hq1 Hqn].
  - lia.
  - destruct (Nat.eq_dec q (S n')) as [-> | Hneq].
    + exists (fact n'); split; [apply fact_ge_1 |].
      change (fact (S n')) with (S n' * fact n')%nat; ring.
    + assert (Hqle : (1 <= q <= n')%nat) by lia.
      destruct (IH Hqle) as [d [Hd Hfac]].
      exists (S n' * d)%nat; split; [nia |].
      change (fact (S n')) with (S n' * fact n')%nat; rewrite Hfac; ring.
Qed.

Lemma INR_fact_add_ge_pow :
  forall n K : nat,
    INR (fact n) * pow (INR (S n)) K <= INR (fact (n + K)).
Proof.
  intros n K; induction K as [| K' IH].
  - rewrite Nat.add_0_r; cbn [pow]; lra.
  - replace (n + S K')%nat with (S (n + K'))%nat by lia.
    change (fact (S (n + K'))) with (S (n + K') * fact (n + K'))%nat.
    rewrite mult_INR.
    cbn [pow].
    replace (INR (fact n) * (INR (S n) * pow (INR (S n)) K'))
      with (INR (S n) * (INR (fact n) * pow (INR (S n)) K')) by ring.
    apply Rmult_le_compat.
    + apply pos_INR.
    + apply Rmult_le_pos; [apply pos_INR | apply pow_le; apply pos_INR].
    + apply le_INR; lia.
    + exact IH.
Qed.

Definition e_partial (n : nat) : R :=
  sum_f_R0 (fun j => 1 / INR (fact j)) n.

Lemma e_partial_cv : Un_cv e_partial (exp 1).
Proof.
  intros eps Heps.
  destruct (exp_series_cv 1 eps Heps) as [N HN].
  exists N; intros n Hn.
  replace (e_partial n) with (sum_f_R0 (fun j => pow 1 j / INR (fact j)) n).
  - apply HN; exact Hn.
  - unfold e_partial; clear HN Hn; induction n as [| n' IH].
    + cbn [sum_f_R0]; rewrite pow1; reflexivity.
    + cbn [sum_f_R0]; rewrite IH, pow1; reflexivity.
Qed.

Lemma e_partial_mono :
  forall a b : nat, (a <= b)%nat -> e_partial a <= e_partial b.
Proof.
  intros a b; induction b as [| b' IH]; intro Hab.
  - assert (a = 0%nat) by lia; subst a; lra.
  - destruct (Nat.eq_dec a (S b')) as [-> | Hneq]; [lra |].
    assert (Hle : (a <= b')%nat) by lia.
    specialize (IH Hle).
    unfold e_partial in *; cbn [sum_f_R0].
    pose proof (fact_INR_pos (S b')).
    assert (0 < 1 / INR (fact (S b'))) by (apply Rdiv_lt_0_compat; lra).
    lra.
Qed.

Lemma e_partial_int_scaled_prefix :
  forall m n : nat,
    (m <= n)%nat ->
    exists Sm : nat,
      (1 <= Sm)%nat /\ INR (fact n) * e_partial m = INR Sm.
Proof.
  intros m n; induction m as [| m' IH]; intro Hmn.
  - exists (fact n); split; [apply fact_ge_1 |].
    unfold e_partial; cbn [sum_f_R0 fact INR]; lra.
  - assert (Hm' : (m' <= n)%nat) by lia.
    destruct (IH Hm') as [Sm' [HSm' Heq']].
    destruct (fact_div_fact_nat (S m') n Hmn) as [c [Hc Hfac]].
    exists (Sm' + c)%nat; split; [lia |].
    unfold e_partial; cbn [sum_f_R0].
    fold (e_partial m').
    rewrite Rmult_plus_distr_l, Heq', plus_INR.
    apply Rplus_eq_compat_l.
    rewrite Hfac, mult_INR.
    pose proof (fact_INR_pos (S m')).
    field; lra.
Qed.

Lemma e_partial_int_scaled :
  forall n : nat,
    exists S_n : nat,
      (1 <= S_n)%nat /\ INR (fact n) * e_partial n = INR S_n.
Proof.
  intro n; apply e_partial_int_scaled_prefix; lia.
Qed.

Lemma e_partial_tail_split :
  forall n K : nat,
    e_partial (n + S K) - e_partial n =
    sum_f_R0 (fun k => 1 / INR (fact (S n + k))) K.
Proof.
  intros n K; induction K as [| K' IH].
  - replace (n + 1)%nat with (S n)%nat by lia.
    unfold e_partial; cbn [sum_f_R0].
    replace (S n + 0)%nat with (S n)%nat by lia.
    lra.
  - replace (n + S (S K'))%nat with (S (n + S K'))%nat by lia.
    unfold e_partial in *; cbn [sum_f_R0].
    replace (S n + S K')%nat with (S (n + S K'))%nat by lia.
    lra.
Qed.

Lemma pow_1_div_eq :
  forall (x : R) (k : nat), x <> 0 -> pow (1 / x) k = 1 / pow x k.
Proof.
  intros x k Hx; induction k as [| k' IH].
  - cbn [pow]; field.
  - cbn [pow]; rewrite IH.
    pose proof (pow_nonzero x k' Hx).
    field; split; assumption.
Qed.

Lemma geom_shift_identity :
  forall (r : R) (K : nat),
    (1 - r) * sum_f_R0 (fun k => pow r (S k)) K = r - pow r (S (S K)).
Proof.
  intros r K; induction K as [| K' IH].
  - cbn [sum_f_R0 pow]; ring.
  - cbn [sum_f_R0]; rewrite Rmult_plus_distr_l, IH.
    cbn [pow]; ring.
Qed.

Lemma sum_f_R0_scal_l :
  forall (c : R) (u : nat -> R) (K : nat),
    c * sum_f_R0 u K = sum_f_R0 (fun k => c * u k) K.
Proof.
  intros c u K; induction K as [| K' IH].
  - cbn [sum_f_R0]; ring.
  - cbn [sum_f_R0]; rewrite Rmult_plus_distr_l, IH; ring.
Qed.

Lemma e_partial_tail_upper :
  forall n K : nat,
    (1 <= n)%nat ->
    e_partial (n + S K) - e_partial n <= 1 / (INR (fact n) * INR n).
Proof.
  intros n K Hn.
  rewrite e_partial_tail_split.
  assert (HSn_pos : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hfn_pos : 0 < INR (fact n)) by apply fact_INR_pos.
  set (r := 1 / INR (S n)).
  assert (Hstep :
    sum_f_R0 (fun k => 1 / INR (fact (S n + k))) K <=
    (1 / INR (fact n)) * sum_f_R0 (fun k => pow r (S k)) K).
  { rewrite sum_f_R0_scal_l.
    apply P108i_OneSidedLandauPositivity.sum_f_R0_le_compat; intros k _.
    unfold r; rewrite pow_1_div_eq by lra.
    pose proof (INR_fact_add_ge_pow n (S k)) as Hpow.
    replace (n + S k)%nat with (S n + k)%nat in Hpow by lia.
    pose proof (fact_INR_pos (S n + k)) as Hfnk_pos.
    assert (Hpn_pos : 0 < pow (INR (S n)) (S k)) by (apply pow_lt; exact HSn_pos).
    replace ((1 / INR (fact n)) * (1 / pow (INR (S n)) (S k)))
      with (1 / (INR (fact n) * pow (INR (S n)) (S k)))
      by (field; split; lra).
    unfold Rdiv; rewrite !Rmult_1_l; apply Rinv_le_contravar.
    - apply Rmult_lt_0_compat; assumption.
    - exact Hpow. }
  assert (Hr_bounds : 0 <= r /\ r < 1).
  { unfold r; rewrite S_INR; split.
    - apply Rlt_le, Rdiv_lt_0_compat; lra.
    - apply (Rmult_lt_reg_r (INR n + 1) _ _ ltac:(lra)).
      replace (1 / (INR n + 1) * (INR n + 1)) with 1 by (field; lra).
      lra. }
  assert (Hgeom : sum_f_R0 (fun k => pow r (S k)) K <= 1 / INR n).
  { pose proof (geom_shift_identity r K) as Hid.
    assert (Hpow_nn : 0 <= pow r (S (S K))) by (apply pow_le; lra).
    assert (Hmul : (1 - r) * sum_f_R0 (fun k => pow r (S k)) K <= r) by lra.
    assert (H1mr_pos : 0 < 1 - r) by lra.
    apply (Rmult_le_reg_l (1 - r) _ _ H1mr_pos).
    eapply Rle_trans; [exact Hmul |].
    unfold r; rewrite S_INR.
    replace ((1 - 1 / (INR n + 1)) * (1 / INR n)) with (1 / (INR n + 1))
      by (field; split; lra).
    lra. }
  eapply Rle_trans; [exact Hstep |].
  assert (Hdiv_fn_nn : 0 <= 1 / INR (fact n)) by (apply Rlt_le, Rdiv_lt_0_compat; lra).
  eapply Rle_trans.
  - apply Rmult_le_compat_l; [exact Hdiv_fn_nn | exact Hgeom].
  - right; field; split; lra.
Qed.

Lemma un_cv_shift :
  forall (u : nat -> R) (l : R) (M : nat),
    Un_cv u l -> Un_cv (fun k => u (M + k)%nat) l.
Proof.
  intros u l M Hu eps Heps.
  destruct (Hu eps Heps) as [N HN].
  exists N; intros k Hk; apply HN; lia.
Qed.

Lemma e_tail_bounds :
  forall n : nat,
    (1 <= n)%nat ->
    1 / INR (fact (S n)) < exp 1 - e_partial n /\
    exp 1 - e_partial n <= 1 / (INR (fact n) * INR n).
Proof.
  intros n Hn.
  split.
  - assert (Hlim_ge : e_partial (n + 2)%nat <= exp 1).
    { apply (un_cv_le (fun _ => e_partial (n + 2)%nat)
                      (fun k => e_partial ((n + 2)%nat + k)%nat)
                      (e_partial (n + 2)%nat) (exp 1)).
      - apply Un_cv_const.
      - apply un_cv_shift; exact e_partial_cv.
      - intro k; apply e_partial_mono; lia. }
    replace (n + 2)%nat with (S (S n)) in Hlim_ge by lia.
    unfold e_partial in Hlim_ge; cbn [sum_f_R0] in Hlim_ge.
    fold (e_partial n) in Hlim_ge.
    pose proof (fact_INR_pos (S (S n))) as Hpos2.
    assert (Hterm2 : 0 < 1 / INR (fact (S (S n)))) by (apply Rdiv_lt_0_compat; lra).
    lra.
  - assert (Hlim_le : exp 1 <= e_partial n + 1 / (INR (fact n) * INR n)).
    { apply (un_cv_le (fun k => e_partial (S n + k)%nat)
                      (fun _ => e_partial n + 1 / (INR (fact n) * INR n))
                      (exp 1) (e_partial n + 1 / (INR (fact n) * INR n))).
      - apply un_cv_shift; exact e_partial_cv.
      - apply Un_cv_const.
      - intro k; replace (S n + k)%nat with (n + S k)%nat by lia.
        pose proof (e_partial_tail_upper n k Hn); lra. }
    lra.
Qed.

Theorem e_effective_irrationality_bound :
  forall (p : Z) (q : nat),
    (1 <= q)%nat ->
    1 / INR (fact (S (Nat.max q 2))) < Rabs (exp 1 - IZR p / INR q).
Proof.
  intros p q Hq.
  set (n := Nat.max q 2).
  assert (Hn2 : (2 <= n)%nat) by (unfold n; lia).
  assert (Hqn : (1 <= q <= n)%nat) by (unfold n; lia).
  destruct (le_divides_fact q n Hqn) as [d_q [Hdq Hfac_q]].
  destruct (e_partial_int_scaled n) as [S_n [HSn He_int]].
  pose proof (e_tail_bounds n ltac:(lia)) as [Hlow Hupp].
  pose proof (fact_INR_pos n) as Hfn_pos.
  pose proof (lt_0_INR (S n) ltac:(lia)) as HSn_pos.
  pose proof (lt_0_INR n ltac:(lia)) as Hn_pos.
  pose proof (lt_0_INR q ltac:(lia)) as Hq_pos.
  set (delta := INR (fact n) * (exp 1 - e_partial n)).
  assert (Hdelta_low : 1 / INR (S n) < delta).
  { unfold delta.
    change (fact (S n)) with (S n * fact n)%nat in Hlow.
    rewrite mult_INR in Hlow.
    replace (1 / INR (S n)) with (INR (fact n) * (1 / (INR (S n) * INR (fact n))))
      by (field; split; lra).
    apply Rmult_lt_compat_l; assumption. }
  assert (Hdelta_upp : delta <= 1 / 2).
  { unfold delta.
    assert (Hle_n : INR (fact n) * (exp 1 - e_partial n) <= 1 / INR n).
    { eapply Rle_trans.
      - apply Rmult_le_compat_l; [lra | exact Hupp].
      - right; field; split; lra. }
    assert (H2n : 2 <= INR n) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact Hn2).
    assert (Hinv : 1 / INR n <= 1 / 2)
      by (unfold Rdiv; rewrite !Rmult_1_l; apply Rinv_le_contravar; lra).
    lra. }
  set (m := (Z.of_nat d_q * p - Z.of_nat S_n)%Z).
  assert (Hscaled_eq : INR (fact n) * (exp 1 - IZR p / INR q) = delta - IZR m).
  { unfold delta, m.
    rewrite minus_IZR, mult_IZR, <- !INR_IZR_INZ.
    replace (INR (fact n) * (exp 1 - IZR p / INR q))
      with (INR (fact n) * (exp 1 - e_partial n) + INR (fact n) * e_partial n -
            INR (fact n) * (IZR p / INR q)) by ring.
    rewrite He_int, Hfac_q, mult_INR.
    field; lra. }
  assert (Hscaled_gap : 1 / INR (S n) < Rabs (INR (fact n) * (exp 1 - IZR p / INR q))).
  { rewrite Hscaled_eq.
    destruct (Z_le_gt_dec m 0) as [Hm0 | Hm1].
    - assert (HIZR : IZR m <= 0) by (replace 0 with (IZR 0) by reflexivity; apply IZR_le; exact Hm0).
      eapply Rlt_le_trans; [exact Hdelta_low |].
      eapply Rle_trans; [| apply Rle_abs].
      lra.
    - assert (Hm_ge1 : (1 <= m)%Z) by lia.
      assert (HIZR : 1 <= IZR m) by (replace 1 with (IZR 1) by reflexivity; apply IZR_le; exact Hm_ge1).
      assert (H3n : 3 <= INR (S n))
        by (replace 3 with (INR 3) by (cbn [INR]; lra); apply le_INR; lia).
      assert (H13 : 1 / INR (S n) <= 1 / 3)
        by (unfold Rdiv; rewrite !Rmult_1_l; apply Rinv_le_contravar; lra).
      rewrite Rabs_minus_sym.
      eapply Rlt_le_trans with (r2 := 1 / 2); [lra |].
      eapply Rle_trans; [| apply Rle_abs].
      lra. }
  rewrite Rabs_mult, (Rabs_right (INR (fact n)) ltac:(lra)) in Hscaled_gap.
  change (fact (S n)) with (S n * fact n)%nat.
  rewrite mult_INR.
  replace (1 / (INR (S n) * INR (fact n))) with ((1 / INR (S n)) / INR (fact n))
    by (field; split; lra).
  apply (Rmult_lt_reg_r (INR (fact n)) _ _ Hfn_pos).
  replace ((1 / INR (S n)) / INR (fact n) * INR (fact n)) with (1 / INR (S n))
    by (field; lra).
  rewrite Rmult_comm; exact Hscaled_gap.
Qed.

Theorem e_is_irrational : is_irrational (exp 1).
Proof.
  intros p q Hq Heq.
  pose proof (e_effective_irrationality_bound p q Hq) as Hgap.
  rewrite Heq, Rminus_diag, Rabs_R0 in Hgap.
  pose proof (fact_INR_pos (S (Nat.max q 2))) as Hpos.
  assert (0 < 1 / INR (fact (S (Nat.max q 2)))) by (apply Rdiv_lt_0_compat; lra).
  lra.
Qed.

(* ============================================================================
 * Section 2: Four-Arithmetic Irrationality Bridge for (PI, exp 1)
 * ============================================================================ *)

Lemma not_irrational_exists_rat :
  forall x : R,
    ~ is_irrational x ->
    exists (p : Z) (q : nat), (1 <= q)%nat /\ x = IZR p / INR q.
Proof.
  intros x Hn.
  unfold is_irrational in Hn.
  apply not_all_ex_not in Hn; destruct Hn as [p Hn].
  apply not_all_ex_not in Hn; destruct Hn as [q Hn].
  apply imply_to_and in Hn; destruct Hn as [Hq Hneq].
  exists p, q; split; [exact Hq | apply NNPP; exact Hneq].
Qed.

Theorem pi_e_sum_or_diff_irrational :
  is_irrational (PI + exp 1) \/ is_irrational (PI - exp 1).
Proof.
  destruct (classic (is_irrational (PI + exp 1))) as [Hp | Hnp]; [left; exact Hp |].
  destruct (classic (is_irrational (PI - exp 1))) as [Hm | Hnm]; [right; exact Hm |].
  exfalso.
  destruct (not_irrational_exists_rat _ Hnp) as [p1 [q1 [Hq1 Hsum]]].
  destruct (not_irrational_exists_rat _ Hnm) as [p2 [q2 [Hq2 Hdiff]]].
  pose proof (lt_0_INR q1 ltac:(lia)) as Hq1_pos.
  pose proof (lt_0_INR q2 ltac:(lia)) as Hq2_pos.
  apply (e_is_irrational (p1 * Z.of_nat q2 - p2 * Z.of_nat q1)%Z (2 * q1 * q2)%nat ltac:(nia)).
  replace (exp 1) with (((PI + exp 1) - (PI - exp 1)) / 2) by lra.
  rewrite Hsum, Hdiff, minus_IZR, !mult_IZR, <- !INR_IZR_INZ, !mult_INR.
  change (INR 2) with 2.
  field; repeat split; lra.
Qed.

Definition not_quadratic_over_Z (x : R) : Prop :=
  forall (a b c : Z),
    (a <> 0 \/ b <> 0 \/ c <> 0)%Z ->
    IZR a * x * x + IZR b * x + IZR c <> 0.

Theorem pi_e_sum_or_prod_irrational :
  not_quadratic_over_Z (exp 1) ->
  is_irrational (PI + exp 1) \/ is_irrational (PI * exp 1).
Proof.
  intro Hnq.
  destruct (classic (is_irrational (PI + exp 1))) as [Hp | Hnp]; [left; exact Hp |].
  destruct (classic (is_irrational (PI * exp 1))) as [Hm | Hnm]; [right; exact Hm |].
  exfalso.
  destruct (not_irrational_exists_rat _ Hnp) as [p1 [q1 [Hq1 Hsum]]].
  destruct (not_irrational_exists_rat _ Hnm) as [p2 [q2 [Hq2 Hprod]]].
  pose proof (lt_0_INR q1 ltac:(lia)) as Hq1_pos.
  pose proof (lt_0_INR q2 ltac:(lia)) as Hq2_pos.
  set (a := Z.of_nat (q1 * q2)).
  set (b := (- (p1 * Z.of_nat q2))%Z).
  set (c := (p2 * Z.of_nat q1)%Z).
  apply (Hnq a b c ltac:(unfold a; left; lia)).
  unfold a, b, c.
  rewrite opp_IZR, !mult_IZR, <- !INR_IZR_INZ, !mult_INR.
  assert (Hpoly : (exp 1) * (exp 1) - (PI + exp 1) * (exp 1) + PI * exp 1 = 0) by ring.
  rewrite Hsum, Hprod in Hpoly.
  replace (INR q1 * INR q2 * exp 1 * exp 1 + - (IZR p1 * INR q2) * exp 1 + IZR p2 * INR q1)
    with (INR q1 * INR q2 * (exp 1 * exp 1 - IZR p1 / INR q1 * exp 1 + IZR p2 / INR q2))
    by (field; split; lra).
  rewrite Hpoly; ring.
Qed.

Definition pi_e_four_irrational : Prop :=
  is_irrational (PI + exp 1) /\
  is_irrational (PI - exp 1) /\
  is_irrational (PI * exp 1) /\
  is_irrational (PI / exp 1).

Definition alg_indep_linear_bilinear (x y : R) : Prop :=
  forall (a0 a1 a2 a3 : Z),
    (a0 <> 0 \/ a1 <> 0 \/ a2 <> 0 \/ a3 <> 0)%Z ->
    IZR a0 + IZR a1 * x + IZR a2 * y + IZR a3 * (x * y) <> 0.

Theorem alg_indep_implies_pi_e_four_irrational :
  alg_indep_linear_bilinear PI (exp 1) ->
  pi_e_four_irrational.
Proof.
  intro Hind; unfold pi_e_four_irrational; repeat split.
  - intros p q Hq Heq.
    pose proof (lt_0_INR q ltac:(lia)) as Hq_pos.
    apply (Hind (-p)%Z (Z.of_nat q) (Z.of_nat q) 0%Z ltac:(right; left; lia)).
    rewrite opp_IZR, <- INR_IZR_INZ.
    change (IZR 0) with 0.
    replace (- IZR p + INR q * PI + INR q * exp 1 + 0 * (PI * exp 1))
      with (INR q * ((PI + exp 1) - IZR p / INR q)) by (field; lra).
    rewrite Heq; ring.
  - intros p q Hq Heq.
    pose proof (lt_0_INR q ltac:(lia)) as Hq_pos.
    apply (Hind (-p)%Z (Z.of_nat q) (- Z.of_nat q)%Z 0%Z ltac:(right; left; lia)).
    rewrite !opp_IZR, <- INR_IZR_INZ.
    change (IZR 0) with 0.
    replace (- IZR p + INR q * PI + - INR q * exp 1 + 0 * (PI * exp 1))
      with (INR q * ((PI - exp 1) - IZR p / INR q)) by (field; lra).
    rewrite Heq; ring.
  - intros p q Hq Heq.
    pose proof (lt_0_INR q ltac:(lia)) as Hq_pos.
    apply (Hind (-p)%Z 0%Z 0%Z (Z.of_nat q) ltac:(right; right; right; lia)).
    rewrite opp_IZR, <- INR_IZR_INZ.
    change (IZR 0) with 0.
    replace (- IZR p + 0 * PI + 0 * exp 1 + INR q * (PI * exp 1))
      with (INR q * ((PI * exp 1) - IZR p / INR q)) by (field; lra).
    rewrite Heq; ring.
  - intros p q Hq Heq.
    pose proof (lt_0_INR q ltac:(lia)) as Hq_pos.
    pose proof (exp_pos 1) as Hexp_pos.
    apply (Hind 0%Z (Z.of_nat q) (-p)%Z 0%Z ltac:(right; left; lia)).
    rewrite opp_IZR, <- INR_IZR_INZ.
    change (IZR 0) with 0.
    replace (0 + INR q * PI + - IZR p * exp 1 + 0 * (PI * exp 1))
      with (INR q * exp 1 * (PI / exp 1 - IZR p / INR q)) by (field; split; lra).
    rewrite Heq; ring.
Qed.

(* ============================================================================
 * Section 3: Prime-Zero Irrationality Anchor in Rigid Collision & ERH
 * ============================================================================ *)

Definition irrational_gap (x : R) (pq : Z * nat) : R :=
  Rabs (x - IZR (fst pq) / INR (snd pq)).

Lemma irrational_gap_pos :
  forall (x : R) (p : Z) (q : nat),
    is_irrational x ->
    (1 <= q)%nat ->
    0 < irrational_gap x (p, q).
Proof.
  intros x p q Hx Hq.
  unfold irrational_gap; cbn [fst snd].
  specialize (Hx p q Hq).
  apply Rabs_pos_lt; lra.
Qed.

Definition irrational_anchor_rigid_collision
    (x : R)
    (lower_fn upper_fn : R -> (Z * nat) -> R)
    (Hlow : forall s p q, (1 <= q)%nat -> lower_fn s (p, q) <= irrational_gap x (p, q))
    (Hupp : forall s p q, (1 <= q)%nat -> irrational_gap x (p, q) <= upper_fn s (p, q))
  : RigidCollisionStructure R (Z * nat).
Proof.
  refine (mk_rigid_collision R (Z * nat)
            (fun _ pq => irrational_gap x pq)
            lower_fn upper_fn
            (fun _ pq => (1 <= snd pq)%nat) _ _).
  - intros s [p q] Hq; apply Hlow; exact Hq.
  - intros s [p q] Hq; apply Hupp; exact Hq.
Defined.

Definition e_diophantine_rigid_collision
    (upper_fn : R -> (Z * nat) -> R)
    (Hupp : forall s p q, (1 <= q)%nat -> irrational_gap (exp 1) (p, q) <= upper_fn s (p, q))
  : RigidCollisionStructure R (Z * nat) :=
  irrational_anchor_rigid_collision
    (exp 1)
    (fun _ pq => 1 / INR (fact (S (Nat.max (snd pq) 2))))
    upper_fn
    (fun _ p q Hq => Rlt_le _ _ (e_effective_irrationality_bound p q Hq))
    Hupp.

Definition anchored_prime_erh_gain (x : R) (p q : Z) (c_q : R) (X : nat) : R :=
  prime_erh_gain q c_q X + 1 / (1 + irrational_gap x (p, X)).

Lemma anchored_prime_erh_gain_sandwich :
  forall (x : R) (p q : Z) (c_q : R) (X : nat),
    is_irrational x ->
    (1 <= X)%nat ->
    prime_erh_gain q c_q X < anchored_prime_erh_gain x p q c_q X /\
    anchored_prime_erh_gain x p q c_q X < prime_erh_gain q c_q X + 1.
Proof.
  intros x p q c_q X Hx HX.
  pose proof (irrational_gap_pos x p X Hx HX) as Hgap.
  unfold anchored_prime_erh_gain.
  assert (Hpos : 0 < 1 / (1 + irrational_gap x (p, X))) by (apply Rdiv_lt_0_compat; lra).
  assert (Hlt1 : 1 / (1 + irrational_gap x (p, X)) < 1).
  { apply (Rmult_lt_reg_r (1 + irrational_gap x (p, X)) _ _ ltac:(lra)).
    replace (1 / (1 + irrational_gap x (p, X)) * (1 + irrational_gap x (p, X))) with 1 by (field; lra).
    lra. }
  lra.
Qed.

Theorem irrational_anchor_preserves_erh_s_lower :
  forall (x : R) (p q : Z) (phi : Z -> R) (c_q : R),
    is_irrational x ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (~ critical_line_eta) ->
    forall R_bnd : R,
      exists X : nat,
        (1 <= X)%nat /\ R_bnd < anchored_prime_erh_gain x p q c_q X.
Proof.
  intros x p q phi c_q Hx Hq Hprim Hncl R_bnd.
  destruct (not_critical_line_forces_erh_s_lower q phi c_q Hq Hprim Hncl R_bnd)
    as [X [HX [_ Hgain]]].
  pose proof (anchored_prime_erh_gain_sandwich x p q c_q X Hx HX) as [Hsand _].
  exists X; split; [exact HX | lra].
Qed.

Theorem irrational_anchor_upper_closes_erh_rh_and_hp :
  forall (x : R) (p q : Z) (phi : Z -> R) (c_q : R)
         (W : Z) (gs : list Z) (alpha : R),
    is_irrational x ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W)%Z ->
    gs <> [] ->
    ((~ critical_line_eta) ->
      exists B : R, forall X : nat, (1 <= X)%nat ->
        anchored_prime_erh_gain x p q c_q X <= B) ->
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V_op) /\
         (forall g, cf_kuttaka_op W alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros x p q phi c_q W gs alpha Hx Hq Hprim HW Hgs Hanch.
  assert (Hfront : ErhPrimeGainUpperFrontier q c_q).
  { intro Hncl.
    destruct (Hanch Hncl) as [B HB].
    exists B; intros X HX.
    pose proof (anchored_prime_erh_gain_sandwich x p q c_q X Hx HX) as [Hsand _].
    specialize (HB X HX); lra. }
  split; [exact Hfront |].
  exact (erh_prime_gain_frontier_closes_oai_full_comparison_rh_and_hp
           q phi c_q W gs alpha Hq Hprim HW Hgs Hfront).
Qed.

Theorem e_and_pi_e_anchored_prime_zero_master :
  forall (p q : Z) (phi : Z -> R) (c_q : R)
         (W : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W)%Z ->
    gs <> [] ->
    is_irrational (exp 1) /\
    (is_irrational (PI + exp 1) \/ is_irrational (PI - exp 1)) /\
    (not_quadratic_over_Z (exp 1) ->
      is_irrational (PI + exp 1) \/ is_irrational (PI * exp 1)) /\
    (alg_indep_linear_bilinear PI (exp 1) -> pi_e_four_irrational) /\
    ((~ critical_line_eta) ->
      forall R_bnd : R,
        exists X : nat,
          (1 <= X)%nat /\ R_bnd < anchored_prime_erh_gain (exp 1) p q c_q X) /\
    (((~ critical_line_eta) ->
       exists B : R, forall X : nat, (1 <= X)%nat ->
         anchored_prime_erh_gain (exp 1) p q c_q X <= B) ->
      ErhPrimeGainUpperFrontier q c_q /\
      ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
      inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
        nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
      critical_line_eta /\
      riemann_hypothesis /\
      (forall zeta_full : C -> C,
         (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
         (forall s, ~ in_critical_strip s ->
            (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
            s <> (1, 0) ->
            ~ c_is_zero (zeta_full s)) ->
         riemann_hypothesis_mathlib_form zeta_full) /\
      (forall s : C, in_critical_strip s -> eta_zero s ->
         u_closed_to_S1 (fst s) = (-1, 0) /\
         c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
         exists (V_op : Z -> R) (f : Z -> C) (lam : C),
           is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V_op) /\
           (forall g, cf_kuttaka_op W alpha V_op f g = c_mul lam (f g)) /\
           0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
           snd lam = 0 /\
           s = (u_sign_mirror, fst lam))).
Proof.
  intros p q phi c_q W gs alpha Hq Hprim HW Hgs.
  split; [| split; [| split; [| split; [| split]]]].
  - exact e_is_irrational.
  - exact pi_e_sum_or_diff_irrational.
  - exact pi_e_sum_or_prod_irrational.
  - exact alg_indep_implies_pi_e_four_irrational.
  - intros Hncl R_bnd.
    exact (irrational_anchor_preserves_erh_s_lower
             (exp 1) p q phi c_q e_is_irrational Hq Hprim Hncl R_bnd).
  - intro Hanch.
    exact (irrational_anchor_upper_closes_erh_rh_and_hp
             (exp 1) p q phi c_q W gs alpha e_is_irrational Hq Hprim HW Hgs Hanch).
Qed.
