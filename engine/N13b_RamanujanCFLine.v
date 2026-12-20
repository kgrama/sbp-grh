(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13b_RamanujanCFLine.v — Pure Generalized Continued Fraction,
 *   Euler-Wallis Matrix Chain, and Ramanujan `exp`/`ln` CF Error & Convergence Line.
 *
 *  Built strictly on [Stdlib] + [N13_SignedCFLine] + [N13a_KuttakaSolverLine]
 *  (ZERO P* imports, zero [vm_compute], zero [Admitted], zero custom [Axiom],
 *  zero [Parameter]):
 *    1. Generalized continued fraction convergents [gcf_p], [gcf_q], product
 *       [Rprod_from1], exact Euler-Wallis determinant [gcf_det_identity], step
 *       difference [gcf_step_diff], and real transfer chain [ew_chain] with
 *       exact column/determinant correspondence ([ew_chain_cols_exact],
 *       [ew_chain_det_exact]).
 *    2. Canonical Ramanujan [exp] & [ln] CF coefficients ([ram_exp_a],
 *       [ram_exp_b], [ram_ln_a], [ram_ln_b]), denominator lower bound
 *       [gcf_q_pos_lower], and alternating bracket bound [ramanujan_exp_cf_error].
 *    3. Negative-numerator Ramanujan [ln] CF monotonicity
 *       ([ramanujan_ln_cf_monotone]), unconditional Pringsheim positivity
 *       ([ramanujan_ln_q_pos], [ramanujan_ln_p_pos]), and unconditional [Un_cv]
 *       convergence ([ramanujan_ln_cf_converges]) for all [|u| <= 1].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N13_SignedCFLine N13a_KuttakaSolverLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERALIZED CONTINUED FRACTION CONVERGENTS & EULER-WALLIS CHAIN        *)
(** ========================================================================= *)

Fixpoint gcf_p (a b : nat -> R) (k : nat) : R :=
  match k with
  | O => b 0%nat
  | S O => b 1%nat * b 0%nat + a 1%nat
  | S (S m as n) => b (S n) * gcf_p a b n + a (S n) * gcf_p a b m
  end.

Fixpoint gcf_q (a b : nat -> R) (k : nat) : R :=
  match k with
  | O => 1
  | S O => b 1%nat
  | S (S m as n) => b (S n) * gcf_q a b n + a (S n) * gcf_q a b m
  end.

Fixpoint Rprod_from1 (f : nat -> R) (k : nat) : R :=
  match k with
  | O => 1
  | S k' => Rprod_from1 f k' * f (S k')
  end.

Theorem gcf_det_identity : forall a b k,
  gcf_p a b (S k) * gcf_q a b k - gcf_p a b k * gcf_q a b (S k) =
    pow (- 1) k * Rprod_from1 a (S k).
Proof.
  intros a b. induction k as [| k' IH].
  - cbn [gcf_p gcf_q pow Rprod_from1]. ring.
  - change (gcf_p a b (S (S k'))) with (b (S (S k')) * gcf_p a b (S k') + a (S (S k')) * gcf_p a b k').
    change (gcf_q a b (S (S k'))) with (b (S (S k')) * gcf_q a b (S k') + a (S (S k')) * gcf_q a b k').
    replace ((b (S (S k')) * gcf_p a b (S k') + a (S (S k')) * gcf_p a b k') * gcf_q a b (S k') -
             gcf_p a b (S k') * (b (S (S k')) * gcf_q a b (S k') + a (S (S k')) * gcf_q a b k'))
      with (- a (S (S k')) * (gcf_p a b (S k') * gcf_q a b k' - gcf_p a b k' * gcf_q a b (S k'))) by ring.
    rewrite IH. cbn [pow Rprod_from1]. ring.
Qed.

Theorem gcf_step_diff : forall a b k,
  gcf_q a b k <> 0 -> gcf_q a b (S k) <> 0 ->
  gcf_p a b (S k) / gcf_q a b (S k) - gcf_p a b k / gcf_q a b k =
    (pow (- 1) k * Rprod_from1 a (S k)) / (gcf_q a b k * gcf_q a b (S k)).
Proof.
  intros a b k Hq0 Hq1.
  rewrite <- (gcf_det_identity a b k). field; split; assumption.
Qed.

Fixpoint ew_chain (a b : nat -> R) (k : nat) : rmat2 :=
  match k with
  | O => mk_rmat2 1 (b 0%nat) 0 1
  | S k' => rmat2_mul (ew_chain a b k') (ew_step_mat (a (S k')) (b (S k')))
  end.

Theorem ew_chain_cols_exact : forall a b k,
  rm12 (ew_chain a b k) = gcf_p a b k /\
  rm22 (ew_chain a b k) = gcf_q a b k /\
  rm11 (ew_chain a b (S k)) = gcf_p a b k /\
  rm21 (ew_chain a b (S k)) = gcf_q a b k.
Proof.
  intros a b.
  assert (H : forall k,
    rm12 (ew_chain a b k) = gcf_p a b k /\
    rm22 (ew_chain a b k) = gcf_q a b k /\
    rm11 (ew_chain a b (S k)) = gcf_p a b k /\
    rm21 (ew_chain a b (S k)) = gcf_q a b k /\
    rm12 (ew_chain a b (S k)) = gcf_p a b (S k) /\
    rm22 (ew_chain a b (S k)) = gcf_q a b (S k)).
  { induction k as [| k' IH].
    - cbn [ew_chain rmat2_mul ew_step_mat gcf_p gcf_q rm11 rm12 rm21 rm22].
      repeat split; ring.
    - destruct IH as [Hp0 [Hq0 [Hp1 [Hq1 [Hp2 Hq2]]]]].
      repeat split; try assumption.
      + change (ew_chain a b (S (S k')))
          with (rmat2_mul (ew_chain a b (S k')) (ew_step_mat (a (S (S k'))) (b (S (S k'))))).
        unfold rmat2_mul, ew_step_mat; cbn [rm11 rm12 rm21 rm22].
        rewrite Hp2; ring.
      + change (ew_chain a b (S (S k')))
          with (rmat2_mul (ew_chain a b (S k')) (ew_step_mat (a (S (S k'))) (b (S (S k'))))).
        unfold rmat2_mul, ew_step_mat; cbn [rm11 rm12 rm21 rm22].
        rewrite Hq2; ring.
      + change (ew_chain a b (S (S k')))
          with (rmat2_mul (ew_chain a b (S k')) (ew_step_mat (a (S (S k'))) (b (S (S k'))))).
        change (gcf_p a b (S (S k')))
          with (b (S (S k')) * gcf_p a b (S k') + a (S (S k')) * gcf_p a b k').
        unfold rmat2_mul, ew_step_mat; cbn [rm11 rm12 rm21 rm22].
        rewrite Hp1, Hp2; ring.
      + change (ew_chain a b (S (S k')))
          with (rmat2_mul (ew_chain a b (S k')) (ew_step_mat (a (S (S k'))) (b (S (S k'))))).
        change (gcf_q a b (S (S k')))
          with (b (S (S k')) * gcf_q a b (S k') + a (S (S k')) * gcf_q a b k').
        unfold rmat2_mul, ew_step_mat; cbn [rm11 rm12 rm21 rm22].
        rewrite Hq1, Hq2; ring. }
  intros k. destruct (H k) as [H1 [H2 [H3 [H4 _]]]].
  repeat split; assumption.
Qed.

Theorem ew_chain_det_exact : forall a b k,
  rmat2_det (ew_chain a b k) = pow (- 1) k * Rprod_from1 a k.
Proof.
  intros a b. induction k as [| k' IH].
  - cbn [ew_chain pow Rprod_from1]. unfold rmat2_det; cbn [rm11 rm12 rm21 rm22]. ring.
  - cbn [ew_chain pow Rprod_from1].
    rewrite rmat2_det_mul, IH, ew_step_mat_det. ring.
Qed.

(** ========================================================================= *)
(** 2. CANONICAL RAMANUJAN COEFFICIENTS & POSITIVE-CF ERROR BOUND             *)
(** ========================================================================= *)

Definition ram_ln_a (u : R) (j : nat) : R :=
  - (INR j * INR j) * (u * u).

Definition ram_ln_b (j : nat) : R :=
  2 * INR j + 1.

Definition ram_exp_a (psi : R) (j : nat) : R :=
  psi * psi.

Definition ram_exp_b (j : nat) : R :=
  4 * INR j + 2.

Lemma ram_exp_a_pos : forall L j, L <> 0 -> (1 <= j)%nat -> 0 < ram_exp_a L j.
Proof.
  intros L j HL _. unfold ram_exp_a. nra.
Qed.

Lemma ram_exp_b_pos : forall j, (1 <= j)%nat -> 0 < ram_exp_b j.
Proof.
  intros j _. unfold ram_exp_b. pose proof (pos_INR j). lra.
Qed.

Lemma Rprod_from1_pos : forall f k,
  (forall j, (1 <= j)%nat -> 0 < f j) -> 0 < Rprod_from1 f k.
Proof.
  intros f k Hf. induction k as [| k' IH]; cbn [Rprod_from1]; [lra |].
  apply Rmult_lt_0_compat; [exact IH | apply Hf; lia].
Qed.

Lemma gcf_q_pos_lower : forall a b k,
  (forall j, (1 <= j)%nat -> 0 <= a j) ->
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  Rprod_from1 b k <= gcf_q a b k /\ 0 < gcf_q a b k.
Proof.
  intros a b k Ha Hb.
  assert (Hpair : forall n,
    (Rprod_from1 b n <= gcf_q a b n /\ 0 < gcf_q a b n) /\
    (Rprod_from1 b (S n) <= gcf_q a b (S n) /\ 0 < gcf_q a b (S n))).
  { induction n as [| m IH].
    - cbn [gcf_q Rprod_from1]; rewrite Rmult_1_l; pose proof (Hb 1%nat ltac:(lia)); repeat split; lra.
    - destruct IH as [[H0 H0p] [H1 H1p]]. split; [split; assumption |].
      change (gcf_q a b (S (S m))) with (b (S (S m)) * gcf_q a b (S m) + a (S (S m)) * gcf_q a b m).
      change (Rprod_from1 b (S (S m))) with (Rprod_from1 b (S m) * b (S (S m))).
      pose proof (Hb (S (S m)) ltac:(lia)) as Hb2.
      pose proof (Ha (S (S m)) ltac:(lia)) as Ha2.
      assert (Hmul : Rprod_from1 b (S m) * b (S (S m)) <= b (S (S m)) * gcf_q a b (S m)) by nra.
      split; nra. }
  exact (proj1 (Hpair k)).
Qed.

Theorem ramanujan_exp_cf_error : forall a b k,
  (forall j, (1 <= j)%nat -> 0 < a j) ->
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  Rabs (gcf_p a b (S k) / gcf_q a b (S k) - gcf_p a b k / gcf_q a b k) <=
    Rprod_from1 a (S k) / (Rprod_from1 b k * Rprod_from1 b (S k)).
Proof.
  intros a b k Ha Hb.
  pose proof (gcf_q_pos_lower a b k (fun j Hj => Rlt_le _ _ (Ha j Hj)) Hb) as [Hle0 Hp0].
  pose proof (gcf_q_pos_lower a b (S k) (fun j Hj => Rlt_le _ _ (Ha j Hj)) Hb) as [Hle1 Hp1].
  rewrite gcf_step_diff by lra.
  unfold Rdiv; rewrite !Rabs_mult.
  assert (Hpow1 : Rabs (pow (- 1) k) = 1).
  { clear. induction k as [| m IH]; cbn [pow]; [apply Rabs_R1 |].
    rewrite Rabs_mult, IH. replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
  pose proof (Rprod_from1_pos a (S k) Ha) as Hpa.
  pose proof (Rprod_from1_pos b k Hb) as Hpb0.
  pose proof (Rprod_from1_pos b (S k) Hb) as Hpb1.
  rewrite Hpow1, Rmult_1_l, Rabs_pos_eq with (x := Rprod_from1 a (S k)) by lra.
  rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; nra).
  apply Rmult_le_compat_l; [lra |].
  apply Rinv_le_contravar; nra.
Qed.

(** ========================================================================= *)
(** 3. NEGATIVE-NUMERATOR CF (RAMANUJAN `ln` CF): MONOTONE Un_cv CONVERGENCE  *)
(** ========================================================================= *)

Lemma neg_prod_sign : forall f k,
  (forall j, (1 <= j)%nat -> f j <= 0) ->
  0 <= pow (- 1) (S k) * Rprod_from1 f (S k).
Proof.
  intros f k Hf. induction k as [| m IH].
  - cbn [pow Rprod_from1]. pose proof (Hf 1%nat ltac:(lia)); nra.
  - cbn [pow Rprod_from1] in *.
    replace (- 1 * (- 1 * pow (- 1) m) * (Rprod_from1 f (S m) * f (S (S m))))
      with ((- f (S (S m))) * (- 1 * pow (- 1) m * Rprod_from1 f (S m))) by ring.
    pose proof (Hf (S (S m)) ltac:(lia)); nra.
Qed.

Theorem ramanujan_ln_cf_monotone : forall a b k,
  (forall j, (1 <= j)%nat -> a j <= 0) ->
  0 < gcf_q a b k -> 0 < gcf_q a b (S k) ->
  gcf_p a b (S k) / gcf_q a b (S k) <= gcf_p a b k / gcf_q a b k.
Proof.
  intros a b k Ha Hq0 Hq1.
  assert (Hdiff : gcf_p a b (S k) / gcf_q a b (S k) - gcf_p a b k / gcf_q a b k <= 0).
  { rewrite gcf_step_diff by lra.
    pose proof (neg_prod_sign a k Ha) as Hns.
    cbn [pow] in Hns.
    assert (Hnum : pow (- 1) k * Rprod_from1 a (S k) <= 0) by lra.
    unfold Rdiv; assert (Hinv : 0 < / (gcf_q a b k * gcf_q a b (S k))) by (apply Rinv_0_lt_compat; nra); nra. }
  lra.
Qed.

Theorem ramanujan_ln_q_pos : forall u k,
  Rabs u <= 1 ->
  let a := fun j => - (INR j * INR j) * (u * u) in
  let b := fun j => 2 * INR j + 1 in
  0 < gcf_q a b k /\ (INR k + 2) * gcf_q a b k <= gcf_q a b (S k).
Proof.
  intros u k Hu a b.
  assert (Hu2 : u * u <= 1).
  { pose proof (Rle_abs u) as H1.
    pose proof (Rle_abs (- u)) as H2. rewrite Rabs_Ropp in H2. nra. }
  induction k as [| m [Hq0 Hstep]].
  - cbn [gcf_q INR]. unfold b; cbn [INR]. split; lra.
  - assert (Hq1 : 0 < gcf_q a b (S m)) by (pose proof (pos_INR m); nra).
    split; [exact Hq1 |].
    change (gcf_q a b (S (S m)))
      with (b (S (S m)) * gcf_q a b (S m) + a (S (S m)) * gcf_q a b m).
    change (b (S (S m))) with (2 * INR (S (S m)) + 1).
    change (a (S (S m))) with (- (INR (S (S m)) * INR (S (S m))) * (u * u)).
    rewrite !S_INR.
    pose proof (pos_INR m).
    assert (Hquad : (INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_q a b m <=
                    (INR m + 1 + 1) * gcf_q a b (S m)).
    { assert (Hm2 : 0 <= (INR m + 1 + 1) * (INR m + 1 + 1)) by nra.
      assert (H1 : (INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_q a b m <=
                   (INR m + 1 + 1) * (INR m + 1 + 1) * gcf_q a b m).
      { replace ((INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_q a b m)
          with (((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_q a b m) * (u * u)) by ring.
        replace ((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_q a b m)
          with (((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_q a b m) * 1) at 2 by ring.
        apply Rmult_le_compat_l; [nra | exact Hu2]. }
      assert (H2 : (INR m + 1 + 1) * ((INR m + 2) * gcf_q a b m) <=
                   (INR m + 1 + 1) * gcf_q a b (S m)) by nra.
      lra. }
    replace (- ((INR m + 1 + 1) * (INR m + 1 + 1)) * (u * u) * gcf_q a b m)
      with (- ((INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_q a b m)) by ring.
    nra.
Qed.

Theorem ramanujan_ln_cf_monotone_unconditional : forall u k,
  Rabs u <= 1 ->
  let a := fun j => - (INR j * INR j) * (u * u) in
  let b := fun j => 2 * INR j + 1 in
  gcf_p a b (S k) / gcf_q a b (S k) <= gcf_p a b k / gcf_q a b k.
Proof.
  intros u k Hu a b.
  destruct (ramanujan_ln_q_pos u k Hu) as [Hq0 _].
  destruct (ramanujan_ln_q_pos u (S k) Hu) as [Hq1 _].
  apply ramanujan_ln_cf_monotone; [| exact Hq0 | exact Hq1].
  intros j _. unfold a. nra.
Qed.

Theorem ramanujan_ln_p_pos : forall u k,
  Rabs u <= 1 ->
  let a := fun j => - (INR j * INR j) * (u * u) in
  let b := fun j => 2 * INR j + 1 in
  0 < gcf_p a b k /\ (INR k + 2) * gcf_p a b k <= gcf_p a b (S k).
Proof.
  intros u k Hu a b.
  assert (Hu2 : u * u <= 1).
  { pose proof (Rle_abs u) as H1.
    pose proof (Rle_abs (- u)) as H2. rewrite Rabs_Ropp in H2. nra. }
  induction k as [| m [Hp0 Hstep]].
  - cbn [gcf_p INR]. unfold a, b; cbn [INR]. split; lra.
  - assert (Hp1 : 0 < gcf_p a b (S m)) by (pose proof (pos_INR m); nra).
    split; [exact Hp1 |].
    change (gcf_p a b (S (S m)))
      with (b (S (S m)) * gcf_p a b (S m) + a (S (S m)) * gcf_p a b m).
    change (b (S (S m))) with (2 * INR (S (S m)) + 1).
    change (a (S (S m))) with (- (INR (S (S m)) * INR (S (S m))) * (u * u)).
    rewrite !S_INR.
    pose proof (pos_INR m).
    assert (Hquad : (INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_p a b m <=
                    (INR m + 1 + 1) * gcf_p a b (S m)).
    { assert (Hm2 : 0 <= (INR m + 1 + 1) * (INR m + 1 + 1)) by nra.
      assert (H1 : (INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_p a b m <=
                   (INR m + 1 + 1) * (INR m + 1 + 1) * gcf_p a b m).
      { replace ((INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_p a b m)
          with (((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_p a b m) * (u * u)) by ring.
        replace ((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_p a b m)
          with (((INR m + 1 + 1) * (INR m + 1 + 1) * gcf_p a b m) * 1) at 2 by ring.
        apply Rmult_le_compat_l; [nra | exact Hu2]. }
      assert (H2 : (INR m + 1 + 1) * ((INR m + 2) * gcf_p a b m) <=
                   (INR m + 1 + 1) * gcf_p a b (S m)) by nra.
      lra. }
    replace (- ((INR m + 1 + 1) * (INR m + 1 + 1)) * (u * u) * gcf_p a b m)
      with (- ((INR m + 1 + 1) * (INR m + 1 + 1) * (u * u) * gcf_p a b m)) by ring.
    nra.
Qed.

Theorem ramanujan_ln_cf_converges : forall u,
  Rabs u <= 1 ->
  let a := fun j => - (INR j * INR j) * (u * u) in
  let b := fun j => 2 * INR j + 1 in
  exists L, 0 <= L /\ Un_cv (fun k => gcf_p a b k / gcf_q a b k) L.
Proof.
  intros u Hu a b.
  set (C := fun k => gcf_p a b k / gcf_q a b k).
  assert (HC_pos : forall k, 0 < C k).
  { intro k. unfold C.
    destruct (ramanujan_ln_p_pos u k Hu) as [Hp _].
    destruct (ramanujan_ln_q_pos u k Hu) as [Hq _].
    apply Rdiv_lt_0_compat; assumption. }
  assert (HC_dec : forall k, C (S k) <= C k).
  { intro k. apply ramanujan_ln_cf_monotone_unconditional; exact Hu. }
  assert (Hgrow : Un_growing (fun k => - C k)).
  { intro k. pose proof (HC_dec k); lra. }
  assert (Hbd : bound (EUn (fun k => - C k))).
  { exists 0. intros y [k ->]. pose proof (HC_pos k); lra. }
  destruct (completeness (EUn (fun k => - C k)) Hbd
              (ex_intro _ (- C 0%nat) (ex_intro _ 0%nat eq_refl))) as [M HM_lub].
  pose proof (Un_cv_crit_lub (fun k => - C k) Hgrow M HM_lub) as HM.
  exists (- M). split.
  - destruct (Rle_lt_dec 0 (- M)) as [Hle | Hgt]; [exact Hle |].
    exfalso.
    destruct (HM (M / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd.
    unfold R_dist in Hd. apply Rabs_def2 in Hd.
    pose proof (HC_pos N). lra.
  - intros eps Heps.
    destruct (HM eps Heps) as [N HN].
    exists N. intros k Hk.
    pose proof (HN k Hk) as Hd.
    unfold R_dist in *.
    replace (C k - - M) with (- (- C k - M)) by ring.
    rewrite Rabs_Ropp. exact Hd.
Qed.
