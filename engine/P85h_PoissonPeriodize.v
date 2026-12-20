(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85h_PoissonPeriodize.v — Periodized Gaussian Heat Kernel on S^1 = R / Z
    (P85 sum/ops series).

    Pure Poisson-periodization layer on top of `N09_RadialDecayLine`,
    `N11_GaussianLine`, and `P85g_FourierIntegral`:
      - `gauss_shift_partial t x N = g_t(x) + sum_{n=1}^N (g_t(x + n) + g_t(x - n))`
      - `gauss_shift_even_partial`: exact even symmetry `F_t(- x) = F_t(x)`
      - `gauss_shift_periodic_1`:   exact 1-periodicity `F_t(x + 1) = F_t(x)`

    Fourier integrals live in `P85g_FourierIntegral.v`; composed Jacobi theta
    lives in `P85i_JacobiTheta.v`.
    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine P85g_FourierIntegral.

Open Scope R_scope.

Definition gauss_shift_partial (t x : R) (N : nat) : R :=
  gauss_kernel t x +
  Rsum_nat (fun k => gauss_kernel t (x + INR (S k)) + gauss_kernel t (x - INR (S k))) N.

Lemma gauss_shift_even_partial : forall t x N,
  gauss_shift_partial t (- x) N = gauss_shift_partial t x N.
Proof.
  intros t x N. unfold gauss_shift_partial. rewrite gauss_kernel_even. f_equal.
  induction N as [| k IH]; cbn [Rsum_nat]; [reflexivity |].
  rewrite IH.
  replace (- x + INR (S k)) with (- (x - INR (S k))) by ring.
  replace (- x - INR (S k)) with (- (x + INR (S k))) by ring.
  rewrite !gauss_kernel_even. ring.
Qed.

Theorem gauss_shift_periodic_1 : forall t x F1 F2,
  0 < t ->
  Un_cv (gauss_shift_partial t (x + 1)) F1 ->
  Un_cv (gauss_shift_partial t x) F2 ->
  F1 = F2.
Proof.
  intros t x F1 F2 Ht HF1 HF2.
  assert (Hdiff_eq : forall N,
    gauss_shift_partial t (x + 1) N - gauss_shift_partial t x N =
    gauss_kernel t (x + INR (S N)) - gauss_kernel t (x - INR N)).
  { induction N as [| k IH].
    - unfold gauss_shift_partial. cbn [Rsum_nat]. change (INR 0) with 0. change (INR 1) with 1.
      replace (x - 0) with x by ring. ring.
    - unfold gauss_shift_partial in *. cbn [Rsum_nat] in *.
      replace (x + 1 + INR (S k)) with (x + INR (S (S k))) by (rewrite !S_INR; ring).
      replace (x + 1 - INR (S k)) with (x - INR k) by (rewrite S_INR; ring).
      lra. }
  assert (Htail0 : Un_cv (fun N => gauss_kernel t (x + INR (S N)) - gauss_kernel t (x - INR N)) 0).
  { set (r := exp (- PI * t)).
    pose proof PI_RGT_0.
    assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
    assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
    set (B := exp (PI * t * (Rabs x + 1) * (Rabs x + 1))).
    assert (HB : 0 < B) by (unfold B; apply exp_pos).
    assert (Hpow0 : Un_cv (fun N => pow r N) 0).
    { intros eps Heps.
      set (M := - ln eps / (PI * t)).
      destruct (archimed M) as [Hu _].
      exists (Z.to_nat (Z.max 0 (up M))). intros n Hn.
      unfold R_dist. rewrite Rminus_0_r, Rabs_pos_eq by (left; apply pow_lt; exact Hr0).
      unfold r. rewrite pow_exp_INR.
      assert (Hn_gt : M < INR n).
      { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
        apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
        rewrite INR_IZR_INZ. apply IZR_le.
        rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
      assert (Hmul : INR n * (- PI * t) < ln eps).
      { unfold M in Hn_gt.
        pose proof (Rmult_lt_compat_l (PI * t) _ _ ltac:(nra) Hn_gt) as Hlt.
        replace (PI * t * (- ln eps / (PI * t))) with (- ln eps) in Hlt by (field; nra).
        lra. }
      rewrite <- (exp_ln eps Heps). apply exp_increasing; exact Hmul. }
    intros eps Heps.
    destruct (Hpow0 (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
    exists N. intros n Hn.
    specialize (HN n Hn). unfold R_dist in *. rewrite Rminus_0_r in *.
    rewrite Rabs_pos_eq in HN by (left; apply pow_lt; exact Hr0).
    pose proof (gauss_shift_decay_bound t x (Rabs x) (INR (S n)) Ht (Rabs_pos x) (pos_INR (S n)) ltac:(lra)) as H1.
    pose proof (gauss_shift_decay_bound t (- x) (Rabs x) (INR n) Ht (Rabs_pos x) (pos_INR n)
                  ltac:(rewrite Rabs_Ropp; lra)) as H2.
    replace (- x + INR n) with (- (x - INR n)) in H2 by ring.
    rewrite gauss_kernel_even in H2.
    assert (He1 : exp (- PI * t * INR (S n)) <= pow r n).
    { unfold r. rewrite pow_exp_INR, S_INR. assert (Hpit : 0 < PI * t) by nra. left; apply exp_increasing; nra. }
    assert (He2 : exp (- PI * t * INR n) = pow r n).
    { unfold r. rewrite pow_exp_INR. f_equal; ring. }
    pose proof (gauss_kernel_nonneg t (x + INR (S n))).
    pose proof (gauss_kernel_nonneg t (x - INR n)).
    assert (H2B : 2 * B * pow r n < eps).
    { apply Rmult_lt_compat_l with (r := 2 * B) in HN; [| lra].
      replace (2 * B * (eps / (2 * B))) with eps in HN by (field; lra).
      lra. }
    unfold B in *. apply Rabs_def1; nra. }
  pose proof (CV_minus _ _ _ _ HF1 HF2) as Hsub.
  assert (Hsub0 : Un_cv (fun N => gauss_shift_partial t (x + 1) N - gauss_shift_partial t x N) 0).
  { intros eps Heps. destruct (Htail0 eps Heps) as [N HN]. exists N. intros n Hn.
    rewrite Hdiff_eq. apply HN; exact Hn. }
  pose proof (UL_sequence _ _ _ Hsub Hsub0) as Heq. lra.
Qed.
