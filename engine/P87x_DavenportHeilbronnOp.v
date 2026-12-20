(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87x_DavenportHeilbronnOp.v — Davenport-Heilbronn Operator Hosted on the
    P01 Base-Variant Cylinder & Exact Euler-Step Separation.

    Singular focused module (~120 lines):
      1. Period-5 Davenport-Heilbronn coefficients `dh_coeff` and `P00R.cyl_val`
         encoding `dh_cyl_val` (`dh_cyl_val_decode`).
      2. Exact period cancellation `dh_char_sum_5_zero` and uniform partial-sum
         bound `dh_Rsum1_bounded` (`<= 2`).
      3. `dh_partial_bvcyl_rebase_inv`: exact 0-ULP rebase invariance on `P01`.
      4. `dh_not_multiplicative`: `dh_coeff (2 * 2) = -1 <> kappa^2`, proving
         Davenport-Heilbronn breaks the Euler multiplicativity of `P01a` while
         sharing the full `P01` cylinder.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        P00R_CylinderEquivalence P01_BaseVariantCylinder
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder P87v_QuadraticL1NonZero.

Open Scope R_scope.

Definition dh_kappa : R := (sqrt (10 - 2 * sqrt 5) - 2) / (sqrt 5 - 1).

Definition dh_coeff (n : nat) : R :=
  match Nat.modulo n 5 with
  | 1%nat => 1
  | 2%nat => dh_kappa
  | 3%nat => - dh_kappa
  | 4%nat => - 1
  | _     => 0
  end.

Definition dh_cyl (n : nat) : C := (dh_coeff n, 0).

Definition dh_cyl_val (n : nat) : cyl_val :=
  match Nat.modulo n 5 with
  | 1%nat => cyl_finite 0 0
  | 2%nat => cyl_finite (ln dh_kappa) 0
  | 3%nat => cyl_finite (ln dh_kappa) PI
  | 4%nat => cyl_finite 0 PI
  | _     => cyl_zero
  end.

Lemma dh_kappa_bounds : 0 < dh_kappa < 1.
Proof.
  unfold dh_kappa.
  assert (Hs5 : 2 < sqrt 5 /\ sqrt 5 < 9 / 4).
  { split.
    - rewrite <- (sqrt_square 2) at 1; [apply sqrt_lt_1_alt; lra | lra].
    - rewrite <- (sqrt_square (9 / 4)) by lra; apply sqrt_lt_1_alt; lra. }
  assert (H10 : 4 < 10 - 2 * sqrt 5 < 6) by lra.
  assert (Hs10 : 2 < sqrt (10 - 2 * sqrt 5) /\ sqrt (10 - 2 * sqrt 5) < 5 / 2).
  { split.
    - rewrite <- (sqrt_square 2) at 1; [apply sqrt_lt_1_alt; lra | lra].
    - rewrite <- (sqrt_square (5 / 2)) by lra; apply sqrt_lt_1_alt; lra. }
  assert (Hden : 0 < sqrt 5 - 1) by lra.
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_lt_reg_r with (r := sqrt 5 - 1); [exact Hden |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra.
Qed.

Lemma dh_cyl_val_decode : forall n,
  cyl_decode (dh_cyl_val n) = dh_cyl n.
Proof.
  intros n; unfold dh_cyl_val, dh_cyl, dh_coeff.
  pose proof dh_kappa_bounds as [Hk0 _].
  destruct (Nat.modulo n 5) as [| [| [| [| [| k]]]]];
    unfold cyl_decode, ccx_re, ccx_im, cval_exp;
    try reflexivity;
    try (replace ((0 - 0) / 1) with 0 by field; rewrite exp_0);
    try (replace ((ln dh_kappa - 0) / 1) with (ln dh_kappa) by field; rewrite exp_ln by exact Hk0);
    rewrite ?cos_0, ?sin_0, ?cos_PI, ?sin_PI;
    apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma dh_coeff_per5 : forall n, dh_coeff (n + 5) = dh_coeff n.
Proof.
  intros n; unfold dh_coeff; replace (n + 5)%nat with (n + 1 * 5)%nat by lia;
    rewrite Nat.Div0.mod_add; reflexivity.
Qed.

Lemma dh_Rsum1_5 : Rsum1 dh_coeff 5 = 0.
Proof. cbn [Rsum1]; unfold dh_coeff; simpl; ring. Qed.

Lemma dh_Rsum1_per5 : forall N, Rsum1 dh_coeff (N + 5) = Rsum1 dh_coeff N.
Proof.
  intros N; rewrite (Rsum1_split dh_coeff N (N + 5) ltac:(lia)).
  replace (N + 5 - N)%nat with 5%nat by lia.
  assert (H5 : Rsum1 (fun k => dh_coeff (N + k)%nat) 5 = 0).
  { clear; induction N as [| n IH]; [apply dh_Rsum1_5 |].
    cbn [Rsum1] in *.
    replace (S n + 1)%nat with (n + 2)%nat by lia;
    replace (S n + 2)%nat with (n + 3)%nat by lia;
    replace (S n + 3)%nat with (n + 4)%nat by lia;
    replace (S n + 4)%nat with (n + 5)%nat by lia;
    replace (S n + 5)%nat with ((n + 1) + 5)%nat by lia.
    rewrite (dh_coeff_per5 (n + 1)%nat); lra. }
  rewrite H5; ring.
Qed.

Theorem dh_char_sum_5_zero : char_sum dh_cyl_val 5 = c_zero.
Proof.
  unfold char_sum, c_sum_from1; cbn [c_sum]; rewrite !dh_cyl_val_decode.
  unfold dh_cyl, dh_coeff, c_add, c_zero; simpl; apply injective_projections; cbn [fst snd]; ring.
Qed.

Theorem dh_Rsum1_bounded : forall N, Rabs (Rsum1 dh_coeff N) <= 2.
Proof.
  intros N.
  assert (Hred : Rsum1 dh_coeff N = Rsum1 dh_coeff (N mod 5)).
  { pose proof (Nat.div_mod N 5 ltac:(lia)) as Hdm.
    set (q := (N / 5)%nat) in *; set (r := (N mod 5)%nat) in *.
    rewrite Hdm; clearbody q r; clear Hdm N.
    induction q as [| q' IH]; [cbn [Nat.mul Nat.add]; reflexivity |].
    replace (5 * S q' + r)%nat with ((5 * q' + r) + 5)%nat by lia.
    rewrite dh_Rsum1_per5; exact IH. }
  rewrite Hred; pose proof (Nat.mod_upper_bound N 5 ltac:(lia)) as Hlt.
  destruct dh_kappa_bounds as [Hk0 Hk1].
  destruct (N mod 5)%nat as [| [| [| [| [| k]]]]]; try lia;
    cbn [Rsum1]; unfold dh_coeff; simpl; unfold Rabs; destruct (Rcase_abs _); lra.
Qed.

Theorem dh_partial_bvcyl_rebase_inv : forall lnB2 p N,
  lnB2 <> 0 ->
  dirichlet_L_partial dh_cyl_val (bvcyl_strip_sigma (bvcyl_rebase lnB2 p),
                                  bvcyl_inv_theta (bvcyl_rebase lnB2 p)) N =
  dirichlet_L_partial dh_cyl_val (bvcyl_strip_sigma p, bvcyl_inv_theta p) N.
Proof.
  intros lnB2 p N H2.
  destruct (bvcyl_rebase_preserves_inv lnB2 p H2) as [Hr Ht].
  unfold bvcyl_strip_sigma; rewrite Hr, Ht; reflexivity.
Qed.

Theorem dh_not_multiplicative :
  dh_coeff (2 * 2) <> dh_coeff 2 * dh_coeff 2.
Proof.
  unfold dh_coeff; simpl; pose proof dh_kappa_bounds as [Hk0 _]; nra.
Qed.
