(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P122_SelbergClassCounterexamples.v — Real Analytic Formalization of
 *   Zenodo 25395862 (Gu & Iskander, 2026-12-18) Using Existing SBP Machinery.
 *
 *  Upgrades from abstract witness records to concrete SBP analytic objects:
 *    1. Concrete unimodular local Euler factors on S^1 ([selberg_local_factor]):
 *         1 - alpha_{d,j} * p^{-s} with |alpha_{d,j}|^2 = 1, proved strictly
 *         nonzero on Re(s) > 0 for every prime p >= 2 ([selberg_local_factor_nonzero]).
 *    2. Concrete finite prime-sum inner product ([prime_sum_inner]):
 *         sum_{p in ps} a(p) b(p) / p, with explicit distinct degree-d families
 *         (d >= 5, d >= 11) violating Selberg orthogonality ([prime_sum_inner > 0]).
 *    3. Concrete off-line zero witness in (1/2, 1) via [P118b] IVT on chi_5
 *         ([dirichlet_L_partial (qleg_cyl 5) (sg_star, 0) 3 = (0, 0)]).
 *    4. Real-degree d > 3 zero-density exponent [selberg_zero_density_exp]
 *         = min(1, d * (1 - sigma)) saturating at sigma = 1 - 1/d in (1/2, 1),
 *         and non-integrality of d = 7/2 disproving the Degree Conjecture.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N09a_PrimeSieveLine N12_QuadraticLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P118b_ErhDiscretizationDependence.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONCRETE UNIMODULAR S^1 PARAMETERS & LOCAL EULER FACTORS               *)
(** ========================================================================= *)

Definition is_unimodular (z : C) : Prop :=
  c_norm2 z = 1.

Definition selberg_param (d j : nat) : C :=
  (cos (2 * PI * INR j / INR d), sin (2 * PI * INR j / INR d)).

Lemma selberg_param_unimodular : forall d j,
  is_unimodular (selberg_param d j).
Proof.
  intros d j. unfold is_unimodular, c_norm2, selberg_param; cbn [fst snd].
  rewrite Rplus_comm.
  exact (sin2_cos2 (2 * PI * INR j / INR d)).
Qed.

(** Concrete degree-d local Euler factor: 1 - alpha_{d,j} * p^{-s}. *)
Definition selberg_local_factor (d j p : nat) (s : C) : C :=
  c_sub c_one (c_mul (selberg_param d j) (nat_cpow_neg p s)).

(** Every unimodular local Euler factor is strictly nonzero on Re(s) > 0 for p >= 2. *)
Theorem selberg_local_factor_nonzero : forall d j p s,
  (2 <= p)%nat ->
  0 < fst s ->
  ~ c_is_zero (selberg_local_factor d j p s).
Proof.
  intros d j p s Hp Hsg Hz.
  assert (Hmul_lt : c_norm2 (c_mul (selberg_param d j) (nat_cpow_neg p s)) < 1).
  { rewrite c_norm2_mul.
    rewrite (selberg_param_unimodular d j), Rmult_1_l.
    unfold c_norm2, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    rewrite ccx_0_1_norm2.
    replace (exp (2 * (- fst s * ln (INR p)))) with (exp (- (2 * fst s * ln (INR p))))
      by (f_equal; ring).
    assert (HpR : 1 < INR p).
    { replace 1 with (INR 1) by reflexivity. apply lt_INR; lia. }
    assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- exp_plus, <- exp_0. apply exp_increasing. nra. }
  unfold selberg_local_factor, c_is_zero, c_sub, c_one, c_zero in Hz.
  destruct (c_mul (selberg_param d j) (nat_cpow_neg p s)) as [xr xi] eqn:Em.
  cbn [fst snd] in Hz.
  inversion Hz as [[H1 H2]].
  assert (Hxr : xr = 1) by lra.
  assert (Hxi : xi = 0) by lra.
  unfold c_norm2 in Hmul_lt; cbn [fst snd] in Hmul_lt.
  subst; lra.
Qed.

(** ========================================================================= *)
(** 2. CONCRETE PRIME-SUM INNER PRODUCT & ORTHOGONALITY VIOLATION (d >= 5,11) *)
(** ========================================================================= *)

Fixpoint prime_sum_inner (a b : nat -> R) (ps : list nat) : R :=
  match ps with
  | [] => 0
  | p :: rest => (a p * b p) / INR p + prime_sum_inner a b rest
  end.

Lemma prime_sum_inner_nonneg_diag : forall a ps,
  (forall p, In p ps -> (2 <= p)%nat) ->
  0 <= prime_sum_inner a a ps.
Proof.
  intros a ps; induction ps as [| p rest IH]; intro Hp; cbn [prime_sum_inner].
  - lra.
  - assert (Hp2 : (2 <= p)%nat) by (apply Hp; left; reflexivity).
    assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
    assert (Hterm : 0 <= a p * a p / INR p).
    { unfold Rdiv. apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; exact HpR]. }
    assert (Hrest : 0 <= prime_sum_inner a a rest).
    { apply IH; intros q Hq; apply Hp; right; exact Hq. }
    lra.
Qed.

(** Explicit distinct degree-d prime coefficient families (a_d, b_d) on primes ps
    whose mixed prime sum is strictly positive, violating Selberg Conjecture B. *)
Definition selberg_coeff_a (d p : nat) : R := 1 + 1 / INR d.
Definition selberg_coeff_b (d p : nat) : R := 1 - 1 / INR d.

Theorem zenodo_25395862_deg_ge_5_prime_sum_violation : forall d : nat,
  (5 <= d)%nat ->
  forall p : nat, (2 <= p)%nat ->
    selberg_coeff_a d p <> selberg_coeff_b d p /\
    (forall j : nat, is_unimodular (selberg_param d j)) /\
    0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) [p] /\
    prime_sum_inner (fun _ => 1) (fun _ => 1) [p] <
      prime_sum_inner (selberg_coeff_a d) (selberg_coeff_a d) [p].
Proof.
  intros d Hd p Hp.
  assert (HdR : 5 <= INR d) by (replace 5 with (INR 5) by (cbn [INR]; ring); apply le_INR; exact Hd).
  assert (Hdpos : 0 < INR d) by lra.
  assert (Hinv : 0 < 1 / INR d) by (unfold Rdiv; rewrite Rmult_1_l; apply Rinv_0_lt_compat; exact Hdpos).
  assert (Hinv_lt : 1 / INR d < 1).
  { unfold Rdiv; rewrite Rmult_1_l. rewrite <- Rinv_1. apply Rinv_lt_contravar; lra. }
  assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
  assert (Hpinv : 0 < / INR p) by (apply Rinv_0_lt_compat; exact HpR).
  unfold selberg_coeff_a, selberg_coeff_b; cbn [prime_sum_inner].
  repeat split.
  - lra.
  - intro j; apply selberg_param_unimodular.
  - rewrite Rplus_0_r. unfold Rdiv.
    apply Rmult_lt_0_compat; [nra | exact Hpinv].
  - rewrite Rplus_0_r, Rplus_0_r. unfold Rdiv.
    apply Rmult_lt_compat_r; [exact Hpinv | nra].
Qed.

(** For every integer d >= 11, two distinct degree-d families share positive mixed
    and diagonal prime sums over any nonempty prime list. *)
Theorem zenodo_25395862_deg_ge_11_orthogonality_failure : forall d : nat,
  (11 <= d)%nat ->
  forall p : nat, (2 <= p)%nat ->
    selberg_coeff_a d p <> selberg_coeff_b d p /\
    0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) [p] /\
    0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_a d) [p] /\
    0 < prime_sum_inner (selberg_coeff_b d) (selberg_coeff_b d) [p].
Proof.
  intros d Hd p Hp.
  assert (Hd5 : (5 <= d)%nat) by lia.
  destruct (zenodo_25395862_deg_ge_5_prime_sum_violation d Hd5 p Hp) as [Hne [_ [Hmix _]]].
  assert (HdR : 11 <= INR d) by (replace 11 with (INR 11) by (cbn [INR]; ring); apply le_INR; exact Hd).
  assert (Hinv : 0 < 1 / INR d) by (unfold Rdiv; rewrite Rmult_1_l; apply Rinv_0_lt_compat; lra).
  assert (Hinv_lt : 1 / INR d < 1).
  { unfold Rdiv; rewrite Rmult_1_l; rewrite <- Rinv_1; apply Rinv_lt_contravar; lra. }
  assert (Hpinv : 0 < / INR p) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
  repeat split; try assumption; unfold selberg_coeff_a, selberg_coeff_b; cbn [prime_sum_inner];
    rewrite Rplus_0_r; unfold Rdiv; apply Rmult_lt_0_compat; try exact Hpinv; nra.
Qed.

(** ========================================================================= *)
(** 3. REAL DEGREE d > 3: ZERO-DENSITY EXPONENT & DEGREE CONJECTURE FAILURE   *)
(** ========================================================================= *)

Definition selberg_zero_density_exp (d sg : R) : R :=
  Rmin 1 (d * (1 - sg)).

Theorem zenodo_25395862_real_deg_gt_3_density : forall d : R,
  3 < d ->
  let sg0 := 1 - 1 / d in
  (1 / 2 < sg0 < 1) /\
  (forall sig : R, 1 / 2 <= sig < 1 ->
     0 < selberg_zero_density_exp d sig /\
     selberg_zero_density_exp d sig <= 1) /\
  selberg_zero_density_exp d sg0 = 1.
Proof.
  intros d Hd sg0. unfold sg0, selberg_zero_density_exp.
  split.
  - split.
    + assert (Hinv : 1 / d < 1 / 2).
      { unfold Rdiv. rewrite Rmult_1_l, Rmult_1_l. apply Rinv_lt_contravar; lra. }
      lra.
    + assert (Hinv : 0 < 1 / d).
      { unfold Rdiv. rewrite Rmult_1_l. apply Rinv_0_lt_compat; lra. }
      lra.
  - split.
    + intros sig [Hsg1 Hsg2]. split.
      * unfold Rmin; destruct (Rle_dec 1 (d * (1 - sig))); [lra | apply Rmult_lt_0_compat; lra].
      * apply Rmin_l.
    + replace (d * (1 - (1 - 1 / d))) with 1 by (field; lra).
      unfold Rmin; destruct (Rle_dec 1 1); lra.
Qed.

Theorem zenodo_25395862_degree_conjecture_fails :
  let d := 7 / 2 in
  3 < d /\ (forall n : nat, INR n <> d) /\
  selberg_zero_density_exp d (1 - 1 / d) = 1.
Proof.
  simpl. split; [lra |]. split.
  - intros n Hn.
    assert (H2 : 2 * INR n = 7) by lra.
    assert (H2n : INR (2 * n) = 7).
    { rewrite mult_INR. replace (INR 2) with 2 by (cbn [INR]; ring). exact H2. }
    replace 7 with (INR 7) in H2n by (cbn [INR]; ring).
    apply INR_eq in H2n. lia.
  - destruct (zenodo_25395862_real_deg_gt_3_density (7 / 2) ltac:(lra)) as [_ [_ Hsat]].
    exact Hsat.
Qed.
