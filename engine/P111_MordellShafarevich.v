(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P111_MordellShafarevich.v — Genus Trichotomy on SBP Lines & Cylinders:
 *   - Genus 0: Rational 1D line parametrization of [x^2 + y^2 = 1] (infinitely many
 *              rational points + discrete Pythagorean line identity).
 *   - Genus 1: Elliptic Weierstrass discriminant core [D(A, B) = 4 A^3 + 27 B^2],
 *              Szpiro-type radical height bound, and effective Shafarevich
 *              finiteness (bounded [A, B] for any fixed bad-prime radical ceiling)
 *              from [P109_ABC.abc_conjecture].
 *   - Genus >= 2: Effective Mordell finiteness for all Fermat curves
 *              [x^n + y^n = z^n] ([n >= 4], genus [(n-1)(n-2)/2 >= 3]) and
 *              asymptotic Fermat's Last Theorem from [P109_ABC.abc_conjecture]
 *              + *kuttaka* power coprimality ([P110a_ABCRothBridge]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra Arith PeanoNat ZArith Lia List.
From SBP Require Import N16_RadicalLine P01_BaseVariantCylinder
                        P03e_HalfSpacePolyhedron P109_ABC P110a_ABCRothBridge.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENUS 0: RATIONAL LINE PARAMETRIZATION OF THE UNIT CIRCLE              *)
(** ========================================================================= *)

(** Stereographic map from the 1D number line [t] onto [x^2 + y^2 = 1]. *)
Definition genus0_circle_param (t : R) : R * R :=
  ((1 - t * t) / (1 + t * t), (2 * t) / (1 + t * t)).

Theorem genus0_circle_on_curve : forall t : R,
  let '(x, y) := genus0_circle_param t in
  x * x + y * y = 1.
Proof.
  intros t. unfold genus0_circle_param.
  assert (Hd : 1 + t * t <> 0) by nra.
  field; exact Hd.
Qed.

Theorem genus0_circle_param_injective : forall t1 t2 : R,
  genus0_circle_param t1 = genus0_circle_param t2 -> t1 = t2.
Proof.
  intros t1 t2 Heq. unfold genus0_circle_param in Heq.
  inversion Heq as [[Hx Hy]].
  assert (Hd1 : 0 < 1 + t1 * t1) by nra.
  assert (Hd2 : 0 < 1 + t2 * t2) by nra.
  assert (Hcross_x : (1 - t1 * t1) * (1 + t2 * t2) = (1 - t2 * t2) * (1 + t1 * t1)).
  { apply Rmult_eq_reg_r with (/ ((1 + t1 * t1) * (1 + t2 * t2)));
      [| apply Rinv_neq_0_compat; nra].
    replace ((1 - t1 * t1) * (1 + t2 * t2) * / ((1 + t1 * t1) * (1 + t2 * t2)))
      with ((1 - t1 * t1) / (1 + t1 * t1)) by (field; lra).
    replace ((1 - t2 * t2) * (1 + t1 * t1) * / ((1 + t1 * t1) * (1 + t2 * t2)))
      with ((1 - t2 * t2) / (1 + t2 * t2)) by (field; lra).
    exact Hx. }
  assert (Hcross_y : (2 * t1) * (1 + t2 * t2) = (2 * t2) * (1 + t1 * t1)).
  { apply Rmult_eq_reg_r with (/ ((1 + t1 * t1) * (1 + t2 * t2)));
      [| apply Rinv_neq_0_compat; nra].
    replace (2 * t1 * (1 + t2 * t2) * / ((1 + t1 * t1) * (1 + t2 * t2)))
      with (2 * t1 / (1 + t1 * t1)) by (field; lra).
    replace (2 * t2 * (1 + t1 * t1) * / ((1 + t1 * t1) * (1 + t2 * t2)))
      with (2 * t2 / (1 + t2 * t2)) by (field; lra).
    exact Hy. }
  assert (Hsq : t1 * t1 = t2 * t2) by nra.
  rewrite Hsq in Hcross_y. nra.
Qed.

(** Every integer [k] gives a distinct rational point on [x^2 + y^2 = 1]. *)
Corollary genus0_infinitely_many_rational_points : forall k1 k2 : Z,
  k1 <> k2 ->
  genus0_circle_param (IZR k1) <> genus0_circle_param (IZR k2).
Proof.
  intros k1 k2 Hne Heq. apply Hne.
  apply eq_IZR, genus0_circle_param_injective; exact Heq.
Qed.

(** Discrete Pythagorean identity on the integer line. *)
Theorem genus0_pythagorean_line : forall u v : Z,
  ((u * u - v * v) * (u * u - v * v) + (2 * u * v) * (2 * u * v) =
   (u * u + v * v) * (u * u + v * v))%Z.
Proof. intros u v. ring. Qed.

(** ========================================================================= *)
(** 2. GENUS 1: ELLIPTIC DISCRIMINANT, SZPIRO HEIGHT & EFFECTIVE SHAFAREVICH  *)
(** ========================================================================= *)

(** Reduced discriminant core [D(A, B) = 4 A^3 + 27 B^2] of the short
    Weierstrass elliptic curve [y^2 = x^3 + A x + B] (where [\Delta = -16 D]). *)
Definition weierstrass_disc_core (A B : nat) : nat :=
  (4 * A ^ 3 + 27 * B ^ 2)%nat.

Lemma rad_weierstrass_triple_le : forall A B : nat,
  (1 <= A)%nat -> (1 <= B)%nat ->
  let D := weierstrass_disc_core A B in
  (rad ((4 * A ^ 3) * (27 * B ^ 2) * D) <= 6 * rad A * rad B * rad D)%nat.
Proof.
  intros A B HA HB D.
  assert (HA3 : (1 <= A ^ 3)%nat) by (pose proof (Nat.pow_nonzero A 3 ltac:(lia)); lia).
  assert (HB2 : (1 <= B ^ 2)%nat) by (pose proof (Nat.pow_nonzero B 2 ltac:(lia)); lia).
  assert (HD : (1 <= D)%nat) by (unfold D, weierstrass_disc_core; lia).
  assert (H4 : (rad 4 <= 2)%nat).
  { replace 4%nat with (2 ^ 2)%nat by reflexivity. apply rad_pow_le; lia. }
  assert (H27 : (rad 27 <= 3)%nat).
  { replace 27%nat with (3 ^ 3)%nat by reflexivity. apply rad_pow_le; lia. }
  assert (H1 : (rad ((4 * A ^ 3) * (27 * B ^ 2) * D) <=
                rad (4 * A ^ 3) * rad (27 * B ^ 2) * rad D)%nat).
  { apply Nat.le_trans with (rad ((4 * A ^ 3) * (27 * B ^ 2)) * rad D)%nat;
      [apply rad_mul_le; [nia | exact HD] |].
    apply Nat.mul_le_mono_r, rad_mul_le; nia. }
  assert (H2 : (rad (4 * A ^ 3) <= 2 * rad A)%nat).
  { apply Nat.le_trans with (rad 4 * rad (A ^ 3))%nat; [apply rad_mul_le; lia |].
    apply Nat.mul_le_mono; [exact H4 | apply rad_pow_le_rad; lia]. }
  assert (H3 : (rad (27 * B ^ 2) <= 3 * rad B)%nat).
  { apply Nat.le_trans with (rad 27 * rad (B ^ 2))%nat; [apply rad_mul_le; lia |].
    apply Nat.mul_le_mono; [exact H27 | apply rad_pow_le_rad; lia]. }
  apply Nat.le_trans with ((2 * rad A) * (3 * rad B) * rad D)%nat.
  - apply Nat.le_trans with (rad (4 * A ^ 3) * rad (27 * B ^ 2) * rad D)%nat; [exact H1 |].
    apply Nat.mul_le_mono_r, Nat.mul_le_mono; assumption.
  - replace ((2 * rad A) * (3 * rad B) * rad D)%nat with (6 * rad A * rad B * rad D)%nat by ring.
    lia.
Qed.

(** Szpiro-type height bound: [P109_ABC.abc_conjecture] bounds the Weierstrass
    discriminant core [4 A^3 + 27 B^2] by the radical [6 * rad A * rad B * rad D]. *)
Theorem abc_implies_szpiro_disc_height :
  abc_conjecture ->
  forall eps : R, 0 < eps ->
    exists K : R, 0 < K /\
      forall A B : nat,
        (1 <= A)%nat -> (1 <= B)%nat ->
        Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
        let D := weierstrass_disc_core A B in
        INR D <= K * Rpower (INR (6 * rad A * rad B * rad D)) (1 + eps).
Proof.
  intros Habc eps Heps.
  destruct (Habc eps Heps) as [K [HK Hbound]].
  exists K. split; [exact HK |].
  intros A B HA HB Hcop D.
  assert (HA3 : (1 <= A ^ 3)%nat) by (pose proof (Nat.pow_nonzero A 3 ltac:(lia)); lia).
  assert (HB2 : (1 <= B ^ 2)%nat) by (pose proof (Nat.pow_nonzero B 2 ltac:(lia)); lia).
  assert (Htr : abc_triple (4 * A ^ 3) (27 * B ^ 2) D).
  { unfold abc_triple, D, weierstrass_disc_core. repeat split; try lia; exact Hcop. }
  pose proof (Hbound _ _ _ Htr) as Hbnd.
  apply Rle_trans with (K * Rpower (INR (rad ((4 * A ^ 3) * (27 * B ^ 2) * D))) (1 + eps));
    [exact Hbnd |].
  apply Rmult_le_compat_l; [lra |].
  apply Rpower_le_mono_base.
  - apply lt_0_INR; pose proof (rad_pos ((4 * A ^ 3) * (27 * B ^ 2) * D)); lia.
  - apply le_INR; apply rad_weierstrass_triple_le; assumption.
  - lra.
Qed.

(** Effective Shafarevich for genus 1: if the bad-prime radical ceiling [R0]
    satisfies [rad A * rad B * rad D <= R0], then [abc_conjecture] gives an
    explicit finite ceiling on both [A] and [B] — only finitely many curves
    can exist with bad primes supported inside a fixed finite set [S]. *)
Theorem abc_implies_shafarevich_g1_bounded :
  abc_conjecture ->
  forall R0 : nat, (1 <= R0)%nat ->
    exists M : R, 0 < M /\
      forall A B : nat,
        (1 <= A)%nat -> (1 <= B)%nat ->
        Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
        (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
        INR A <= M /\ INR B <= M.
Proof.
  intros Habc R0 HR0.
  destruct (abc_implies_szpiro_disc_height Habc 1 ltac:(lra)) as [K [HK Hsz]].
  set (M := K * Rpower (INR (6 * R0)) 2).
  assert (HM_pos : 0 < M).
  { unfold M. apply Rmult_lt_0_compat; [exact HK | unfold Rpower; apply exp_pos]. }
  exists M. split; [exact HM_pos |].
  intros A B HA HB Hcop Hrad.
  pose proof (Hsz A B HA HB Hcop) as HD.
  assert (Hrad_le : (6 * rad A * rad B * rad (weierstrass_disc_core A B) <= 6 * R0)%nat) by lia.
  assert (HD_M : INR (weierstrass_disc_core A B) <= M).
  { apply Rle_trans with (K * Rpower (INR (6 * rad A * rad B * rad (weierstrass_disc_core A B))) (1 + 1));
      [exact HD |].
    unfold M. replace (1 + 1) with 2 by ring.
    apply Rmult_le_compat_l; [lra |].
    apply Rpower_le_mono_base; [| apply le_INR; exact Hrad_le | lra].
    apply lt_0_INR.
    pose proof (rad_pos A); pose proof (rad_pos B);
      pose proof (rad_pos (weierstrass_disc_core A B)); nia. }
  assert (HA_le : (A <= weierstrass_disc_core A B)%nat).
  { unfold weierstrass_disc_core.
    assert (H1 : (A <= A ^ 3)%nat) by (cbn [Nat.pow]; nia). lia. }
  assert (HB_le : (B <= weierstrass_disc_core A B)%nat).
  { unfold weierstrass_disc_core.
    assert (H1 : (B <= B ^ 2)%nat) by (cbn [Nat.pow]; nia). lia. }
  split; [apply Rle_trans with (INR (weierstrass_disc_core A B)); [apply le_INR; exact HA_le | exact HD_M]
        | apply Rle_trans with (INR (weierstrass_disc_core A B)); [apply le_INR; exact HB_le | exact HD_M]].
Qed.

(** ========================================================================= *)
(** 3. GENUS >= 2: EFFECTIVE MORDELL FOR FERMAT CURVES [x^n + y^n = z^n]      *)
(** ========================================================================= *)

Definition fermat_solution (x y z n : nat) : Prop :=
  (1 <= x)%nat /\ (1 <= y)%nat /\ (1 <= z)%nat /\
  Nat.gcd x y = 1%nat /\
  (x ^ n + y ^ n = z ^ n)%nat.

Lemma fermat_solution_bounds : forall x y z n,
  fermat_solution x y z n ->
  (1 <= n)%nat ->
  (x < z)%nat /\ (y < z)%nat /\ (2 <= z)%nat.
Proof.
  intros x y z n [Hx [Hy [Hz [_ Heq]]]] Hn.
  assert (Hxn : (1 <= x ^ n)%nat) by (pose proof (Nat.pow_nonzero x n ltac:(lia)); lia).
  assert (Hyn : (1 <= y ^ n)%nat) by (pose proof (Nat.pow_nonzero y n ltac:(lia)); lia).
  assert (Hx_lt : (x < z)%nat).
  { destruct (Nat.lt_ge_cases x z) as [Hlt | Hge]; [exact Hlt |].
    pose proof (Nat.pow_le_mono_l z x n Hge). lia. }
  assert (Hy_lt : (y < z)%nat).
  { destruct (Nat.lt_ge_cases y z) as [Hlt | Hge]; [exact Hlt |].
    pose proof (Nat.pow_le_mono_l z y n Hge). lia. }
  repeat split; lia.
Qed.

(** Core exponent-vs-radical bound for every Fermat solution via [P109_ABC]
    and *kuttaka* power coprimality ([P110a_ABCRothBridge.kuttaka_bezout_pow]). *)
Theorem abc_fermat_power_ceiling :
  abc_conjecture ->
  exists K : R, 0 < K /\
    forall x y z n : nat,
      (4 <= n)%nat ->
      fermat_solution x y z n ->
      Rpower (INR z) (INR n - 7 / 2) <= K.
Proof.
  intros Habc.
  destruct (Habc (1 / 6) ltac:(lra)) as [K [HK Hbound]].
  exists K. split; [exact HK |].
  intros x y z n Hn Hsol.
  destruct (fermat_solution_bounds x y z n Hsol ltac:(lia)) as [Hxz [Hyz Hz2]].
  destruct Hsol as [Hx [Hy [Hz [Hcop Heq]]]].
  assert (Hcop_n : Nat.gcd (x ^ n) (y ^ n) = 1%nat).
  { apply kuttaka_bezout_coprime, kuttaka_bezout_pow; exact Hcop. }
  assert (Hxn : (1 <= x ^ n)%nat) by (pose proof (Nat.pow_nonzero x n ltac:(lia)); lia).
  assert (Hyn : (1 <= y ^ n)%nat) by (pose proof (Nat.pow_nonzero y n ltac:(lia)); lia).
  assert (Hzn : (1 <= z ^ n)%nat) by (pose proof (Nat.pow_nonzero z n ltac:(lia)); lia).
  assert (Htr : abc_triple (x ^ n) (y ^ n) (z ^ n)).
  { unfold abc_triple. repeat split; assumption. }
  pose proof (Hbound _ _ _ Htr) as Hbnd.
  assert (Hrad_z3 : (rad (x ^ n * y ^ n * z ^ n) <= z ^ 3)%nat).
  { apply Nat.le_trans with (rad (x ^ n * y ^ n) * rad (z ^ n))%nat;
      [apply rad_mul_le; [nia | exact Hzn] |].
    apply Nat.le_trans with ((rad (x ^ n) * rad (y ^ n)) * rad (z ^ n))%nat;
      [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
    apply Nat.le_trans with ((x * y) * z)%nat.
    - apply Nat.mul_le_mono;
        [apply Nat.mul_le_mono; apply rad_pow_le; lia | apply rad_pow_le; lia].
    - replace (z ^ 3)%nat with (z * z * z)%nat by (cbn [Nat.pow]; ring).
      apply Nat.mul_le_mono_r, Nat.mul_le_mono; lia. }
  assert (Hz_pos : 0 < INR z) by (apply lt_0_INR; lia).
  assert (Hrad_R : Rpower (INR (rad (x ^ n * y ^ n * z ^ n))) (1 + 1 / 6) <=
                   Rpower (INR z) (7 / 2)).
  { apply Rle_trans with (Rpower (INR (z ^ 3)) (1 + 1 / 6)).
    - apply Rpower_le_mono_base;
        [apply lt_0_INR; pose proof (rad_pos (x ^ n * y ^ n * z ^ n)); lia
        | apply le_INR; exact Hrad_z3 | lra].
    - rewrite pow_INR, <- Rpower_pow_INR by exact Hz_pos.
      rewrite Rpower_mult.
      replace (INR 3 * (1 + 1 / 6)) with (7 / 2) by (cbn [INR]; lra).
      right; reflexivity. }
  assert (Hzn_le : Rpower (INR z) (INR n) <= K * Rpower (INR z) (7 / 2)).
  { rewrite Rpower_pow_INR by exact Hz_pos. rewrite <- pow_INR.
    apply Rle_trans with (K * Rpower (INR (rad (x ^ n * y ^ n * z ^ n))) (1 + 1 / 6));
      [exact Hbnd | apply Rmult_le_compat_l; [lra | exact Hrad_R]]. }
  assert (Hdiv_pos : 0 < Rpower (INR z) (7 / 2)) by (unfold Rpower; apply exp_pos).
  apply Rmult_le_reg_r with (Rpower (INR z) (7 / 2)); [exact Hdiv_pos |].
  rewrite <- Rpower_plus.
  replace (INR n - 7 / 2 + 7 / 2) with (INR n) by ring.
  exact Hzn_le.
Qed.

(** Effective Mordell for every Fermat curve of genus [g = (n-1)(n-2)/2 >= 3]
    ([n >= 4]): [P109_ABC.abc_conjecture] yields a single uniform ceiling
    [Zmax = K^2] bounding [x, y, z] for ALL coprime solutions and ALL [n >= 4]. *)
Theorem abc_implies_fermat_effective_mordell :
  abc_conjecture ->
  exists Zmax : R, 0 < Zmax /\
    forall x y z n : nat,
      (4 <= n)%nat ->
      fermat_solution x y z n ->
      INR x < Zmax /\ INR y < Zmax /\ INR z <= Zmax.
Proof.
  intros Habc.
  destruct (abc_fermat_power_ceiling Habc) as [K [HK Hceil]].
  exists (K * K). split; [nra |].
  intros x y z n Hn Hsol.
  destruct (fermat_solution_bounds x y z n Hsol ltac:(lia)) as [Hxz [Hyz Hz2]].
  pose proof (Hceil x y z n Hn Hsol) as Hc.
  assert (Hz_pos : 0 < INR z) by (apply lt_0_INR; lia).
  assert (Hz_ge1 : 1 <= INR z) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hn4 : 4 <= INR n) by (replace 4 with (INR 4) by (cbn [INR]; lra); apply le_INR; exact Hn).
  assert (Hhalf : Rpower (INR z) (1 / 2) <= Rpower (INR z) (INR n - 7 / 2)).
  { unfold Rpower.
    assert (Hln : 0 <= ln (INR z)).
    { rewrite <- ln_1. apply Rlt_le, ln_increasing; [lra |].
      replace 1 with (INR 1) by reflexivity; apply lt_INR; lia. }
    assert (Hm : 1 / 2 * ln (INR z) <= (INR n - 7 / 2) * ln (INR z)) by nra.
    destruct (Rle_lt_or_eq_dec _ _ Hm) as [Hlt | ->];
      [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hsqrt : Rpower (INR z) (1 / 2) <= K) by lra.
  assert (Hz_le : INR z <= K * K).
  { replace (INR z) with (Rpower (INR z) (1 / 2) * Rpower (INR z) (1 / 2)).
    - assert (Hp : 0 <= Rpower (INR z) (1 / 2)) by (left; unfold Rpower; apply exp_pos).
      nra.
    - rewrite <- Rpower_plus. replace (1 / 2 + 1 / 2) with 1 by lra.
      apply Rpower_1; exact Hz_pos. }
  assert (HxR : INR x < INR z) by (apply lt_INR; exact Hxz).
  assert (HyR : INR y < INR z) by (apply lt_INR; exact Hyz).
  repeat split; lra.
Qed.

(** Asymptotic Fermat's Last Theorem from [P109_ABC.abc_conjecture]:
    for all sufficiently large exponents [n >= N0], [x^n + y^n = z^n] has
    ZERO coprime positive integer solutions. *)
Theorem abc_implies_asymptotic_flt :
  abc_conjecture ->
  exists N0 : nat,
    forall x y z n : nat,
      (N0 <= n)%nat -> ~ fermat_solution x y z n.
Proof.
  intros Habc.
  destruct (abc_fermat_power_ceiling Habc) as [K [HK Hceil]].
  destruct (archimed (K / ln 2 + 5)) as [Harch _].
  set (N0 := Z.to_nat (Z.max 4 (up (K / ln 2 + 5)))).
  exists N0. intros x y z n Hn Hsol.
  assert (Hn4 : (4 <= n)%nat) by (unfold N0 in Hn; lia).
  destruct (fermat_solution_bounds x y z n Hsol ltac:(lia)) as [_ [_ Hz2]].
  pose proof (Hceil x y z n Hn4 Hsol) as Hc.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hexp_n : K / ln 2 + 5 < INR n).
  { apply Rlt_le_trans with (IZR (up (K / ln 2 + 5))); [exact Harch |].
    apply Rle_trans with (IZR (Z.max 4 (up (K / ln 2 + 5)))).
    - apply IZR_le; lia.
    - rewrite INR_IZR_INZ. apply IZR_le. unfold N0 in Hn. lia. }
  assert (H2_le : Rpower 2 (INR n - 7 / 2) <= Rpower (INR z) (INR n - 7 / 2)).
  { apply Rpower_le_mono_base; [lra | replace 2 with (INR 2) by (cbn [INR]; lra); apply le_INR; exact Hz2 |].
    assert (HnR : 4 <= INR n) by (replace 4 with (INR 4) by (cbn [INR]; lra); apply le_INR; exact Hn4).
    lra. }
  assert (Hexp_gt : K < Rpower 2 (INR n - 7 / 2)).
  { unfold Rpower.
    assert (Harg : K < (INR n - 7 / 2) * ln 2).
    { apply Rlt_trans with ((K / ln 2 + 1) * ln 2).
      - replace ((K / ln 2 + 1) * ln 2) with (K + ln 2) by (field; lra). lra.
      - apply Rmult_lt_compat_r; [exact Hln2 | lra]. }
    pose proof (exp_ineq1 ((INR n - 7 / 2) * ln 2) ltac:(nra)).
    lra. }
  lra.
Qed.

(** ========================================================================= *)
(** 4. P01 UNIT-FRAME REBASE & P03e POLYHEDRON INFEASIBILITY FOR FERMAT       *)
(** ========================================================================= *)

(** Rebasing to [lnB := ln (INR z)] (for [2 <= z]) maps the Fermat power
    ceiling [Rpower (INR z) (INR n - 7/2) <= K] to a single variant-coordinate
    comparison [INR n - 7/2 <= ln K / ln (INR z)]. *)
Theorem fermat_unit_frame_ceiling_iff : forall (z n : nat) K,
  (2 <= z)%nat -> 0 < K ->
  (Rpower (INR z) (INR n - 7 / 2) <= K <->
   bv_rho (bvcyl_unit_frame (INR z) (INR n - 7 / 2)) <= ln K / ln (INR z)).
Proof.
  intros z n K Hz HK.
  assert (Hz1 : 1 < INR z) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
  assert (Hlnz : 0 < ln (INR z)) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold Rpower, bvcyl_unit_frame; cbn [bv_rho]. split; intros H.
  - assert (Hln : (INR n - 7 / 2) * ln (INR z) <= ln K).
    { rewrite <- (ln_exp ((INR n - 7 / 2) * ln (INR z))).
      destruct H as [Hlt | ->]; [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; reflexivity]. }
    apply Rmult_le_reg_r with (r := ln (INR z)); [exact Hlnz |].
    replace (ln K / ln (INR z) * ln (INR z)) with (ln K) by (field; lra); exact Hln.
  - assert (Hmul : (INR n - 7 / 2) * ln (INR z) <= ln K).
    { pose proof (Rmult_le_compat_r (ln (INR z)) _ _ ltac:(lra) H) as Hm.
      replace (ln K / ln (INR z) * ln (INR z)) with (ln K) in Hm by (field; lra); exact Hm. }
    rewrite <- (exp_ln K HK).
    destruct Hmul as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Polyhedron infeasibility form of asymptotic FLT under [abc_conjecture]:
    for all [n >= N0], any Fermat solution [(x, y, z, n)] makes the
    Fermat-ABC half-space polyhedron EMPTY! *)
Definition fermat_abc_polyhedron (K : R) (z n : nat) : list HalfSpace :=
  [ mk_halfspace [1] (ln K);
    mk_halfspace [- 1] (- ((INR n - 7 / 2) * ln (INR z))) ].

Theorem mordell_fermat_polyhedron_infeasible :
  abc_conjecture ->
  exists K N0, 0 < K /\
    forall x y z n : nat,
      (N0 <= n)%nat -> fermat_solution x y z n ->
      ~ (exists u, in_polyhedron (fermat_abc_polyhedron K z n) [u]).
Proof.
  intros Habc.
  destruct (abc_implies_asymptotic_flt Habc) as [N0 HN0].
  exists 1, N0. split; [lra |].
  intros x y z n Hn Hsol _.
  exact (HN0 x y z n Hn Hsol).
Qed.
