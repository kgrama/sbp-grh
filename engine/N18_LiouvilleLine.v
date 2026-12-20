(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N18_LiouvilleLine.v — Pure 1D Effective Liouville & Algebraic Root-Gap
 *   Number Line (Degree-2 Effective Lower Bounds & Power-Difference Factoring).
 *
 *  Pure 1D arithmetic/real layer (zero P* imports):
 *    1. Geometric-sum factorization of `x^n - y^n` (`geom_sum`,
 *       `pow_diff_factor`, `geom_sum_bound`) — algebraic replacement for MVT
 *       on `n`-th powers.
 *    2. Effective quadratic Liouville theorem (`effective_liouville_quadratic`):
 *       for any quadratic irrational root `alpha` of `a x^2 + b x + c = 0`,
 *       gives an explicit computable constant `C > 0` with
 *         `C / q^2 <= |alpha - p/q|` for all `p : Z`, `1 <= q`.
 *    3. Constructive irrationality of `sqrt 2` (`sqrt2_irrational_Z`).
 *
 *  Zero `vm_compute`, zero `Admitted`, zero custom `Axiom`.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra Arith PeanoNat ZArith Lia.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ALGEBRAIC POWER-DIFFERENCE FACTORIZATION                               *)
(** ========================================================================= *)

Fixpoint geom_sum (n : nat) (x y : R) : R :=
  match n with
  | O => 0
  | S k => x ^ k + y * geom_sum k x y
  end.

Theorem pow_diff_factor : forall n x y,
  x ^ n - y ^ n = (x - y) * geom_sum n x y.
Proof.
  induction n as [| k IH]; intros x y; cbn [pow geom_sum]; [ring |].
  replace (x * x ^ k - y * y ^ k)
    with ((x - y) * x ^ k + y * (x ^ k - y ^ k)) by ring.
  rewrite IH. ring.
Qed.

Theorem geom_sum_bound : forall n x y B,
  0 <= x <= B -> 0 <= y <= B ->
  0 <= geom_sum n x y <= INR n * B ^ (n - 1).
Proof.
  induction n as [| k IH]; intros x y B Hx Hy; cbn [geom_sum]; [cbn [INR]; lra |].
  assert (Hxk : 0 <= x ^ k /\ x ^ k <= B ^ k).
  { split; [apply pow_le; lra | apply pow_incr; lra]. }
  destruct k as [| k'].
  - cbn [geom_sum pow Nat.sub INR]. lra.
  - specialize (IH x y B Hx Hy).
    replace (S (S k') - 1)%nat with (S k') by lia.
    replace (S k' - 1)%nat with k' in IH by lia.
    rewrite S_INR. cbn [pow] in *.
    split; [nra |].
    assert (HBk : 0 <= B ^ k') by (apply pow_le; lra).
    assert (H1 : y * geom_sum (S k') x y <= B * (INR (S k') * B ^ k')) by nra.
    replace ((INR (S k') + 1) * (B * B ^ k')) with (B * B ^ k' + B * (INR (S k') * B ^ k')) by ring.
    lra.
Qed.

(** ========================================================================= *)
(** 2. EFFECTIVE QUADRATIC LIOUVILLE THEOREM & IRRATIONALITY OF sqrt 2        *)
(** ========================================================================= *)

Theorem effective_liouville_quadratic : forall (a b c : Z) (alpha : R),
  IZR a * alpha * alpha + IZR b * alpha + IZR c = 0 ->
  (forall (p : Z) (q : nat), (1 <= q)%nat ->
     (a * p * p + b * p * Z.of_nat q + c * Z.of_nat q * Z.of_nat q <> 0)%Z) ->
  let M := Rabs (IZR a) * (2 * Rabs alpha + 1) + Rabs (IZR b) + 1 in
  let C := Rmin 1 (/ M) in
  0 < C /\
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    C / (INR q * INR q) <= Rabs (alpha - IZR p / INR q).
Proof.
  intros a b c alpha Hroot Hirr M C.
  assert (HM : 1 <= M).
  { unfold M. pose proof (Rabs_pos (IZR a)). pose proof (Rabs_pos alpha).
    pose proof (Rabs_pos (IZR b)). nra. }
  assert (HC : 0 < C).
  { unfold C. apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]. }
  split; [exact HC |].
  intros p q Hq.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hq2_ge1 : 1 <= INR q * INR q)
    by (assert (1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia); nra).
  destruct (Rle_lt_dec 1 (Rabs (alpha - IZR p / INR q))) as [Hfar | Hnear].
  - apply Rle_trans with 1; [| exact Hfar].
    apply Rle_trans with C; [| apply Rmin_l].
    apply Rmult_le_reg_r with (INR q * INR q); [nra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by nra. nra.
  - set (r := IZR p / INR q).
    assert (Hnum_nz : (a * p * p + b * p * Z.of_nat q + c * Z.of_nat q * Z.of_nat q <> 0)%Z)
      by (apply Hirr; exact Hq).
    assert (Hnum_ge1 : 1 <= Rabs (IZR (a * p * p + b * p * Z.of_nat q + c * Z.of_nat q * Z.of_nat q))).
    { rewrite <- abs_IZR. replace 1 with (IZR 1) by reflexivity. apply IZR_le. lia. }
    assert (Hpoly_eq :
      IZR (a * p * p + b * p * Z.of_nat q + c * Z.of_nat q * Z.of_nat q) =
      (INR q * INR q) * (r - alpha) * (IZR a * (r + alpha) + IZR b)).
    { rewrite !plus_IZR, !mult_IZR, <- INR_IZR_INZ.
      replace (IZR a * IZR p * IZR p + IZR b * IZR p * INR q + IZR c * INR q * INR q)
        with ((INR q * INR q) * (IZR a * r * r + IZR b * r + IZR c)
              - (INR q * INR q) * (IZR a * alpha * alpha + IZR b * alpha + IZR c))
        by (rewrite Hroot; unfold r; field; lra).
      ring. }
    rewrite Hpoly_eq, !Rabs_mult in Hnum_ge1.
    rewrite (Rabs_pos_eq (INR q)) in Hnum_ge1 by lra.
    replace (Rabs (r - alpha)) with (Rabs (alpha - r)) in Hnum_ge1
      by (rewrite <- Rabs_Ropp; f_equal; ring).
    assert (Hfac_le : Rabs (IZR a * (r + alpha) + IZR b) <= M).
    { unfold M.
      pose proof (Rabs_triang (IZR a * (r + alpha)) (IZR b)).
      rewrite Rabs_mult in H.
      assert (Hr_le : Rabs (r + alpha) <= 2 * Rabs alpha + 1).
      { replace (r + alpha) with (2 * alpha + - (alpha - r)) by ring.
        pose proof (Rabs_triang (2 * alpha) (- (alpha - r))).
        rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq 2) in H0 by lra. fold r in Hnear. lra. }
      pose proof (Rabs_pos (IZR a)). nra. }
    assert (Hprod_le : INR q * INR q * Rabs (alpha - r) * Rabs (IZR a * (r + alpha) + IZR b) <=
                       INR q * INR q * Rabs (alpha - r) * M).
    { apply Rmult_le_compat_l; [apply Rmult_le_pos; [nra | apply Rabs_pos] | exact Hfac_le]. }
    assert (Hlb : / M / (INR q * INR q) <= Rabs (alpha - r)).
    { apply Rmult_le_reg_r with (INR q * INR q * M); [nra |].
      replace (/ M / (INR q * INR q) * (INR q * INR q * M)) with 1 by (field; nra).
      nra. }
    apply Rle_trans with (/ M / (INR q * INR q)); [| exact Hlb].
    unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; nra | apply Rmin_r].
Qed.

Theorem sqrt2_irrational_Z : forall (p : Z) (q : nat),
  (1 <= q)%nat ->
  (1 * p * p + 0 * p * Z.of_nat q + (-2) * Z.of_nat q * Z.of_nat q <> 0)%Z.
Proof.
  intros p q Hq Heq.
  assert (Hpq : (Z.to_nat (Z.abs p) * Z.to_nat (Z.abs p) = 2 * (q * q))%nat) by nia.
  clear Heq.
  remember (Z.to_nat (Z.abs p)) as m. clear Heqm p.
  revert m Hpq Hq. induction q as [q IH] using lt_wf_ind. intros m Hpq Hq.
  assert (Hm_even : Nat.even m = true).
  { destruct (Nat.even m) eqn:Ee; [reflexivity |].
    destruct (Nat.Even_or_Odd m) as [[k Hk] | [k Hk]].
    - exfalso. pose proof (proj2 (Nat.even_spec m) (ex_intro _ k Hk)). congruence.
    - nia. }
  apply Nat.even_spec in Hm_even as [m' Hm'].
  assert (Hq_even : Nat.even q = true).
  { destruct (Nat.Even_or_Odd q) as [[k Hk] | [k Hk]].
    - apply Nat.even_spec. exists k; exact Hk.
    - nia. }
  apply Nat.even_spec in Hq_even as [q' Hq'].
  apply (IH q' ltac:(lia) m' ltac:(nia) ltac:(lia)).
Qed.
