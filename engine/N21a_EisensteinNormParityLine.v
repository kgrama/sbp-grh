(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N21a_EisensteinNormParityLine.v — Pure Eisenstein Integer Ring Z[omega],
 *   6-Unit Classification, Real Norm-Form Parity Shear, and Coset Constant
 *   (N21a pure number-line extension of N21_EisensteinLine).
 *
 *  Ports the concrete Eisenstein arithmetic and theta-parity algebraic core
 *  from OpenAI `DirichletL/EisensteinTheta.lean` and `Arithmetic/`:
 *    1. Section 1 (Pure [Z]): Eisenstein ring [eis_int] ([omega^2 + omega + 1 = 0]),
 *       conjugate, multiplicative norm [eis_norm], positivity, unit criterion
 *       ([eis_unit_iff_norm_1]), and exact 6-unit classification ([eis_units_6_complete]).
 *    2. Section 2 (Pure [R] & [Z]): real norm form [eis_norm_R x y = x^2 - x*y + y^2],
 *       explicit involution/bijection [eis_parity_fwd] / [eis_parity_inv] on [Z * Z],
 *       exact Gaussian parity completion-of-squares [eis_norm_parity_decomp],
 *       coset constant [eis_coset_const_eq], and direct bridge to
 *       [N21_EisensteinLine.eisenstein_term] ([eis_norm_R_eq_uhp_denom]).
 *
 *  Pure N* foundation: imports ONLY Stdlib and N21_EisensteinLine (ZERO P* imports).
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N21_EisensteinLine.

(* ============================================================================
 * Section 1: Eisenstein Integer Ring Z[omega] and 6-Unit Classification
 * ============================================================================ *)

Open Scope Z_scope.

Record eis_int : Type := mk_eis {
  eis_a : Z;
  eis_b : Z
}.

Definition eis_zero : eis_int := mk_eis 0 0.
Definition eis_one  : eis_int := mk_eis 1 0.
Definition eis_omega : eis_int := mk_eis 0 1.

Definition eis_add (x y : eis_int) : eis_int :=
  mk_eis (eis_a x + eis_a y) (eis_b x + eis_b y).

Definition eis_neg (x : eis_int) : eis_int :=
  mk_eis (- eis_a x) (- eis_b x).

Definition eis_sub (x y : eis_int) : eis_int :=
  eis_add x (eis_neg y).

Definition eis_mul (x y : eis_int) : eis_int :=
  mk_eis (eis_a x * eis_a y - eis_b x * eis_b y)
         (eis_a x * eis_b y + eis_b x * eis_a y - eis_b x * eis_b y).

Definition eis_conj (x : eis_int) : eis_int :=
  mk_eis (eis_a x - eis_b x) (- eis_b x).

Definition eis_norm (x : eis_int) : Z :=
  eis_a x * eis_a x - eis_a x * eis_b x + eis_b x * eis_b x.

Lemma eis_eq_iff : forall x y : eis_int,
  x = y <-> eis_a x = eis_a y /\ eis_b x = eis_b y.
Proof.
  intros [a1 b1] [a2 b2]; cbn [eis_a eis_b]. split.
  - intro H; inversion H; split; reflexivity.
  - intros [Ha Hb]; subst; reflexivity.
Qed.

Lemma eis_add_comm : forall x y : eis_int, eis_add x y = eis_add y x.
Proof.
  intros [a1 b1] [a2 b2]; unfold eis_add; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_add_assoc : forall x y z : eis_int,
  eis_add (eis_add x y) z = eis_add x (eis_add y z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]; unfold eis_add; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_mul_comm : forall x y : eis_int, eis_mul x y = eis_mul y x.
Proof.
  intros [a1 b1] [a2 b2]; unfold eis_mul; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_mul_assoc : forall x y z : eis_int,
  eis_mul (eis_mul x y) z = eis_mul x (eis_mul y z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]; unfold eis_mul; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_mul_1_l : forall x : eis_int, eis_mul eis_one x = x.
Proof.
  intros [a b]; unfold eis_mul, eis_one; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_mul_add_distr_l : forall x y z : eis_int,
  eis_mul x (eis_add y z) = eis_add (eis_mul x y) (eis_mul x z).
Proof.
  intros [a1 b1] [a2 b2] [a3 b3]; unfold eis_mul, eis_add; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Lemma eis_omega_char_poly :
  eis_add (eis_add (eis_mul eis_omega eis_omega) eis_omega) eis_one = eis_zero.
Proof.
  unfold eis_add, eis_mul, eis_omega, eis_one, eis_zero.
  cbn [eis_a eis_b]. f_equal; ring.
Qed.

Lemma eis_mul_conj_eq_norm : forall x : eis_int,
  eis_mul x (eis_conj x) = mk_eis (eis_norm x) 0.
Proof.
  intros [a b]; unfold eis_mul, eis_conj, eis_norm; cbn [eis_a eis_b]; f_equal; ring.
Qed.

Theorem eis_norm_mul : forall x y : eis_int,
  eis_norm (eis_mul x y) = eis_norm x * eis_norm y.
Proof.
  intros [a1 b1] [a2 b2]; unfold eis_norm, eis_mul; cbn [eis_a eis_b]; ring.
Qed.

Theorem eis_norm_nonneg : forall x : eis_int, 0 <= eis_norm x.
Proof.
  intros [a b]; unfold eis_norm; cbn [eis_a eis_b]. nia.
Qed.

Theorem eis_norm_eq_0_iff : forall x : eis_int,
  eis_norm x = 0 <-> x = eis_zero.
Proof.
  intros [a b]; unfold eis_norm, eis_zero; cbn [eis_a eis_b]. split.
  - intro H. assert (a = 0 /\ b = 0) by nia. destruct H0; subst; reflexivity.
  - intro H; inversion H; subst; ring.
Qed.

Theorem eis_unit_iff_norm_1 : forall x : eis_int,
  (exists y : eis_int, eis_mul x y = eis_one) <-> eis_norm x = 1.
Proof.
  intro x; split.
  - intros [y Hy].
    apply (f_equal eis_norm) in Hy.
    rewrite eis_norm_mul in Hy.
    change (eis_norm eis_one) with 1 in Hy.
    pose proof (eis_norm_nonneg x) as Hx.
    pose proof (eis_norm_nonneg y) as Hy0.
    destruct (Z.eq_dec (eis_norm x) 0) as [H0 | Hxnz]; [rewrite H0 in Hy; lia |].
    destruct (Z.eq_dec (eis_norm y) 0) as [H0 | Hynz]; [rewrite H0 in Hy; lia |].
    nia.
  - intro Hn. exists (eis_conj x).
    rewrite eis_mul_conj_eq_norm, Hn. reflexivity.
Qed.

Theorem eis_units_6_complete : forall x : eis_int,
  eis_norm x = 1 <->
  x = mk_eis 1 0 \/ x = mk_eis (-1) 0 \/
  x = mk_eis 0 1 \/ x = mk_eis 0 (-1) \/
  x = mk_eis 1 1 \/ x = mk_eis (-1) (-1).
Proof.
  intros [a b]; unfold eis_norm; cbn [eis_a eis_b]. split.
  - intro Hn.
    assert (H4 : (2 * a - b) * (2 * a - b) + 3 * (b * b) = 4).
    { replace ((2 * a - b) * (2 * a - b) + 3 * (b * b))
        with (4 * (a * a - a * b + b * b)) by ring.
      rewrite Hn; ring. }
    assert (Hsq1 : 0 <= (2 * a - b) * (2 * a - b)) by (apply Z.square_nonneg).
    assert (H3b : 3 * (b * b) <= 4) by lia.
    assert (Hb_hi : b <= 1) by (destruct (Z_le_gt_dec 2 b); [assert (4 <= b * b) by nia; lia | lia]).
    assert (Hb_lo : -1 <= b) by (destruct (Z_le_gt_dec b (-2)); [assert (4 <= b * b) by nia; lia | lia]).
    assert (Hb : b = -1 \/ b = 0 \/ b = 1) by lia.
    destruct Hb as [-> | [-> | ->]].
    + assert (Hfac : a * (a + 1) = 0).
      { replace (a * (a + 1)) with ((a * a - a * (-1) + (-1) * (-1)) - 1) by ring. rewrite Hn; ring. }
      apply Z.mul_eq_0 in Hfac as [-> | Ha1];
        [right; right; right; left; reflexivity
        | replace a with (-1) by lia; right; right; right; right; right; reflexivity].
    + assert (Hfac : (a - 1) * (a + 1) = 0).
      { replace ((a - 1) * (a + 1)) with ((a * a - a * 0 + 0 * 0) - 1) by ring. rewrite Hn; ring. }
      apply Z.mul_eq_0 in Hfac as [Ha1 | Ha1];
        [replace a with 1 by lia; left; reflexivity
        | replace a with (-1) by lia; right; left; reflexivity].
    + assert (Hfac : a * (a - 1) = 0).
      { replace (a * (a - 1)) with ((a * a - a * 1 + 1 * 1) - 1) by ring. rewrite Hn; ring. }
      apply Z.mul_eq_0 in Hfac as [-> | Ha1];
        [right; right; left; reflexivity
        | replace a with 1 by lia; right; right; right; right; left; reflexivity].
  - intros [H | [H | [H | [H | [H | H]]]]]; inversion H; subst; ring.
Qed.

(* ============================================================================
 * Section 2: Real Norm Form, Parity Shear Bijection & Coset Constant
 *            (DirichletL/EisensteinTheta.lean & N21_EisensteinLine link)
 * ============================================================================ *)

Definition eis_parity_fwd (p : Z * Z) : bool * (Z * Z) :=
  (Z.odd (snd p), (fst p - Z.div (snd p) 2, Z.div (snd p) 2)).

Definition eis_parity_inv (q : bool * (Z * Z)) : Z * Z :=
  (fst (snd q) + snd (snd q), 2 * snd (snd q) + (if fst q then 1 else 0)).

Theorem eis_parity_inv_left : forall p : Z * Z,
  eis_parity_inv (eis_parity_fwd p) = p.
Proof.
  intros [x y]; unfold eis_parity_inv, eis_parity_fwd; cbn [fst snd].
  pose proof (Z.div_mod y 2 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound y 2 ltac:(lia)) as Hbd.
  f_equal; [ring |].
  destruct (Z.odd y) eqn:Hodd.
  - apply Z.odd_spec in Hodd as [k Hk]. lia.
  - rewrite <- Z.negb_even in Hodd.
    assert (Hev : Z.even y = true) by (destruct (Z.even y); [reflexivity | discriminate]).
    apply Z.even_spec in Hev as [k Hk]. lia.
Qed.

Theorem eis_parity_inv_right : forall q : bool * (Z * Z),
  eis_parity_fwd (eis_parity_inv q) = q.
Proof.
  intros [e [u v]]; unfold eis_parity_fwd, eis_parity_inv; cbn [fst snd].
  destruct e.
  - assert (Hodd : Z.odd (2 * v + 1) = true) by (apply Z.odd_spec; exists v; ring).
    pose proof (Z.div_mod (2 * v + 1) 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (2 * v + 1) 2 ltac:(lia)) as Hbd.
    assert (Hdiv : Z.div (2 * v + 1) 2 = v) by lia.
    rewrite Hodd, Hdiv. f_equal; f_equal; lia.
  - assert (Hodd : Z.odd (2 * v + 0) = false).
    { destruct (Z.odd (2 * v + 0)) eqn:Ho; [| reflexivity].
      exfalso. apply Z.odd_spec in Ho as [k Hk]. lia. }
    pose proof (Z.div_mod (2 * v + 0) 2 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (2 * v + 0) 2 ltac:(lia)) as Hbd.
    assert (Hdiv : Z.div (2 * v + 0) 2 = v) by lia.
    rewrite Hodd, Hdiv. f_equal; f_equal; lia.
Qed.

Open Scope R_scope.

Definition eis_norm_R (x y : R) : R := x * x - x * y + y * y.

Definition eis_x_shift (a b L : R) (e : bool) : R :=
  (2 * a - b - L * (if e then 1 else 0)) / (2 * L).

Definition eis_y_shift (b L : R) (e : bool) : R :=
  (b + L * (if e then 1 else 0)) / (2 * L).

Theorem eis_norm_parity_decomp : forall (a b L : R) (e : bool) (i j : Z),
  L <> 0 ->
  eis_norm_R (a + L * (IZR i + IZR j)) (b + L * (2 * IZR j + (if e then 1 else 0))) =
  L * L * (IZR i + eis_x_shift a b L e) ^ 2 +
  (3 * L * L) * (IZR j + eis_y_shift b L e) ^ 2.
Proof.
  intros a b L e i j HL.
  unfold eis_norm_R, eis_x_shift, eis_y_shift.
  destruct e; field; exact HL.
Qed.

Definition eis_coset_const (a b L : R) : R :=
  (if Req_EM_T (eis_x_shift a b L false) 0 then
     if Req_EM_T (eis_y_shift b L false) 0 then 1 else 0
   else 0) +
  (if Req_EM_T (eis_x_shift a b L true) 0 then
     if Req_EM_T (eis_y_shift b L true) 0 then 1 else 0
   else 0).

Lemma eis_y_shift_true_bounds : forall (b L : R),
  0 < L -> 0 <= b -> b < L ->
  0 < eis_y_shift b L true /\ eis_y_shift b L true < 1.
Proof.
  intros b L HL Hb0 HbL.
  unfold eis_y_shift.
  assert (H2L : 0 < 2 * L) by lra.
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply (Rmult_lt_reg_r (2 * L) _ _ H2L).
    replace ((b + L * 1) / (2 * L) * (2 * L)) with (b + L) by (field; lra).
    lra.
Qed.

Lemma eis_y_shift_false_iff_0 : forall (b L : R),
  0 < L -> (eis_y_shift b L false = 0 <-> b = 0).
Proof.
  intros b L HL. unfold eis_y_shift.
  split; intro H.
  - apply (f_equal (fun u => u * (2 * L))) in H.
    replace ((b + L * 0) / (2 * L) * (2 * L)) with b in H by (field; lra).
    lra.
  - subst b. field; lra.
Qed.

Lemma eis_x_shift_false_b0_iff_0 : forall (a L : R),
  0 < L -> (eis_x_shift a 0 L false = 0 <-> a = 0).
Proof.
  intros a L HL. unfold eis_x_shift.
  split; intro H.
  - apply (f_equal (fun u => u * (2 * L))) in H.
    replace ((2 * a - 0 - L * 0) / (2 * L) * (2 * L)) with (2 * a) in H by (field; lra).
    lra.
  - subst a. field; lra.
Qed.

Theorem eis_coset_const_eq : forall (a b L : R),
  0 < L -> 0 <= a -> a < L -> 0 <= b -> b < L ->
  (eis_coset_const a b L = 1 <-> a = 0 /\ b = 0) /\
  (eis_coset_const a b L = 0 <-> ~ (a = 0 /\ b = 0)).
Proof.
  intros a b L HL Ha0 HaL Hb0 HbL.
  pose proof (eis_y_shift_true_bounds b L HL Hb0 HbL) as [Hy1 _].
  unfold eis_coset_const.
  assert (Htrue0 : (if Req_EM_T (eis_x_shift a b L true) 0 then
                      if Req_EM_T (eis_y_shift b L true) 0 then 1 else 0
                    else 0) = 0).
  { destruct (Req_EM_T (eis_x_shift a b L true) 0); [| reflexivity].
    destruct (Req_EM_T (eis_y_shift b L true) 0); [lra | reflexivity]. }
  rewrite Htrue0, Rplus_0_r.
  destruct (Req_EM_T (eis_x_shift a b L false) 0) as [Hx0 | Hx0];
  destruct (Req_EM_T (eis_y_shift b L false) 0) as [Hy0' | Hy0'].
  - apply (proj1 (eis_y_shift_false_iff_0 b L HL)) in Hy0'.
    subst b.
    apply (proj1 (eis_x_shift_false_b0_iff_0 a L HL)) in Hx0.
    subst a.
    split; split; intro H; try lra; try (exfalso; apply H; split; reflexivity); split; reflexivity.
  - assert (Hnb : ~ (a = 0 /\ b = 0))
      by (intros [_ ->]; apply Hy0', (proj2 (eis_y_shift_false_iff_0 0 L HL)); reflexivity).
    split; split; intro H; try lra; try (exfalso; apply Hnb; exact H); try exact Hnb; reflexivity.
  - assert (Hnab : ~ (a = 0 /\ b = 0))
      by (intros [-> ->]; apply Hx0, (proj2 (eis_x_shift_false_b0_iff_0 0 L HL)); reflexivity).
    split; split; intro H; try lra; try (exfalso; apply Hnab; exact H); try exact Hnab; reflexivity.
  - assert (Hnb : ~ (a = 0 /\ b = 0))
      by (intros [_ ->]; apply Hy0', (proj2 (eis_y_shift_false_iff_0 0 L HL)); reflexivity).
    split; split; intro H; try lra; try (exfalso; apply Hnb; exact H); try exact Hnb; reflexivity.
Qed.

(** Direct identity linking [eis_norm_R] to the upper-half-plane quadratic form at
    [z0 = -1/2 + i*sqrt(3)/2] used by [N21_EisensteinLine.eisenstein_term]. *)
Theorem eis_norm_R_eq_uhp_denom : forall m n : R,
  (m * (- (1 / 2)) + n) ^ 2 + (m * (sqrt 3 / 2)) ^ 2 = eis_norm_R n m.
Proof.
  intros m n.
  unfold eis_norm_R.
  replace ((m * (- (1 / 2)) + n) ^ 2 + (m * (sqrt 3 / 2)) ^ 2)
    with (n * n - n * m + m * m * ((1 + sqrt 3 * sqrt 3) / 4)) by field.
  rewrite sqrt_sqrt by lra.
  field.
Qed.
