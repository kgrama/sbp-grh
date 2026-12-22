(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13d_CubicKuttakaLineCore.v — Plastic Polynomial & 3x3 Companion Matrix Algebra.

    Core algebraic and analytic foundation for [N13d_CubicKuttakaLine]:
      1. Section 1 — Rational map [cubic_g x := 1 - x / (x^3 - 1)] and the
         plastic polynomial [plastic_poly x := x^3 - x - 1]:
           - [cubic_g_zero_iff]: exact equivalence [g(x) = 0 <-> x^3 - x - 1 = 0]
             for [x^3 <> 1], plus fixed-point identities [x^2 = 1 + 1/x] and
             [x = 1 + 1/(x^2 + x)] (and never vanishing by division alone).
           - [plastic_root_exists], [plastic_root_unique_ge_1]: unique real root
             [rho] in [[132/100, 133/100]] via IVT and strict monotonicity on [x >= 1].
           - [plastic_int_no_root], [plastic_root_irrational]: complete proof via
             rational-root Gauss cancellation that [rho] is irrational.
      2. Section 2 — 3x3 integer matrices ([mat3]), cubic Kuttaka companion steps
         [cubic_kuttaka_mat q1 q2] ([det = 1]), sign-mirror matrices
         [cubic_kuttaka_mirror_mat q1 q2] ([det = -1]), and [plastic_mat]
         ([[[0,1,0],[0,0,1],[1,1,0]]]) with exact eigenvector [(1, rho, rho^2)].

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Rational Map g(x) = 1 - x / (x^3 - 1) & Plastic Ratio x^3 - x - 1
 * ============================================================================ *)

Definition cubic_g (x : R) : R := 1 - x / (x * x * x - 1).

Definition plastic_poly (x : R) : R := x * x * x - x - 1.

Theorem cubic_g_eq_ratio :
  forall x : R,
    x * x * x - 1 <> 0 ->
    cubic_g x = plastic_poly x / (x * x * x - 1).
Proof.
  intros x Hne.
  unfold cubic_g, plastic_poly.
  field; exact Hne.
Qed.

Theorem cubic_g_zero_iff :
  forall x : R,
    x * x * x - 1 <> 0 ->
    (cubic_g x = 0 <-> plastic_poly x = 0).
Proof.
  intros x Hne.
  rewrite (cubic_g_eq_ratio x Hne).
  split; intro H.
  - apply (f_equal (fun u => u * (x * x * x - 1))) in H.
    replace (plastic_poly x / (x * x * x - 1) * (x * x * x - 1))
      with (plastic_poly x) in H by (field; exact Hne).
    lra.
  - rewrite H; unfold Rdiv; ring.
Qed.

Theorem cubic_g_zero_identities :
  forall x : R,
    x * x * x - 1 <> 0 ->
    cubic_g x = 0 ->
    x / (x * x * x - 1) = 1 /\
    x * x * x = x + 1 /\
    x <> 0 /\
    x * x = 1 + 1 / x /\
    (x * x + x <> 0 -> x = 1 + 1 / (x * x + x)).
Proof.
  intros x Hne Hg.
  assert (Hp : plastic_poly x = 0) by (apply (proj1 (cubic_g_zero_iff x Hne)); exact Hg).
  unfold cubic_g in Hg; unfold plastic_poly in Hp.
  assert (Hdiv : x / (x * x * x - 1) = 1) by lra.
  assert (Hcube : x * x * x = x + 1) by lra.
  assert (Hxnz : x <> 0) by (intro Heq; rewrite Heq in Hcube; lra).
  assert (Hsq : x * x = 1 + 1 / x).
  { apply (Rmult_eq_reg_r x); [| exact Hxnz].
    replace ((1 + 1 / x) * x) with (x + 1) by (field; exact Hxnz).
    exact Hcube. }
  split; [exact Hdiv |].
  split; [exact Hcube |].
  split; [exact Hxnz |].
  split; [exact Hsq |].
  intro Hq.
  apply (Rmult_eq_reg_r (x * x + x)); [| exact Hq].
  replace ((1 + 1 / (x * x + x)) * (x * x + x))
    with (x * x + x + 1) by (field; exact Hq).
  nra.
Qed.

Theorem plastic_poly_strict_mono_ge_1 :
  forall x y : R,
    1 <= x ->
    x < y ->
    plastic_poly x < plastic_poly y.
Proof.
  intros x y Hx Hxy.
  unfold plastic_poly.
  assert (Hfact : y * y * y - y - 1 - (x * x * x - x - 1) =
                  (y - x) * (y * y + x * y + x * x - 1)) by ring.
  assert (Hpos1 : 0 < y - x) by lra.
  assert (Hpos2 : 0 < y * y + x * y + x * x - 1) by nra.
  nra.
Qed.

Lemma plastic_poly_continuous : continuity plastic_poly.
Proof.
  intro x.
  unfold plastic_poly.
  assert (Hid : continuity_pt (fun u : R => u) x).
  { intros eps Heps; exists eps; split; [exact Heps |].
    intros y [_ Hy]; exact Hy. }
  apply continuity_pt_minus.
  - apply continuity_pt_minus.
    + apply continuity_pt_mult; [apply continuity_pt_mult; exact Hid | exact Hid].
    + exact Hid.
  - apply continuity_pt_const; unfold constant; reflexivity.
Qed.

Theorem plastic_root_exists :
  exists rho : R,
    132 / 100 <= rho <= 133 / 100 /\
    plastic_poly rho = 0 /\
    cubic_g rho = 0.
Proof.
  assert (Hlt : (132 / 100 < 133 / 100)%R) by lra.
  assert (Hf_lo : plastic_poly (132 / 100) < 0) by (unfold plastic_poly; lra).
  assert (Hf_hi : 0 < plastic_poly (133 / 100)) by (unfold plastic_poly; lra).
  destruct (IVT plastic_poly (132 / 100) (133 / 100)
                plastic_poly_continuous Hlt Hf_lo Hf_hi) as [rho [[Hlo Hhi] Hroot]].
  exists rho.
  assert (Hden : rho * rho * rho - 1 <> 0) by nra.
  split; [lra |].
  split; [exact Hroot |].
  exact (proj2 (cubic_g_zero_iff rho Hden) Hroot).
Qed.

Theorem plastic_root_unique_ge_1 :
  forall x y : R,
    1 <= x ->
    1 <= y ->
    plastic_poly x = 0 ->
    plastic_poly y = 0 ->
    x = y.
Proof.
  intros x y Hx Hy Hpx Hpy.
  destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
  - pose proof (plastic_poly_strict_mono_ge_1 x y Hx Hlt) as Hm; lra.
  - exact Heq.
  - pose proof (plastic_poly_strict_mono_ge_1 y x Hy Hgt) as Hm; lra.
Qed.

Theorem plastic_int_no_root :
  forall z : Z, (z * z * z - z - 1 <> 0)%Z.
Proof.
  intro z.
  assert (Hz : (z <= -1 \/ z = 0 \/ z = 1 \/ 2 <= z)%Z) by lia.
  destruct Hz as [Hm | [Hz0 | [Hz1 | Hp]]].
  - assert ((z * z >= 1)%Z) by nia.
    nia.
  - subst z; lia.
  - subst z; lia.
  - assert ((z * z >= 4)%Z) by nia.
    nia.
Qed.

Theorem plastic_root_irrational :
  forall rho : R,
    plastic_poly rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      rho <> IZR p / INR q.
Proof.
  intros rho Hroot p q Hq Heq.
  rewrite Heq in Hroot.
  unfold plastic_poly in Hroot.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  apply (f_equal (fun u => u * (INR q * INR q * INR q))) in Hroot.
  replace ((IZR p / INR q * (IZR p / INR q) * (IZR p / INR q) - IZR p / INR q - 1) *
           (INR q * INR q * INR q))
    with (IZR p * IZR p * IZR p - IZR p * (INR q * INR q) - INR q * INR q * INR q)
    in Hroot by (field; lra).
  rewrite Rmult_0_l in Hroot.
  rewrite INR_IZR_INZ in Hroot.
  set (qz := Z.of_nat q) in *.
  assert (Hqz : (1 <= qz)%Z) by (unfold qz; lia).
  rewrite <- !mult_IZR, <- !minus_IZR in Hroot.
  change 0 with (IZR 0) in Hroot.
  apply eq_IZR in Hroot.
  set (g := Z.gcd p qz).
  assert (Hg_pos : (0 < g)%Z).
  { unfold g. pose proof (Z.gcd_nonneg p qz) as Hnn.
    assert (Hnz : Z.gcd p qz <> 0%Z).
    { intro Hz; apply Z.gcd_eq_0_r in Hz; lia. }
    lia. }
  destruct (Z.gcd_divide_l p qz) as [p' Hp'].
  destruct (Z.gcd_divide_r p qz) as [q' Hq'].
  fold g in Hp', Hq'.
  assert (Hq'_pos : (0 < q')%Z) by nia.
  assert (Hcop : Z.gcd p' q' = 1%Z).
  { assert (Hmul : (Z.gcd p' q' * g = g * 1)%Z).
    { rewrite <- Z.gcd_mul_mono_r_nonneg by lia.
      rewrite <- Hp', <- Hq'. unfold g; lia. }
    nia. }
  assert (Hz' : (g * g * g * (p' * p' * p' - p' * (q' * q') - q' * q' * q') = 0)%Z).
  { rewrite Hp', Hq' in Hroot. nia. }
  assert (Hg3 : (0 < g * g * g)%Z) by nia.
  assert (Hred : (p' * p' * p' - p' * (q' * q') - q' * q' * q' = 0)%Z) by nia.
  assert (Hdiv3 : Z.divide q' (p' * (p' * p'))).
  { exists (p' * q' + q' * q')%Z. nia. }
  assert (Hcop' : Z.gcd q' p' = 1%Z) by (rewrite Z.gcd_comm; exact Hcop).
  assert (Hdiv2 : Z.divide q' (p' * p')).
  { apply Z.gauss with (m := p'); [exact Hdiv3 | exact Hcop']. }
  assert (Hdiv1 : Z.divide q' p').
  { apply Z.gauss with (m := p'); [exact Hdiv2 | exact Hcop']. }
  assert (Hdiv_gcd : Z.divide q' 1%Z).
  { rewrite <- Hcop'. apply Z.gcd_greatest; [apply Z.divide_refl | exact Hdiv1]. }
  assert (Hq1 : (q' = 1)%Z) by (apply Z.divide_1_r_nonneg; [lia | exact Hdiv_gcd]).
  rewrite Hq1 in Hred.
  replace (p' * p' * p' - p' * (1 * 1) - 1 * 1 * 1)%Z
    with (p' * p' * p' - p' - 1)%Z in Hred by ring.
  exact (plastic_int_no_root p' Hred).
Qed.

Corollary plastic_root_residual_pos :
  forall rho : R,
    plastic_poly rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      0 < Rabs (rho - IZR p / INR q).
Proof.
  intros rho Hroot p q Hq.
  apply Rabs_pos_lt.
  intro Hdiff.
  apply (plastic_root_irrational rho Hroot p q Hq).
  lra.
Qed.

(* ============================================================================
 * Section 2: 3x3 Integer Matrices (mat3), Cubic Kuttaka, and Plastic Companion
 * ============================================================================ *)

Open Scope Z_scope.

Record mat3 : Type := mk_mat3 {
  a11 : Z; a12 : Z; a13 : Z;
  a21 : Z; a22 : Z; a23 : Z;
  a31 : Z; a32 : Z; a33 : Z
}.

Definition mat3_id : mat3 := mk_mat3 1 0 0 0 1 0 0 0 1.

Definition mat3_mul (A B : mat3) : mat3 :=
  mk_mat3
    (a11 A * a11 B + a12 A * a21 B + a13 A * a31 B)
    (a11 A * a12 B + a12 A * a22 B + a13 A * a32 B)
    (a11 A * a13 B + a12 A * a23 B + a13 A * a33 B)
    (a21 A * a11 B + a22 A * a21 B + a23 A * a31 B)
    (a21 A * a12 B + a22 A * a22 B + a23 A * a32 B)
    (a21 A * a13 B + a22 A * a23 B + a23 A * a33 B)
    (a31 A * a11 B + a32 A * a21 B + a33 A * a31 B)
    (a31 A * a12 B + a32 A * a22 B + a33 A * a32 B)
    (a31 A * a13 B + a32 A * a23 B + a33 A * a33 B).

Fixpoint mat3_pow (M : mat3) (k : nat) : mat3 :=
  match k with
  | O => mat3_id
  | S k' => mat3_mul M (mat3_pow M k')
  end.

Definition mat3_det (M : mat3) : Z :=
  a11 M * (a22 M * a33 M - a23 M * a32 M)
  - a12 M * (a21 M * a33 M - a23 M * a31 M)
  + a13 M * (a21 M * a32 M - a22 M * a31 M).

Definition mat3_trace (M : mat3) : Z := a11 M + a22 M + a33 M.

Definition mat3_vec_mul (M : mat3) (v : Z * Z * Z) : Z * Z * Z :=
  let '(x, y, z) := v in
  (a11 M * x + a12 M * y + a13 M * z,
   a21 M * x + a22 M * y + a23 M * z,
   a31 M * x + a32 M * y + a33 M * z).

Definition mat3_euler_poly (M : mat3) (z : Z) : Z :=
  mat3_det (mk_mat3
    (1 - z * a11 M) (- z * a12 M) (- z * a13 M)
    (- z * a21 M) (1 - z * a22 M) (- z * a23 M)
    (- z * a31 M) (- z * a32 M) (1 - z * a33 M)).

Theorem mat3_det_id : mat3_det mat3_id = 1.
Proof.
  reflexivity.
Qed.

Theorem mat3_det_mul : forall A B : mat3,
  mat3_det (mat3_mul A B) = mat3_det A * mat3_det B.
Proof.
  intros [x11 x12 x13 x21 x22 x23 x31 x32 x33]
         [y11 y12 y13 y21 y22 y23 y31 y32 y33].
  unfold mat3_det, mat3_mul; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
  ring.
Qed.

Theorem mat3_det_pow : forall (M : mat3) (k : nat),
  mat3_det (mat3_pow M k) = (mat3_det M) ^ Z.of_nat k.
Proof.
  intros M k; induction k as [| k' IH].
  - cbn [mat3_pow Z.of_nat]; rewrite mat3_det_id, Z.pow_0_r; reflexivity.
  - cbn [mat3_pow].
    replace (Z.of_nat (S k')) with (1 + Z.of_nat k') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r, mat3_det_mul, IH by lia.
    reflexivity.
Qed.

Theorem mat3_vec_mul_id : forall v : Z * Z * Z,
  mat3_vec_mul mat3_id v = v.
Proof.
  intros [[x y] z]; unfold mat3_vec_mul, mat3_id; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
  f_equal; [f_equal |]; ring.
Qed.

Theorem mat3_vec_mul_assoc : forall (A B : mat3) (v : Z * Z * Z),
  mat3_vec_mul (mat3_mul A B) v = mat3_vec_mul A (mat3_vec_mul B v).
Proof.
  intros [x11 x12 x13 x21 x22 x23 x31 x32 x33]
         [y11 y12 y13 y21 y22 y23 y31 y32 y33]
         [[v1 v2] v3].
  unfold mat3_vec_mul, mat3_mul; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
  f_equal; [f_equal |]; ring.
Qed.

(** Every unimodular cubic Kuttaka step matrix has determinant [+1]. *)
Definition cubic_kuttaka_mat (q1 q2 : Z) : mat3 :=
  mk_mat3 0 1 0
          0 0 1
          1 (- q2) (- q1).

Theorem cubic_kuttaka_mat_det : forall q1 q2,
  mat3_det (cubic_kuttaka_mat q1 q2) = 1.
Proof.
  intros q1 q2; unfold mat3_det, cubic_kuttaka_mat; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33]; ring.
Qed.

Theorem cubic_kuttaka_mat_euler_poly : forall q1 q2 z,
  mat3_euler_poly (cubic_kuttaka_mat q1 q2) z = 1 + q1 * z + q2 * z * z - z * z * z.
Proof.
  intros q1 q2 z; unfold mat3_euler_poly, mat3_det, cubic_kuttaka_mat;
    cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33]; ring.
Qed.

(** Sign-mirror variant crossing the virtual orientation mirror (`det = -1`). *)
Definition cubic_kuttaka_mirror_mat (q1 q2 : Z) : mat3 :=
  mk_mat3 0 1 0
          0 0 1
          (-1) q2 q1.

Theorem cubic_kuttaka_mirror_mat_det : forall q1 q2,
  mat3_det (cubic_kuttaka_mirror_mat q1 q2) = -1.
Proof.
  intros q1 q2; unfold mat3_det, cubic_kuttaka_mirror_mat; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33]; ring.
Qed.

(** Companion matrix of the plastic ratio [x^3 - x - 1 = 0]: [[0,1,0],[0,0,1],[1,1,0]]. *)
Definition plastic_mat : mat3 := cubic_kuttaka_mat 0 (-1).

Theorem plastic_mat_det : mat3_det plastic_mat = 1.
Proof.
  unfold plastic_mat; apply cubic_kuttaka_mat_det.
Qed.

Theorem plastic_mat_pow_det : forall k : nat,
  mat3_det (mat3_pow plastic_mat k) = 1.
Proof.
  intro k; rewrite mat3_det_pow, plastic_mat_det, Z.pow_1_l; [reflexivity | lia].
Qed.

Theorem plastic_mat_euler_poly : forall z : Z,
  mat3_euler_poly plastic_mat z = 1 - z * z - z * z * z.
Proof.
  intro z; unfold plastic_mat; rewrite cubic_kuttaka_mat_euler_poly; ring.
Qed.

Definition mat3_R_vec_mul (M : mat3) (v : R * R * R) : R * R * R :=
  let '(x, y, z) := v in
  ((IZR (a11 M) * x + IZR (a12 M) * y + IZR (a13 M) * z)%R,
   (IZR (a21 M) * x + IZR (a22 M) * y + IZR (a23 M) * z)%R,
   (IZR (a31 M) * x + IZR (a32 M) * y + IZR (a33 M) * z)%R).

Lemma mat3_R_vec_mul_assoc : forall (A B : mat3) (v : R * R * R),
  mat3_R_vec_mul (mat3_mul A B) v = mat3_R_vec_mul A (mat3_R_vec_mul B v).
Proof.
  intros [x11 x12 x13 x21 x22 x23 x31 x32 x33]
         [y11 y12 y13 y21 y22 y23 y31 y32 y33]
         [[v1 v2] v3].
  unfold mat3_R_vec_mul, mat3_mul; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
  rewrite !plus_IZR, !mult_IZR.
  f_equal; [f_equal |]; ring.
Qed.

Theorem plastic_mat_real_eigen :
  forall rho : R,
    plastic_poly rho = 0%R ->
    forall k : nat,
      mat3_R_vec_mul (mat3_pow plastic_mat k) (1%R, rho, (rho * rho)%R) =
      (pow rho k, pow rho (S k), pow rho (S (S k))).
Proof.
  intros rho Hroot k.
  unfold plastic_poly in Hroot.
  assert (Hcube : (rho * rho * rho = rho + 1)%R) by lra.
  induction k as [| k' IH].
  - cbn [mat3_pow pow].
    unfold mat3_R_vec_mul, mat3_id; cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
    change (IZR 0) with 0%R; change (IZR 1) with 1%R.
    f_equal; [f_equal |]; ring.
  - cbn [mat3_pow].
    rewrite mat3_R_vec_mul_assoc, IH.
    unfold mat3_R_vec_mul, plastic_mat, cubic_kuttaka_mat;
      cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
    cbn [Z.opp IZR].
    f_equal; [f_equal |].
    + ring.
    + ring.
    + change (pow rho (S (S (S k')))) with (rho * (rho * (rho * pow rho k')))%R.
      replace (rho * (rho * (rho * pow rho k')))%R
        with ((rho * rho * rho) * pow rho k')%R by ring.
      rewrite Hcube.
      change (pow rho (S k')) with (rho * pow rho k')%R.
      ring.
Qed.
