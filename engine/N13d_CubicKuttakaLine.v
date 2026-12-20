(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13d_CubicKuttakaLine.v — Cubic Kuttaka (Signed 3-Tuple Jacobi-Perron,
    SL_3(Z) Companion Matrices, and the Plastic Ratio x^3 - x - 1 = 0)
    (N13d pure 1D/3x3 number-line axis).

    Built strictly on [Stdlib] + [N01_SignMirrorLine] + [N13_SignedCFLine]
    (ZERO [P*] imports, ZERO [Admitted], ZERO custom [Axiom], ZERO [Parameter],
    ZERO [vm_compute]):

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
      3. Section 3 — Signed 3-tuple Aryabhata cubic Kuttaka iteration
         ([cubic_kuttaka_iter], [cubic_kuttaka_ext_iter]):
           - [cubic_kuttaka_halving]: strict exponential halving [2^k * |w_k| <= |c|]
           - [cubic_kuttaka_gcd_inv]: exact 3-tuple GCD invariance
           - [cubic_kuttaka_bezout_inv]: [(a_k, b_k, c_k) = M_k * (a, b, c)] with
             [mat3_det M_k = 1]
           - [cubic_kuttaka_mirror_crosses_n01]: [det = -1] orientation flip
             coupled with [N01_SignMirrorLine.not_sign] involution.
      4. Section 4 — Padovan recurrence ([padovan_triple], [padovan]), matrix-power
         correspondence, strict positivity, and nonzero convergent residual
         [0 < Rabs (rho - padovan (S k) / padovan k)] for all [k].

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N13_SignedCFLine.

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

(* ============================================================================
 * Section 3: Signed 3-Tuple Aryabhata Cubic Kuttaka Iteration
 * ============================================================================ *)

Definition cubic_kuttaka_q2 (a b : Z) : Z :=
  if Z.eqb b 0 then 0 else sdiv_z a b.

Definition cubic_kuttaka_step (t : Z * Z * Z) : Z * Z * Z :=
  let '(a, b, c) := t in
  if Z.eqb c 0 then (a, b, 0)
  else
    let q2 := cubic_kuttaka_q2 a b in
    let r2 := a - q2 * b in
    (b, c, srem_z r2 c).

Fixpoint cubic_kuttaka_iter (k : nat) (a b c : Z) : Z * Z * Z :=
  match k with
  | O => (a, b, c)
  | S k' => cubic_kuttaka_step (cubic_kuttaka_iter k' a b c)
  end.

Record cubic_kuttaka_ext : Type := mk_cubic_kuttaka_ext {
  ke3_a : Z;
  ke3_b : Z;
  ke3_c : Z;
  ke3_M : mat3;
  ke3_steps : nat
}.

Definition cubic_kuttaka_ext_step (st : cubic_kuttaka_ext) : cubic_kuttaka_ext :=
  let a := ke3_a st in
  let b := ke3_b st in
  let c := ke3_c st in
  if Z.eqb c 0 then st
  else
    let q2 := cubic_kuttaka_q2 a b in
    let r2 := a - q2 * b in
    let q1 := sdiv_z r2 c in
    mk_cubic_kuttaka_ext b c (srem_z r2 c)
      (mat3_mul (cubic_kuttaka_mat q1 q2) (ke3_M st))
      (S (ke3_steps st)).

Fixpoint cubic_kuttaka_ext_iter (k : nat) (a b c : Z) : cubic_kuttaka_ext :=
  match k with
  | O => mk_cubic_kuttaka_ext a b c mat3_id O
  | S k' => cubic_kuttaka_ext_step (cubic_kuttaka_ext_iter k' a b c)
  end.

(** Strict exponential halving of the trailing coordinate at every step. *)
Theorem cubic_kuttaka_halving : forall k a b c,
  2 ^ Z.of_nat k * Z.abs (snd (cubic_kuttaka_iter k a b c)) <= Z.abs c.
Proof.
  induction k as [| k' IH]; intros a b c.
  - cbn [cubic_kuttaka_iter snd Z.of_nat]; rewrite Z.pow_0_r; lia.
  - cbn [cubic_kuttaka_iter]. pose proof (IH a b c) as Hprev.
    destruct (cubic_kuttaka_iter k' a b c) as [[u v] w]; cbn [snd] in *.
    unfold cubic_kuttaka_step.
    replace (Z.of_nat (S k')) with (1 + Z.of_nat k') by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    destruct (Z.eqb_spec w 0) as [-> | Hnz]; cbn [snd].
    + rewrite Z.mul_0_r; apply Z.abs_nonneg.
    + set (r2 := u - cubic_kuttaka_q2 u v * v).
      pose proof (srem_z_abs_half r2 w Hnz) as Hhalf.
      pose proof (Z.pow_nonneg 2 (Z.of_nat k') ltac:(lia)) as Hpow.
      replace (2 * 2 ^ Z.of_nat k' * Z.abs (srem_z r2 w))
        with (2 ^ Z.of_nat k' * (2 * Z.abs (srem_z r2 w))) by ring.
      eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [exact Hpow | exact Hhalf] | exact Hprev].
Qed.

Lemma Zgcd3_step : forall a b c q1 q2,
  Z.gcd b (Z.gcd c (a - q2 * b - q1 * c)) = Z.gcd a (Z.gcd b c).
Proof.
  intros a b c q1 q2.
  set (lhs := Z.gcd b (Z.gcd c (a - q2 * b - q1 * c))).
  set (rhs := Z.gcd a (Z.gcd b c)).
  assert (Hlr : Z.divide lhs rhs).
  { unfold rhs; apply Z.gcd_greatest.
    - unfold lhs.
      assert (Hb : Z.divide lhs b) by apply Z.gcd_divide_l.
      assert (Hc : Z.divide lhs c).
      { eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_l]. }
      assert (Hr : Z.divide lhs (a - q2 * b - q1 * c)).
      { eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_r]. }
      destruct Hb as [xb Hxb], Hc as [xc Hxc], Hr as [xr Hxr].
      exists (xr + q2 * xb + q1 * xc). nia.
    - apply Z.gcd_greatest.
      + unfold lhs; apply Z.gcd_divide_l.
      + unfold lhs; eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_l]. }
  assert (Hrl : Z.divide rhs lhs).
  { unfold lhs; apply Z.gcd_greatest.
    - unfold rhs; eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_l].
    - apply Z.gcd_greatest.
      + unfold rhs; eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_r].
      + assert (Ha : Z.divide rhs a) by (unfold rhs; apply Z.gcd_divide_l).
        assert (Hb : Z.divide rhs b)
          by (unfold rhs; eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_l]).
        assert (Hc : Z.divide rhs c)
          by (unfold rhs; eapply Z.divide_trans; [apply Z.gcd_divide_r | apply Z.gcd_divide_r]).
        apply Z.divide_sub_r; [apply Z.divide_sub_r; [exact Ha | apply Z.divide_mul_r; exact Hb]
                              | apply Z.divide_mul_r; exact Hc]. }
  apply Z.divide_antisym_nonneg;
    [unfold lhs; apply Z.gcd_nonneg | unfold rhs; apply Z.gcd_nonneg | exact Hlr | exact Hrl].
Qed.

(** Exact 3-tuple GCD invariance at every step [k]. *)
Theorem cubic_kuttaka_gcd_inv : forall k a b c,
  let '(u, v, w) := cubic_kuttaka_iter k a b c in
  Z.gcd u (Z.gcd v w) = Z.gcd a (Z.gcd b c).
Proof.
  induction k as [| k' IH]; intros a b c.
  - reflexivity.
  - cbn [cubic_kuttaka_iter]. pose proof (IH a b c) as Hprev.
    destruct (cubic_kuttaka_iter k' a b c) as [[u v] w].
    unfold cubic_kuttaka_step.
    destruct (Z.eqb_spec w 0) as [-> | Hnz].
    + exact Hprev.
    + unfold srem_z; rewrite Zgcd3_step; exact Hprev.
Qed.

(** Exact 3x3 Bezout & SL_3(Z) invariant for the extended cubic Kuttaka chain. *)
Theorem cubic_kuttaka_bezout_inv : forall k a b c,
  let st := cubic_kuttaka_ext_iter k a b c in
  (ke3_a st, ke3_b st, ke3_c st) = mat3_vec_mul (ke3_M st) (a, b, c) /\
  mat3_det (ke3_M st) = 1.
Proof.
  induction k as [| k' IH]; intros a b c.
  - cbn [cubic_kuttaka_ext_iter ke3_a ke3_b ke3_c ke3_M].
    rewrite mat3_vec_mul_id, mat3_det_id; split; reflexivity.
  - cbn [cubic_kuttaka_ext_iter].
    destruct (IH a b c) as [Hvec Hdet].
    destruct (cubic_kuttaka_ext_iter k' a b c) as [u v w M fl];
      cbn [ke3_a ke3_b ke3_c ke3_M] in *.
    unfold cubic_kuttaka_ext_step; cbn [ke3_a ke3_b ke3_c ke3_M].
    destruct (Z.eqb_spec w 0) as [-> | Hnz]; cbn [ke3_a ke3_b ke3_c ke3_M].
    + exact (conj Hvec Hdet).
    + split.
      * rewrite mat3_vec_mul_assoc, <- Hvec.
        unfold mat3_vec_mul, cubic_kuttaka_mat, srem_z;
          cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
        f_equal; [f_equal |]; ring.
      * rewrite mat3_det_mul, cubic_kuttaka_mat_det, Hdet; ring.
Qed.

Theorem cubic_kuttaka_mirror_crosses_n01 :
  forall (W q1 q2 : Z) (M : mat3) (c : Z),
    1 <= W ->
    mat3_det (mat3_mul (cubic_kuttaka_mirror_mat q1 q2) M) = - mat3_det M /\
    not_sign W (not_sign W c) = c.
Proof.
  intros W q1 q2 M c HW.
  split.
  - rewrite mat3_det_mul, cubic_kuttaka_mirror_mat_det; ring.
  - exact (proj1 (sbp_not_klein_four_group W c HW)).
Qed.

(* ============================================================================
 * Section 4: Padovan Recurrence, Positivity & Nonzero Convergent Residuals
 * ============================================================================ *)

Fixpoint padovan_triple (k : nat) : Z * Z * Z :=
  match k with
  | O => (1, 1, 1)
  | S k' =>
      let '(x, y, z) := padovan_triple k' in
      (y, z, x + y)
  end.

Definition padovan (k : nat) : Z := fst (fst (padovan_triple k)).

Theorem padovan_triple_eq_plastic_mat : forall k : nat,
  padovan_triple k = mat3_vec_mul (mat3_pow plastic_mat k) (1, 1, 1).
Proof.
  induction k as [| k' IH].
  - cbn [padovan_triple mat3_pow].
    rewrite mat3_vec_mul_id; reflexivity.
  - cbn [padovan_triple mat3_pow].
    rewrite mat3_vec_mul_assoc, <- IH.
    destruct (padovan_triple k') as [[x y] z].
    unfold mat3_vec_mul, plastic_mat, cubic_kuttaka_mat;
      cbn [a11 a12 a13 a21 a22 a23 a31 a32 a33].
    f_equal; [f_equal |]; ring.
Qed.

Theorem padovan_triple_components : forall k : nat,
  padovan_triple k = (padovan k, padovan (S k), padovan (S (S k))).
Proof.
  intro k; unfold padovan.
  remember (padovan_triple k) as t eqn:Ht.
  destruct t as [[x y] z].
  assert (H1 : padovan_triple (S k) = (y, z, x + y))
    by (cbn [padovan_triple]; rewrite <- Ht; reflexivity).
  assert (H2 : padovan_triple (S (S k)) = (z, x + y, y + z))
    by (cbn [padovan_triple]; rewrite <- Ht; reflexivity).
  rewrite H1, H2; reflexivity.
Qed.

Theorem padovan_recurrence : forall k : nat,
  padovan (S (S (S k))) = padovan (S k) + padovan k.
Proof.
  intro k.
  unfold padovan.
  destruct (padovan_triple k) as [[x y] z] eqn:Hk.
  cbn [padovan_triple fst]; rewrite Hk; cbn [fst]; ring.
Qed.

Lemma padovan_triple_pos : forall k : nat,
  let '(x, y, z) := padovan_triple k in
  1 <= x /\ 1 <= y /\ 1 <= z.
Proof.
  induction k as [| k' IH].
  - cbn [padovan_triple]; lia.
  - cbn [padovan_triple].
    destruct (padovan_triple k') as [[x y] z]; lia.
Qed.

Theorem padovan_pos : forall k : nat, 1 <= padovan k.
Proof.
  intro k; unfold padovan.
  pose proof (padovan_triple_pos k) as Hp.
  destruct (padovan_triple k) as [[x y] z]; cbn [fst]; lia.
Qed.

Corollary padovan_ratio_never_hits_plastic :
  forall (rho : R) (k : nat),
    plastic_poly rho = 0%R ->
    (0 < Rabs (rho - IZR (padovan (S k)) / IZR (padovan k)))%R.
Proof.
  intros rho k Hroot.
  pose proof (padovan_pos k) as Hpk.
  set (qn := Z.to_nat (padovan k)).
  assert (Hqn1 : (1 <= qn)%nat) by (unfold qn; lia).
  assert (Hqeq : IZR (padovan k) = INR qn).
  { rewrite INR_IZR_INZ. unfold qn. rewrite Z2Nat.id; [reflexivity | lia]. }
  rewrite Hqeq.
  exact (plastic_root_residual_pos rho Hroot (padovan (S k)) qn Hqn1).
Qed.

Theorem cubic_kuttaka_plastic_master :
  exists rho : R,
    (132 / 100 <= rho <= 133 / 100)%R /\
    cubic_g rho = 0%R /\
    plastic_poly rho = 0%R /\
    (forall rho' : R, (1 <= rho')%R -> plastic_poly rho' = 0%R -> rho' = rho) /\
    (forall (p : Z) (q : nat), (1 <= q)%nat -> rho <> (IZR p / INR q)%R) /\
    (forall k : nat,
      (0 < Rabs (rho - IZR (padovan (S k)) / IZR (padovan k)))%R /\
      mat3_det (mat3_pow plastic_mat k) = 1 /\
      mat3_R_vec_mul (mat3_pow plastic_mat k) (1%R, rho, (rho * rho)%R) =
        (pow rho k, pow rho (S k), pow rho (S (S k)))).
Proof.
  destruct plastic_root_exists as [rho [Hband [Hroot Hg]]].
  exists rho.
  split; [exact Hband |].
  split; [exact Hg |].
  split; [exact Hroot |].
  split; [intros rho' Hge Hrp; exact (plastic_root_unique_ge_1 rho' rho Hge ltac:(lra) Hrp Hroot) |].
  split; [exact (plastic_root_irrational rho Hroot) |].
  intro k; split; [exact (padovan_ratio_never_hits_plastic rho k Hroot) |].
  split; [exact (plastic_mat_pow_det k) | exact (plastic_mat_real_eigen rho Hroot k)].
Qed.
