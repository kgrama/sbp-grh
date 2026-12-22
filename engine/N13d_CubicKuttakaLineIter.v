(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13d_CubicKuttakaLineIter.v — Cubic Kuttaka Iteration & Padovan Convergents.

    Dynamics, invariants, and Padovan sequence correspondence for
    [N13d_CubicKuttakaLine]:
      3. Section 3 — Signed 3-tuple Aryabhata cubic Kuttaka iteration
         ([cubic_kuttaka_iter], [cubic_kuttaka_ext_iter]):
           - [cubic_kuttaka_halving]: strict exponential halving [2^k * |w_k| <= |c|]
           - [cubic_kuttaka_gcd_inv]: exact 3-tuple GCD invariance
           - [cubic_kuttaka_bezout_inv]: [(a_k, b_k, c_k) = M_k * (a, b, c)] with
             [mat3_det M_k = 1]
           - [cubic_kuttaka_mirror_crosses_n01]: [det = -1] orientation flip
             coupled with [N01_SignMirrorLine.not_sign] involution.
      4. Section 4 — Padovan recurrence ([padovan_triple], [padovan]), matrix-power
         correspondence, strict positivity, nonzero convergent residual
         [0 < Rabs (rho - padovan (S k) / padovan k)] for all [k], and
         [cubic_kuttaka_plastic_master].

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N13_SignedCFLine N13d_CubicKuttakaLineCore.

Open Scope Z_scope.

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
