(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03d_PrimeKuttakaCF.v — Prime Number Line Fed Through Signed *Kuttaka* & CF
 *
 *  Connects [P02b_PrimePositionCylinder] ([primes_up_to], [first_n_primes])
 *  directly to [N13_SignedCFLine] (signed *kuttaka* CF & mirror-crossing
 *  matrices) and [P01b_ShearKuttakaLAR] (nD LAR shear reduction), with zero
 *  higher-P imports, zero [vm_compute], zero [Admitted], zero custom [Axiom]:
 *    1. Distinct-prime coprimality [distinct_primes_gcd_1]: any two distinct
 *       primes [p <> q] have [Z.gcd (Z.of_nat p) (Z.of_nat q) = 1].
 *    2. [prime_pair_kuttaka_cf]: feeding any two distinct primes [p, q] from
 *       [primes_up_to M] through [kuttaka_iter k] preserves [gcd = 1] at every
 *       step, halves exponentially [2^k * |r_k| <= q], and yields an exact
 *       unimodular Bezout CF matrix [M_k] with [det M_k = (-1)^flips].
 *    3. [prime_line_kuttaka_prod]: chaining [kuttaka_mat (Z.of_nat p)] across
 *       any prime list [ps] (e.g. [primes_up_to M] or [first_n_primes n]) gives
 *       a unimodular matrix with exact determinant [(-1) ^ length ps]
 *       ([prime_line_kuttaka_det]) and Euler polynomial
 *       [1 - tr(M_ps)*z + (-1)^(length ps)*z^2] ([prime_line_kuttaka_euler_poly]).
 *    4. [prime_vec_kuttaka_lar]: feeding [map Z.of_nat (primes_up_to M)] into
 *       [P01b_ShearKuttakaLAR.axis_kuttaka_lar i j] halves coordinate [j] and
 *       preserves exact coprimality [gcd = 1].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N13_SignedCFLine P00S_ProjCylinder P01b_ShearKuttakaLAR
                        P02b_PrimePositionCylinder.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. DISTINCT-PRIME COPRIMALITY & PAIRWISE KUTTAKA CF                       *)
(** ========================================================================= *)

Lemma distinct_primes_gcd_1 : forall p q : nat,
  Z.prime (Z.of_nat p) -> Z.prime (Z.of_nat q) -> p <> q ->
  Z.gcd (Z.of_nat p) (Z.of_nat q) = 1.
Proof.
  intros p q Hp Hq Hne.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  pose proof (Z.prime_ge_2 _ Hq) as Hq2.
  set (g := Z.gcd (Z.of_nat p) (Z.of_nat q)).
  assert (Hg0 : 0 <= g) by apply Z.gcd_nonneg.
  assert (Hgp : (g | Z.of_nat p)) by apply Z.gcd_divide_l.
  assert (Hgq : (g | Z.of_nat q)) by apply Z.gcd_divide_r.
  assert (Hg_pos : 0 < g).
  { destruct (Z.eq_dec g 0) as [H0 | Hnz]; [| lia].
    rewrite H0 in Hgp. destruct Hgp as [k Hk]. rewrite Z.mul_0_r in Hk. lia. }
  assert (Hg_le_p : g <= Z.of_nat p) by (apply Z.divide_pos_le; [lia | exact Hgp]).
  assert (Hg_le_q : g <= Z.of_nat q) by (apply Z.divide_pos_le; [lia | exact Hgq]).
  destruct (Z.eq_dec g 1) as [Heq | Hne1]; [exact Heq |].
  destruct (Z.eq_dec g (Z.of_nat p)) as [Heqp | Hnep].
  - rewrite Heqp in Hgq.
    destruct (Z.eq_dec (Z.of_nat p) (Z.of_nat q)) as [Hpq | Hnpq]; [lia |].
    destruct Hq as [_ Hqprim].
    exfalso. apply (Hqprim (Z.of_nat p) ltac:(lia)). exact Hgq.
  - destruct Hp as [_ Hpprim].
    exfalso. apply (Hpprim g ltac:(lia)). exact Hgp.
Qed.

Theorem prime_pair_kuttaka_cf : forall k p q : nat,
  Z.prime (Z.of_nat p) -> Z.prime (Z.of_nat q) -> p <> q ->
  let st := kuttaka_ext_iter k (Z.of_nat p) (Z.of_nat q) in
  Z.gcd (fst (kuttaka_iter k (Z.of_nat p) (Z.of_nat q)))
        (snd (kuttaka_iter k (Z.of_nat p) (Z.of_nat q))) = 1 /\
  2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k (Z.of_nat p) (Z.of_nat q))) <= Z.of_nat q /\
  ke_a st = m11 (ke_M st) * Z.of_nat p + m12 (ke_M st) * Z.of_nat q /\
  ke_b st = m21 (ke_M st) * Z.of_nat p + m22 (ke_M st) * Z.of_nat q /\
  mat2_det (ke_M st) = (- 1) ^ Z.of_nat (ke_flips st).
Proof.
  intros k p q Hp Hq Hne st.
  pose proof (distinct_primes_gcd_1 p q Hp Hq Hne) as Hgcd.
  pose proof (kuttaka_gcd_inv k (Z.of_nat p) (Z.of_nat q)) as Hinv.
  pose proof (kuttaka_halving k (Z.of_nat p) (Z.of_nat q)) as Hhalf.
  pose proof (kuttaka_bezout_mirror_inv k (Z.of_nat p) (Z.of_nat q)) as [Ha [Hb Hdet]].
  rewrite (Z.abs_eq (Z.of_nat q)) in Hhalf by lia.
  rewrite Hgcd in Hinv.
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 2. PRIME-LINE CHAINED KUTTAKA CF MATRIX & EULER POLYNOMIAL                *)
(** ========================================================================= *)

Definition prime_line_kuttaka_prod (ps : list nat) : mat2 :=
  fold_left (fun M p => mat2_mul M (kuttaka_mat (Z.of_nat p))) ps mat2_id.

Lemma prime_line_kuttaka_det_aux : forall ps M,
  mat2_det (fold_left (fun A p => mat2_mul A (kuttaka_mat (Z.of_nat p))) ps M) =
  mat2_det M * (- 1) ^ Z.of_nat (length ps).
Proof.
  induction ps as [| p rest IH]; intros M; cbn [fold_left length].
  - rewrite Z.pow_0_r; ring.
  - rewrite IH, mat2_det_mul, kuttaka_mat_det.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.

Theorem prime_line_kuttaka_det : forall ps,
  mat2_det (prime_line_kuttaka_prod ps) = (- 1) ^ Z.of_nat (length ps).
Proof.
  intros ps. unfold prime_line_kuttaka_prod.
  rewrite prime_line_kuttaka_det_aux.
  unfold mat2_id, mat2_det; cbn [m11 m12 m21 m22]. ring.
Qed.

Theorem prime_line_kuttaka_euler_poly : forall ps z,
  mat2_euler_poly (prime_line_kuttaka_prod ps) z =
  1 - mat2_trace (prime_line_kuttaka_prod ps) * z +
  (- 1) ^ Z.of_nat (length ps) * z * z.
Proof.
  intros ps z.
  rewrite mat2_euler_poly_char, prime_line_kuttaka_det. reflexivity.
Qed.

Corollary primes_up_to_kuttaka_det : forall M,
  mat2_det (prime_line_kuttaka_prod (primes_up_to M)) =
  (- 1) ^ Z.of_nat (length (primes_up_to M)).
Proof.
  intros M. apply prime_line_kuttaka_det.
Qed.

(** ========================================================================= *)
(** 3. PRIME VECTOR nD KUTTAKA LAR REDUCTION (P01b + P02b)                    *)
(** ========================================================================= *)

Lemma is_prime_b_Zprime : forall p : nat,
  is_prime_b p = true -> Z.prime (Z.of_nat p).
Proof.
  intros p Hp.
  destruct (is_prime_b_sound p Hp) as [Hp2 Hndiv].
  constructor; [lia |].
  intros d Hd [q Hq].
  assert (Hd_nat : (2 <= Z.to_nat d)%nat) by lia.
  assert (Hq_pos : 0 < q) by nia.
  assert (Hq_nat : (2 <= Z.to_nat q)%nat) by nia.
  assert (Hmul : (Z.to_nat q * Z.to_nat d = p)%nat) by nia.
  destruct (le_lt_dec (Z.to_nat d) (Z.to_nat q)) as [Hle | Hgt].
  - apply (Hndiv (Z.to_nat d) Hd_nat ltac:(nia)).
    rewrite <- Hmul. apply Nat.Div0.mod_mul.
  - apply (Hndiv (Z.to_nat q) Hq_nat ltac:(nia)).
    rewrite <- Hmul, Nat.mul_comm. apply Nat.Div0.mod_mul.
Qed.

Theorem prime_vec_kuttaka_lar : forall M i j,
  let ps := primes_up_to M in
  let v  := map Z.of_nat ps in
  (i < length ps)%nat -> (j < length ps)%nat -> i <> j ->
  nth i ps 0%nat <> nth j ps 0%nat ->
  2 * Z.abs (nth j (axis_kuttaka_lar i j v) 0) <= Z.abs (nth j v 0) /\
  Z.gcd (nth i (axis_kuttaka_lar i j v) 0) (nth j (axis_kuttaka_lar i j v) 0) = 1.
Proof.
  intros M i j ps v Hi Hj Hij Hne.
  assert (Hlen : length v = length ps) by (unfold v; apply length_map).
  assert (Hpi : Z.prime (Z.of_nat (nth i ps 0%nat))).
  { destruct (primes_up_to_all_prime M (nth i ps 0%nat) (nth_In ps 0%nat Hi)) as [_ [Hp _]].
    apply is_prime_b_Zprime; exact Hp. }
  assert (Hpj : Z.prime (Z.of_nat (nth j ps 0%nat))).
  { destruct (primes_up_to_all_prime M (nth j ps 0%nat) (nth_In ps 0%nat Hj)) as [_ [Hp _]].
    apply is_prime_b_Zprime; exact Hp. }
  assert (Hvi : nth i v 0 = Z.of_nat (nth i ps 0%nat))
    by (unfold v; apply (map_nth Z.of_nat ps 0%nat i)).
  assert (Hvj : nth j v 0 = Z.of_nat (nth j ps 0%nat))
    by (unfold v; apply (map_nth Z.of_nat ps 0%nat j)).
  pose proof (Z.prime_ge_2 _ Hpj) as Hpj2.
  split.
  - apply axis_kuttaka_lar_halving; [lia | lia | exact Hij | lia].
  - rewrite axis_kuttaka_lar_gcd by lia.
    rewrite Hvi, Hvj.
    apply distinct_primes_gcd_1; assumption.
Qed.

(** ========================================================================= *)
(** 4. COMPACT RP^1 ~= S^1 MOBIUS BOUNDARY CLOSURE OF PRIME KUTTAKA CHAINS    *)
(** ========================================================================= *)

Definition mat2_apply_Z (M : mat2) (p : Z * Z) : Z * Z :=
  (m11 M * fst p + m12 M * snd p,
   m21 M * fst p + m22 M * snd p).

Lemma unimodular_preserves_nonzero : forall M p,
  (mat2_det M = 1 \/ mat2_det M = -1) ->
  (fst p <> 0 \/ snd p <> 0) ->
  (fst (mat2_apply_Z M p) <> 0 \/ snd (mat2_apply_Z M p) <> 0).
Proof.
  intros [a b c d] [x y] Hdet Hnz.
  unfold mat2_det, mat2_apply_Z in *; simpl in *.
  destruct (Z.eq_dec (a * x + b * y) 0) as [H1 | H1]; [| left; exact H1].
  destruct (Z.eq_dec (c * x + d * y) 0) as [H2 | H2]; [| right; exact H2].
  exfalso.
  assert (Hx : (a * d - b * c) * x = d * (a * x + b * y) - b * (c * x + d * y)) by ring.
  assert (Hy : (a * d - b * c) * y = a * (c * x + d * y) - c * (a * x + b * y)) by ring.
  rewrite H1, H2 in Hx, Hy.
  destruct Hdet as [Hd | Hd]; rewrite Hd in Hx, Hy; lia.
Qed.

Lemma neg1_pow_pm1 : forall n : nat,
  (-1) ^ Z.of_nat n = 1 \/ (-1) ^ Z.of_nat n = -1.
Proof.
  induction n as [| n IH].
  - left. reflexivity.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    destruct IH as [H | H]; rewrite H; [right | left]; ring.
Qed.

(** Every prime Kuttaka chain acts faithfully on the compact projective circle
    RP^1 ~= S^1 without collapsing any nonzero boundary point to (0, 0). *)
Theorem prime_line_kuttaka_RP1_closure : forall (ps : list nat) (p : Z * Z) (k : Z),
  (fst p <> 0 \/ snd p <> 0) -> k <> 0 ->
  let M := prime_line_kuttaka_prod ps in
  let q := mat2_apply_Z M p in
  (fst q <> 0 \/ snd q <> 0) /\
  (let '(X, Y) := pc_to_S1 q in (X * X + Y * Y = 1)%R) /\
  pc_to_S1 (mat2_apply_Z M (k * fst p, k * snd p)) = pc_to_S1 q.
Proof.
  intros ps [x y] k Hnz Hk M q.
  assert (Hdet : mat2_det M = 1 \/ mat2_det M = -1).
  { unfold M; rewrite prime_line_kuttaka_det; apply neg1_pow_pm1. }
  assert (Hq_nz : fst q <> 0 \/ snd q <> 0).
  { unfold q; apply unimodular_preserves_nonzero; assumption. }
  split; [exact Hq_nz |].
  split; [apply pc_to_S1_on_circle; exact Hq_nz |].
  replace (mat2_apply_Z M (k * fst (x, y), k * snd (x, y)))
    with (k * fst q, k * snd q).
  - apply pc_to_S1_scale_invariant; assumption.
  - unfold q, mat2_apply_Z; simpl; f_equal; ring.
Qed.
