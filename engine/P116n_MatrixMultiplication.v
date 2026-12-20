(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116n_MatrixMultiplication.v — Matrix Multiplication Exponent omega:
 *   Bilinear Rank Framework, Schoolbook n^3 Upper Bound, Strassen 2x2 Rank <= 7
 *   (Matching [N13a_KuttakaSolverLine.rmat2_mul]), Kronecker Submultiplicativity,
 *   Strassen Upper Bound omega <= ln 7 / ln 2 < 31/11 < 3, Gaussian-Elimination
 *   Lower Bound R(<n,n,n>) >= n^2 & omega >= 2, and P03e Exponent Polyhedron.
 *
 *  Composes:
 *    - N13a_KuttakaSolverLine   (`rmat2`, `mk_rmat2`, `rmat2_mul`, `rm11`, `rm12`, `rm21`, `rm22`)
 *    - N33_TensorGeometryLine   (`Tensor02_n`, `is_bilinear_02`)
 *    - P03e_HalfSpacePolyhedron (`HalfSpace`, `mk_halfspace`, `in_polyhedron`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import N13a_KuttakaSolverLine N33_TensorGeometryLine
                        P03e_HalfSpacePolyhedron.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. FINITE SUMS & BILINEAR MATRIX MULTIPLICATION RANK                      *)
(** ========================================================================= *)

Fixpoint sum_fin (n : nat) (f : nat -> R) : R :=
  match n with
  | O => 0
  | S k => sum_fin k f + f k
  end.

Lemma sum_fin_ext : forall n f g,
  (forall k, (k < n)%nat -> f k = g k) ->
  sum_fin n f = sum_fin n g.
Proof.
  induction n as [| n' IH]; intros f g Hext; cbn [sum_fin]; [reflexivity |].
  rewrite (IH f g ltac:(intros; apply Hext; lia)), (Hext n' ltac:(lia)).
  reflexivity.
Qed.

Lemma sum_fin_0 : forall n, sum_fin n (fun _ => 0) = 0.
Proof.
  induction n as [| n' IH]; cbn [sum_fin]; [reflexivity | rewrite IH; ring].
Qed.

Lemma sum_fin_add : forall n f g,
  sum_fin n (fun k => f k + g k) = sum_fin n f + sum_fin n g.
Proof.
  induction n as [| n' IH]; intros f g; cbn [sum_fin]; [ring | rewrite IH; ring].
Qed.

Lemma sum_fin_scale_l : forall n c f,
  sum_fin n (fun k => c * f k) = c * sum_fin n f.
Proof.
  induction n as [| n' IH]; intros c f; cbn [sum_fin]; [ring | rewrite IH; ring].
Qed.

Lemma sum_fin_scale_r : forall n f c,
  sum_fin n (fun k => f k * c) = sum_fin n f * c.
Proof.
  induction n as [| n' IH]; intros f c; cbn [sum_fin]; [ring | rewrite IH; ring].
Qed.

Lemma sum_fin_swap : forall a b f,
  sum_fin a (fun i => sum_fin b (fun j => f i j)) =
  sum_fin b (fun j => sum_fin a (fun i => f i j)).
Proof.
  induction a as [| a' IH]; intros b f; cbn [sum_fin].
  - symmetry. apply sum_fin_0.
  - rewrite IH, sum_fin_add. reflexivity.
Qed.

Lemma sum_fin_single : forall n a f,
  (a < n)%nat ->
  (forall k, (k < n)%nat -> k <> a -> f k = 0) ->
  sum_fin n f = f a.
Proof.
  induction n as [| n' IH]; intros a f Han Hz; [lia |].
  cbn [sum_fin]. destruct (Nat.eq_dec a n') as [<- | Hne].
  - rewrite (sum_fin_ext a f (fun _ => 0) ltac:(intros; apply Hz; lia)), sum_fin_0. ring.
  - rewrite (Hz n' ltac:(lia) ltac:(lia)), (IH a f ltac:(lia) ltac:(intros; apply Hz; lia)). ring.
Qed.

Lemma sum_fin_shift : forall a b f,
  sum_fin (a + b)%nat f = sum_fin a f + sum_fin b (fun j => f (a + j)%nat).
Proof.
  intros a b. induction b as [| b' IH]; intros f.
  - rewrite Nat.add_0_r. cbn [sum_fin]. ring.
  - replace (a + S b')%nat with (S (a + b'))%nat by lia.
    cbn [sum_fin]. rewrite IH. ring.
Qed.

Lemma sum_fin_prod : forall a b f,
  sum_fin (a * b)%nat f =
  sum_fin a (fun i => sum_fin b (fun j => f (i * b + j)%nat)).
Proof.
  induction a as [| a' IH]; intros b f; cbn [Nat.mul sum_fin]; [reflexivity |].
  replace (b + a' * b)%nat with (a' * b + b)%nat by lia.
  rewrite sum_fin_shift, IH. reflexivity.
Qed.

Lemma sum_fin_split_le : forall n m f,
  (n <= m)%nat ->
  (forall k, (n <= k)%nat -> (k < m)%nat -> f k = 0) ->
  sum_fin m f = sum_fin n f.
Proof.
  intros n m f Hnm Hz.
  replace m with (n + (m - n))%nat by lia.
  rewrite sum_fin_shift.
  rewrite (sum_fin_ext (m - n)%nat (fun j => f (n + j)%nat) (fun _ => 0)
             ltac:(intros; apply Hz; lia)), sum_fin_0.
  ring.
Qed.

Definition mat_mul (n : nat) (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin n (fun k => A i k * B k j).

Record BilinearMM : Type := mk_bilinear_mm {
  bm_U : nat -> nat -> nat -> R;
  bm_V : nat -> nat -> nat -> R;
  bm_W : nat -> nat -> nat -> R
}.

Definition bilinear_eval (n r : nat) (alg : BilinearMM)
    (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin r (fun t =>
    bm_W alg t i j *
    sum_fin n (fun p => sum_fin n (fun q => bm_U alg t p q * A p q)) *
    sum_fin n (fun p => sum_fin n (fun q => bm_V alg t p q * B p q))).

Definition bilinear_mm_valid (n r : nat) (alg : BilinearMM) : Prop :=
  forall (A B : nat -> nat -> R) (i j : nat),
    (i < n)%nat -> (j < n)%nat ->
    bilinear_eval n r alg A B i j = mat_mul n A B i j.

Definition mm_rank_le (n r : nat) : Prop :=
  exists alg : BilinearMM, bilinear_mm_valid n r alg.

Definition omega_upper_bound (w : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall n : nat, (1 <= n)%nat ->
        exists r : nat, mm_rank_le n r /\ INR r <= C * Rpower (INR n) (w + eps).

Definition mm_omega_eq_2_conjecture : Prop := omega_upper_bound 2.

(** Bridge to [N33_TensorGeometryLine.Tensor02_n]: a valid algorithm defines a
    bilinear map on entry vectors of dimension [n * n]. *)
Theorem bilinear_eval_linear_in_A : forall n r alg A1 A2 B c1 c2 i j,
  bilinear_eval n r alg (fun p q => c1 * A1 p q + c2 * A2 p q) B i j =
  c1 * bilinear_eval n r alg A1 B i j + c2 * bilinear_eval n r alg A2 B i j.
Proof.
  intros n r alg A1 A2 B c1 c2 i j. unfold bilinear_eval.
  rewrite (sum_fin_ext r _ (fun t =>
    c1 * (bm_W alg t i j * sum_fin n (fun p => sum_fin n (fun q => bm_U alg t p q * A1 p q)) *
          sum_fin n (fun p => sum_fin n (fun q => bm_V alg t p q * B p q))) +
    c2 * (bm_W alg t i j * sum_fin n (fun p => sum_fin n (fun q => bm_U alg t p q * A2 p q)) *
          sum_fin n (fun p => sum_fin n (fun q => bm_V alg t p q * B p q))))).
  - rewrite sum_fin_add, !sum_fin_scale_l. reflexivity.
  - intros t _.
    rewrite (sum_fin_ext n _ (fun p =>
      c1 * sum_fin n (fun q => bm_U alg t p q * A1 p q) +
      c2 * sum_fin n (fun q => bm_U alg t p q * A2 p q))).
    + rewrite sum_fin_add, !sum_fin_scale_l. ring.
    + intros p _.
      rewrite (sum_fin_ext n _ (fun q =>
        c1 * (bm_U alg t p q * A1 p q) + c2 * (bm_U alg t p q * A2 p q)))
        by (intros; ring).
      rewrite sum_fin_add, !sum_fin_scale_l. reflexivity.
Qed.

(** ========================================================================= *)
(** 2. SCHOOLBOOK n^3 RANK & STRASSEN 2x2 RANK <= 7 (MATCHING N13a.rmat2_mul) *)
(** ========================================================================= *)

Definition naive_mm_alg (n : nat) : BilinearMM :=
  mk_bilinear_mm
    (fun t p q =>
       let ij := (t / n)%nat in
       let k0 := (t mod n)%nat in
       let i0 := (ij / n)%nat in
       if (Nat.eqb p i0 && Nat.eqb q k0)%bool then 1 else 0)
    (fun t p q =>
       let ij := (t / n)%nat in
       let k0 := (t mod n)%nat in
       let j0 := (ij mod n)%nat in
       if (Nat.eqb p k0 && Nat.eqb q j0)%bool then 1 else 0)
    (fun t i j =>
       let ij := (t / n)%nat in
       let i0 := (ij / n)%nat in
       let j0 := (ij mod n)%nat in
       if (Nat.eqb i i0 && Nat.eqb j j0)%bool then 1 else 0).

Lemma div_mod_pair : forall a b q r : nat,
  (r < b)%nat -> ((q * b + r) / b = q /\ (q * b + r) mod b = r)%nat.
Proof.
  intros a b q r Hrb.
  split; symmetry; [apply Nat.div_unique with r | apply Nat.mod_unique with q]; try exact Hrb; lia.
Qed.

Theorem mm_naive_rank_le : forall n : nat, mm_rank_le n (n * n * n)%nat.
Proof.
  intros n. exists (naive_mm_alg n). intros A B i j Hi Hj.
  unfold bilinear_eval, mat_mul.
  rewrite sum_fin_prod.
  rewrite (sum_fin_ext (n * n)%nat _ (fun ij =>
    sum_fin n (fun k0 =>
      (if (Nat.eqb i (ij / n)%nat && Nat.eqb j (ij mod n)%nat)%bool then 1 else 0) *
      (A (ij / n)%nat k0) * (B k0 (ij mod n)%nat)))).
  - rewrite sum_fin_prod, sum_fin_single with (a := i).
    + rewrite sum_fin_single with (a := j).
      * destruct (div_mod_pair n n i j Hj) as [Hd Hm].
        rewrite Hd, Hm, !Nat.eqb_refl. cbn [andb].
        apply sum_fin_ext. intros k _. ring.
      * exact Hj.
      * intros j' Hj' Hne.
        destruct (div_mod_pair n n i j' Hj') as [Hd Hm].
        rewrite Hd, Hm, Nat.eqb_refl.
        replace (Nat.eqb j j') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext n _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
    + exact Hi.
    + intros i' Hi' Hne.
      rewrite (sum_fin_ext n _ (fun _ => 0)).
      * apply sum_fin_0.
      * intros j' Hj'.
        destruct (div_mod_pair n n i' j' Hj') as [Hd Hm].
        rewrite Hd.
        replace (Nat.eqb i i') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext n _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
  - intros ij Hij. apply sum_fin_ext. intros k0 Hk0.
    destruct (div_mod_pair n n ij k0 Hk0) as [Hd Hm].
    unfold naive_mm_alg; cbn [bm_U bm_V bm_W]. rewrite Hd, Hm.
    set (i0 := (ij / n)%nat). set (j0 := (ij mod n)%nat).
    assert (Hi0 : (i0 < n)%nat) by (unfold i0; apply Nat.Div0.div_lt_upper_bound; nia).
    assert (Hj0 : (j0 < n)%nat) by (unfold j0; apply Nat.mod_upper_bound; lia).
    assert (HU : sum_fin n (fun p => sum_fin n (fun q =>
                   (if (Nat.eqb p i0 && Nat.eqb q k0)%bool then 1 else 0) * A p q)) = A i0 k0).
    { rewrite (sum_fin_single n i0 _ Hi0).
      - rewrite (sum_fin_single n k0 _ Hk0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros q' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb q' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros p' _ Hne. rewrite (sum_fin_ext n _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros q' _. replace (Nat.eqb p' i0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    assert (HV : sum_fin n (fun p => sum_fin n (fun q =>
                   (if (Nat.eqb p k0 && Nat.eqb q j0)%bool then 1 else 0) * B p q)) = B k0 j0).
    { rewrite (sum_fin_single n k0 _ Hk0).
      - rewrite (sum_fin_single n j0 _ Hj0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros q' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb q' j0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros p' _ Hne. rewrite (sum_fin_ext n _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros q' _. replace (Nat.eqb p' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    rewrite HU, HV. ring.
Qed.

Definition m_idx2 (x00 x01 x10 x11 : R) (i j : nat) : R :=
  match i, j with
  | 0%nat, 0%nat => x00
  | 0%nat, 1%nat => x01
  | 1%nat, 0%nat => x10
  | 1%nat, 1%nat => x11
  | _, _ => 0
  end.

Definition strassen_U (t p q : nat) : R :=
  match t with
  | 0%nat => m_idx2 1 0 0 1 p q
  | 1%nat => m_idx2 0 0 1 1 p q
  | 2%nat => m_idx2 1 0 0 0 p q
  | 3%nat => m_idx2 0 0 0 1 p q
  | 4%nat => m_idx2 1 1 0 0 p q
  | 5%nat => m_idx2 (-1) 0 1 0 p q
  | 6%nat => m_idx2 0 1 0 (-1) p q
  | _ => 0
  end.

Definition strassen_V (t p q : nat) : R :=
  match t with
  | 0%nat => m_idx2 1 0 0 1 p q
  | 1%nat => m_idx2 1 0 0 0 p q
  | 2%nat => m_idx2 0 1 0 (-1) p q
  | 3%nat => m_idx2 (-1) 0 1 0 p q
  | 4%nat => m_idx2 0 0 0 1 p q
  | 5%nat => m_idx2 1 1 0 0 p q
  | 6%nat => m_idx2 0 0 1 1 p q
  | _ => 0
  end.

Definition strassen_W (t i j : nat) : R :=
  match t with
  | 0%nat => m_idx2 1 0 0 1 i j
  | 1%nat => m_idx2 0 0 1 (-1) i j
  | 2%nat => m_idx2 0 1 0 1 i j
  | 3%nat => m_idx2 1 0 1 0 i j
  | 4%nat => m_idx2 (-1) 1 0 0 i j
  | 5%nat => m_idx2 0 0 0 1 i j
  | 6%nat => m_idx2 1 0 0 0 i j
  | _ => 0
  end.

Definition strassen_alg : BilinearMM :=
  mk_bilinear_mm strassen_U strassen_V strassen_W.

Theorem strassen_2x2_valid : bilinear_mm_valid 2%nat 7%nat strassen_alg.
Proof.
  intros A B i j Hi Hj.
  destruct i as [| [| i']]; destruct j as [| [| j']]; try lia;
    unfold bilinear_eval, mat_mul; cbn [sum_fin strassen_alg bm_U bm_V bm_W strassen_U strassen_V strassen_W m_idx2];
    ring.
Qed.

Theorem mm_rank_2x2_le_7 : mm_rank_le 2%nat 7%nat.
Proof.
  exists strassen_alg. exact strassen_2x2_valid.
Qed.

Definition rmat2_fun (M : rmat2) (i j : nat) : R :=
  match i, j with
  | 0%nat, 0%nat => rm11 M
  | 0%nat, 1%nat => rm12 M
  | 1%nat, 0%nat => rm21 M
  | 1%nat, 1%nat => rm22 M
  | _, _ => 0
  end.

Theorem strassen_matches_rmat2_mul : forall A B : rmat2,
  mk_rmat2
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 0%nat 0%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 0%nat 1%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 1%nat 0%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 1%nat 1%nat) =
  rmat2_mul A B.
Proof.
  intros A B.
  rewrite (strassen_2x2_valid _ _ 0%nat 0%nat ltac:(lia) ltac:(lia)),
          (strassen_2x2_valid _ _ 0%nat 1%nat ltac:(lia) ltac:(lia)),
          (strassen_2x2_valid _ _ 1%nat 0%nat ltac:(lia) ltac:(lia)),
          (strassen_2x2_valid _ _ 1%nat 1%nat ltac:(lia) ltac:(lia)).
  unfold mat_mul, rmat2_mul, rmat2_fun. cbn [sum_fin rm11 rm12 rm21 rm22].
  f_equal; ring.
Qed.

(** ========================================================================= *)
(** 3. KRONECKER SUBMULTIPLICATIVITY, MONOTONICITY & STRASSEN EXPONENT BOUND  *)
(** ========================================================================= *)

Definition kron_alg (m s : nat) (alg1 alg2 : BilinearMM) : BilinearMM :=
  mk_bilinear_mm
    (fun t p q => bm_U alg1 (t / s)%nat (p / m)%nat (q / m)%nat *
                  bm_U alg2 (t mod s)%nat (p mod m)%nat (q mod m)%nat)
    (fun t p q => bm_V alg1 (t / s)%nat (p / m)%nat (q / m)%nat *
                  bm_V alg2 (t mod s)%nat (p mod m)%nat (q mod m)%nat)
    (fun t i j => bm_W alg1 (t / s)%nat (i / m)%nat (j / m)%nat *
                  bm_W alg2 (t mod s)%nat (i mod m)%nat (j mod m)%nat).

Lemma kron_quad_sum : forall n m (U1 U2 X : nat -> nat -> R),
  (1 <= m)%nat ->
  sum_fin (n * m)%nat (fun p => sum_fin (n * m)%nat (fun q =>
    (U1 (p / m)%nat (q / m)%nat * U2 (p mod m)%nat (q mod m)%nat) * X p q)) =
  sum_fin n (fun p1 => sum_fin n (fun q1 =>
    U1 p1 q1 * sum_fin m (fun p2 => sum_fin m (fun q2 =>
      U2 p2 q2 * X (p1 * m + p2)%nat (q1 * m + q2)%nat)))).
Proof.
  intros n m U1 U2 X Hm.
  rewrite sum_fin_prod. apply sum_fin_ext. intros p1 _.
  rewrite sum_fin_swap, sum_fin_prod. apply sum_fin_ext. intros q1 _.
  rewrite sum_fin_swap, <- sum_fin_scale_l. apply sum_fin_ext. intros p2 Hp2.
  rewrite <- sum_fin_scale_l. apply sum_fin_ext. intros q2 Hq2.
  destruct (div_mod_pair n m p1 p2 Hp2) as [Hdp Hmp].
  destruct (div_mod_pair n m q1 q2 Hq2) as [Hdq Hmq].
  rewrite Hdp, Hmp, Hdq, Hmq. ring.
Qed.

Theorem mm_rank_submult : forall n m r s : nat,
  mm_rank_le n r -> mm_rank_le m s -> mm_rank_le (n * m)%nat (r * s)%nat.
Proof.
  intros n m r s [alg1 Hval1] [alg2 Hval2].
  exists (kron_alg m s alg1 alg2).
  intros A B i j Hi Hj.
  assert (Hm_pos : (1 <= m)%nat) by nia.
  assert (Hn_pos : (1 <= n)%nat) by nia.
  assert (Hi1 : (i / m < n)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hj1 : (j / m < n)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hi2 : (i mod m < m)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hj2 : (j mod m < m)%nat) by (apply Nat.mod_upper_bound; lia).
  set (AU := fun t2 p1 q1 => sum_fin m (fun p2 => sum_fin m (fun q2 =>
               bm_U alg2 t2 p2 q2 * A (p1 * m + p2)%nat (q1 * m + q2)%nat))).
  set (BV := fun t2 p1 q1 => sum_fin m (fun p2 => sum_fin m (fun q2 =>
               bm_V alg2 t2 p2 q2 * B (p1 * m + p2)%nat (q1 * m + q2)%nat))).
  unfold bilinear_eval. rewrite sum_fin_prod.
  rewrite (sum_fin_ext r _ (fun t1 =>
    sum_fin s (fun t2 =>
      bm_W alg2 t2 (i mod m)%nat (j mod m)%nat *
      (bm_W alg1 t1 (i / m)%nat (j / m)%nat *
       sum_fin n (fun p1 => sum_fin n (fun q1 => bm_U alg1 t1 p1 q1 * AU t2 p1 q1)) *
       sum_fin n (fun p1 => sum_fin n (fun q1 => bm_V alg1 t1 p1 q1 * BV t2 p1 q1)))))).
  - rewrite sum_fin_swap.
    rewrite (sum_fin_ext s _ (fun t2 =>
      bm_W alg2 t2 (i mod m)%nat (j mod m)%nat *
      bilinear_eval n r alg1 (AU t2) (BV t2) (i / m)%nat (j / m)%nat)).
    + rewrite (sum_fin_ext s _ (fun t2 =>
        bm_W alg2 t2 (i mod m)%nat (j mod m)%nat *
        sum_fin n (fun k1 => AU t2 (i / m)%nat k1 * BV t2 k1 (j / m)%nat)))
        by (intros t2 Ht2; rewrite (Hval1 (AU t2) (BV t2) _ _ Hi1 Hj1); reflexivity).
      rewrite (sum_fin_ext s _ (fun t2 =>
        sum_fin n (fun k1 =>
          bm_W alg2 t2 (i mod m)%nat (j mod m)%nat * AU t2 (i / m)%nat k1 * BV t2 k1 (j / m)%nat)))
        by (intros t2 Ht2; rewrite <- sum_fin_scale_l; apply sum_fin_ext; intros; ring).
      rewrite sum_fin_swap.
      rewrite (sum_fin_ext n _ (fun k1 =>
        bilinear_eval m s alg2
          (fun p2 q2 => A ((i / m) * m + p2)%nat (k1 * m + q2)%nat)
          (fun p2 q2 => B (k1 * m + p2)%nat ((j / m) * m + q2)%nat)
          (i mod m)%nat (j mod m)%nat))
        by (intros k1 _; reflexivity).
      rewrite (sum_fin_ext n _ (fun k1 =>
        sum_fin m (fun k2 => A i (k1 * m + k2)%nat * B (k1 * m + k2)%nat j))).
      * unfold mat_mul. rewrite sum_fin_prod. reflexivity.
      * intros k1 Hk1.
        rewrite Hval2 by assumption.
        unfold mat_mul. apply sum_fin_ext. intros k2 _.
        rewrite (Nat.mul_comm (i / m)%nat m), <- Nat.Div0.div_mod,
                (Nat.mul_comm (j / m)%nat m), <- Nat.Div0.div_mod.
        reflexivity.
    + intros t2 Ht2. rewrite sum_fin_scale_l. reflexivity.
  - intros t1 Ht1. apply sum_fin_ext. intros t2 Ht2.
    destruct (div_mod_pair r s t1 t2 Ht2) as [Hdt Hmt].
    unfold kron_alg; cbn [bm_U bm_V bm_W]. rewrite Hdt, Hmt.
    rewrite (kron_quad_sum n m (bm_U alg1 t1) (bm_U alg2 t2) A Hm_pos),
            (kron_quad_sum n m (bm_V alg1 t1) (bm_V alg2 t2) B Hm_pos).
    unfold AU, BV. ring.
Qed.

Theorem mm_rank_1_1 : mm_rank_le 1%nat 1%nat.
Proof.
  apply (mm_naive_rank_le 1%nat).
Qed.

Theorem mm_rank_pow_le : forall n r k : nat,
  mm_rank_le n r -> mm_rank_le (n ^ k)%nat (r ^ k)%nat.
Proof.
  intros n r k Hnr. induction k as [| k' IH]; cbn [Nat.pow].
  - exact mm_rank_1_1.
  - apply mm_rank_submult; assumption.
Qed.

Theorem strassen_pow2_rank : forall k : nat,
  mm_rank_le (2 ^ k)%nat (7 ^ k)%nat.
Proof.
  intros k. apply mm_rank_pow_le, mm_rank_2x2_le_7.
Qed.

Theorem mm_rank_mono : forall n m r : nat,
  (n <= m)%nat -> mm_rank_le m r -> mm_rank_le n r.
Proof.
  intros n m r Hnm [alg Hval].
  exists (mk_bilinear_mm
    (fun t p q => if (Nat.ltb p n && Nat.ltb q n)%bool then bm_U alg t p q else 0)
    (fun t p q => if (Nat.ltb p n && Nat.ltb q n)%bool then bm_V alg t p q else 0)
    (fun t i j => bm_W alg t i j)).
  intros A B i j Hi Hj.
  set (A' := fun p q => if (Nat.ltb p n && Nat.ltb q n)%bool then A p q else 0).
  set (B' := fun p q => if (Nat.ltb p n && Nat.ltb q n)%bool then B p q else 0).
  assert (Heq : bilinear_eval n r
    (mk_bilinear_mm
      (fun t p q => if (Nat.ltb p n && Nat.ltb q n)%bool then bm_U alg t p q else 0)
      (fun t p q => if (Nat.ltb p n && Nat.ltb q n)%bool then bm_V alg t p q else 0)
      (fun t i0 j0 => bm_W alg t i0 j0)) A B i j =
    bilinear_eval m r alg A' B' i j).
  { unfold bilinear_eval. cbn [bm_U bm_V bm_W]. apply sum_fin_ext. intros t Ht.
    assert (HU : sum_fin m (fun p => sum_fin m (fun q => bm_U alg t p q * A' p q)) =
                 sum_fin n (fun p => sum_fin n (fun q =>
                   (if (Nat.ltb p n && Nat.ltb q n)%bool then bm_U alg t p q else 0) * A p q))).
    { rewrite (sum_fin_split_le n m _ Hnm).
      - apply sum_fin_ext. intros p Hp.
        rewrite (sum_fin_split_le n m _ Hnm).
        + apply sum_fin_ext. intros q Hq.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with true
            by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
          unfold A'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with true
            by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
          reflexivity.
        + intros q Hqn _. unfold A'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with false
            by (symmetry; apply andb_false_iff; right; apply Nat.ltb_ge; exact Hqn).
          ring.
      - intros p Hpn _.
        rewrite (sum_fin_ext m _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros q _. unfold A'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with false
            by (symmetry; apply andb_false_iff; left; apply Nat.ltb_ge; exact Hpn).
          ring. }
    assert (HV : sum_fin m (fun p => sum_fin m (fun q => bm_V alg t p q * B' p q)) =
                 sum_fin n (fun p => sum_fin n (fun q =>
                   (if (Nat.ltb p n && Nat.ltb q n)%bool then bm_V alg t p q else 0) * B p q))).
    { rewrite (sum_fin_split_le n m _ Hnm).
      - apply sum_fin_ext. intros p Hp.
        rewrite (sum_fin_split_le n m _ Hnm).
        + apply sum_fin_ext. intros q Hq.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with true
            by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
          unfold B'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with true
            by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
          reflexivity.
        + intros q Hqn _. unfold B'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with false
            by (symmetry; apply andb_false_iff; right; apply Nat.ltb_ge; exact Hqn).
          ring.
      - intros p Hpn _.
        rewrite (sum_fin_ext m _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros q _. unfold B'.
          replace (Nat.ltb p n && Nat.ltb q n)%bool with false
            by (symmetry; apply andb_false_iff; left; apply Nat.ltb_ge; exact Hpn).
          ring. }
    rewrite HU, HV. reflexivity. }
  rewrite Heq, (Hval A' B' i j ltac:(lia) ltac:(lia)).
  unfold mat_mul. rewrite (sum_fin_split_le n m _ Hnm).
  - apply sum_fin_ext. intros k Hk. unfold A', B'.
    replace (Nat.ltb i n && Nat.ltb k n)%bool with true
      by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
    replace (Nat.ltb k n && Nat.ltb j n)%bool with true
      by (symmetry; apply andb_true_iff; split; apply Nat.ltb_lt; assumption).
    reflexivity.
  - intros k Hkn _. unfold A'.
    replace (Nat.ltb i n && Nat.ltb k n)%bool with false
      by (symmetry; apply andb_false_iff; right; apply Nat.ltb_ge; exact Hkn).
    ring.
Qed.

Lemma ln_pow_nat : forall x k, 0 < x -> ln (x ^ k) = INR k * ln x.
Proof.
  intros x k Hx. induction k as [| k' IH]; cbn [pow INR].
  - rewrite ln_1. ring.
  - rewrite ln_mult, IH by (try exact Hx; try apply pow_lt; exact Hx).
    destruct k'; [cbn [INR]; ring | rewrite S_INR; ring].
Qed.

Theorem strassen_exponent_bounds :
  2 < ln 7 / ln 2 /\ ln 7 / ln 2 < 31 / 11 /\ ln 7 / ln 2 < 3.
Proof.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (H1 : 2 * ln 2 < ln 7).
  { replace 2 with (INR 2) at 1 by (cbn [INR]; lra).
    rewrite <- (ln_pow_nat 2 2 ltac:(lra)).
    apply ln_increasing; [cbn [pow]; lra | cbn [pow]; lra]. }
  assert (H2 : 11 * ln 7 < 31 * ln 2).
  { replace 11 with (INR 11) by (cbn [INR]; lra).
    replace 31 with (INR 31) by (cbn [INR]; lra).
    rewrite <- (ln_pow_nat 7 11 ltac:(lra)), <- (ln_pow_nat 2 31 ltac:(lra)).
    apply ln_increasing; [apply pow_lt; lra | cbn [pow]; lra]. }
  assert (H3 : ln 7 < 3 * ln 2).
  { replace 3 with (INR 3) by (cbn [INR]; lra).
    rewrite <- (ln_pow_nat 2 3 ltac:(lra)).
    apply ln_increasing; [cbn [pow]; lra | cbn [pow]; lra]. }
  repeat split; unfold Rdiv;
    [ apply Rmult_lt_reg_r with (ln 2); [exact Hln2 |
        replace ((ln 7 * / ln 2) * ln 2) with (ln 7) by (field; lra); exact H1]
    | apply Rmult_lt_reg_r with (11 * ln 2); [nra |
        replace ((ln 7 * / ln 2) * (11 * ln 2)) with (11 * ln 7) by (field; lra);
        replace ((31 * / 11) * (11 * ln 2)) with (31 * ln 2) by (field; lra); exact H2]
    | apply Rmult_lt_reg_r with (ln 2); [exact Hln2 |
        replace ((ln 7 * / ln 2) * ln 2) with (ln 7) by (field; lra); exact H3] ].
Qed.

Lemma exists_pow2_sandwich : forall n : nat,
  (1 <= n)%nat ->
  exists k : nat, (n <= 2 ^ k /\ 2 ^ k < 2 * n)%nat.
Proof.
  intros n Hn. induction n as [| n' IH]; [lia |].
  destruct (Nat.eq_dec n' 0) as [-> | Hnz].
  - exists 0%nat. cbn [Nat.pow]. lia.
  - destruct (IH ltac:(lia)) as [k [H1 H2]].
    destruct (Nat.le_gt_cases (S n') (2 ^ k)) as [Hle | Hgt].
    + exists k. lia.
    + exists (S k). cbn [Nat.pow]. lia.
Qed.

Theorem strassen_omega_upper_bound : omega_upper_bound (ln 7 / ln 2).
Proof.
  intros eps Heps.
  exists 7. split; [lra |].
  intros n Hn.
  destruct (exists_pow2_sandwich n Hn) as [k [Hnk Hk2n]].
  exists (7 ^ k)%nat. split.
  - apply mm_rank_mono with (2 ^ k)%nat; [exact Hnk | apply strassen_pow2_rank].
  - assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (H7_pow : INR (7 ^ k)%nat = Rpower (INR (2 ^ k)%nat) (ln 7 / ln 2)).
    { rewrite !pow_INR. replace (INR 7) with 7 by (cbn [INR]; lra).
      replace (INR 2) with 2 by (cbn [INR]; lra).
      unfold Rpower. rewrite ln_pow_nat by lra.
      replace ((ln 7 / ln 2) * (INR k * ln 2)) with (INR k * ln 7) by (field; lra).
      rewrite <- ln_pow_nat by lra. rewrite exp_ln by (apply pow_lt; lra). reflexivity. }
    assert (H2k_lt : INR (2 ^ k)%nat <= 2 * INR n).
    { replace 2 with (INR 2) by (cbn [INR]; lra).
      rewrite <- mult_INR. apply le_INR; lia. }
    assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
    assert (Hn_ge1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    rewrite H7_pow.
    apply Rle_trans with (Rpower (2 * INR n) (ln 7 / ln 2)).
    + unfold Rpower.
      assert (Hln_le : ln (INR (2 ^ k)%nat) <= ln (2 * INR n)).
      { destruct (Req_dec (INR (2 ^ k)%nat) (2 * INR n)) as [Heq | Hne];
          [rewrite Heq; right; reflexivity
          | left; apply ln_increasing; [apply lt_0_INR; pose proof (Nat.pow_nonzero 2 k ltac:(lia)); lia | lra] ]. }
      assert (Hm : (ln 7 / ln 2) * ln (INR (2 ^ k)%nat) <= (ln 7 / ln 2) * ln (2 * INR n)).
      { pose proof strassen_exponent_bounds as [Hgt2 _]. nra. }
      destruct Hm as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
    + unfold Rpower. rewrite ln_mult by lra.
      rewrite Rmult_plus_distr_l, exp_plus.
      assert (Hexp2 : exp ((ln 7 / ln 2) * ln 2) = 7).
      { replace ((ln 7 / ln 2) * ln 2) with (ln 7) by (field; lra). apply exp_ln; lra. }
      rewrite Hexp2.
      apply Rmult_le_compat_l; [lra |].
      assert (Hln_n : 0 <= ln (INR n))
        by (rewrite <- ln_1; destruct Hn_ge1 as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
      assert (Hm : (ln 7 / ln 2) * ln (INR n) <= (ln 7 / ln 2 + eps) * ln (INR n)) by nra.
      destruct Hm as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
Qed.

(** ========================================================================= *)
(** 4. GAUSSIAN ELIMINATION LOWER BOUND R(<n,n,n>) >= n^2 & OMEGA >= 2        *)
(** ========================================================================= *)

Fixpoint find_nz (m : nat) (f : nat -> R) :
  {j : nat | (j < m)%nat /\ f j <> 0} + {forall j, (j < m)%nat -> f j = 0}.
Proof.
  destruct m as [| m'].
  - right. intros j Hj. lia.
  - destruct (find_nz m' f) as [[j [Hjm Hfj]] | Hall].
    + left. exists j. split; [lia | exact Hfj].
    + destruct (Req_EM_T (f m') 0) as [Hz | Hnz].
      * right. intros j Hj. destruct (Nat.eq_dec j m') as [-> | Hne]; [exact Hz | apply Hall; lia].
      * left. exists m'. split; [lia | exact Hnz].
Defined.

Definition skip_idx (j0 k : nat) : nat :=
  if Nat.ltb k j0 then k else S k.

Lemma sum_fin_skip : forall m j0 f,
  (j0 < S m)%nat ->
  sum_fin (S m) f = f j0 + sum_fin m (fun k => f (skip_idx j0 k)).
Proof.
  induction m as [| m' IH]; intros j0 f Hj0.
  - assert (j0 = 0%nat) by lia. subst j0. cbn [sum_fin]. ring.
  - destruct (Nat.eq_dec j0 (S m')) as [-> | Hne].
    + rewrite (sum_fin_ext (S m') (fun k => f (skip_idx (S m') k)) f).
      * cbn [sum_fin]. ring.
      * intros k Hk. unfold skip_idx.
        replace (Nat.ltb k (S m')) with true by (symmetry; apply Nat.ltb_lt; lia).
        reflexivity.
    + change (sum_fin (S (S m')) f) with (sum_fin (S m') f + f (S m')).
      change (sum_fin (S m') (fun k => f (skip_idx j0 k)))
        with (sum_fin m' (fun k => f (skip_idx j0 k)) + f (skip_idx j0 m')).
      rewrite (IH j0 f ltac:(lia)).
      replace (skip_idx j0 m') with (S m')
        by (unfold skip_idx; replace (Nat.ltb m' j0) with false by (symmetry; apply Nat.ltb_ge; lia); reflexivity).
      ring.
Qed.

Lemma lin_dep_gt_dim : forall (r m : nat) (M : nat -> nat -> R),
  (r < m)%nat ->
  exists c : nat -> R,
    (exists j : nat, (j < m)%nat /\ c j <> 0) /\
    forall i : nat, (i < r)%nat -> sum_fin m (fun j => c j * M i j) = 0.
Proof.
  induction r as [| r' IH]; intros m M Hrm.
  - exists (fun j => if Nat.eqb j 0 then 1 else 0). split.
    + exists 0%nat. split; [lia | cbn [Nat.eqb]; lra].
    + intros i Hi. lia.
  - destruct (find_nz m (fun j => M 0%nat j)) as [[j0 [Hj0 Hnz]] | Hall].
    + destruct m as [| m']; [lia |].
      set (M' := fun i k =>
        M (S i) (skip_idx j0 k) - (M (S i) j0 / M 0%nat j0) * M 0%nat (skip_idx j0 k)).
      destruct (IH m' M' ltac:(lia)) as [c' [[k0 [Hk0 Hck0]] Hort]].
      set (S0 := sum_fin m' (fun k => c' k * M 0%nat (skip_idx j0 k))).
      exists (fun j =>
        if Nat.eqb j j0
        then - S0 / M 0%nat j0
        else c' (if Nat.ltb j j0 then j else (j - 1)%nat)).
      split.
      * exists (skip_idx j0 k0). split.
        -- unfold skip_idx. destruct (Nat.ltb k0 j0) eqn:E;
             [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E]; lia.
        -- unfold skip_idx. destruct (Nat.ltb k0 j0) eqn:E.
           ++ apply Nat.ltb_lt in E.
              replace (Nat.eqb k0 j0) with false by (symmetry; apply Nat.eqb_neq; lia).
              replace (Nat.ltb k0 j0) with true by (symmetry; apply Nat.ltb_lt; lia).
              exact Hck0.
           ++ apply Nat.ltb_ge in E.
              replace (Nat.eqb (S k0) j0) with false by (symmetry; apply Nat.eqb_neq; lia).
              replace (Nat.ltb (S k0) j0) with false by (symmetry; apply Nat.ltb_ge; lia).
              replace (S k0 - 1)%nat with k0 by lia. exact Hck0.
      * intros i Hi. rewrite (sum_fin_skip m' j0 _ Hj0).
        destruct (Nat.eqb j0 j0) eqn:Ej0; [| rewrite Nat.eqb_refl in Ej0; discriminate Ej0].
        rewrite (sum_fin_ext m' _ (fun k => c' k * M i (skip_idx j0 k))).
        -- destruct i as [| i'].
           ++ fold S0. field. exact Hnz.
           ++ specialize (Hort i' ltac:(lia)).
              unfold M' in Hort.
              rewrite (sum_fin_ext m' _ (fun k =>
                c' k * M (S i') (skip_idx j0 k) -
                ((M (S i') j0 / M 0%nat j0) * (c' k * M 0%nat (skip_idx j0 k)))))
                in Hort by (intros; ring).
              assert (Hsub : forall n f g,
                sum_fin n (fun k => f k - g k) = sum_fin n f - sum_fin n g).
              { clear. intros n f g. induction n as [| n' IHn]; cbn [sum_fin]; [ring | rewrite IHn; ring]. }
              rewrite Hsub, sum_fin_scale_l in Hort.
              fold S0 in Hort.
              assert (Hsum_eq : sum_fin m' (fun k => c' k * M (S i') (skip_idx j0 k)) =
                (M (S i') j0 / M 0%nat j0) * S0) by lra.
              rewrite Hsum_eq. field. exact Hnz.
        -- intros k Hk. unfold skip_idx. destruct (Nat.ltb k j0) eqn:E.
           ++ apply Nat.ltb_lt in E.
              replace (Nat.eqb k j0) with false by (symmetry; apply Nat.eqb_neq; lia).
              replace (Nat.ltb k j0) with true by (symmetry; apply Nat.ltb_lt; lia).
              reflexivity.
           ++ apply Nat.ltb_ge in E.
              replace (Nat.eqb (S k) j0) with false by (symmetry; apply Nat.eqb_neq; lia).
              replace (Nat.ltb (S k) j0) with false by (symmetry; apply Nat.ltb_ge; lia).
              replace (S k - 1)%nat with k by lia. reflexivity.
    + destruct (IH m (fun i j => M (S i) j) ltac:(lia)) as [c [Hnz Hort]].
      exists c. split; [exact Hnz |].
      intros [| i'] Hi'.
      * rewrite (sum_fin_ext m _ (fun _ => 0)) by (intros j Hj; rewrite Hall by exact Hj; ring).
        apply sum_fin_0.
      * exact (Hort i' ltac:(lia)).
Qed.

Theorem mm_rank_lower_bound_n2 : forall n r : nat,
  (1 <= n)%nat -> mm_rank_le n r -> (n * n <= r)%nat.
Proof.
  intros n r Hn [alg Hval].
  destruct (Nat.le_gt_cases (n * n) r) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  destruct (lin_dep_gt_dim r (n * n)%nat (fun t col => bm_U alg t (col / n)%nat (col mod n)%nat) Hgt)
    as [c [[col0 [Hcol0 Hc0]] Horth]].
  set (A := fun p q => c (p * n + q)%nat).
  set (B := fun p q : nat => if Nat.eqb p q then 1 else 0).
  assert (Hi : (col0 / n < n)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hj : (col0 mod n < n)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hev0 : bilinear_eval n r alg A B (col0 / n)%nat (col0 mod n)%nat = 0).
  { unfold bilinear_eval.
    rewrite (sum_fin_ext r _ (fun _ => 0)); [apply sum_fin_0 |].
    intros t Ht. specialize (Horth t Ht).
    rewrite sum_fin_prod in Horth.
    assert (HA : sum_fin n (fun p => sum_fin n (fun q => bm_U alg t p q * A p q)) = 0).
    { rewrite <- Horth. apply sum_fin_ext. intros p Hp. apply sum_fin_ext. intros q Hq.
      destruct (div_mod_pair n n p q Hq) as [Hdp Hmq]. rewrite Hdp, Hmq. unfold A. ring. }
    rewrite HA. ring. }
  pose proof (Hval A B (col0 / n)%nat (col0 mod n)%nat Hi Hj) as Heq.
  rewrite Hev0 in Heq.
  unfold mat_mul, B in Heq.
  rewrite sum_fin_single with (a := (col0 mod n)%nat) in Heq;
    [| exact Hj | intros k Hk Hne; replace (Nat.eqb k (col0 mod n)) with false by (symmetry; apply Nat.eqb_neq; exact Hne); ring].
  rewrite Nat.eqb_refl in Heq. unfold A in Heq.
  rewrite (Nat.mul_comm (col0 / n)%nat n), <- Nat.Div0.div_mod in Heq.
  lra.
Qed.

Theorem omega_lower_bound_2 : forall w : R,
  omega_upper_bound w -> 2 <= w.
Proof.
  intros w Hw.
  destruct (Rle_lt_dec 2 w) as [H2w | Hlt]; [exact H2w |].
  exfalso.
  set (eps := (2 - w) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hw eps Heps) as [C [HC Hbd]].
  set (X := exp (ln (C + 1) / eps)).
  destruct (archimed X) as [HX _].
  assert (HX_pos : 0 < X) by (unfold X; apply exp_pos).
  set (n := (Z.to_nat (up X) + 1)%nat).
  assert (Hn1 : (1 <= n)%nat) by lia.
  assert (Hn_gt : X < INR n).
  { unfold n. rewrite plus_INR, INR_IZR_INZ, Z2Nat.id by (assert (0 < IZR (up X)) by lra; apply le_IZR; cbn [IZR]; lra).
    cbn [INR]. lra. }
  assert (Hn_pos : 0 < INR n) by lra.
  destruct (Hbd n Hn1) as [r [Hrk Hle]].
  pose proof (mm_rank_lower_bound_n2 n r Hn1 Hrk) as Hn2r.
  assert (Hr_ge : INR n * INR n <= INR r) by (rewrite <- mult_INR; apply le_INR; exact Hn2r).
  assert (Hn2_pow : INR n * INR n = Rpower (INR n) 2).
  { replace 2 with (INR 2) by (cbn [INR]; lra).
    unfold Rpower. rewrite <- (ln_pow_nat (INR n) 2 Hn_pos), exp_ln by (apply pow_lt; exact Hn_pos).
    cbn [pow]. ring. }
  assert (Hpow_le : Rpower (INR n) eps <= C).
  { assert (Hpos_div : 0 < Rpower (INR n) (w + eps)) by (unfold Rpower; apply exp_pos).
    apply Rle_trans with (Rpower (INR n) 2 / Rpower (INR n) (w + eps)).
    - replace (Rpower (INR n) eps) with (Rpower (INR n) 2 / Rpower (INR n) (w + eps)).
      + right; reflexivity.
      + unfold Rpower, eps.
        replace (2 * ln (INR n)) with ((w + (2 - w) / 2) * ln (INR n) + ((2 - w) / 2) * ln (INR n)) by field.
        rewrite exp_plus. field. pose proof (exp_pos ((w + (2 - w) / 2) * ln (INR n))). lra.
    - replace (Rpower (INR n) 2 / Rpower (INR n) (w + eps))
        with (Rpower (INR n) 2 * / Rpower (INR n) (w + eps)) by reflexivity.
      apply Rmult_le_reg_r with (Rpower (INR n) (w + eps)); [exact Hpos_div |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      rewrite <- Hn2_pow. exact (Rle_trans _ _ _ Hr_ge Hle). }
  assert (Hpow_gt : C + 1 < Rpower (INR n) eps).
  { assert (HC1 : 0 < C + 1) by lra.
    rewrite <- (exp_ln (C + 1) HC1).
    unfold Rpower. apply exp_increasing.
    replace (ln (C + 1)) with (eps * ln X).
    - apply Rmult_lt_compat_l; [exact Heps | apply ln_increasing; assumption].
    - unfold X. rewrite ln_exp. field. lra. }
  lra.
Qed.

Definition mm_omega_polyhedron (w : R) : list HalfSpace :=
  [ mk_halfspace [-1] (- w);
    mk_halfspace [1] w;
    mk_halfspace [-1] (-2);
    mk_halfspace [1] (ln 7 / ln 2) ].

Theorem mm_omega_polyhedron_feasible_iff : forall w : R,
  (exists u : R, in_polyhedron (mm_omega_polyhedron w) [u]) <->
  (2 <= w /\ w <= ln 7 / ln 2).
Proof.
  intros w. unfold mm_omega_polyhedron, in_polyhedron. split.
  - intros [u Hp].
    repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H end.
    unfold in_halfspace in *. cbn [hs_normal hs_rhs rdot] in *. lra.
  - intros [H2 H7]. exists w.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]).
    apply Forall_nil.
Qed.
