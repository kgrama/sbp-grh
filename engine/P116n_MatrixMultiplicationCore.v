(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116n_MatrixMultiplicationCore.v — Matrix Multiplication Core Model:
 *   Finite Sums, Bilinear Tensor Rank Framework, Schoolbook n^3 Upper Bound,
 *   and Strassen 2x2 Rank <= 7 (Matching [N13a_KuttakaSolverLine.rmat2_mul]).
 *
 *  Composes:
 *    - N13a_KuttakaSolverLine (`rmat2`, `mk_rmat2`, `rmat2_mul`, `rm11`, `rm12`, `rm21`, `rm22`)
 *    - N33_TensorGeometryLine (`Tensor02_n`, `is_bilinear_02`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N13a_KuttakaSolverLine N33_TensorGeometryLine.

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
