(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116q_MatrixMultOpenProblems.v — Four Open Problems in Matrix Multiplication
 *   and Bilinear Tensor Complexity:
 *   1. Exact 3x3 Matrix Multiplication Rank (Laderman 1976 23-product upper bound
 *      <= 23, Gaussian lower bound >= 9, open range [19..23] via P03e polyhedron)
 *   2. Rectangular Matrix Multiplication Exponent alpha (cyclic rank invariance
 *      R(<n,m,p>) = R(<m,p,n>), lower bound R(<n,m,p>) >= n*m, dual exponent
 *      alpha <= 1, conjectural alpha = 1)
 *   3. Border Rank vs. Exact Tensor Rank (2x2 upper-triangular Toeplitz map:
 *      border rank <= 2 via (a0 + eps*a1)(b0 + eps*b1) - a0*b0, exact rank = 3)
 *   4. Cohn-Umans Group-Theoretic Matrix Multiplication & Triple Product Property
 *      (TPP embeds matrix multiplication into finite group algebra C[G]; explicit
 *      S_3 TPP witness for <2,2,2> inside a group of order 6)
 *
 *  Re-export facade for:
 *    - [P116q_MatrixMultOpenProblemsLaderman]: 3x3 Laderman 23-product witness,
 *      Gaussian lower bound >= 9, and [bounded_val_polyhedron] open range.
 *    - [P116q_MatrixMultOpenProblemsRectangular]: rectangular bilinear rank,
 *      cyclic invariance, n*m lower bound, and dual exponent alpha <= 1.
 *    - [P116q_MatrixMultOpenProblemsBorderRank]: 2x2 upper-triangular Toeplitz
 *      border rank <= 2 vs. exact tensor rank = 3 separation.
 *    - [P116q_MatrixMultOpenProblemsCohnUmans]: finite group algebra, TPP
 *      embedding theorem, and order-6 S_3 witness for <2,2,2>.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116n_MatrixMultiplication.
From SBP Require Export P116q_MatrixMultOpenProblemsLaderman
                        P116q_MatrixMultOpenProblemsRectangular
                        P116q_MatrixMultOpenProblemsBorderRank
                        P116q_MatrixMultOpenProblemsCohnUmans.

Import ListNotations.
Open Scope R_scope.

(* Preserve qualified P116q_MatrixMultOpenProblems.<decl> extraction for HW specs. *)
Definition laderman_alg : BilinearMM :=
  P116q_MatrixMultOpenProblemsLaderman.laderman_alg.

Definition rect_mat_mul (n m p : nat) (A B : nat -> nat -> R) (i j : nat) : R :=
  P116q_MatrixMultOpenProblemsRectangular.rect_mat_mul n m p A B i j.

Definition rect_bilinear_eval (n m p r : nat) (alg : BilinearMM)
    (A B : nat -> nat -> R) (i j : nat) : R :=
  P116q_MatrixMultOpenProblemsRectangular.rect_bilinear_eval n m p r alg A B i j.

Definition rect_naive_alg (m p : nat) : BilinearMM :=
  P116q_MatrixMultOpenProblemsRectangular.rect_naive_alg m p.

Definition dual_exponent_polyhedron (alpha : R) : list HalfSpace :=
  P116q_MatrixMultOpenProblemsRectangular.dual_exponent_polyhedron alpha.

Definition toeplitz2_eval (a0 a1 b0 b1 : R) : R * R :=
  P116q_MatrixMultOpenProblemsBorderRank.toeplitz2_eval a0 a1 b0 b1.

Definition sum_t2_terms (ts : list Toeplitz2Term) (a0 a1 b0 b1 : R) : R * R :=
  P116q_MatrixMultOpenProblemsBorderRank.sum_t2_terms ts a0 a1 b0 b1.

Definition S3_group : FinGroup :=
  P116q_MatrixMultOpenProblemsCohnUmans.S3_group.

Definition group_alg_mul (Gr : FinGroup) (a b : g_car Gr -> R) (g : g_car Gr) : R :=
  P116q_MatrixMultOpenProblemsCohnUmans.group_alg_mul Gr a b g.

(* Preserve canonical Definition declarations for card-referenced anchors. *)
Definition satisfies_TPP (Gr : FinGroup) (S T U : list (g_car Gr)) : Prop :=
  P116q_MatrixMultOpenProblemsCohnUmans.satisfies_TPP Gr S T U.

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem laderman_3x3_valid : bilinear_mm_valid 3%nat 23%nat laderman_alg.
Proof. exact P116q_MatrixMultOpenProblemsLaderman.laderman_3x3_valid. Qed.

Theorem mm_rank_3x3_le_23 : mm_rank_le 3%nat 23%nat.
Proof. exact P116q_MatrixMultOpenProblemsLaderman.mm_rank_3x3_le_23. Qed.

Theorem mm_rank_3x3_bounds :
  (forall r : nat, mm_rank_le 3%nat r -> (9 <= r)%nat) /\ mm_rank_le 3%nat 23%nat.
Proof. exact P116q_MatrixMultOpenProblemsLaderman.mm_rank_3x3_bounds. Qed.

Theorem mm_3x3_rank_polyhedron_feasible_iff : forall r : R,
  (exists u : R, in_polyhedron (mm_3x3_rank_polyhedron r) [u]) <->
  (19 <= r /\ r <= 23).
Proof. exact P116q_MatrixMultOpenProblemsLaderman.mm_3x3_rank_polyhedron_feasible_iff. Qed.

Theorem rect_mm_naive_rank_le : forall n m p : nat,
  rect_mm_rank_le n m p (n * m * p)%nat.
Proof. exact P116q_MatrixMultOpenProblemsRectangular.rect_mm_naive_rank_le. Qed.

Theorem rect_mm_rank_cyclic : forall n m p r : nat,
  rect_mm_rank_le n m p r -> rect_mm_rank_le m p n r.
Proof. exact P116q_MatrixMultOpenProblemsRectangular.rect_mm_rank_cyclic. Qed.

Theorem rect_mm_rank_lower_bound_nm : forall n m p r : nat,
  (1 <= p)%nat -> rect_mm_rank_le n m p r -> (n * m <= r)%nat.
Proof. exact P116q_MatrixMultOpenProblemsRectangular.rect_mm_rank_lower_bound_nm. Qed.

Theorem alpha_upper_bound_1 : forall alpha : R,
  dual_mm_exponent_ge alpha -> alpha <= 1.
Proof. exact P116q_MatrixMultOpenProblemsRectangular.alpha_upper_bound_1. Qed.

Theorem dual_exponent_polyhedron_feasible_iff : forall alpha : R,
  (exists u : R, in_polyhedron (dual_exponent_polyhedron alpha) [u]) <->
  (0 <= alpha /\ alpha <= 1).
Proof. exact P116q_MatrixMultOpenProblemsRectangular.dual_exponent_polyhedron_feasible_iff. Qed.

Theorem toeplitz2_border_rank_le_2 : toeplitz2_border_rank_le 2%nat.
Proof. exact P116q_MatrixMultOpenProblemsBorderRank.toeplitz2_border_rank_le_2. Qed.

Theorem toeplitz2_exact_rank_le_3 : toeplitz2_rank_le 3%nat.
Proof. exact P116q_MatrixMultOpenProblemsBorderRank.toeplitz2_exact_rank_le_3. Qed.

Theorem toeplitz2_exact_rank_gt_2 : ~ toeplitz2_rank_le 2%nat.
Proof. exact P116q_MatrixMultOpenProblemsBorderRank.toeplitz2_exact_rank_gt_2. Qed.

Theorem toeplitz2_gap_witnessed : border_rank_gap_conjecture.
Proof. exact P116q_MatrixMultOpenProblemsBorderRank.toeplitz2_gap_witnessed. Qed.

Theorem cohn_umans_tpp_embeds_mm :
  forall (Gr : FinGroup) (S T U : list (g_car Gr))
         (A B : g_car Gr -> g_car Gr -> R),
  satisfies_TPP Gr S T U ->
  let a_G := fun g : g_car Gr =>
    sum_list S (fun s => sum_list T (fun t =>
      if g_eqb Gr (g_mul Gr s (g_inv Gr t)) g then A s t else 0)) in
  let b_G := fun g : g_car Gr =>
    sum_list T (fun t' => sum_list U (fun u' =>
      if g_eqb Gr (g_mul Gr t' (g_inv Gr u')) g then B t' u' else 0)) in
  forall s u, In s S -> In u U ->
    group_alg_mul Gr a_G b_G (g_mul Gr s (g_inv Gr u)) =
    sum_list T (fun t => A s t * B t u).
Proof. exact P116q_MatrixMultOpenProblemsCohnUmans.cohn_umans_tpp_embeds_mm. Qed.

Theorem s3_tpp_2x2x2 :
  satisfies_TPP S3_group [s3_e; s3_12] [s3_e; s3_13] [s3_e; s3_23].
Proof. exact P116q_MatrixMultOpenProblemsCohnUmans.s3_tpp_2x2x2. Qed.

Theorem tpp_capacity_polyhedron_feasible_iff : forall lb cap ub : R,
  (exists u : R, in_polyhedron (tpp_capacity_polyhedron lb cap ub) [u]) <->
  (lb <= cap /\ cap <= ub).
Proof. exact P116q_MatrixMultOpenProblemsCohnUmans.tpp_capacity_polyhedron_feasible_iff. Qed.
