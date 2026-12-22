(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116n_MatrixMultiplication.v — Matrix Multiplication Exponent omega:
 *   Bilinear Rank Framework, Schoolbook n^3 Upper Bound, Strassen 2x2 Rank <= 7
 *   (Matching [N13a_KuttakaSolverLine.rmat2_mul]), Kronecker Submultiplicativity,
 *   Strassen Upper Bound omega <= ln 7 / ln 2 < 31/11 < 3, Gaussian-Elimination
 *   Lower Bound R(<n,n,n>) >= n^2 & omega >= 2, and P03e Exponent Polyhedron.
 *
 *  Re-export facade for:
 *    - [P116n_MatrixMultiplicationCore]: finite sums ([sum_fin]), bilinear
 *      rank model ([BilinearMM], [bilinear_eval], [mm_rank_le]), schoolbook
 *      n^3 bound, and Strassen 2x2 algorithm matching [N13a.rmat2_mul].
 *    - [P116n_MatrixMultiplicationBounds]: Kronecker submultiplicativity,
 *      rank monotonicity, Strassen exponent bound [omega <= ln 7 / ln 2],
 *      Gaussian-elimination lower bound [R(<n,n,n>) >= n^2] and [omega >= 2],
 *      and [P03e] exponent polyhedron.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import List Reals.
From SBP Require Import N13a_KuttakaSolverLine N33_TensorGeometryLine
                        P03e_HalfSpacePolyhedron.
From SBP Require Export P116n_MatrixMultiplicationCore
                        P116n_MatrixMultiplicationBounds.

Import ListNotations.
Open Scope R_scope.

(* Preserve qualified P116n_MatrixMultiplication.<decl> resolution for HW specs. *)
Notation mat_mul := P116n_MatrixMultiplicationCore.mat_mul (only parsing).
Notation bilinear_eval := P116n_MatrixMultiplicationCore.bilinear_eval (only parsing).
Notation strassen_alg := P116n_MatrixMultiplicationCore.strassen_alg (only parsing).

(* Preserve qualified P116n_MatrixMultiplication.<decl> resolution for card anchors. *)
Definition mm_rank_le (n r : nat) : Prop :=
  P116n_MatrixMultiplicationCore.mm_rank_le n r.

Definition mm_omega_eq_2_conjecture : Prop := omega_upper_bound 2.

Theorem mm_naive_rank_le : forall n : nat, mm_rank_le n (n * n * n)%nat.
Proof. exact P116n_MatrixMultiplicationCore.mm_naive_rank_le. Qed.

Theorem mm_rank_2x2_le_7 : mm_rank_le 2%nat 7%nat.
Proof. exact P116n_MatrixMultiplicationCore.mm_rank_2x2_le_7. Qed.

Theorem strassen_matches_rmat2_mul : forall A B : rmat2,
  mk_rmat2
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 0%nat 0%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 0%nat 1%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 1%nat 0%nat)
    (bilinear_eval 2%nat 7%nat strassen_alg (rmat2_fun A) (rmat2_fun B) 1%nat 1%nat) =
  rmat2_mul A B.
Proof. exact P116n_MatrixMultiplicationCore.strassen_matches_rmat2_mul. Qed.

Theorem mm_rank_submult : forall n m r s : nat,
  mm_rank_le n r -> mm_rank_le m s -> mm_rank_le (n * m)%nat (r * s)%nat.
Proof. exact P116n_MatrixMultiplicationBounds.mm_rank_submult. Qed.

Theorem strassen_omega_upper_bound : omega_upper_bound (ln 7 / ln 2).
Proof. exact P116n_MatrixMultiplicationBounds.strassen_omega_upper_bound. Qed.

Lemma lin_dep_gt_dim : forall (r m : nat) (M : nat -> nat -> R),
  (r < m)%nat ->
  exists c : nat -> R,
    (exists j : nat, (j < m)%nat /\ c j <> 0) /\
    forall i : nat, (i < r)%nat -> sum_fin m (fun j => c j * M i j) = 0.
Proof. exact P116n_MatrixMultiplicationBounds.lin_dep_gt_dim. Qed.

Theorem mm_rank_lower_bound_n2 : forall n r : nat,
  (1 <= n)%nat -> mm_rank_le n r -> (n * n <= r)%nat.
Proof. exact P116n_MatrixMultiplicationBounds.mm_rank_lower_bound_n2. Qed.

Theorem omega_lower_bound_2 : forall w : R,
  omega_upper_bound w -> 2 <= w.
Proof. exact P116n_MatrixMultiplicationBounds.omega_lower_bound_2. Qed.

Theorem mm_omega_polyhedron_feasible_iff : forall w : R,
  (exists u : R, in_polyhedron (mm_omega_polyhedron w) [u]) <->
  (2 <= w /\ w <= ln 7 / ln 2).
Proof. exact P116n_MatrixMultiplicationBounds.mm_omega_polyhedron_feasible_iff. Qed.
