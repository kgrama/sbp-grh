(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116q_MatrixMultOpenProblemsLaderman.v — Exact 3x3 Matrix Multiplication
 *   Rank (Laderman 1976 23-product upper bound <= 23, Gaussian lower bound
 *   >= 9, open range [19..23] via P03e polyhedron).
 *
 *  Also provides [bounded_val_polyhedron] and
 *  [bounded_val_polyhedron_feasible_iff] shared by the companion modules.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter],
 *  zero [Conjecture], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Rpower Lra.
From SBP Require Import P03e_HalfSpacePolyhedron P116n_MatrixMultiplication.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT 3x3 MATRIX MULTIPLICATION RANK (LADERMAN <= 23, OPEN 19..23)     *)
(** ========================================================================= *)

Definition laderman_U (t p q : nat) : R :=
  match t with
  | 0%nat => match p, q with
             | 0%nat, 0%nat | 0%nat, 1%nat | 0%nat, 2%nat => 1
             | 1%nat, 0%nat | 1%nat, 1%nat | 2%nat, 1%nat | 2%nat, 2%nat => -1
             | _, _ => 0 end
  | 1%nat => match p, q with
             | 0%nat, 0%nat => 1 | 1%nat, 0%nat => -1 | _, _ => 0 end
  | 2%nat => match p, q with | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 3%nat => match p, q with
             | 0%nat, 0%nat => -1 | 1%nat, 0%nat | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 4%nat => match p, q with
             | 1%nat, 0%nat | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 5%nat => match p, q with | 0%nat, 0%nat => 1 | _, _ => 0 end
  | 6%nat => match p, q with
             | 0%nat, 0%nat => -1 | 2%nat, 0%nat | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 7%nat => match p, q with
             | 0%nat, 0%nat => -1 | 2%nat, 0%nat => 1 | _, _ => 0 end
  | 8%nat => match p, q with
             | 2%nat, 0%nat | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 9%nat => match p, q with
             | 0%nat, 0%nat | 0%nat, 1%nat | 0%nat, 2%nat => 1
             | 1%nat, 1%nat | 1%nat, 2%nat | 2%nat, 0%nat | 2%nat, 1%nat => -1
             | _, _ => 0 end
  | 10%nat => match p, q with | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 11%nat => match p, q with
              | 0%nat, 2%nat => -1 | 2%nat, 1%nat | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 12%nat => match p, q with
              | 0%nat, 2%nat => 1 | 2%nat, 2%nat => -1 | _, _ => 0 end
  | 13%nat => match p, q with | 0%nat, 2%nat => 1 | _, _ => 0 end
  | 14%nat => match p, q with
              | 2%nat, 1%nat | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 15%nat => match p, q with
              | 0%nat, 2%nat => -1 | 1%nat, 1%nat | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 16%nat => match p, q with
              | 0%nat, 2%nat => 1 | 1%nat, 2%nat => -1 | _, _ => 0 end
  | 17%nat => match p, q with
              | 1%nat, 1%nat | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 18%nat => match p, q with | 0%nat, 1%nat => 1 | _, _ => 0 end
  | 19%nat => match p, q with | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 20%nat => match p, q with | 1%nat, 0%nat => 1 | _, _ => 0 end
  | 21%nat => match p, q with | 2%nat, 0%nat => 1 | _, _ => 0 end
  | 22%nat => match p, q with | 2%nat, 2%nat => 1 | _, _ => 0 end
  | _ => 0
  end.

Definition laderman_V (t p q : nat) : R :=
  match t with
  | 0%nat => match p, q with | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 1%nat => match p, q with
             | 0%nat, 1%nat => -1 | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 2%nat => match p, q with
             | 0%nat, 0%nat | 1%nat, 1%nat | 1%nat, 2%nat | 2%nat, 0%nat => -1
             | 0%nat, 1%nat | 1%nat, 0%nat | 2%nat, 2%nat => 1
             | _, _ => 0 end
  | 3%nat => match p, q with
             | 0%nat, 0%nat | 1%nat, 1%nat => 1 | 0%nat, 1%nat => -1 | _, _ => 0 end
  | 4%nat => match p, q with
             | 0%nat, 0%nat => -1 | 0%nat, 1%nat => 1 | _, _ => 0 end
  | 5%nat => match p, q with | 0%nat, 0%nat => 1 | _, _ => 0 end
  | 6%nat => match p, q with
             | 0%nat, 0%nat | 1%nat, 2%nat => 1 | 0%nat, 2%nat => -1 | _, _ => 0 end
  | 7%nat => match p, q with
             | 0%nat, 2%nat => 1 | 1%nat, 2%nat => -1 | _, _ => 0 end
  | 8%nat => match p, q with
             | 0%nat, 0%nat => -1 | 0%nat, 2%nat => 1 | _, _ => 0 end
  | 9%nat => match p, q with | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 10%nat => match p, q with
              | 0%nat, 0%nat | 1%nat, 1%nat | 1%nat, 2%nat | 2%nat, 0%nat => -1
              | 0%nat, 2%nat | 1%nat, 0%nat | 2%nat, 1%nat => 1
              | _, _ => 0 end
  | 11%nat => match p, q with
              | 1%nat, 1%nat | 2%nat, 0%nat => 1 | 2%nat, 1%nat => -1 | _, _ => 0 end
  | 12%nat => match p, q with
              | 1%nat, 1%nat => 1 | 2%nat, 1%nat => -1 | _, _ => 0 end
  | 13%nat => match p, q with | 2%nat, 0%nat => 1 | _, _ => 0 end
  | 14%nat => match p, q with
              | 2%nat, 0%nat => -1 | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 15%nat => match p, q with
              | 1%nat, 2%nat | 2%nat, 0%nat => 1 | 2%nat, 2%nat => -1 | _, _ => 0 end
  | 16%nat => match p, q with
              | 1%nat, 2%nat => 1 | 2%nat, 2%nat => -1 | _, _ => 0 end
  | 17%nat => match p, q with
              | 2%nat, 0%nat => -1 | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 18%nat => match p, q with | 1%nat, 0%nat => 1 | _, _ => 0 end
  | 19%nat => match p, q with | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 20%nat => match p, q with | 0%nat, 2%nat => 1 | _, _ => 0 end
  | 21%nat => match p, q with | 0%nat, 1%nat => 1 | _, _ => 0 end
  | 22%nat => match p, q with | 2%nat, 2%nat => 1 | _, _ => 0 end
  | _ => 0
  end.

Definition laderman_W (t i j : nat) : R :=
  match t with
  | 0%nat => match i, j with | 0%nat, 1%nat => 1 | _, _ => 0 end
  | 1%nat => match i, j with | 1%nat, 0%nat | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 2%nat => match i, j with | 1%nat, 0%nat => 1 | _, _ => 0 end
  | 3%nat => match i, j with | 0%nat, 1%nat | 1%nat, 0%nat | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 4%nat => match i, j with | 0%nat, 1%nat | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 5%nat => match i, j with
             | 0%nat, 0%nat | 0%nat, 1%nat | 0%nat, 2%nat
             | 1%nat, 0%nat | 1%nat, 1%nat
             | 2%nat, 0%nat | 2%nat, 2%nat => 1
             | _, _ => 0 end
  | 6%nat => match i, j with | 0%nat, 2%nat | 2%nat, 0%nat | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 7%nat => match i, j with | 2%nat, 0%nat | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 8%nat => match i, j with | 0%nat, 2%nat | 2%nat, 2%nat => 1 | _, _ => 0 end
  | 9%nat => match i, j with | 0%nat, 2%nat => 1 | _, _ => 0 end
  | 10%nat => match i, j with | 2%nat, 0%nat => 1 | _, _ => 0 end
  | 11%nat => match i, j with | 0%nat, 1%nat | 2%nat, 0%nat | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 12%nat => match i, j with | 2%nat, 0%nat | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 13%nat => match i, j with
              | 0%nat, 0%nat | 0%nat, 1%nat | 0%nat, 2%nat
              | 1%nat, 0%nat | 1%nat, 2%nat
              | 2%nat, 0%nat | 2%nat, 1%nat => 1
              | _, _ => 0 end
  | 14%nat => match i, j with | 0%nat, 1%nat | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 15%nat => match i, j with | 0%nat, 2%nat | 1%nat, 0%nat | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 16%nat => match i, j with | 1%nat, 0%nat | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 17%nat => match i, j with | 0%nat, 2%nat | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 18%nat => match i, j with | 0%nat, 0%nat => 1 | _, _ => 0 end
  | 19%nat => match i, j with | 1%nat, 1%nat => 1 | _, _ => 0 end
  | 20%nat => match i, j with | 1%nat, 2%nat => 1 | _, _ => 0 end
  | 21%nat => match i, j with | 2%nat, 1%nat => 1 | _, _ => 0 end
  | 22%nat => match i, j with | 2%nat, 2%nat => 1 | _, _ => 0 end
  | _ => 0
  end.

Definition laderman_alg : BilinearMM :=
  mk_bilinear_mm laderman_U laderman_V laderman_W.

Theorem laderman_3x3_valid : bilinear_mm_valid 3%nat 23%nat laderman_alg.
Proof.
  intros A B i j Hi Hj.
  unfold bilinear_eval, mat_mul, laderman_alg. cbn [bm_U bm_V bm_W].
  destruct i as [| [| [| i']]]; try lia;
  destruct j as [| [| [| j']]]; try lia;
  cbn [sum_fin laderman_U laderman_V laderman_W]; ring.
Qed.

Theorem mm_rank_3x3_le_23 : mm_rank_le 3%nat 23%nat.
Proof. exists laderman_alg. exact laderman_3x3_valid. Qed.

Theorem mm_rank_3x3_bounds :
  (forall r : nat, mm_rank_le 3%nat r -> (9 <= r)%nat) /\ mm_rank_le 3%nat 23%nat.
Proof.
  split.
  - intros r Hr. change 9%nat with (3 * 3)%nat.
    apply mm_rank_lower_bound_n2; [lia | exact Hr].
  - exact mm_rank_3x3_le_23.
Qed.

(** Open conjecture window for the exact bilinear rank of 3x3 matrix
    multiplication over Q/R: 19 <= R(<3,3,3>) <= 23. *)
Definition mm_3x3_exact_rank_open_range (r : nat) : Prop :=
  (19 <= r /\ r <= 23)%nat.

Definition bounded_val_polyhedron (lo hi val : R) : list HalfSpace :=
  [ mk_halfspace [1] hi; mk_halfspace [- 1] (- lo);
    mk_halfspace [1] val; mk_halfspace [- 1] (- val) ].

Lemma bounded_val_polyhedron_feasible_iff : forall lo hi val : R,
  (exists u : R, in_polyhedron (bounded_val_polyhedron lo hi val) [u]) <->
  (lo <= val /\ val <= hi).
Proof.
  intros lo hi val. split.
  - intros [u Hp]. unfold in_polyhedron, bounded_val_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 Hp3]; subst.
    inversion Hp3 as [| ? ? H4 _]; subst.
    unfold in_halfspace in H1, H2, H3, H4;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4. lra.
  - intros [Hlo Hhi]. exists val.
    unfold in_polyhedron, bounded_val_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil.
Qed.

Definition mm_3x3_rank_polyhedron (r : R) : list HalfSpace :=
  bounded_val_polyhedron 19 23 r.

Theorem mm_3x3_rank_polyhedron_feasible_iff : forall r : R,
  (exists u : R, in_polyhedron (mm_3x3_rank_polyhedron r) [u]) <->
  (19 <= r /\ r <= 23).
Proof. intros r. apply bounded_val_polyhedron_feasible_iff. Qed.
