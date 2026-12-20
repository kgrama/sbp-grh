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
 *  Composes:
 *    - P03e_HalfSpacePolyhedron (`HalfSpace`, `mk_halfspace`, `in_polyhedron`)
 *    - P116n_MatrixMultiplication (`sum_fin`, `BilinearMM`, `bilinear_eval`,
 *                                  `bilinear_mm_valid`, `mm_rank_le`, `mm_rank_lower_bound_n2`)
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

(** ========================================================================= *)
(** 2. RECTANGULAR MATRIX MULTIPLICATION EXPONENT alpha & CYCLIC INVARIANCE   *)
(** ========================================================================= *)

Definition rect_mat_mul (n m p : nat) (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin m (fun k => A i k * B k j).

Definition rect_bilinear_eval (n m p r : nat) (alg : BilinearMM)
    (A B : nat -> nat -> R) (i j : nat) : R :=
  sum_fin r (fun t =>
    bm_W alg t i j *
    sum_fin n (fun a => sum_fin m (fun b => bm_U alg t a b * A a b)) *
    sum_fin m (fun b => sum_fin p (fun c => bm_V alg t b c * B b c))).

Definition rect_bilinear_mm_valid (n m p r : nat) (alg : BilinearMM) : Prop :=
  forall (A B : nat -> nat -> R) (i j : nat),
    (i < n)%nat -> (j < p)%nat ->
    rect_bilinear_eval n m p r alg A B i j = rect_mat_mul n m p A B i j.

Definition rect_mm_rank_le (n m p r : nat) : Prop :=
  exists alg : BilinearMM, rect_bilinear_mm_valid n m p r alg.

Definition rect_naive_alg (m p : nat) : BilinearMM :=
  mk_bilinear_mm
    (fun t a b =>
       let ij := (t / m)%nat in
       let k0 := (t mod m)%nat in
       let i0 := (ij / p)%nat in
       if (Nat.eqb a i0 && Nat.eqb b k0)%bool then 1 else 0)
    (fun t b c =>
       let ij := (t / m)%nat in
       let k0 := (t mod m)%nat in
       let j0 := (ij mod p)%nat in
       if (Nat.eqb b k0 && Nat.eqb c j0)%bool then 1 else 0)
    (fun t i j =>
       let ij := (t / m)%nat in
       let i0 := (ij / p)%nat in
       let j0 := (ij mod p)%nat in
       if (Nat.eqb i i0 && Nat.eqb j j0)%bool then 1 else 0).

Theorem rect_mm_naive_rank_le : forall n m p : nat,
  rect_mm_rank_le n m p (n * m * p)%nat.
Proof.
  intros n m p. exists (rect_naive_alg m p). intros A B i j Hi Hj.
  unfold rect_bilinear_eval, rect_mat_mul.
  replace (n * m * p)%nat with ((n * p) * m)%nat by lia.
  rewrite sum_fin_prod.
  rewrite (sum_fin_ext (n * p)%nat _ (fun ij =>
    sum_fin m (fun k0 =>
      (if (Nat.eqb i (ij / p)%nat && Nat.eqb j (ij mod p)%nat)%bool then 1 else 0) *
      (A (ij / p)%nat k0) * (B k0 (ij mod p)%nat)))).
  - rewrite sum_fin_prod, sum_fin_single with (a := i).
    + rewrite sum_fin_single with (a := j).
      * destruct (div_mod_pair p p i j Hj) as [Hd Hm].
        rewrite Hd, Hm, !Nat.eqb_refl. cbn [andb].
        apply sum_fin_ext. intros k _. ring.
      * exact Hj.
      * intros j' Hj' Hne.
        destruct (div_mod_pair p p i j' Hj') as [Hd Hm].
        rewrite Hd, Hm, Nat.eqb_refl.
        replace (Nat.eqb j j') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext m _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
    + exact Hi.
    + intros i' Hi' Hne.
      rewrite (sum_fin_ext p _ (fun _ => 0)).
      * apply sum_fin_0.
      * intros j' Hj'.
        destruct (div_mod_pair p p i' j' Hj') as [Hd Hm].
        rewrite Hd.
        replace (Nat.eqb i i') with false by (symmetry; apply Nat.eqb_neq; lia).
        cbn [andb].
        rewrite (sum_fin_ext m _ (fun _ => 0)) by (intros; ring).
        apply sum_fin_0.
  - intros ij Hij. apply sum_fin_ext. intros k0 Hk0.
    destruct (div_mod_pair m m ij k0 Hk0) as [Hd Hm].
    unfold rect_naive_alg; cbn [bm_U bm_V bm_W]. rewrite Hd, Hm.
    set (i0 := (ij / p)%nat). set (j0 := (ij mod p)%nat).
    assert (Hppos : (p <> 0)%nat) by lia.
    assert (Hi0 : (i0 < n)%nat) by (unfold i0; apply Nat.Div0.div_lt_upper_bound; lia).
    assert (Hj0 : (j0 < p)%nat) by (unfold j0; apply Nat.mod_upper_bound; exact Hppos).
    assert (HU : sum_fin n (fun a => sum_fin m (fun b =>
                   (if (Nat.eqb a i0 && Nat.eqb b k0)%bool then 1 else 0) * A a b)) = A i0 k0).
    { rewrite (sum_fin_single n i0 _ Hi0).
      - rewrite (sum_fin_single m k0 _ Hk0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros b' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb b' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros a' _ Hne. rewrite (sum_fin_ext m _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros b' _. replace (Nat.eqb a' i0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    assert (HV : sum_fin m (fun b => sum_fin p (fun c =>
                   (if (Nat.eqb b k0 && Nat.eqb c j0)%bool then 1 else 0) * B b c)) = B k0 j0).
    { rewrite (sum_fin_single m k0 _ Hk0).
      - rewrite (sum_fin_single p j0 _ Hj0).
        + rewrite !Nat.eqb_refl. cbn [andb]. ring.
        + intros c' _ Hne. rewrite Nat.eqb_refl.
          replace (Nat.eqb c' j0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring.
      - intros b' _ Hne. rewrite (sum_fin_ext p _ (fun _ => 0)).
        + apply sum_fin_0.
        + intros c' _. replace (Nat.eqb b' k0) with false by (symmetry; apply Nat.eqb_neq; lia).
          cbn [andb]. ring. }
    rewrite HU, HV. ring.
Qed.

Lemma rect_tensor_delta : forall n m p r alg a' b' a b c' c,
  rect_bilinear_mm_valid n m p r alg ->
  (a' < n)%nat -> (b' < m)%nat ->
  (a < n)%nat -> (b < m)%nat ->
  (c' < p)%nat -> (c < p)%nat ->
  sum_fin r (fun t => bm_W alg t a' c' * bm_U alg t a b * bm_V alg t b' c) =
  (if (Nat.eqb a' a && Nat.eqb c' c && Nat.eqb b b')%bool then 1 else 0).
Proof.
  intros n m p r alg a' b' a b c' c Hval Ha' Hb' Ha Hb Hc' Hc.
  set (E1 := fun x y : nat => if (Nat.eqb x a && Nat.eqb y b)%bool then 1 else 0).
  set (E2 := fun x y : nat => if (Nat.eqb x b' && Nat.eqb y c)%bool then 1 else 0).
  pose proof (Hval E1 E2 a' c' Ha' Hc') as Hev.
  assert (HU : forall t,
    sum_fin n (fun x => sum_fin m (fun y => bm_U alg t x y * E1 x y)) = bm_U alg t a b).
  { intros t. rewrite (sum_fin_single n a _ Ha).
    - rewrite (sum_fin_single m b _ Hb).
      + unfold E1. rewrite !Nat.eqb_refl. cbn [andb]. ring.
      + intros y _ Hne. unfold E1. rewrite Nat.eqb_refl.
        replace (Nat.eqb y b) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring.
    - intros x _ Hne. rewrite (sum_fin_ext m _ (fun _ => 0)).
      + apply sum_fin_0.
      + intros y _. unfold E1.
        replace (Nat.eqb x a) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring. }
  assert (HV : forall t,
    sum_fin m (fun x => sum_fin p (fun y => bm_V alg t x y * E2 x y)) = bm_V alg t b' c).
  { intros t. rewrite (sum_fin_single m b' _ Hb').
    - rewrite (sum_fin_single p c _ Hc).
      + unfold E2. rewrite !Nat.eqb_refl. cbn [andb]. ring.
      + intros y _ Hne. unfold E2. rewrite Nat.eqb_refl.
        replace (Nat.eqb y c) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring.
    - intros x _ Hne. rewrite (sum_fin_ext p _ (fun _ => 0)).
      + apply sum_fin_0.
      + intros y _. unfold E2.
        replace (Nat.eqb x b') with false by (symmetry; apply Nat.eqb_neq; exact Hne).
        cbn [andb]. ring. }
  unfold rect_bilinear_eval in Hev.
  rewrite (sum_fin_ext r _ (fun t => bm_W alg t a' c' * bm_U alg t a b * bm_V alg t b' c))
    in Hev by (intros t _; rewrite HU, HV; reflexivity).
  rewrite Hev. unfold rect_mat_mul, E1, E2.
  rewrite (sum_fin_single m b _ Hb).
  - rewrite Nat.eqb_refl.
    destruct (Nat.eqb b b') eqn:Ebb, (Nat.eqb a' a) eqn:Eaa, (Nat.eqb c' c) eqn:Ecc;
      cbn [andb]; ring.
  - intros k _ Hne.
    replace (Nat.eqb k b) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
    rewrite (andb_false_r (Nat.eqb a' a)). ring.
Qed.

(** Cyclic symmetry of rectangular matrix multiplication rank:
    R(<n, m, p>) = R(<m, p, n>) via cycling tensor factors (U, V, W) -> (V, W, U). *)
Theorem rect_mm_rank_cyclic : forall n m p r : nat,
  rect_mm_rank_le n m p r -> rect_mm_rank_le m p n r.
Proof.
  intros n m p r [alg Hval].
  exists (mk_bilinear_mm
            (fun t b c => bm_V alg t b c)
            (fun t c a => bm_W alg t a c)
            (fun t b a => bm_U alg t a b)).
  intros A B i j Hi Hj.
  unfold rect_bilinear_eval, rect_mat_mul; cbn [bm_U bm_V bm_W].
  rewrite (sum_fin_ext r _ (fun t =>
    sum_fin m (fun x => sum_fin p (fun y =>
      sum_fin p (fun z => sum_fin n (fun w =>
        (bm_W alg t w z * bm_U alg t j i * bm_V alg t x y) * (A x y * B z w))))))).
  - rewrite sum_fin_swap. rewrite (sum_fin_ext m _ (fun x =>
      sum_fin p (fun y => sum_fin p (fun z => sum_fin n (fun w =>
        sum_fin r (fun t =>
          (bm_W alg t w z * bm_U alg t j i * bm_V alg t x y) * (A x y * B z w))))))).
    + rewrite (sum_fin_single m i _ Hi).
      * rewrite (sum_fin_ext p _ (fun y => sum_fin p (fun z => sum_fin n (fun w =>
          sum_fin r (fun t => bm_W alg t w z * bm_U alg t j i * bm_V alg t i y) * (A i y * B z w))))).
        -- apply sum_fin_ext. intros y Hy.
           rewrite (sum_fin_single p y _ Hy).
           ++ rewrite (sum_fin_single n j _ Hj).
              ** rewrite (rect_tensor_delta n m p r alg j i j i y y Hval Hj Hi Hj Hi Hy Hy).
                 rewrite !Nat.eqb_refl. cbn [andb]. ring.
              ** intros w Hw Hne.
                 rewrite (rect_tensor_delta n m p r alg w i j i y y Hval Hw Hi Hj Hi Hy Hy).
                 replace (Nat.eqb w j) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
                 cbn [andb]. ring.
           ++ intros z Hz Hne. rewrite (sum_fin_ext n _ (fun _ => 0)).
              ** apply sum_fin_0.
              ** intros w Hw.
                 rewrite (rect_tensor_delta n m p r alg w i j i z y Hval Hw Hi Hj Hi Hz Hy).
                 replace (Nat.eqb z y) with false by (symmetry; apply Nat.eqb_neq; exact Hne).
                 rewrite Bool.andb_false_r. cbn [andb]. ring.
        -- intros y Hy. apply sum_fin_ext. intros z Hz. apply sum_fin_ext. intros w Hw.
           rewrite <- sum_fin_scale_r. reflexivity.
      * intros x Hx Hne.
        rewrite (sum_fin_ext p _ (fun _ => 0)); [apply sum_fin_0 |].
        intros y Hy. rewrite (sum_fin_ext p _ (fun _ => 0)); [apply sum_fin_0 |].
        intros z Hz. rewrite (sum_fin_ext n _ (fun _ => 0)); [apply sum_fin_0 |].
        intros w Hw.
        rewrite sum_fin_scale_r.
        rewrite (rect_tensor_delta n m p r alg w x j i z y Hval Hw Hx Hj Hi Hz Hy).
        replace (Nat.eqb i x) with false by (symmetry; apply Nat.eqb_neq; lia).
        rewrite Bool.andb_false_r. ring.
    + intros x _. rewrite sum_fin_swap. apply sum_fin_ext. intros y _.
      rewrite sum_fin_swap. apply sum_fin_ext. intros z _.
      rewrite sum_fin_swap. reflexivity.
  - intros t _.
    rewrite <- (sum_fin_scale_l m (bm_U alg t j i)), <- sum_fin_scale_r.
    apply sum_fin_ext. intros x _.
    rewrite <- (sum_fin_scale_l p (bm_U alg t j i)), <- sum_fin_scale_r.
    apply sum_fin_ext. intros y _.
    rewrite <- (sum_fin_scale_l p (bm_U alg t j i * (bm_V alg t x y * A x y))).
    apply sum_fin_ext. intros z _.
    rewrite <- (sum_fin_scale_l n (bm_U alg t j i * (bm_V alg t x y * A x y))).
    apply sum_fin_ext. intros w _. ring.
Qed.

Theorem rect_mm_rank_lower_bound_nm : forall n m p r : nat,
  (1 <= p)%nat -> rect_mm_rank_le n m p r -> (n * m <= r)%nat.
Proof.
  intros n m p r Hp [alg Hval].
  destruct (Nat.le_gt_cases (n * m) r) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  assert (Hm_pos : (1 <= m)%nat) by (destruct m; [lia | lia]).
  destruct (lin_dep_gt_dim r (n * m)%nat (fun t col => bm_U alg t (col / m)%nat (col mod m)%nat) Hgt)
    as [c [[col0 [Hcol0 Hc0]] Horth]].
  set (A := fun a b => c (a * m + b)%nat).
  set (i0 := (col0 / m)%nat).
  set (k0 := (col0 mod m)%nat).
  set (B := fun k j : nat => if (Nat.eqb k k0 && Nat.eqb j 0)%bool then 1 else 0).
  assert (Hi0 : (i0 < n)%nat) by (unfold i0; apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Hk0 : (k0 < m)%nat) by (unfold k0; apply Nat.mod_upper_bound; lia).
  assert (Hev0 : rect_bilinear_eval n m p r alg A B i0 0%nat = 0).
  { unfold rect_bilinear_eval.
    rewrite (sum_fin_ext r _ (fun _ => 0)); [apply sum_fin_0 |].
    intros t Ht. specialize (Horth t Ht).
    rewrite sum_fin_prod in Horth.
    assert (HA : sum_fin n (fun a => sum_fin m (fun b => bm_U alg t a b * A a b)) = 0).
    { rewrite <- Horth. apply sum_fin_ext. intros a Ha. apply sum_fin_ext. intros b Hb.
      destruct (div_mod_pair m m a b Hb) as [Hda Hmb]. rewrite Hda, Hmb. unfold A. ring. }
    rewrite HA. ring. }
  pose proof (Hval A B i0 0%nat Hi0 ltac:(lia)) as Heq.
  rewrite Hev0 in Heq.
  unfold rect_mat_mul, B in Heq.
  rewrite (sum_fin_single m k0 _ Hk0) in Heq;
    [| intros k _ Hne; replace (Nat.eqb k k0) with false by (symmetry; apply Nat.eqb_neq; exact Hne); cbn [andb]; ring].
  rewrite !Nat.eqb_refl in Heq. cbn [andb] in Heq.
  unfold A, i0, k0 in Heq.
  rewrite (Nat.mul_comm (col0 / m)%nat m), <- Nat.Div0.div_mod in Heq by lia.
  lra.
Qed.

(** Dual matrix multiplication exponent alpha:
    M(n, floor(n^alpha), n) can be computed in O(n^{2 + eps}) operations. *)
Definition dual_mm_exponent_ge (alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall n m : nat, (1 <= n)%nat -> (1 <= m)%nat ->
        INR m <= Rpower (INR n) alpha ->
        exists r : nat, rect_mm_rank_le n m n r /\ INR r <= C * Rpower (INR n) (2 + eps).

Definition dual_mm_exponent_eq_1_conjecture : Prop :=
  dual_mm_exponent_ge 1.

Theorem alpha_upper_bound_1 : forall alpha : R,
  dual_mm_exponent_ge alpha -> alpha <= 1.
Proof.
  intros alpha Hdual.
  destruct (Rle_lt_dec alpha 1) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  set (eps := (alpha - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hdual eps Heps) as [C [HC Hbd]].
  set (X := Rmax 2 (exp (ln (2 * C + 2) / eps))).
  destruct (archimed X) as [HX _].
  assert (HX2 : 2 <= X) by (unfold X; apply Rmax_l).
  set (n := (Z.to_nat (up X) + 1)%nat).
  assert (Hn1 : (1 <= n)%nat) by lia.
  assert (Hn_gt : X < INR n).
  { unfold n. rewrite plus_INR, INR_IZR_INZ, Z2Nat.id by (assert (0 < IZR (up X)) by lra; apply le_IZR; cbn [IZR]; lra).
    cbn [INR]. lra. }
  assert (Hn2 : 2 < INR n) by lra.
  set (Y := Rpower (INR n) alpha).
  assert (HY2 : 2 < Y).
  { unfold Y. apply Rlt_trans with (INR n); [exact Hn2 |].
    unfold Rpower.
    assert (Hln : 0 < ln (INR n)) by (rewrite <- ln_1; apply ln_increasing; lra).
    rewrite <- (exp_ln (INR n) ltac:(lra)) at 1.
    apply exp_increasing. nra. }
  destruct (archimed Y) as [HY_lt HY_le].
  set (zm := (up Y - 1)%Z).
  assert (Hzm_pos : (1 <= zm)%Z).
  { apply le_IZR. unfold zm. rewrite minus_IZR. cbn [IZR]. lra. }
  set (m := Z.to_nat zm).
  assert (Hm1 : (1 <= m)%nat).
  { unfold m. apply Z2Nat.inj_le with (n := 1%Z) (m := zm); lia. }
  assert (Hm_val : INR m = IZR (up Y) - 1).
  { unfold m. rewrite INR_IZR_INZ, Z2Nat.id by lia. unfold zm. rewrite minus_IZR. reflexivity. }
  assert (Hm_le_Y : INR m <= Y) by lra.
  assert (Hm_gt_halfY : Y / 2 < INR m) by lra.
  destruct (Hbd n m Hn1 Hm1 Hm_le_Y) as [r [Hrk Hle]].
  pose proof (rect_mm_rank_lower_bound_nm n m n r Hn1 Hrk) as Hnm.
  assert (Hr_ge : INR n * INR m <= INR r) by (rewrite <- mult_INR; apply le_INR; exact Hnm).
  assert (Hpow_split : INR n * Y = Rpower (INR n) (2 + eps) * Rpower (INR n) eps).
  { unfold Y, Rpower. rewrite <- exp_plus, <- (exp_ln (INR n) ltac:(lra)) at 1.
    rewrite <- exp_plus. f_equal. unfold eps. field. }
  assert (Heps_big : 2 * C + 2 <= Rpower (INR n) eps).
  { assert (Hln_pow : exp (ln (2 * C + 2) / eps) <= INR n)
      by (unfold X in Hn_gt; pose proof (Rmax_r 2 (exp (ln (2 * C + 2) / eps))); lra).
    assert (Hln_ge : ln (2 * C + 2) / eps <= ln (INR n)).
    { rewrite <- (ln_exp (ln (2 * C + 2) / eps)).
      destruct Hln_pow as [Hlt | ->]; [left; apply ln_increasing; [apply exp_pos | exact Hlt] | right; reflexivity]. }
    assert (Hm_le : ln (2 * C + 2) <= eps * ln (INR n)).
    { replace (ln (2 * C + 2)) with (eps * (ln (2 * C + 2) / eps)) by (field; lra).
      nra. }
    rewrite <- (exp_ln (2 * C + 2) ltac:(lra)).
    unfold Rpower.
    destruct Hm_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hpow2 : 0 < Rpower (INR n) (2 + eps)) by (unfold Rpower; apply exp_pos).
  assert (Hlt_contr : C * Rpower (INR n) (2 + eps) < INR n * INR m).
  { apply Rlt_trans with (INR n * (Y / 2)); [| nra].
    replace (INR n * (Y / 2)) with ((INR n * Y) / 2) by field.
    rewrite Hpow_split. nra. }
  lra.
Qed.

Definition dual_exponent_polyhedron (alpha : R) : list HalfSpace :=
  bounded_val_polyhedron 0 1 alpha.

Theorem dual_exponent_polyhedron_feasible_iff : forall alpha : R,
  (exists u : R, in_polyhedron (dual_exponent_polyhedron alpha) [u]) <->
  (0 <= alpha /\ alpha <= 1).
Proof. intros alpha. apply bounded_val_polyhedron_feasible_iff. Qed.

(** ========================================================================= *)
(** 3. BORDER RANK VS. EXACT TENSOR RANK (2x2 UPPER-TRIANGULAR TOEPLITZ)      *)
(** ========================================================================= *)

Definition toeplitz2_eval (a0 a1 b0 b1 : R) : R * R :=
  (a0 * b0, a0 * b1 + a1 * b0).

Record Toeplitz2Term : Type := mk_t2_term {
  t2_u0 : R; t2_u1 : R;
  t2_v0 : R; t2_v1 : R;
  t2_w0 : R; t2_w1 : R
}.

Fixpoint sum_t2_terms (ts : list Toeplitz2Term) (a0 a1 b0 b1 : R) : R * R :=
  match ts with
  | [] => (0, 0)
  | t :: rest =>
      let p := (t2_u0 t * a0 + t2_u1 t * a1) * (t2_v0 t * b0 + t2_v1 t * b1) in
      let (r0, r1) := sum_t2_terms rest a0 a1 b0 b1 in
      (t2_w0 t * p + r0, t2_w1 t * p + r1)
  end.

Definition toeplitz2_rank_le (r : nat) : Prop :=
  exists ts : list Toeplitz2Term,
    length ts = r /\
    forall a0 a1 b0 b1 : R, sum_t2_terms ts a0 a1 b0 b1 = toeplitz2_eval a0 a1 b0 b1.

Definition toeplitz2_border_rank_le (r : nat) : Prop :=
  exists E1 E2 : R -> R -> R -> R -> R,
    forall eps : R, 0 < eps ->
      exists ts : list Toeplitz2Term,
        length ts = r /\
        forall a0 a1 b0 b1 : R,
          sum_t2_terms ts a0 a1 b0 b1 =
          (a0 * b0 + eps * E1 a0 a1 b0 b1, a0 * b1 + a1 * b0 + eps * E2 a0 a1 b0 b1).

Theorem toeplitz2_border_rank_le_2 : toeplitz2_border_rank_le 2%nat.
Proof.
  exists (fun _ _ _ _ => 0), (fun _ a1 _ b1 => a1 * b1).
  intros eps Heps.
  exists [ mk_t2_term 1 eps 1 eps 0 (/ eps);
           mk_t2_term 1 0   1 0   1 (- / eps) ].
  split; [reflexivity |].
  intros a0 a1 b0 b1. cbn [sum_t2_terms t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1].
  f_equal; field; lra.
Qed.

Theorem toeplitz2_exact_rank_le_3 : toeplitz2_rank_le 3%nat.
Proof.
  exists [ mk_t2_term 1 0 1 0 1 0;
           mk_t2_term 1 0 0 1 0 1;
           mk_t2_term 0 1 1 0 0 1 ].
  split; [reflexivity |].
  intros a0 a1 b0 b1. cbn [sum_t2_terms t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1].
  unfold toeplitz2_eval. f_equal; ring.
Qed.

Theorem toeplitz2_exact_rank_gt_2 : ~ toeplitz2_rank_le 2%nat.
Proof.
  intros [ts [Hlen Heq]].
  destruct ts as [| t1 [| t2 [| t3 rest]]]; cbn [length] in Hlen; try discriminate.
  assert (H00_1 : fst (sum_t2_terms [t1; t2] 1 0 1 0) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H01_1 : fst (sum_t2_terms [t1; t2] 1 0 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H01_2 : snd (sum_t2_terms [t1; t2] 1 0 0 1) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  assert (H10_1 : fst (sum_t2_terms [t1; t2] 0 1 1 0) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H10_2 : snd (sum_t2_terms [t1; t2] 0 1 1 0) = 1)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  assert (H11_1 : fst (sum_t2_terms [t1; t2] 0 1 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [fst]; ring).
  assert (H11_2 : snd (sum_t2_terms [t1; t2] 0 1 0 1) = 0)
    by (rewrite Heq; unfold toeplitz2_eval; cbn [snd]; ring).
  cbn [sum_t2_terms fst snd] in H00_1, H01_1, H01_2, H10_1, H10_2, H11_1, H11_2.
  destruct t1 as [u10 u11 v10 v11 w10 w11].
  destruct t2 as [u20 u21 v20 v21 w20 w21].
  cbn [t2_u0 t2_u1 t2_v0 t2_v1 t2_w0 t2_w1] in *.
  set (x1 := u10 * v10). set (y1 := u10 * v11). set (z1 := u11 * v10). set (q1 := u11 * v11).
  set (x2 := u20 * v20). set (y2 := u20 * v21). set (z2 := u21 * v20). set (q2 := u21 * v21).
  assert (Hdet1 : x1 * q1 - y1 * z1 = 0) by (unfold x1, y1, z1, q1; ring).
  assert (Hdet2 : x2 * q2 - y2 * z2 = 0) by (unfold x2, y2, z2, q2; ring).
  assert (Hx : w10 * x1 + w20 * x2 = 1) by (unfold x1, x2; nra).
  assert (Hy : w10 * y1 + w20 * y2 = 0) by (unfold y1, y2; nra).
  assert (Hy' : w11 * y1 + w21 * y2 = 1) by (unfold y1, y2; nra).
  assert (Hz : w10 * z1 + w20 * z2 = 0) by (unfold z1, z2; nra).
  assert (Hz' : w11 * z1 + w21 * z2 = 1) by (unfold z1, z2; nra).
  assert (Hq : w10 * q1 + w20 * q2 = 0) by (unfold q1, q2; nra).
  assert (Hq' : w11 * q1 + w21 * q2 = 0) by (unfold q1, q2; nra).
  set (D := w10 * w21 - w20 * w11).
  assert (Hcram : forall a1 a2 c1 c2,
    w10 * a1 + w20 * a2 = c1 -> w11 * a1 + w21 * a2 = c2 ->
    D * a1 = w21 * c1 - w20 * c2 /\ D * a2 = w10 * c2 - w11 * c1).
  { intros a1 a2 c1 c2 H1 H2. rewrite <- H1, <- H2. unfold D. split; ring. }
  destruct (Hcram y1 y2 0 1 Hy Hy') as [Hy1_eq Hy2_eq].
  destruct (Hcram z1 z2 0 1 Hz Hz') as [Hz1_eq Hz2_eq].
  destruct (Hcram q1 q2 0 0 Hq Hq') as [Hq1_eq Hq2_eq].
  assert (Hw20_0 : w20 = 0).
  { assert (Hsq : D * D * (x1 * q1 - y1 * z1) = 0) by (rewrite Hdet1; ring).
    replace (D * D * (x1 * q1 - y1 * z1)) with (x1 * (D * (D * q1)) - (D * y1) * (D * z1))
      in Hsq by ring.
    rewrite Hq1_eq, Hy1_eq, Hz1_eq in Hsq.
    assert (Hwsq : w20 * w20 = 0) by lra.
    nra. }
  assert (Hw10_0 : w10 = 0).
  { assert (Hsq : D * D * (x2 * q2 - y2 * z2) = 0) by (rewrite Hdet2; ring).
    replace (D * D * (x2 * q2 - y2 * z2)) with (x2 * (D * (D * q2)) - (D * y2) * (D * z2))
      in Hsq by ring.
    rewrite Hq2_eq, Hy2_eq, Hz2_eq in Hsq.
    assert (Hwsq : w10 * w10 = 0) by lra.
    nra. }
  rewrite Hw10_0, Hw20_0 in Hx. lra.
Qed.

Definition border_rank_gap_conjecture : Prop :=
  toeplitz2_border_rank_le 2%nat /\ ~ toeplitz2_rank_le 2%nat /\ toeplitz2_rank_le 3%nat.

Theorem toeplitz2_gap_witnessed : border_rank_gap_conjecture.
Proof.
  exact (conj toeplitz2_border_rank_le_2 (conj toeplitz2_exact_rank_gt_2 toeplitz2_exact_rank_le_3)).
Qed.

Definition border_rank_polyhedron (r_border r_exact : R) : list HalfSpace :=
  [ mk_halfspace [1; -1] 0; mk_halfspace [1; 0] r_border; mk_halfspace [- 1; 0] (- r_border);
    mk_halfspace [0; 1] r_exact; mk_halfspace [0; - 1] (- r_exact) ].

Theorem border_rank_polyhedron_feasible_iff : forall r_border r_exact : R,
  (exists u v, in_polyhedron (border_rank_polyhedron r_border r_exact) [u; v]) <->
  r_border <= r_exact.
Proof.
  intros r_border r_exact. split.
  - intros [u [v Hp]]. unfold in_polyhedron, border_rank_polyhedron in Hp.
    inversion Hp as [| ? ? H1 Hp1]; subst.
    inversion Hp1 as [| ? ? H2 Hp2]; subst.
    inversion Hp2 as [| ? ? H3 Hp3]; subst.
    inversion Hp3 as [| ? ? H4 Hp4]; subst.
    inversion Hp4 as [| ? ? H5 _]; subst.
    unfold in_halfspace in H1, H2, H3, H4, H5;
      cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4, H5. lra.
  - intros Hle. exists r_border, r_exact.
    unfold in_polyhedron, border_rank_polyhedron.
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil.
Qed.

(** ========================================================================= *)
(** 4. COHN-UMANS GROUP-THEORETIC MATRIX MULTIPLICATION & S3 TPP WITNESS      *)
(** ========================================================================= *)

Record FinGroup : Type := mk_fingroup {
  g_car : Type;
  g_eqb : g_car -> g_car -> bool;
  g_mul : g_car -> g_car -> g_car;
  g_inv : g_car -> g_car;
  g_one : g_car;
  g_elems : list g_car;
  g_eqb_eq : forall x y, g_eqb x y = true <-> x = y;
  g_mul_assoc : forall x y z, g_mul x (g_mul y z) = g_mul (g_mul x y) z;
  g_one_l : forall x, g_mul g_one x = x;
  g_one_r : forall x, g_mul x g_one = x;
  g_inv_l : forall x, g_mul (g_inv x) x = g_one;
  g_inv_r : forall x, g_mul x (g_inv x) = g_one;
  g_elems_nodup : NoDup g_elems;
  g_elems_all : forall x, In x g_elems
}.

Definition satisfies_TPP (Gr : FinGroup) (S T U : list (g_car Gr)) : Prop :=
  NoDup S /\ NoDup T /\ NoDup U /\
  forall s1 s2 t1 t2 u1 u2,
    In s1 S -> In s2 S ->
    In t1 T -> In t2 T ->
    In u1 U -> In u2 U ->
    g_mul Gr (g_mul Gr (g_mul Gr (g_inv Gr s1) s2) (g_mul Gr (g_inv Gr t1) t2))
             (g_mul Gr (g_inv Gr u1) u2) = g_one Gr ->
    s1 = s2 /\ t1 = t2 /\ u1 = u2.

Fixpoint sum_list {X : Type} (l : list X) (f : X -> R) : R :=
  match l with
  | [] => 0
  | x :: rest => f x + sum_list rest f
  end.

Lemma sum_list_ext : forall {X : Type} (l : list X) (f g : X -> R),
  (forall x, In x l -> f x = g x) ->
  sum_list l f = sum_list l g.
Proof.
  intros X l. induction l as [| x rest IH]; intros f g Hext; cbn [sum_list]; [reflexivity |].
  rewrite (Hext x (or_introl eq_refl)), (IH f g ltac:(intros y Hy; apply Hext; right; exact Hy)).
  reflexivity.
Qed.

Lemma sum_list_0 : forall {X : Type} (l : list X), sum_list l (fun _ => 0) = 0.
Proof. induction l; cbn [sum_list]; [reflexivity | lra]. Qed.

Lemma sum_list_single : forall {X : Type} (l : list X) (a : X) (f : X -> R),
  NoDup l -> In a l ->
  (forall x, In x l -> x <> a -> f x = 0) ->
  sum_list l f = f a.
Proof.
  intros X l. induction l as [| x rest IH]; intros a f Hnd Hin Hz; [inversion Hin |].
  inversion Hnd as [| ? ? Hni Hnd']; subst.
  cbn [sum_list]. destruct Hin as [-> | Hin'].
  - rewrite (sum_list_ext rest f (fun _ => 0)).
    + rewrite sum_list_0. ring.
    + intros y Hy. apply Hz; [right; exact Hy |].
      intro Heq; subst y; contradiction.
  - rewrite (Hz x (or_introl eq_refl) ltac:(intro Heq; subst x; contradiction)).
    rewrite (IH a f Hnd' Hin' ltac:(intros y Hy; apply Hz; right; exact Hy)).
    ring.
Qed.

Lemma sum_list_add : forall {X : Type} (l : list X) (f g : X -> R),
  sum_list l (fun x => f x + g x) = sum_list l f + sum_list l g.
Proof. induction l; cbn [sum_list]; intros f g; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_scale_l : forall {X : Type} (l : list X) (c : R) (f : X -> R),
  sum_list l (fun x => c * f x) = c * sum_list l f.
Proof. induction l; cbn [sum_list]; intros c f; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_scale_r : forall {X : Type} (l : list X) (f : X -> R) (c : R),
  sum_list l (fun x => f x * c) = sum_list l f * c.
Proof. induction l; cbn [sum_list]; intros f c; [ring | rewrite IHl; ring]. Qed.

Lemma sum_list_swap : forall {X Y : Type} (lx : list X) (ly : list Y) (f : X -> Y -> R),
  sum_list lx (fun x => sum_list ly (fun y => f x y)) =
  sum_list ly (fun y => sum_list lx (fun x => f x y)).
Proof.
  intros X Y lx. induction lx as [| x rest IH]; intros ly f; cbn [sum_list].
  - symmetry. apply sum_list_0.
  - rewrite IH, sum_list_add. reflexivity.
Qed.

Definition group_alg_mul (Gr : FinGroup) (a b : g_car Gr -> R) (g : g_car Gr) : R :=
  sum_list (g_elems Gr) (fun h1 =>
    sum_list (g_elems Gr) (fun h2 =>
      if g_eqb Gr (g_mul Gr h1 h2) g then a h1 * b h2 else 0)).

Lemma tpp_pair_unique : forall (Gr : FinGroup) (S T U : list (g_car Gr)) s s' t t' u u',
  satisfies_TPP Gr S T U ->
  In s S -> In s' S -> In t T -> In t' T -> In u U -> In u' U ->
  g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u')) =
  g_mul Gr s' (g_inv Gr u) ->
  s' = s /\ t = t' /\ u' = u.
Proof.
  intros Gr S T U s s' t t' u u' [_ [_ [_ Htp]]] Hs Hs' Ht Ht' Hu Hu' Heq.
  apply (Htp s' s t t' u' u Hs' Hs Ht Ht' Hu' Hu).
  assert (Hre :
    g_mul Gr (g_mul Gr (g_mul Gr (g_inv Gr s') s) (g_mul Gr (g_inv Gr t) t'))
             (g_mul Gr (g_inv Gr u') u) =
    g_mul Gr (g_inv Gr s')
             (g_mul Gr (g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) u)).
  { rewrite !g_mul_assoc. reflexivity. }
  rewrite Hre, Heq.
  rewrite <- (g_mul_assoc Gr s' (g_inv Gr u) u), (g_inv_l Gr u), g_one_r.
  apply g_inv_l.
Qed.

Lemma group_sum_pull_pairs :
  forall (Gr : FinGroup) {X Y : Type} (lx : list X) (ly : list Y)
         (phi : X -> Y -> g_car Gr) (C : X -> Y -> R) (F : g_car Gr -> R),
  sum_list (g_elems Gr) (fun h =>
    sum_list lx (fun x => sum_list ly (fun y =>
      if g_eqb Gr (phi x y) h then C x y else 0)) * F h) =
  sum_list lx (fun x => sum_list ly (fun y => C x y * F (phi x y))).
Proof.
  intros Gr X Y lx ly phi C F.
  rewrite (sum_list_ext (g_elems Gr) _ (fun h =>
    sum_list lx (fun x => sum_list ly (fun y =>
      if g_eqb Gr (phi x y) h then C x y * F h else 0)))).
  - rewrite sum_list_swap. apply sum_list_ext. intros x _.
    rewrite sum_list_swap. apply sum_list_ext. intros y _.
    rewrite (sum_list_single (g_elems Gr) (phi x y) _ (g_elems_nodup Gr) (g_elems_all Gr _)).
    + rewrite (proj2 (g_eqb_eq Gr _ _) eq_refl). reflexivity.
    + intros h _ Hne. destruct (g_eqb Gr (phi x y) h) eqn:Eb; [| reflexivity].
      apply (g_eqb_eq Gr) in Eb. congruence.
  - intros h _. rewrite <- sum_list_scale_r. apply sum_list_ext. intros x _.
    rewrite <- sum_list_scale_r. apply sum_list_ext. intros y _.
    destruct (g_eqb Gr (phi x y) h); ring.
Qed.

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
Proof.
  intros Gr S T U A B Htp a_G b_G s' u Hs' Hu.
  unfold group_alg_mul.
  set (g0 := g_mul Gr s' (g_inv Gr u)).
  rewrite (sum_list_ext (g_elems Gr) _ (fun h1 =>
    a_G h1 * sum_list (g_elems Gr) (fun h2 =>
      b_G h2 * (if g_eqb Gr (g_mul Gr h1 h2) g0 then 1 else 0)))).
  - rewrite (sum_list_ext (g_elems Gr) _ (fun h1 =>
      a_G h1 * sum_list T (fun t' => sum_list U (fun u' =>
        B t' u' * (if g_eqb Gr (g_mul Gr h1 (g_mul Gr t' (g_inv Gr u'))) g0 then 1 else 0))))).
    + unfold a_G at 1.
      rewrite (group_sum_pull_pairs Gr S T (fun s t => g_mul Gr s (g_inv Gr t)) A).
      pose proof Htp as Htp_full.
      destruct Htp as [HndS [HndT [HndU Htp_law]]].
      rewrite (sum_list_single S s' _ HndS Hs').
      * apply sum_list_ext. intros t Ht.
        rewrite <- sum_list_scale_l.
        rewrite (sum_list_single T t _ HndT Ht).
        -- rewrite <- sum_list_scale_l.
           rewrite (sum_list_single U u _ HndU Hu).
           ++ rewrite <- (g_mul_assoc Gr s' (g_inv Gr t) (g_mul Gr t (g_inv Gr u))).
              rewrite (g_mul_assoc Gr (g_inv Gr t) t (g_inv Gr u)), g_inv_l, g_one_l.
              fold g0. rewrite (proj2 (g_eqb_eq Gr _ _) eq_refl). ring.
           ++ intros u' Hu' Hne.
              destruct (g_eqb Gr (g_mul Gr (g_mul Gr s' (g_inv Gr t)) (g_mul Gr t (g_inv Gr u'))) g0) eqn:Eb; [| ring].
              apply (g_eqb_eq Gr) in Eb.
              destruct (tpp_pair_unique Gr S T U s' s' t t u u' Htp_full Hs' Hs' Ht Ht Hu Hu' Eb)
                as [_ [_ Hequ]].
              exfalso; apply Hne; exact Hequ.
        -- intros t' Ht' Hne.
           rewrite (sum_list_ext U _ (fun _ => 0)); [rewrite sum_list_0; ring |].
           intros u' Hu'.
           destruct (g_eqb Gr (g_mul Gr (g_mul Gr s' (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) g0) eqn:Eb; [| ring].
           apply (g_eqb_eq Gr) in Eb.
           destruct (tpp_pair_unique Gr S T U s' s' t t' u u' Htp_full Hs' Hs' Ht Ht' Hu Hu' Eb)
             as [_ [Heqt _]].
           exfalso; apply Hne; symmetry; exact Heqt.
      * intros s Hs Hne.
        rewrite (sum_list_ext T _ (fun _ => 0)); [apply sum_list_0 |].
        intros t Ht.
        rewrite (sum_list_ext T _ (fun _ => 0)); [rewrite sum_list_0; ring |].
        intros t' Ht'. rewrite (sum_list_ext U _ (fun _ => 0)); [apply sum_list_0 |].
        intros u' Hu'.
        destruct (g_eqb Gr (g_mul Gr (g_mul Gr s (g_inv Gr t)) (g_mul Gr t' (g_inv Gr u'))) g0) eqn:Eb; [| ring].
        apply (g_eqb_eq Gr) in Eb.
        destruct (tpp_pair_unique Gr S T U s s' t t' u u' Htp_full Hs Hs' Ht Ht' Hu Hu' Eb)
          as [Heqs _].
        exfalso; apply Hne; symmetry; exact Heqs.
    + intros h1 _. f_equal. unfold b_G.
      apply (group_sum_pull_pairs Gr T U (fun t' u' => g_mul Gr t' (g_inv Gr u')) B).
  - intros h1 _. rewrite <- sum_list_scale_l. apply sum_list_ext. intros h2 _.
    destruct (g_eqb Gr (g_mul Gr h1 h2) g0); ring.
Qed.

(** Explicit S_3 (order 6) group and Triple Product Property witness for <2, 2, 2>. *)
Inductive S3Elem : Type :=
  | s3_e
  | s3_12
  | s3_13
  | s3_23
  | s3_123
  | s3_132.

Definition s3_eqb (x y : S3Elem) : bool :=
  match x, y with
  | s3_e, s3_e | s3_12, s3_12 | s3_13, s3_13 | s3_23, s3_23
  | s3_123, s3_123 | s3_132, s3_132 => true
  | _, _ => false
  end.

Definition s3_mul (x y : S3Elem) : S3Elem :=
  match x, y with
  | s3_e, y => y
  | x, s3_e => x
  | s3_12, s3_12 => s3_e   | s3_12, s3_13 => s3_132 | s3_12, s3_23 => s3_123
  | s3_12, s3_123 => s3_23 | s3_12, s3_132 => s3_13
  | s3_13, s3_12 => s3_123 | s3_13, s3_13 => s3_e   | s3_13, s3_23 => s3_132
  | s3_13, s3_123 => s3_12 | s3_13, s3_132 => s3_23
  | s3_23, s3_12 => s3_132 | s3_23, s3_13 => s3_123 | s3_23, s3_23 => s3_e
  | s3_23, s3_123 => s3_13 | s3_23, s3_132 => s3_12
  | s3_123, s3_12 => s3_13 | s3_123, s3_13 => s3_23 | s3_123, s3_23 => s3_12
  | s3_123, s3_123 => s3_132 | s3_123, s3_132 => s3_e
  | s3_132, s3_12 => s3_23 | s3_132, s3_13 => s3_12 | s3_132, s3_23 => s3_13
  | s3_132, s3_123 => s3_e | s3_132, s3_132 => s3_123
  end.

Definition s3_inv (x : S3Elem) : S3Elem :=
  match x with
  | s3_123 => s3_132
  | s3_132 => s3_123
  | y => y
  end.

Definition s3_elems : list S3Elem :=
  [s3_e; s3_12; s3_13; s3_23; s3_123; s3_132].

Definition S3_group : FinGroup.
Proof.
  refine (mk_fingroup S3Elem s3_eqb s3_mul s3_inv s3_e s3_elems
            _ _ _ _ _ _ _ _).
  - intros x y; destruct x, y; cbn; split; intro H; try reflexivity; discriminate.
  - intros x y z; destruct x, y, z; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - intros x; destruct x; reflexivity.
  - unfold s3_elems.
    repeat constructor; cbn; intuition discriminate.
  - intros x; destruct x; unfold s3_elems; cbn; tauto.
Defined.

Theorem s3_tpp_2x2x2 :
  satisfies_TPP S3_group [s3_e; s3_12] [s3_e; s3_13] [s3_e; s3_23].
Proof.
  split; [| split; [| split]].
  - repeat constructor; cbn; intuition discriminate.
  - repeat constructor; cbn; intuition discriminate.
  - repeat constructor; cbn; intuition discriminate.
  - intros x1 x2 y1 y2 z1 z2 Hs1 Hs2 Ht1 Ht2 Hu1 Hu2 Heq.
    cbn [In] in Hs1, Hs2, Ht1, Ht2, Hu1, Hu2.
    destruct Hs1 as [<- | [<- | []]];
    destruct Hs2 as [<- | [<- | []]];
    destruct Ht1 as [<- | [<- | []]];
    destruct Ht2 as [<- | [<- | []]];
    destruct Hu1 as [<- | [<- | []]];
    destruct Hu2 as [<- | [<- | []]];
    cbn in Heq; try discriminate; repeat split; reflexivity.
Qed.

(** Cohn-Umans conjecture: for every eps > 0, finite groups admit TPP subsets
    (or simultaneous TPP families) realizing omega <= 2 + eps. *)
Definition cohn_umans_conjecture_pinpoint : Prop :=
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall k : nat, (1 <= k)%nat ->
        exists (Gr : FinGroup) (S T U : list (g_car Gr)),
          satisfies_TPP Gr S T U /\
          (k <= length S)%nat /\ (k <= length T)%nat /\ (k <= length U)%nat /\
          INR (length (g_elems Gr)) <= C * Rpower (INR k) (2 + eps).

Definition tpp_capacity_polyhedron (lb cap ub : R) : list HalfSpace :=
  bounded_val_polyhedron lb ub cap.

Theorem tpp_capacity_polyhedron_feasible_iff : forall lb cap ub : R,
  (exists u : R, in_polyhedron (tpp_capacity_polyhedron lb cap ub) [u]) <->
  (lb <= cap /\ cap <= ub).
Proof. intros lb cap ub. apply bounded_val_polyhedron_feasible_iff. Qed.
