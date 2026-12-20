(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P01b_ShearKuttakaLAR.v — nD Intercept-Rectangle Symmetries & Pairwise
 *   *Kuttaka* Least-Absolute-Remainder (LAR) Shears (GL_n(Z) / GL_n(Z/mZ))
 *
 *  Built strictly on [Stdlib] + [N01_SignMirrorLine] + [N13_SignedCFLine] +
 *  [N19_ResidueModLine] (zero [Reals], zero [vm_compute], zero [Admitted],
 *  zero custom [Axiom]):
 *    1. The 3 elementary generators on an nD integer vector [v : list Z]:
 *         - [axis_mirror i v]:     N01 sign flip on axis [i] (involution)
 *         - [axis_swap i j v]:     axis transposition [(i, j)] (involution)
 *         - [axis_shear i j k v]:  pairwise shear [v[i] <- v[i] + k * v[j]]
 *                                  with exact inverse [axis_shear i j (-k)]
 *    2. Exact nD *kuttaka* LAR step [axis_kuttaka_lar i j v]:
 *         composes [axis_shear i j (- sdiv_z v[i] v[j])] with [axis_swap i j],
 *         embedding [N13_SignedCFLine.kuttaka_mat q] into any pair of axes
 *         [(i, j)] of an nD intercept rectangle:
 *         - [axis_kuttaka_lar_halving]: [2 * |v'[j]| <= |v[j]|]
 *         - [axis_kuttaka_lar_gcd]:     [gcd(v'[i], v'[j]) = gcd(v[i], v[j])]
 *         - [axis_kuttaka_lar_inv]:     exact bijective inverse in [GL_n(Z)]
 *    3. Explicit non-abelian witnesses in nD:
 *         - [axis_swap_mirror_non_abelian]: [D_4 / B_n] witness
 *         - [axis_swap_S3_non_abelian]:     [S_3 <= S_n] witness
 *         - [axis_shear_non_abelian]:       [SL_2(Z) <= GL_n(Z)] witness
 *    4. Entrywise mod-[m] compatibility ([vec_res_eq]) so all 3 generators
 *       descend directly to [GL_n(Z/mZ)] on modular nD intercept rectangles.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia.
From SBP Require Import N01_SignMirrorLine N13_SignedCFLine N19_ResidueModLine.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. INDEXED UPDATE ON AN nD VECTOR                                         *)
(** ========================================================================= *)

Fixpoint list_set (i : nat) (x : Z) (v : list Z) : list Z :=
  match v, i with
  | [], _ => []
  | _ :: xs, 0%nat => x :: xs
  | y :: xs, S i' => y :: list_set i' x xs
  end.

Lemma list_set_length : forall i x v,
  length (list_set i x v) = length v.
Proof.
  intros i x v. revert i.
  induction v as [| y xs IH]; intros [| i']; simpl; auto.
Qed.

Lemma nth_list_set_eq : forall i x v d,
  (i < length v)%nat ->
  nth i (list_set i x v) d = x.
Proof.
  intros i x v d. revert i.
  induction v as [| y xs IH]; intros [| i'] Hlt; simpl in *; [lia | lia | reflexivity |].
  apply IH. lia.
Qed.

Lemma nth_list_set_neq : forall i j x v d,
  i <> j ->
  nth j (list_set i x v) d = nth j v d.
Proof.
  intros i j x v d. revert i j.
  induction v as [| y xs IH]; intros [| i'] [| j'] Hne; simpl; auto.
  - exfalso. apply Hne. reflexivity.
Qed.

Lemma list_ext_nth : forall (u v : list Z) d,
  length u = length v ->
  (forall k, (k < length u)%nat -> nth k u d = nth k v d) ->
  u = v.
Proof.
  intros u. induction u as [| x xs IH]; intros [| y ys] d Hlen Hnth; simpl in *;
    try lia; [reflexivity |].
  f_equal.
  - exact (Hnth 0%nat ltac:(lia)).
  - apply IH with d; [lia |].
    intros k Hk. exact (Hnth (S k) ltac:(lia)).
Qed.

(** ========================================================================= *)
(** 2. THE THREE ELEMENTARY GL_n(Z) GENERATORS ON AN nD RECTANGLE             *)
(** ========================================================================= *)

Definition axis_mirror (i : nat) (v : list Z) : list Z :=
  list_set i (- nth i v 0) v.

Definition axis_swap (i j : nat) (v : list Z) : list Z :=
  list_set j (nth i v 0) (list_set i (nth j v 0) v).

Definition axis_shear (i j : nat) (k : Z) (v : list Z) : list Z :=
  list_set i (nth i v 0 + k * nth j v 0) v.

Lemma axis_mirror_length : forall i v, length (axis_mirror i v) = length v.
Proof. intros i v. apply list_set_length. Qed.

Lemma axis_swap_length : forall i j v, length (axis_swap i j v) = length v.
Proof. intros i j v. unfold axis_swap. rewrite !list_set_length. reflexivity. Qed.

Lemma axis_shear_length : forall i j k v, length (axis_shear i j k v) = length v.
Proof. intros i j k v. apply list_set_length. Qed.

Theorem axis_mirror_invol : forall i v,
  axis_mirror i (axis_mirror i v) = v.
Proof.
  intros i v.
  apply list_ext_nth with 0; [rewrite !axis_mirror_length; reflexivity |].
  intros t Ht. rewrite !axis_mirror_length in Ht.
  unfold axis_mirror.
  destruct (Nat.eq_dec i t) as [<- | Hne].
  - rewrite !nth_list_set_eq by (rewrite ?list_set_length; lia). ring.
  - rewrite !nth_list_set_neq by exact Hne. reflexivity.
Qed.

Theorem axis_swap_invol : forall i j v,
  (i < length v)%nat -> (j < length v)%nat ->
  axis_swap i j (axis_swap i j v) = v.
Proof.
  intros i j v Hi Hj.
  apply list_ext_nth with 0; [rewrite !axis_swap_length; reflexivity |].
  intros t Ht. rewrite !axis_swap_length in Ht.
  unfold axis_swap.
  destruct (Nat.eq_dec i j) as [<- | Hij].
  - destruct (Nat.eq_dec i t) as [<- | Hit].
    + rewrite !nth_list_set_eq by (rewrite ?list_set_length; lia). reflexivity.
    + rewrite !nth_list_set_neq by exact Hit. reflexivity.
  - destruct (Nat.eq_dec t j) as [-> | Htj].
    + rewrite !nth_list_set_eq by (rewrite ?list_set_length; lia).
      rewrite nth_list_set_neq by (symmetry; exact Hij).
      rewrite nth_list_set_eq by exact Hi. reflexivity.
    + destruct (Nat.eq_dec t i) as [-> | Hti].
      * rewrite nth_list_set_neq by (symmetry; exact Hij).
        rewrite nth_list_set_eq by (rewrite !list_set_length; exact Hi).
        rewrite nth_list_set_eq by (rewrite list_set_length; exact Hj). reflexivity.
      * rewrite !nth_list_set_neq by (intro H; subst; contradiction). reflexivity.
Qed.

Theorem axis_shear_inv : forall i j k v,
  i <> j ->
  axis_shear i j (- k) (axis_shear i j k v) = v.
Proof.
  intros i j k v Hij.
  apply list_ext_nth with 0; [rewrite !axis_shear_length; reflexivity |].
  intros t Ht. rewrite !axis_shear_length in Ht.
  unfold axis_shear.
  destruct (Nat.eq_dec i t) as [<- | Hne].
  - rewrite !nth_list_set_eq by (rewrite ?list_set_length; exact Ht).
    rewrite nth_list_set_neq by exact Hij. ring.
  - rewrite !nth_list_set_neq by exact Hne. reflexivity.
Qed.

(** ========================================================================= *)
(** 3. EXACT nD KUTTAKA LEAST-ABSOLUTE-REMAINDER (LAR) STEP                   *)
(** ========================================================================= *)

Definition axis_kuttaka_lar (i j : nat) (v : list Z) : list Z :=
  let q := sdiv_z (nth i v 0) (nth j v 0) in
  axis_swap i j (axis_shear i j (- q) v).

Lemma axis_kuttaka_lar_length : forall i j v,
  length (axis_kuttaka_lar i j v) = length v.
Proof.
  intros i j v. unfold axis_kuttaka_lar.
  rewrite axis_swap_length, axis_shear_length. reflexivity.
Qed.

Theorem axis_kuttaka_lar_coords : forall i j v,
  (i < length v)%nat -> (j < length v)%nat -> i <> j ->
  nth i (axis_kuttaka_lar i j v) 0 = nth j v 0 /\
  nth j (axis_kuttaka_lar i j v) 0 = srem_z (nth i v 0) (nth j v 0).
Proof.
  intros i j v Hi Hj Hij.
  unfold axis_kuttaka_lar, axis_swap, axis_shear.
  split.
  - rewrite nth_list_set_neq by (symmetry; exact Hij).
    rewrite nth_list_set_eq by (rewrite list_set_length; exact Hi).
    rewrite nth_list_set_neq by exact Hij. reflexivity.
  - rewrite nth_list_set_eq by (rewrite !list_set_length; exact Hj).
    rewrite nth_list_set_eq by exact Hi.
    unfold srem_z. ring.
Qed.

Theorem axis_kuttaka_lar_halving : forall i j v,
  (i < length v)%nat -> (j < length v)%nat -> i <> j ->
  nth j v 0 <> 0 ->
  2 * Z.abs (nth j (axis_kuttaka_lar i j v) 0) <= Z.abs (nth j v 0).
Proof.
  intros i j v Hi Hj Hij Hnz.
  destruct (axis_kuttaka_lar_coords i j v Hi Hj Hij) as [_ Hrem].
  rewrite Hrem. apply srem_z_abs_half. exact Hnz.
Qed.

Theorem axis_kuttaka_lar_gcd : forall i j v,
  (i < length v)%nat -> (j < length v)%nat -> i <> j ->
  Z.gcd (nth i (axis_kuttaka_lar i j v) 0) (nth j (axis_kuttaka_lar i j v) 0) =
  Z.gcd (nth i v 0) (nth j v 0).
Proof.
  intros i j v Hi Hj Hij.
  destruct (axis_kuttaka_lar_coords i j v Hi Hj Hij) as [Hi' Hj'].
  rewrite Hi', Hj'. apply srem_z_gcd_eq.
Qed.

Theorem axis_kuttaka_lar_inv : forall i j v,
  (i < length v)%nat -> (j < length v)%nat -> i <> j ->
  let q := sdiv_z (nth i v 0) (nth j v 0) in
  axis_shear i j q (axis_swap i j (axis_kuttaka_lar i j v)) = v.
Proof.
  intros i j v Hi Hj Hij q.
  unfold axis_kuttaka_lar. fold q.
  rewrite axis_swap_invol by (rewrite axis_shear_length; assumption).
  replace q with (- (- q)) at 1 by ring.
  apply axis_shear_inv. exact Hij.
Qed.

(** ========================================================================= *)
(** 4. EXPLICIT NON-ABELIAN WITNESSES IN nD (D_4, S_3, SL_2 <= GL_n)          *)
(** ========================================================================= *)

Theorem axis_swap_mirror_non_abelian :
  axis_swap 0 1 (axis_mirror 0 [1; 0]) <>
  axis_mirror 0 (axis_swap 0 1 [1; 0]).
Proof.
  unfold axis_swap, axis_mirror. simpl. discriminate.
Qed.

Theorem axis_swap_S3_non_abelian :
  axis_swap 0 1 (axis_swap 1 2 [1; 2; 3]) <>
  axis_swap 1 2 (axis_swap 0 1 [1; 2; 3]).
Proof.
  unfold axis_swap. simpl. discriminate.
Qed.

Theorem axis_shear_non_abelian : forall k1 k2,
  k1 <> 0 -> k2 <> 0 ->
  axis_shear 0 1 k1 (axis_shear 1 0 k2 [0; 1]) <>
  axis_shear 1 0 k2 (axis_shear 0 1 k1 [0; 1]).
Proof.
  intros k1 k2 H1 H2 Heq.
  apply (f_equal (fun l => nth 1 l 0)) in Heq.
  unfold axis_shear in Heq. cbn [nth list_set] in Heq.
  assert (Hprod : k1 * k2 = 0).
  { transitivity ((1 + k2 * (0 + k1 * 1)) - (1 + k2 * 0)); [ring | rewrite <- Heq; ring]. }
  apply Z.mul_eq_0 in Hprod. lia.
Qed.

(** ========================================================================= *)
(** 5. MODULAR DESCENT TO GL_n(Z/mZ) ON N19                                   *)
(** ========================================================================= *)

Definition vec_res_eq (m : Z) (u v : list Z) : Prop :=
  length u = length v /\
  forall t, (t < length u)%nat -> res_eq m (nth t u 0) (nth t v 0).

Theorem axis_mirror_res_compat : forall m i u v,
  0 < m -> vec_res_eq m u v ->
  vec_res_eq m (axis_mirror i u) (axis_mirror i v).
Proof.
  intros m i u v Hm [Hlen Hnth].
  split; [rewrite !axis_mirror_length; exact Hlen |].
  intros t Ht. rewrite axis_mirror_length in Ht.
  unfold axis_mirror.
  destruct (Nat.eq_dec i t) as [<- | Hne].
  - rewrite !nth_list_set_eq by lia.
    replace (- nth i u 0) with (0 - nth i u 0) by ring.
    replace (- nth i v 0) with (0 - nth i v 0) by ring.
    apply res_sub_compat; [exact Hm | apply res_eq_refl | apply Hnth; exact Ht].
  - rewrite !nth_list_set_neq by exact Hne. apply Hnth; exact Ht.
Qed.

Theorem axis_swap_res_compat : forall m i j u v,
  0 < m -> (i < length u)%nat -> (j < length u)%nat ->
  vec_res_eq m u v ->
  vec_res_eq m (axis_swap i j u) (axis_swap i j v).
Proof.
  intros m i j u v Hm Hi Hj [Hlen Hnth].
  split; [rewrite !axis_swap_length; exact Hlen |].
  intros t Ht. rewrite axis_swap_length in Ht.
  unfold axis_swap.
  destruct (Nat.eq_dec j t) as [<- | Hjt].
  - rewrite !nth_list_set_eq by (rewrite list_set_length; lia).
    apply Hnth; exact Hi.
  - rewrite !(nth_list_set_neq j t _ _ 0 Hjt).
    destruct (Nat.eq_dec i t) as [<- | Hit].
    + rewrite !nth_list_set_eq by lia. apply Hnth; exact Hj.
    + rewrite !nth_list_set_neq by exact Hit. apply Hnth; exact Ht.
Qed.

Theorem axis_shear_res_compat : forall m i j k u v,
  0 < m -> (j < length u)%nat ->
  vec_res_eq m u v ->
  vec_res_eq m (axis_shear i j k u) (axis_shear i j k v).
Proof.
  intros m i j k u v Hm Hj [Hlen Hnth].
  split; [rewrite !axis_shear_length; exact Hlen |].
  intros t Ht. rewrite axis_shear_length in Ht.
  unfold axis_shear.
  destruct (Nat.eq_dec i t) as [<- | Hne].
  - rewrite !nth_list_set_eq by lia.
    apply res_add_compat; [exact Hm | apply Hnth; exact Ht |].
    apply res_mul_compat; [exact Hm | apply res_eq_refl | apply Hnth; exact Hj].
  - rewrite !nth_list_set_neq by exact Hne. apply Hnth; exact Ht.
Qed.
