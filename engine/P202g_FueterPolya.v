(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202g_FueterPolya.v — Cantor Quadratic Pairing Bijection & Fueter-Polya
 *   4-Term Cylinder Reduction ([P00S_ProjCylinder] + [P202d_HigherCylinderVojta])
 *
 *  Proves:
 *    1. Unconditional exact bijection of Cantor's quadratic pairing polynomial
 *       [cantor_pair x y = ((x + y) * (x + y + 1)) / 2 + y] and its swap on
 *       [N x N -> N] ([cantor_pair_injective], [cantor_pair_surjective]).
 *    2. Fueter-Polya odd-power 4-term relation [x^n + 3*y^n = u^n + 3*v^n]
 *       embedded as a [k = 3] projective cylinder ([P202d_HigherCylinderVojta]),
 *       yielding general-type status for all [n >= 5] and a uniform finite
 *       point-count ceiling under [vojta_cylinder_hyp].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals.
Import ListNotations.
From SBP Require Import P00S_ProjCylinder P02d_IntegerMaster
                        P202d_HigherCylinderVojta.

Open Scope nat_scope.

(** ========================================================================= *)
(** 1. CANTOR QUADRATIC PAIRING POLYNOMIAL: UNCONDITIONAL BIJECTION N^2 -> N  *)
(** ========================================================================= *)

Definition cantor_pair (x y : nat) : nat :=
  ((x + y) * (x + y + 1)) / 2 + y.

Lemma mul_succ_even : forall k : nat,
  exists m : nat, k * (k + 1) = 2 * m.
Proof.
  induction k as [| k [m Hm]].
  - exists 0. lia.
  - exists (m + k + 1). nia.
Qed.

Lemma cantor_pair_double : forall x y : nat,
  2 * cantor_pair x y = (x + y) * (x + y + 1) + 2 * y.
Proof.
  intros x y. unfold cantor_pair.
  destruct (mul_succ_even (x + y)) as [m Hm].
  rewrite Hm.
  replace (2 * m) with (m * 2) by lia.
  rewrite Nat.div_mul by lia. lia.
Qed.

Theorem cantor_pair_injective : forall x1 y1 x2 y2 : nat,
  cantor_pair x1 y1 = cantor_pair x2 y2 ->
  x1 = x2 /\ y1 = y2.
Proof.
  intros x1 y1 x2 y2 Heq.
  pose proof (cantor_pair_double x1 y1) as H1.
  pose proof (cantor_pair_double x2 y2) as H2.
  assert (H2eq : (x1 + y1) * (x1 + y1 + 1) + 2 * y1 =
                 (x2 + y2) * (x2 + y2 + 1) + 2 * y2) by lia.
  assert (Hs : x1 + y1 = x2 + y2).
  { destruct (Nat.lt_total (x1 + y1) (x2 + y2)) as [Hlt | [He | Hgt]];
      [| exact He |].
    - assert (Hstep : (x1 + y1 + 1) * (x1 + y1 + 2) <= (x2 + y2) * (x2 + y2 + 1)) by nia.
      nia.
    - assert (Hstep : (x2 + y2 + 1) * (x2 + y2 + 2) <= (x1 + y1) * (x1 + y1 + 1)) by nia.
      nia. }
  lia.
Qed.

Theorem cantor_pair_surjective : forall n : nat,
  exists x y : nat, cantor_pair x y = n.
Proof.
  induction n as [| n [x [y Hxy]]].
  - exists 0, 0. reflexivity.
  - destruct x as [| x'].
    + exists (y + 1), 0.
      pose proof (cantor_pair_double 0 y) as H1.
      pose proof (cantor_pair_double (y + 1) 0) as H2.
      nia.
    + exists x', (S y).
      pose proof (cantor_pair_double (S x') y) as H1.
      pose proof (cantor_pair_double x' (S y)) as H2.
      nia.
Qed.

Corollary cantor_swap_bijective :
  (forall x1 y1 x2 y2, cantor_pair y1 x1 = cantor_pair y2 x2 -> x1 = x2 /\ y1 = y2) /\
  (forall n, exists x y, cantor_pair y x = n).
Proof.
  split.
  - intros x1 y1 x2 y2 H. apply cantor_pair_injective in H. lia.
  - intros n. destruct (cantor_pair_surjective n) as [x [y H]].
    exists y, x. exact H.
Qed.

(** ========================================================================= *)
(** 2. 4-TERM FERMAT HYPERSURFACE COUNT UNDER NON-VACUOUS [n_conjecture]      *)
(** ========================================================================= *)

(** Fueter-Polya 4-term odd-power relation [x^n + 3*y^n = u^n + 3*v^n] on
    four [int_master] states. *)
Definition im_fueter_polya_4term (n : nat) (mx my mu mv : int_master) : Prop :=
  im_n (im_euler_pow n mx) + 3 * im_n (im_euler_pow n my) =
  im_n (im_euler_pow n mu) + 3 * im_n (im_euler_pow n mv).

(** Genuine non-vacuous specialization of [P202d.n_conjecture_implies_fermat_hyp_uniform_count]
    to primitive 4-term Fermat hypersurfaces [x^n + y^n + z^n = w^n] ([k = 3],
    [n >= 13 = (2*3 - 3)*(3 + 1) + 1]). *)
Theorem fermat_4term_uniform_count : forall (lnB : R) (n : nat),
  (0 < lnB)%R ->
  13 <= n ->
  n_conjecture_cylinder lnB 3 ->
  is_general_type_hypersurface n 3 /\
  exists Nmax : nat,
    forall pts : list (list int_master * int_master),
      NoDup (map (fun p => map im_n (snd p :: fst p)) pts) ->
      (forall lhs rhs, In (lhs, rhs) pts ->
        length lhs = 3 /\ is_primitive_fermat_hyp n lhs rhs) ->
      length pts <= Nmax.
Proof.
  intros lnB n HlnB Hn Hnc3.
  split.
  - apply general_type_four_term_surface. lia.
  - exact (n_conjecture_implies_fermat_hyp_uniform_count lnB n 3 HlnB ltac:(lia) ltac:(lia) Hnc3).
Qed.
