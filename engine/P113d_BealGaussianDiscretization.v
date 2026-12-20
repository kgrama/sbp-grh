(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P113d_BealGaussianDiscretization.v — The Gaussian Beal identity read on
 *   the SBP lines
 *
 *  The identity [(-2+i)^3 + (-2-i)^3 = (1+i)^4] (F. W. Helenius) stated on
 *  the quadratic cylinder [P00U.QuadInt] at [D = -1], with the phase mirror
 *  [qi_conj], the sign mirror [qi_neg] and the integer line [(n, 0)].
 *    1. [mirror_pair_sum_on_line], [mirror_pair_pow_sum_on_line]: a point
 *       plus its phase mirror, and equal powers of the pair, land on the
 *       integer line at the trace.
 *    2. [gaussian_beal_identity]: the identity holds on the [D = -1] grid.
 *    3. [gaussian_beal_bases_off_line]: none of the three bases is on the
 *       integer line.
 *    4. [gaussian_beal_terms_on_grid]: [A^3 = (-2, 11)], [B^3 = (-2, -11)],
 *       [C^4 = (-4, 0)]; the off-line parts [11] and [-11] cancel.
 *    5. [gaussian_beal_rhs_sign_mirror]: [C^4] is the sign mirror of [2^2]
 *       on the integer line.
 *    6. [gaussian_beal_line_shadow]: on the integer line the identity reads
 *       [2 + 2 = 2^2]: exponents 1, 1, 2 and common prime factor 2.
 *    7. [gaussian_beal_norm_reading]: the norms are 5, 5, 2, pairwise
 *       coprime, and [5^3 + 5^3 <> 2^4].
 *    8. [gaussian_beal_is_discretization]: items 2 to 7 as one statement.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia.
From SBP Require Import P00U_KuttakaNumberField.

Open Scope Z_scope.

(** ** 1. Phase-mirror pairs land on the integer line *)

Theorem mirror_pair_sum_on_line : forall x : QuadInt,
  qi_add x (qi_conj x) = (qi_trace x, 0).
Proof. intros [a b]. unfold qi_add, qi_conj, qi_trace; cbn [fst snd]. f_equal; ring. Qed.

Lemma qi_conj_mul : forall D x y,
  qi_conj (qi_mul D x y) = qi_mul D (qi_conj x) (qi_conj y).
Proof. intros D [a b] [c d]. unfold qi_conj, qi_mul; cbn [fst snd]. f_equal; ring. Qed.

Lemma qi_conj_pow : forall D x n,
  qi_conj (qi_pow D x n) = qi_pow D (qi_conj x) n.
Proof.
  intros D x n; induction n as [| k IH]; cbn [qi_pow].
  - unfold qi_conj, qi_one; cbn [fst snd]. reflexivity.
  - rewrite qi_conj_mul, IH. reflexivity.
Qed.

Theorem mirror_pair_pow_sum_on_line : forall D x n,
  qi_add (qi_pow D x n) (qi_pow D (qi_conj x) n) = (qi_trace (qi_pow D x n), 0).
Proof. intros D x n. rewrite <- qi_conj_pow. apply mirror_pair_sum_on_line. Qed.

(** ** 2. The identity on the D = -1 grid *)

Definition gA : QuadInt := (-2, 1).
Definition gB : QuadInt := (-2, -1).
Definition gC : QuadInt := (1, 1).

Theorem gaussian_beal_terms_on_grid :
  qi_pow (-1) gA 3 = (-2, 11) /\
  qi_pow (-1) gB 3 = (-2, -11) /\
  qi_pow (-1) gC 4 = (-4, 0) /\
  gB = qi_conj gA.
Proof. repeat split; reflexivity. Qed.

Theorem gaussian_beal_identity :
  qi_add (qi_pow (-1) gA 3) (qi_pow (-1) gB 3) = qi_pow (-1) gC 4.
Proof. reflexivity. Qed.

Theorem gaussian_beal_bases_off_line :
  snd gA <> 0 /\ snd gB <> 0 /\ snd gC <> 0.
Proof. unfold gA, gB, gC; cbn [snd]; repeat split; lia. Qed.

(** ** 3. The reading on the integer line *)

Theorem gaussian_beal_rhs_sign_mirror :
  qi_pow (-1) gC 4 = qi_neg (2 ^ 2, 0).
Proof. reflexivity. Qed.

Theorem gaussian_beal_line_shadow :
  qi_trace (qi_pow (-1) gA 3) = - (2 ^ 2) /\
  fst (qi_pow (-1) gA 3) = - 2 /\ fst (qi_pow (-1) gB 3) = - 2 /\
  2 ^ 1 + 2 ^ 1 = 2 ^ 2 /\
  Z.gcd (Z.gcd 2 2) 2 = 2.
Proof. repeat split; reflexivity. Qed.

Theorem gaussian_beal_norm_reading :
  qi_norm (-1) gA = 5 /\ qi_norm (-1) gB = 5 /\ qi_norm (-1) gC = 2 /\
  Z.gcd 5 2 = 1 /\
  qi_norm (-1) (qi_pow (-1) gA 3) = 5 ^ 3 /\
  qi_norm (-1) (qi_pow (-1) gC 4) = 2 ^ 4 /\
  5 ^ 3 + 5 ^ 3 <> 2 ^ 4.
Proof.
  repeat split; try reflexivity.
  intro H; discriminate H.
Qed.

(** ** 4. One statement *)

Theorem gaussian_beal_is_discretization :
  (* on the two-line grid: a coprime-norm identity with exponents 3, 3, 4 *)
  (qi_add (qi_pow (-1) gA 3) (qi_pow (-1) gB 3) = qi_pow (-1) gC 4 /\
   gB = qi_conj gA /\
   snd gA <> 0 /\ snd gB <> 0 /\ snd gC <> 0) /\
  (* the pair sum and the right side are on the integer line, at the sign mirror of 2^2 *)
  (qi_add (qi_pow (-1) gA 3) (qi_pow (-1) gB 3) = (qi_trace (qi_pow (-1) gA 3), 0) /\
   qi_pow (-1) gC 4 = qi_neg (2 ^ 2, 0)) /\
  (* on the integer line: 2 + 2 = 2^2, exponents 1, 1, 2, common factor 2 *)
  (2 ^ 1 + 2 ^ 1 = 2 ^ 2 /\ Z.gcd (Z.gcd 2 2) 2 = 2) /\
  (* through the norm: 5^3 + 5^3 <> 2^4 *)
  (5 ^ 3 + 5 ^ 3 <> 2 ^ 4).
Proof.
  split.
  { split; [exact gaussian_beal_identity |]. split; [reflexivity |].
    exact gaussian_beal_bases_off_line. }
  split.
  { split; [| exact gaussian_beal_rhs_sign_mirror].
    change gB with (qi_conj gA). apply mirror_pair_pow_sum_on_line. }
  split; [split; reflexivity |].
  intro H; discriminate H.
Qed.

Print Assumptions gaussian_beal_is_discretization.
