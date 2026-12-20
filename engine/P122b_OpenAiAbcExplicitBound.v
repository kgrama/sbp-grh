(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P122b_OpenAiAbcExplicitBound.v — composition file.
 *  Release item (OpenAI, 12 Dec 2026): abc with the explicit bound
 *  c <= K_eps * rad(abc)^(1+eps).
 *
 *  SBP statement.  Class: [P120a.abc_rationals_usb K eps], an instance of the
 *  universal solver base.  Interface: [DomainAffineWitness] on abc triples.
 *  Inherited: [P120a.usb_witness_closes_abc_rationals_and_cascades]
 *  ([P109.abc_conjecture] is literally the release bound), then Beal through
 *  [P113c.abc_implies_beal_uniform_bound].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter]. Rocq 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra Arith.
From SBP Require Import N16_RadicalLine P109_ABC P113c_BealConjecture
                        P120_UniversalSolverWitness P120a_UniversalWitness_AbcAndArtin.

Open Scope R_scope.

Theorem openai_abc_explicit_bound_sbp :
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       DomainAffineWitness (abc_rationals_usb K eps) (fun '(a, b, c) => abc_triple a b c)) ->
  (* the release bound *)
  (forall eps : R, 0 < eps -> exists K : R, 0 < K /\
     forall a b c : nat, abc_triple a b c ->
       INR c <= K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)) /\
  (* inherited: Beal, uniform bound on coprime solutions with an exponent >= 4 *)
  (exists K : R, 0 < K /\ forall A B C x y z,
     beal_coprime_solution A B C x y z ->
     ((4 <= x)%nat \/ (4 <= y)%nat \/ (4 <= z)%nat) ->
     Rpower (INR (C ^ z)%nat) (13 / 288) <= K).
Proof.
  intro Hwit.
  destruct (usb_witness_closes_abc_rationals_and_cascades Hwit) as [_ [Habc _]].
  split; [exact Habc | exact (abc_implies_beal_uniform_bound Habc)].
Qed.

(** The full inherited cascade (polyhedron pinpoint, n(n+1) bound, Szpiro). *)
Definition openai_abc_inherited_cascade := usb_witness_closes_abc_rationals_and_cascades.
