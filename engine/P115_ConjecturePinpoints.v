(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115_ConjecturePinpoints.v — Minimal Unproven-Surface Pinpoint Ledger
 *   for P108 (GRH), P109 (ABC), P110 (Roth), P111 (Mordell/Shafarevich/FLT),
 *   and P112 (Shimura Modularity)
 *
 *  Re-export facade for:
 *    - [P115a_ArithmeticPinpoints], [P115b_HigherAGPinpoints],
 *      [P115c_VariantPinpoints]: extended arithmetic, higher AG, and variant
 *      conjecture pinpoints.
 *    - [P115_ConjecturePinpointsGrh]: GRH pinpoint ([grh_pinpoint]),
 *      Euler-Ramanujan-Kuttaka & Three-CF collar ledgers, idele-spectral
 *      collapse, curvature oscillation, and 2-sided force dynamics.
 *    - [P115_ConjecturePinpointsDiophantine]: ABC, Roth, and Shimura/Ribet
 *      pinpoints and their Mordell/Shafarevich/Thue/Hall/Fermat-Catalan/FLT
 *      discharge theorems.
 *    - [P115_ConjecturePinpointsPoincare]: Universal Poincare Ricci-flow
 *      equivalence, defect-dominance transport, and contraction closures.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Reals Rpower.
From SBP Require Import N16_RadicalLine
                        P03e_HalfSpacePolyhedron
                        P109_ABC
                        P111_MordellShafarevich.
From SBP Require Export P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints
                        P115c_VariantPinpoints
                        P115_ConjecturePinpointsGrh
                        P115_ConjecturePinpointsDiophantine
                        P115_ConjecturePinpointsPoincare.
Import ListNotations.

Open Scope R_scope.

(* Preserve qualified P115_ConjecturePinpoints.<decl> resolution for card anchors. *)
Notation abc_polyhedron_pinpoint :=
  P115_ConjecturePinpointsDiophantine.abc_polyhedron_pinpoint (only parsing).

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Theorem abc_pinpoint_iff_abc_conjecture :
  abc_polyhedron_pinpoint <-> abc_conjecture.
Proof.
  exact P115_ConjecturePinpointsDiophantine.abc_pinpoint_iff_abc_conjecture.
Qed.

Theorem abc_pinpoint_discharges_diophantine_stack :
  abc_polyhedron_pinpoint ->
  (forall m n : nat, (2 <= m)%nat -> (2 <= n)%nat ->
     let alpha := Rpower (INR m) (/ INR n) in
     (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
     roth_polyhedron_pinpoint alpha) /\
  (forall R0 : nat, (1 <= R0)%nat ->
     exists M : R, 0 < M /\
       forall A B : nat,
         (1 <= A)%nat -> (1 <= B)%nat ->
         Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
         (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
         INR A <= M /\ INR B <= M) /\
  (exists K N0, 0 < K /\
     forall x y z n : nat,
       (N0 <= n)%nat -> fermat_solution x y z n ->
       ~ (exists u, in_polyhedron (fermat_abc_polyhedron K z n) [u])).
Proof.
  exact P115_ConjecturePinpointsDiophantine.abc_pinpoint_discharges_diophantine_stack.
Qed.
