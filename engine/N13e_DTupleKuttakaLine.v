(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13e_DTupleKuttakaLine.v — Arbitrary-Dimension d-Tuple Signed Kuttaka
    (GL_d(Z) Companion Operators, Exact Integer Inverses, Degree-d Euler
    Polynomials, and Generalized Plastic Equations x^d - x - 1 = 0)
    (N13e pure d-tuple number-line axis).

    Re-export facade for [N13e_DTupleKuttakaLineCore] (arbitrary-dimension
    [dtuple], signed d-tuple Aryabhata Kuttaka reduction, unimodular
    [GL_d(Z)] companion operators, extended Bezout invariant, degree-d Euler
    polynomials, and [N13]/[N13d] specializations) and
    [N13e_DTupleKuttakaLinePlastic] (generalized degree-d plastic equation
    [1 - x/(x^d - 1) = 0] / [x^d - x - 1 = 0], existence, uniqueness,
    irrationality for all [d >= 2], Vandermonde eigen-scaling, and
    [dkuttaka_master]).

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import ZArith Reals.
From SBP Require Export N13e_DTupleKuttakaLineCore N13e_DTupleKuttakaLinePlastic.

(* Preserve canonical Theorem declaration for card-referenced anchor. *)
Open Scope R_scope.

Theorem gen_plastic_root_irrational :
  forall (d : nat) (rho : R),
    (2 <= d)%nat ->
    gen_plastic_poly d rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      rho <> IZR p / INR q.
Proof. exact N13e_DTupleKuttakaLinePlastic.gen_plastic_root_irrational. Qed.
