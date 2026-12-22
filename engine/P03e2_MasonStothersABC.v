(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03e2_MasonStothersABC.v — Univariate Polynomials over R &
 *   Unconditional Mason-Stothers Polynomial ABC Theorem (lowered from P87af2).
 *
 *  Re-export facade for:
 *    - [P03e2_MasonStothersABCCore]: univariate [rpoly] ring, evaluation,
 *      length bounds, [rpoly_deriv_lim], and Horner synthetic division.
 *    - [P03e2_MasonStothersABCWronskian]: [LocalForcePolyhedronDef],
 *      [split_roots]/[split_poly], Wronskian multiplicity bound, and
 *      [mason_stothers_polynomial_abc].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Import N27_RebaseIntegralLine P03e_HalfSpacePolyhedron.
From SBP Require Export P03e2_MasonStothersABCCore
                        P03e2_MasonStothersABCWronskian.

Module LocalForcePolyhedronDef := P03e2_MasonStothersABCWronskian.LocalForcePolyhedronDef.
