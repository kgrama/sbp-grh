(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87af_RadicalHeightRamanujanCF.v — Radical-Height Gaps (ABC / Roth):
 *   Ramanujan Continued Fractions, Signed Kuttaka Reduction, and Explicit
 *   Half-Space Polyhedron Gap Isolation (Facade).
 *
 *  Re-exports the two modular sub-developments:
 *    - `P87af1_RadHeightCFBridge`: radical-height excess, Ramanujan CF & Ricci-flow bridge
 *    - `P03e2_MasonStothersABC`: univariate polynomials over R & Mason-Stothers ABC
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87af1_RadHeightCFBridge
  P03e2_MasonStothersABC.

Module LocalForcePolyhedronDef := P03e2_MasonStothersABC.LocalForcePolyhedronDef.
