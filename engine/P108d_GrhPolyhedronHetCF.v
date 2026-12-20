(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108d_GrhPolyhedronHetCF.v — GRH Half-Space Polyhedron Feasibility,
 *   Unconditional 1/2+eps Bound, 3-4-1 Repulsion Width, and Heterodyne CF Bridge (Facade).
 *
 *  Re-exports the two modular sub-developments:
 *    - `P108d1_GrhPolyhedronBounds`: polyhedron feasibility, 1/2+eps bound, two-sided Chebyshev force
 *    - `P108d2_GrhChebyshevThreeCF`: unified partial bounds, Chebyshev O(X) narrowing & three-CF collar
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P108d1_GrhPolyhedronBounds
  P108d2_GrhChebyshevThreeCF.
