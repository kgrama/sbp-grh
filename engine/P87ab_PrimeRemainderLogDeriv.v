(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab_PrimeRemainderLogDeriv.v — Quadratic Dirichlet Log-Derivative Identity
 *   & Landau-to-Polar Zero-Free Bridge (Facade).
 *
 *  Re-exports the two modular sub-developments:
 *    - `P87ab1_QuadLogDerivLandau`: quadratic Dirichlet log-derivative & Landau polar bridge
 *    - `P87ab2_RealPoleCFBridge`: 3-4-1 width, unconditional pole bound, & sharp residue-1 CF
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87ab1_QuadLogDerivLandau
  P87ab2_RealPoleCFBridge.

Notation pole_cf_a := P87ab2_RealPoleCFBridge.pole_cf_a (only parsing).
Notation pole_cf_b := P87ab2_RealPoleCFBridge.pole_cf_b (only parsing).
