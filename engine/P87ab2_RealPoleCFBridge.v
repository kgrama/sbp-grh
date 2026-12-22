(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab2_RealPoleCFBridge.v — Structural 3-4-1 Width, Unconditional Pole
 *   Bound, and Sharp Residue-1 Real Pole CF Bridge (Sections 4–6 of P87ab)
 *
 *  Re-export facade for:
 *    - [P87ab2_RealPoleCFBridgeCore]: structural 3-4-1 zero-free width,
 *      unconditional pole bound, critical-strip zero-free region, and
 *      Dirichlet horizontal/ODE ray zero-free propagation.
 *    - [P87ab2_RealPoleCFBridgeCF]: sharp residue-1 real pole CF, Kuttaka
 *      transfer, zeta/zeta-deriv bounds, and Cayley Ramanujan ln CF.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87ab2_RealPoleCFBridgeCore
                        P87ab2_RealPoleCFBridgeCF.

Notation pole_cf_a := P87ab2_RealPoleCFBridgeCF.pole_cf_a (only parsing).
Notation pole_cf_b := P87ab2_RealPoleCFBridgeCF.pole_cf_b (only parsing).
