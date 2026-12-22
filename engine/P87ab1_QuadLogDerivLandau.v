(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab1_QuadLogDerivLandau.v — Quadratic Dirichlet Log-Derivative Identity
 *   & Landau Half-Plane Polar Zero-Free Bridge (Sections 1–3 of P87ab)
 *
 *  Re-export facade for:
 *    - [P87ab1_QuadLogDerivLandauCore]: quadratic Dirichlet L-series,
 *      log-derivative identity on [Re(s) > 1], and unfiltered prime difference.
 *    - [P87ab1_QuadLogDerivLandauBridge]: Landau half-plane convergence,
 *      Mellin mirror-pole zero-blocking, and polar radial log-derivative bridge.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87ab1_QuadLogDerivLandauCore
                        P87ab1_QuadLogDerivLandauBridge.
