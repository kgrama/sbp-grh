(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g1_RiemannCalculus.v — Backward-Compatible Re-Export Shim for [N09b_RiemannCalculusLine].
 *
 *  All pure 1D geometric-series and Riemann calculus laws now live at the
 *  lower [N09b_RiemannCalculusLine] layer (zero P* imports).
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export N09b_RiemannCalculusLine.
