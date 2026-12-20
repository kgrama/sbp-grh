(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85n_PrimeRemainderAbel.v — Top-Level Facade for Prime Remainder Abel
 *   Summation, Two-Rail Cancellation, Mirror-Sentinel Mellin Poles, and
 *   Horizontal-Ray Dirichlet Differentiability
 *
 *  Re-exports the three decomposed single-purpose modules:
 *    - [P85n1_PrimeAbelCancel]:     Abel summation, Landau tail, main/twist
 *                                   cancellation split, and two-rail (S_+, S_-) pair
 *    - [P85n2_MirrorMellinPoles]:   Mirror-sentinel Mellin pole benchmarks & split
 *    - [P85n3_DirichletHorizDeriv]: Horizontal-ray termwise & uniform differentiability
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P85n1_PrimeAbelCancel
                        P85n2_MirrorMellinPoles
                        P85n3_DirichletHorizDeriv.
