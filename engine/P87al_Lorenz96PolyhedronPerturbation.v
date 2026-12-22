(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87al_Lorenz96PolyhedronPerturbation.v — Lorenz-96 (L96) Perturbation of the
 *   Two-Sided Chebyshev / GRH Force Polyhedron (Facade)
 *
 *  Re-exports the two modular sub-developments:
 *    - [P87al_Lorenz96PolyhedronPerturbationCore]: cyclic Lorenz-96 dynamics,
 *      skew-symmetric advection, absorbing-ball dissipation, half-space
 *      perturbation margin shift, blind Fejer recovery, and single-step 4D
 *      Chebyshev-Mertens chaotic kick recovery.
 *    - [P87al_Lorenz96PolyhedronPerturbationISS]: uniform L2 norm bound inside
 *      the absorbing ball, sequential polyhedron projection Fejer
 *      non-expansiveness, undamped drift bound, and damped multi-step ISS
 *      bounds (including 4D Chebyshev-Mertens instantiation).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87al_Lorenz96PolyhedronPerturbationCore
  P87al_Lorenz96PolyhedronPerturbationISS.
