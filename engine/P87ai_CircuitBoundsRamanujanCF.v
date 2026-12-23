(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ai_CircuitBoundsRamanujanCF.v — Circuit Lower Bounds (P vs NP /
 *   Walsh-Hadamard Spectral Energy): Ramanujan Continued Fractions, Exact
 *   FWHT Parseval Conservation, Kuttaka Gate/Depth Lattice Reduction, and
 *   Explicit Open Super-Polynomial Gap Isolation (Facade)
 *
 *  Re-export facade for:
 *    - [P87ai_CircuitBoundsRamanujanCFCore]: circuit-size log-gap & Ramanujan
 *      exp CF (`circuit_size_gap_ramanujan_cf`), FWHT Parseval & Kuttaka
 *      gate/depth reduction (`circuit_walsh_parseval_kuttaka`), explicit open
 *      gap polyhedron (`circuit_lower_polyhedron`,
 *      `circuit_lower_bound_gap_polyhedron_iff`), `N04` Gray-point / `P87ad`
 *      Ricci-flow polyhedron bridge (`circuit_gray_seam_polyhedron_bridge`),
 *      and tree-circuit AST & force-polyhedron bridge (`BCircuit`,
 *      `bcircuit_force_polyhedron_bridge`).
 *    - [P87ai_CircuitBoundsRamanujanCFShannon]: concrete DAG Boolean circuit
 *      model (`DagGate`, `dag_truth_pm1`), FWHT Parseval energy
 *      (`dag_circuit_fwht_parseval`), constructive Shannon exponential
 *      circuit lower bound (`shannon_dag_circuit_lower_bound`,
 *      `shannon_hard_table_matches_circuit_parseval`), and 5-bit corollary
 *      (`shannon_dag_5bit_lower_bound_and_polyhedron`).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87ai_CircuitBoundsRamanujanCFCore
                        P87ai_CircuitBoundsRamanujanCFShannon.
