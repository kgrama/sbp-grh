(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g3_ImproperPosIntegral.v — Improper Integrals on (0, infty) &
    Radial-Mirror Substitutions (P85 sum/ops series).

    Re-export facade for:
      - [P85g3_ImproperPosIntegralCore]: finite-interval Haar scaling and
        radial-mirror substitutions, elementary power/exponential evaluations,
        improper integral predicates (`improper_int_0_1`, `improper_int_1_inf`,
        `improper_int_pos`), uniqueness, extensionality, linearity, and
        comparison bounds.
      - [P85g3_ImproperPosIntegralConv]: radial-mirror inversion and Haar
        scaling for improper integrals, benchmarks, and constructive `sig`
        domination convergence via `R_complete`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P85g3_ImproperPosIntegralCore
                        P85g3_ImproperPosIntegralConv.
