(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M2_RebaseSphereClosure.v — Continuous Rebase Cylinder,
    Mirror Intercept Bounds & Compact S^2 Surface Closure.

    Re-export facade for:
      - [P00M2_RebaseSphereClosureContinuous]: normalized `(0, 1)^3` embedding,
        density, exponential chart, value-preserving rebase transport, and the
        48-bit sanity check.
      - [P00M2_RebaseSphereClosureIntercepts]: mirror intercept bounds and
        continuous rebase transport intercept scaling bounds.
      - [P00M2_RebaseSphereClosureS2]: compact `S^2` surface closure.

    Continuation of [P00M1_RebaseCore] (Sections 5-7 of P00M_RebaseCylinder).
    Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P00M2_RebaseSphereClosureContinuous
                        P00M2_RebaseSphereClosureIntercepts
                        P00M2_RebaseSphereClosureS2.
