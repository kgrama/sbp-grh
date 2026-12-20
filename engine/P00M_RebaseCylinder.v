(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M_RebaseCylinder.v — The SBP Rebase Cylinder (L_rho x S^1_theta x L_beta).

    Re-export facade for [P00M1_RebaseCore] (Sections 1-4: topology, (Z2)^4
    bitwise NOT group, complex rebase-cylinder semantics, Gray-coded rebase
    cylinder) and [P00M2_RebaseSphereClosure] (Sections 5-7: continuous rebase
    cylinder, mirror intercept bounds, compact S^2 surface closure).

    Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P00M1_RebaseCore P00M2_RebaseSphereClosure.
