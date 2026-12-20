(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85l2_GammaNonzero.v — Non-Vanishing of Complex Gamma(s) for Re(s) > 0
    via Euler's Finite Product Limit (P85 sum/ops series).

    Re-export facade for [P85l2a_GammaStripBounds] (Sections 1-3: finite-sum
    bounds, Euler finite product & uniform positive lower bound, Beta integral
    evaluation) and [P85l2b_GammaNonzeroBridge] (Section 4: convergence
    euler_gamma_val (S n) s -> Gamma(s) and non-vanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P85l2a_GammaStripBounds P85l2b_GammaNonzeroBridge.
