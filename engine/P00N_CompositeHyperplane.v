(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00N_CompositeHyperplane.v — Composite Number-Line Intersecting Hyperplane:
    decoupled unbound cylinder/log-linear subspace intersecting the 1D Complex
    Number Line FIRST before meeting the Rebase Number Line.

    Architecture (composing N01–N07 and P00J):

      [ Unbound Subspace: L_s x (L_rho x S^1_theta) ]   (NOT bound to L_beta!)
                          |
                          |  intersects FIRST (cx_word)
                          v
                 [ Complex Line L_C (N07) ]  <--- rebase hinge --->  [ Rebase Line L_beta (N06) ]

    Re-export facade for:
      - [P00N_CompositeHyperplaneCore]: hyperplane topology & complex-first alignment,
        unbound decoupling & complex-first symmetry synchronization, rebase
        factorization through `L_C`, Gray-coded 1-bit MSB flips, continuous
        `(0, 1)^5` bridge, and 16:16:16 concrete check (Sections 1-5).
      - [P00N_CompositeHyperplaneS1S2]: closed composite hyperplane on
        `S^1 x S^2` with mirror-intercept bounds and distinctness witness (Section 6).

    Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export P00N_CompositeHyperplaneCore
                        P00N_CompositeHyperplaneS1S2.
