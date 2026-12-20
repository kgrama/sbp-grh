(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am_DirichletRamanujanKuttaka.v — CF 3: Quadratic Dirichlet L(s, chi_p)
    Heterodyne-Kuttaka CF Equivalence, Euler Product Convergence, Twisted 3-4-1,
    and Unconditional All-t Critical-Strip Zero-Free Collar CF (Facade).

    Re-exports the four modular sub-developments:
      - `P87am1_DirichletHeterodyneCF`: heterodyne CF flip, Kuttaka 2x2 matrices, Cayley/Ramanujan CF
      - `P87am2_DirichletEuler341`: Euler product convergence & twisted 3-4-1 on Re(s) > 1
      - `P87am3_DirichletPolylogBounds`: polylogarithmic growth & horizontal Lipschitz bounds
      - `P87am4_DirichletAllTCollar`: vertical Lipschitz & unconditional all-t zero-free collar CF

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export
  P87am1_DirichletHeterodyneCF
  P87am2_DirichletEuler341
  P87am3_DirichletPolylogBounds
  P87am4_DirichletAllTCollar.
