(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a2_ZetaRegCore.v — Pole-Free Regularized Zeta [zeta_reg],
    [Z_star(s) = (s - 1) * zeta(s)], and Re(s) > 0 Analyticity (Facade).

    Re-export facade for:
      - [P87ap3a2_ZetaRegHol]: Euler-Maclaurin remainder integrands and terms,
        box bounds, [zeta_reg] / [Z_star] definitions, and Re(s) > 0 holomorphicity.
      - [P87ap3a2_ZetaRegAgree]: Antiderivative identity, Re(s) > 1 agreement of
        [zeta_reg] / [Z_star] / [Z_star'] with Dirichlet series, and Re(s) >= 3
        nonvanishing.

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From SBP Require Export
  P87ap3a2_ZetaRegHol
  P87ap3a2_ZetaRegAgree.
