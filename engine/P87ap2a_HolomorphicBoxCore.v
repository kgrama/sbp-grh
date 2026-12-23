(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2a_HolomorphicBoxCore.v — Complex Box Holomorphicity, Closure
    Laws, Series Limits, Finite Product Log-Derivative, Horizontal
    Differentiability & Quotient Estimates (Facade; P87 composed analysis series,
    strictly below P108/P117).

    Re-export facade for:
      - [P87ap2a_HolomorphicBoxBase]: complex arithmetic & modulus helpers,
        box holomorphicity [in_box] / [is_hol_box] / [is_hol_halfplane] and
        closure laws, and finite list products [c_hol_prod] / [c_hol_prod_deriv]
        with log-derivative rule.
      - [P87ap2a_HolomorphicBoxLimits]: uniform Weierstrass series limit
        [hol_box_series_limit], horizontal differentiability
        [hol_box_horiz_deriv] / [hol_halfplane_horiz_deriv], and quotient by
        [(z - w)] quadratic estimate [inv_shift_quad_bound].

    Zero admits, zero custom axioms, zero [vm_compute]. *)

From SBP Require Export
  P87ap2a_HolomorphicBoxBase
  P87ap2a_HolomorphicBoxLimits.
