(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87c_PsiEtaModular.v — Modular Identity for psi_eta, Completed Zeta xi(s),
    Mirror Symmetry xi(1 - s) = xi(s), and Critical-Strip Mellin–Xi Link
    (P87 composed analysis series).

    Re-export facade for:
      - [P87c_PsiEtaModularCore]: modular identity for `psi_val` and `psi_eta`,
        completed zeta `xi_spec`, existence, uniqueness, and `xi_mirror_sym`.
      - [P87c_PsiEtaModularScale]: `eta_factor`, base-4 power identities, complex
        improper integral scaling, finite-interval modular relation, and the
        `[1, infty)` Mellin tail.
      - [P87c_PsiEtaModularMellin]: `(0, 1]` Mellin head, algebraic pole
        cancellation, and `mellin_psi_eta_eq_xi`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87c_PsiEtaModularCore
                        P87c_PsiEtaModularScale
                        P87c_PsiEtaModularMellin.
