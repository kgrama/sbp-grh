(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao3a_TwistedMellinL.v — Twisted Mellin-L Integral Identities on Re(s) > 0 (Facade)
    (P87 composed analysis series, strictly below P108/P117).

    Re-exports the two modular sub-developments:
      - [P87ao3a_TwistedMellinLCore]: twisted Mellin integrands, continuity &
        domination helpers, and Mellin transform existence [mellin_theta0_exists]
        and [mellin_theta1_exists] for ALL [(1 < q)%Z] and [0 < Re(s)].
      - [P87ao3a_TwistedMellinLIdentities]: termwise partial Mellin formulas and
        full Mellin-L identities [mellin_theta0_identity] and
        [mellin_theta1_identity] on [0 < Re(s)].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From SBP Require Export
  P87ao3a_TwistedMellinLCore
  P87ao3a_TwistedMellinLIdentities.
