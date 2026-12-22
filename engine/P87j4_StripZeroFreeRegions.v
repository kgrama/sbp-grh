(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j4_StripZeroFreeRegions.v — Analytic Strip Helper Lemmas &
    Unconditional Critical-Strip Zero-Free Region (Facade).

    Re-export facade for:
      - [P87j4_StripZeroFreeRegionsCore]: Riemann integral unit bound,
        complex limit tail bound, p-series & harmonic bounds, elementary
        log/exp inequalities, and `r_cpow_horiz_diff_le`.
      - [P87j4_StripZeroFreeRegionsBounds]: `zeta_em_term_bound` and
        `zeta_em_term_horiz_diff_bound`.
      - [P87j4_StripZeroFreeRegionsZFR]: `zeta_em_horiz_lipschitz` and
        `unconditional_critical_strip_zero_free_region`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87j4_StripZeroFreeRegionsCore
                        P87j4_StripZeroFreeRegionsBounds
                        P87j4_StripZeroFreeRegionsZFR.

(* Preserve qualified P87j4_StripZeroFreeRegions.<decl> resolution for downstream facades. *)
Notation ln_abs_add_3_gt_1 :=
  P87j4_StripZeroFreeRegionsCore.ln_abs_add_3_gt_1 (only parsing).
Notation unconditional_critical_strip_zero_free_region :=
  P87j4_StripZeroFreeRegionsZFR.unconditional_critical_strip_zero_free_region (only parsing).
