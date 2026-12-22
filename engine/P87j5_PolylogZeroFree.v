(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j5_PolylogZeroFree.v — Dynamic Cutoff Polylogarithmic Zero-Free
    Region O((ln(|t|+3))^(-9)) (Facade, Section 8 of P87j_BoundaryNonVanishing).

    Re-export facade for:
      - [P87j5_PolylogZeroFreeCore]: `zeta_em_pole_nbhd_bound`,
        `zeta_em_pole_nbhd_nonzero`, `polylog_cutoff_M`, `polylog_sg_min`,
        `polylog_cutoff_M_spec`, and `polylog_sg_min_term_le`.
      - [P87j5_PolylogZeroFreeBounds]: `zeta_em_polylog_growth` and
        `zeta_em_polylog_horiz_lipschitz`.
      - [P87j5_PolylogZeroFreeZFR]: `polylog_critical_strip_zero_free_region`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From SBP Require Export P87j5_PolylogZeroFreeCore
                        P87j5_PolylogZeroFreeBounds
                        P87j5_PolylogZeroFreeZFR.

(* Preserve qualified P87j5_PolylogZeroFree.<decl> resolution for downstream facades. *)
Notation polylog_critical_strip_zero_free_region :=
  P87j5_PolylogZeroFreeZFR.polylog_critical_strip_zero_free_region (only parsing).
