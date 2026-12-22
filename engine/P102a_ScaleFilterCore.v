(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P102a_ScaleFilterCore.v — Dynamic Anticipatory Scale Zooming and Rebase
    Threshold Filtering (Facade).

    Re-exports the two modular sub-developments:
      - [P102a_ScaleFilterCoreScales]: coarse/fine rebase scale bounds,
        width-relative error bound, monotonicity, 0-ULP threshold filtering,
        zoom modes, and SBP16 CSD ladder bounds.
      - [P102a_ScaleFilterCoreZoom]: mirror-relative word promotion
        ([side_rebase], [zoom_promote], [zoom_at]), sentinel/band/identity
        theorems, and algebraic single-ladder fit/overflow lemmas.

    Verified with Coq / Rocq Prover 9.1.1. Zero Admitted, zero custom Axiom,
    zero Parameter, zero Conjecture, zero vm_compute. *)

From SBP Require Export
  P102a_ScaleFilterCoreScales
  P102a_ScaleFilterCoreZoom.

(** Preserve qualified [P102a_ScaleFilterCore.*] references in downstream
    [From SBP Require P102a_ScaleFilterCore.] clients. *)
Definition rebase_scale := P102a_ScaleFilterCoreScales.rebase_scale.
Definition coarse_zoom_magnitude_bounded := P102a_ScaleFilterCoreScales.coarse_zoom_magnitude_bounded.
