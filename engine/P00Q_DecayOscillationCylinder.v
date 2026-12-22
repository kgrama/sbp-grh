(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Q_DecayOscillationCylinder.v — The SBP Decay-Oscillation Rebase Cylinder,
    extending P00M_RebaseCylinder (L_rho x S^1_theta x L_beta) with the
    1D mirrored radial decay line (N09_RadialDecayLine) and the 1D mirrored
    phase oscillation line (N10_PhaseOscillationLine).

    Re-export facade for:
      - [P00Q_DecayOscillationCylinderCore]: radial decay intercept, phase
        oscillation intercept, alternating & strip-mirror convergence, and
        discrete rebase-cylinder / 1D complex-word bridges (Sections 1-3).
      - [P00Q_DecayOscillationCylinderBounds]: mirror-intercept bounds and
        closed critical-strip envelope theorems (Sections 4-5).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals.
From SBP Require Export P00Q_DecayOscillationCylinderCore
                        P00Q_DecayOscillationCylinderBounds.

Open Scope R_scope.

(* Preserve canonical Theorem declaration for card-referenced anchor. *)
Theorem dcyl_point_conj_mirror : forall lnB,
  lnB <> 0 ->
  forall sg t k,
    fst (dcyl_point lnB sg (- t) k) = fst (dcyl_point lnB sg t k) /\
    snd (dcyl_point lnB sg (- t) k) = - snd (dcyl_point lnB sg t k).
Proof.
  exact P00Q_DecayOscillationCylinderCore.dcyl_point_conj_mirror.
Qed.
