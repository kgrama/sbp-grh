(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N05_ContinuousLine.v — The 1D Continuous SBP Number Line.

    Re-export facade for [N05a_ContinuousCore] (Sections 1-4: continuous
    mirror-offset algebra, exponential chart, normalized u in (0, 1) & Klein
    four-group, discrete-to-continuous embedding & density) and
    [N05b_ContinuousCircle] (Sections 5-7: global homeomorphism (0, 1) <-> R,
    continuous rebase, compactification & circle closure RP^1 ~= S^1).

    Verified with Coq / Rocq Prover 9.1.1. *)

From SBP Require Export N05a_ContinuousCore N05b_ContinuousCircle.

Notation u_sign_mirror := N05a_ContinuousCore.u_sign_mirror (only parsing).
Notation in_unit_closed := N05b_ContinuousCircle.in_unit_closed (only parsing).
