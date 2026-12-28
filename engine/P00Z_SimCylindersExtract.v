(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Z_SimCylindersExtract.v — Pure-integer OCaml extraction of all 10
 *   P00E Number-Line SBP Cylinders from [P00Y_AlphaFoldCylinder] and
 *   [P00Z_SimCylinders]. Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt.
From SBP Require Import P00Y_AlphaFoldCylinder P00Z_SimCylinders.

Extraction "../hardware_specs/sim_cylinders.ml"
  ang_turn
  nl_rebase_word
  pm_cyl_step
  fl_cyl_step
  kn_cyl_step
  gs_cyl_step
  qm_cyl_phase_step
  md_cyl_step
  eq_cyl_mm_step
  ff_cyl_step
  kb_cyl_step
  af_line_cyl_rotate
  af_line_cyl_rebase.
