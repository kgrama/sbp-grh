(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07N_Extract.v — Pure-integer OCaml extraction of [P07N_SBP8TrainFinite].
 *  Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From SBP Require Import P07N_SBP8TrainFinite.

Extraction "../hardware_specs/p07_sbp8_train.ml"
  clamp_disp
  to_disp
  from_disp
  sym_shift
  sgd_step_word
  sgd_step_vec
  train_steps.