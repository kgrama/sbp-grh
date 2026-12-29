(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07E_Extract.v — Pure-integer OCaml extraction of [P07E_NTRUDiscreteGaussian].
 *  Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt.
From SBP Require Import P07E_NTRUDiscreteGaussian.

Extraction "../hardware_specs/p07_ntru_dg.ml"
  ntru_det
  ntru_v1
  ntru_v2
  ntru_s1
  ntru_s2
  ntru_norm_sq
  dg_log_w
  dg_log_w2.
