(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Y_AlphaFoldExtract.v — Pure-integer OCaml extraction of packed
 *   SBP16 & Polar16(8:8) AlphaFold Cylinder from [N34_AlphaFoldLine] and
 *   [P00Y_AlphaFoldCylinder]. Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt.
From SBP Require Import N34_AlphaFoldLine P00Y_AlphaFoldCylinder.

Extraction "../hardware_specs/alphafold_cylinder.ml"
  af_sbp16_mul
  af_sbp16_div
  af_sbp16_recip
  af_sbp16_sqrt
  af_sbp16_neg
  af_sbp16_add
  af_sbp16_sub
  af_word_hist_shift
  af_word_hist_sum
  af_p16_pack
  af_p16_rho
  af_p16_theta
  af_p16_mul
  af_p16_div
  af_p16_conj
  af_p16_rot90
  af_p16_sqrt
  af_word_cyl_intercept
  af_word_cyl_rotate
  af_word_cyl_rebase.
