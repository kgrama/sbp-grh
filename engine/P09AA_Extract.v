(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AA_Extract.v — Full-Spec Polar64-List OCaml Extraction of
 *  [P09AA_Polar64MatrixCrypto]. Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From SBP Require Import P09AA_Polar64MatrixCrypto.

Extraction "../hardware_specs/p09aa_polar64_matrix_crypto.ml"
  P64_WR
  P64_WT
  p64_zero
  p64_rho
  p64_theta
  p64_pack
  p64_unpack
  p64_mul_word
  p64_conj_word
  p64_rot90_word
  p64_recip_word
  p64_vec_add
  p64_dot
  p64_mat_vec
  p64_transpose_rows
  p64_vec_eq
  p64_kem_encode_bit
  p64_kem_decode_bit
  p64_kem_keygen_mat
  p64_kem_encaps_mat
  p64_kem_decaps_mat
  p64_kem_fo_select_vec
  p64_fal_norm_sq
  p64_fal_sign_mat
  p64_fal_verify_mat
  FALCON512_Q
  FALCON512_BETA_SQ
  kfmt_mlkem512.
