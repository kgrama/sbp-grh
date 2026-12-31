(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AD_Extract.v — Full-Spec OCaml Extraction of the Falcon-512 Coq Stack:
 *    - [P09AB_ShaShakePDE]           (Keccak-f[1600], SHA3-256, SHAKE128/256, HashToPoint)
 *    - [P09AC_Falcon512CodecKeyGen]  (mod 12289 NTT, KeyGen, 14-bit PK codec, Golomb-Rice sig codec)
 *    - [P09AD_Falcon512TrapdoorSampler] (Gaussian sampler, integer trapdoor Sign->Verify)
 *
 *  Zero R, zero float, zero Classical axioms. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt.
From SBP Require Import
  P09AB_ShaShakePDE
  P09AC_Falcon512CodecKeyGen
  P09AD_Falcon512TrapdoorSampler
  P09AE_Falcon512FFSampling.

Extraction "../hardware_specs/p09ad_falcon512_stack.ml"
  keccak_f1600
  sha3_256
  shake128
  shake256
  falcon_hash_to_point_n
  falcon_hash_to_point_512
  FQ
  FALCON_PSI_512
  FALCON_PSI_INV_512
  FALCON_INV_512
  fq_add
  fq_sub
  fq_mul
  fq_pow
  fq_inv
  ntt_eval_all
  ntt_inv_all
  ntru_compute_pk_ntt
  ntru_check_pk_rel
  ntru_check_basis_ntt
  psi_4
  psi_inv_4
  inv_4
  falcon_pk_encode
  falcon_pk_decode
  gr_encode_coeff
  gr_decode_coeff
  gr_encode_vec
  falcon_sig_encode_raw
  center_sample_1d
  dg_accept_int
  sampler_z_from_bytes
  round_div_int
  falcon_trapdoor_step
  falcon_sig_norm_ok
  falcon_sign_retry
  falcon_sign_with_shake256
  poly_split
  poly_merge
  ff_sample
  sample_tree_n4.
