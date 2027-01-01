(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12Z_RebaseGemmExtract.v — extraction of the N36 algorithms at the SBP
    word line. Zero R in the extracted code.

    ldot, lgemv and lgemm extract once, as functions of a line. sbp_line is the
    line they run on, so any algorithm written over N36 sline extracts to SBP
    words by applying it to sbp_line.

    Words are SBP4, SBP8 and SBP16. A word extracts as Sent code, a sentinel
    with no base, or On (code, base).

    ExtrOcamlZInt maps Z to the OCaml 63-bit int, range -2^62 .. 2^62 - 1.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlZInt.
From SBP Require Import N36_RebaseAccLine P12A_RebaseAccWord P12B_RebaseGemmWord
                        P12B1_RebaseWord16 P12C_RebaseSoftmax P12D_RebaseNonlin
                        P12E_RebaseTransformer P12F_RebaseDiffusion.

Extraction Language OCaml.

Extraction "../hardware_specs/sbp_rebase_gemm.ml"
  ldot lgemv lgemm sbp_line fmsb fone frdx dmax code_bad bad up enc_d dist anum store
  zero nan acc_add acc_rebase
  w_mul widen add_wide mul_4_8 add_8_8 dot_4_8 gemv_4_8 gemm_4_8
  sbp_dot sbp_gemv sbp_gemm disp pick_base enc enc_block
  sum16 dif16 exp16 ln16 disp16 wput wneg wmul wadd
  total logp softmax softmax_16 softmax_8
  act norm act_8 norm_8 lin16 sigmoid16 tanh16 relu16 silu16 gelu16 swiglu16 geglu16
  rmsnorm16 layernorm16
  rope16 op16 requant norm8 rope gate attend head_step block layers
  empty step greedy conv up2 cat gn_silu ln_silu resblock mha cross mod_norm
  gate_add dit axpby guide net_words sample_step sample.
