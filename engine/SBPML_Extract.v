(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Extract.v — Verified Rocq 9.1.1 OCaml Extraction of the Clean SBP ML Stack.
 *
 *  Extracts all verified computable kernels from:
 *    - [SBPML_Formats]    (SBP4 2:2, SBP8 3:5, bit-shift 16b header, 32-elem blocks)
 *    - [SBPML_PolarOps]   (Polar16 8:8 & dynamic-scale Polar8 4:4 cylinder ops)
 *    - [SBPML_Convert]    (SBP4 <-> SBP8 <-> Polar16 <-> Polar8 converters)
 *    - [SBPML_Linear]     (Multiplier-free SBP4xSBP8 -> geometric SBP8 + P00F sadd_hs)
 *    - [SBPML_Nonlin]     (Polar16 Softmax, RMSNorm, LayerNorm, S^1 activations)
 *    - [SBPML_AttnLayers] (Polar8 KV + Polar16 Hermitian attn, GRU, SSM, MoE, PLE)
 *    - [SBPML_Train]      (Unified geometric SBP8 SGD/Momentum/AdamW + SBP8->SBP4 sync)
 *
 *  Zero R, zero float, zero Classical axioms, zero raw int mul/div/mod.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZInt.
From SBP Require Import
  SBPML_Formats
  SBPML_PolarOps
  SBPML_Convert
  SBPML_Linear
  SBPML_Nonlin
  SBPML_AttnLayers
  SBPML_Train.

Extraction "../hardware_specs/sbp_ml_extracted.ml"
  (* Formats *)
  S4_I S4_L S4_HALF S4_ONE S4_MASK S4_Q S4_GAP S4_TOP
  S8_I S8_L S8_HALF S8_ONE S8_MASK S8_Q S8_GAP S8_TOP
  s4_is_sentinel s8_is_sentinel s4_neg s8_neg
  s8_is_pos s8_abs s8_geo_disp s4_is_pos s4_abs s4_geo_disp
  hdr_pack hdr_base_id hdr_s_off
  mk_sbp4_blk s4_hdr s4_qs
  mk_sbp8_blk s8_beta s8_ws
  mk_polar8_blk p8_beta p8_ks
  (* Polar16 & Polar8 cylinder ops *)
  P16_WR P16_WT P16_HR P16_FR P16_FT P16_QT P16_HT P16_RMASK P16_TMASK P16_RTOP
  P8_WR P8_WT P8_HR P8_FR P8_FT P8_QT P8_HT P8_RMASK P8_TMASK P8_RTOP
  p16_pack p16_rho p16_theta p16_unpack p16_is_sentinel
  p8_pack p8_rho p8_theta p8_unpack p8_is_sentinel
  p16_conj p16_neg p16_recip p16_turn p16_rot90 p16_sqrt
  p16_rebase_step p16_rebase_rho
  p16_mul_rebased p16_div_rebased p16_rope_turn p16_ssm_step
  p8_rebase_step p8_rebase_rho p8_turn_rc p8_conj_rc
  (* Converters *)
  s4_to_s8 s8_clamp_s4_pos s8_to_s4_with_off s8_max_abs_disp s8_blk_to_s4_blk
  s8_to_p16 s8_clamp_pos p16_to_s8
  p16_to_p8_rcyl p8_rcyl_to_p16
  (* Linear & P00F Halve-and-Square Accumulation *)
  s8_rebase_geo_step s8_rebase_geo
  s8_geo_mul_rebased s4_lift_geo_s8 s4_s8_mul_rebased
  s8_geo_halve_k s8_geo_square_k s8_sadd_hs_pos s8_sadd_hs
  s8_acc_step sbp4_sbp8_dot_loop sbp4_sbp8_blk_dot sbp8_vadd_blk
  (* Polar16 Nonlinears *)
  p16_clamp_rad p16_softmax_shift p16_softmax_accum_hs p16_softmax_norm
  p16_rad_sq p16_rmsnorm_inv_rms p16_rmsnorm_scale p16_layernorm_center
  p16_clamp_qtr p16_is_neg_half
  p16_tanh p16_softcap p16_sigmoid p16_silu p16_swiglu p16_gelu p16_geglu p16_relu
  (* Attention, Polar8 KV & Extra Layers *)
  p16_hermitian_prod attn_kv_store_p8 attn_kv_load_p16
  attn_causal_allow attn_swa_allow attn_shared_kv_layer
  gru_polar16_blend ssm_polar16_step
  moe_row_idx moe_row_expert moe_row_local ple_inject_s8
  (* Unified Geometric SBP8 Training *)
  s8_geo_lr_shift s8_sgd_step s8_mom_step s8_adamw_step s8_train_sync_blk.
