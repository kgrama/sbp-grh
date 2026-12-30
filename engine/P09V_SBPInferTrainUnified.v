(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09V_SBPInferTrainUnified.v — Consolidated End-to-End Formal Contract
 *  for Native SBP8 / Polar8(7:1) Inference, Training, and 4-Bit P07L Quantization.
 *
 *  Consolidates and directly imports:
 *    - P00F_TwoReadings          (geo vs off readings, virtual sign-mirror vadd)
 *    - P09L_SBP4AdaptiveConvert  (18-byte 4.50-bpe SBP4/Polar4 pack/unpack)
 *    - P09N_SBP8TrainFinite      (inductive finite SBP8 [2, 253] closure)
 *    - P09R_FractalCNNTraining   (Polar8 [-63, 63], contractive shift-SGD)
 *    - P09S_Looped7LayerModel    (7-layer shared-weight residual & non-vanishing BPTT)
 *    - P09T_S4RepoPipelineFix    (unigram collapse proof & Two-Readings fix)
 *    - P09U_SGDToAdamWHandoff    (bounded phase-handoff state)
 *
 *  Zero [Admitted], zero [Axiom], zero [Parameter], zero [Conjecture].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import
  P09L_SBP4AdaptiveConvert
  P09N_SBP8TrainFinite
  P09R_FractalCNNTraining
  P09S_Looped7LayerModel
  P09T_S4RepoPipelineFix
  P09U_SGDToAdamWHandoff.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Winning Alternating Schedule: SAM -> SGD -> SAM -> SGD                 *)
(* ------------------------------------------------------------------------- *)

Inductive train_op := OpSAM | OpSGD.

Definition alt_schedule (ep : Z) : train_op :=
  if Z.even ep then OpSAM else OpSGD.

Theorem alt_sam_sgd_schedule :
  alt_schedule 0 = OpSAM /\
  alt_schedule 1 = OpSGD /\
  alt_schedule 2 = OpSAM /\
  alt_schedule 3 = OpSGD.
Proof.
  unfold alt_schedule; simpl; repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Master Consolidated SBP Native Infer + Train Theorem                   *)
(* ------------------------------------------------------------------------- *)

Theorem sbp_native_infer_train_contract :
  (* (a) Finite SBP8 training never hits 0, -INF, +INF, or NaN *)
  (forall schedule ws,
     Forall is_finite_sbp8 ws ->
     Forall is_finite_sbp8 (train_steps ws schedule) /\
     Forall (fun w => ~ is_sentinel_sbp8 w) (train_steps ws schedule)) /\
  (* (b) Native Polar8 (7:1) updates stay strictly in [-63, 63] *)
  (forall w grad_acc sh, -63 <= loop_update_p71 w grad_acc sh <= 63) /\
  (* (c) Unswitched same-sign vadd collapses to unigram; Two-Readings breaks it *)
  (exists w1 w2 x1 x2,
     length w1 = length x1 /\ length w2 = length x1 /\ length x1 = length x2 /\
     bilinear_dot w1 x1 > bilinear_dot w2 x1 /\
     bilinear_dot w2 x2 > bilinear_dot w1 x2) /\
  (* (d) P07S residual BPTT never vanishes on positive incoming gradient *)
  (forall n g, 0 < g -> 0 < loop_bwd n (fun x => x / 2) g) /\
  (* (e) Exact 4-bit SBP4/Polar4 pack/unpack round-trip (4.50 bpe) *)
  (forall p m, 0 <= m <= 7 ->
     sbp4_is_pos (sbp4_pack p m) = p /\ sbp4_mag (sbp4_pack p m) = m) /\
  (* (f) P07L step-4 quantization error bound *)
  (forall d, -63 <= d <= 63 -> Z.abs (d - (d / 4) * 4) <= 3).
Proof.
  refine (conj train_steps_never_nan_or_zero
         (conj loop_update_p71_bounded
         (conj bilinear_dot_breaks_unigram_collapse
         (conj loop_bwd_no_vanish_pos
         (conj sbp4_pack_unpack_exact
               p07l_handoff_quant_error_bounded))))).
Qed.
