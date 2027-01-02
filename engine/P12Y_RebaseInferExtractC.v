(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P12Y_RebaseInferExtractC.v — the word operations, extracted for C.

    Rocq writes its extracted syntax as JSON; hardware_specs/rocq_json_to_c.py
    prints each definition in it as one C function, named sx_ and its Rocq name. Z becomes
    int64_t. The only names not printed from the JSON are the Z operations
    below, which the C prologue defines: division and modulo round down, as in
    Rocq.

    sdk/ml/Makefile, target extract, runs both steps.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Extraction ZArith List Bool.
From SBP Require Import P12A_RebaseAccWord P12B_RebaseGemmWord P12B1_RebaseWord16
                        P12C_RebaseSoftmax P12D_RebaseNonlin P12F_RebaseDiffusion
                        P12F1_BaseDeltaLine
                        P12G_RebaseInfer P12H_RebaseStateSpace P12I_DeltaLine
                        P12K_CodeSum.

(** The corrections fixed, so every extracted function is first order. *)
Definition lsum16 (p q : Z) : Z := lsum sum16 p q.
Definition logsig16 (v : Z) : Z := logsig sum16 v.

Extraction Language JSON.
Extraction Inline lsum logsig lin16 lin lnx tanh_rel.

Extract Inlined Constant Z.add => "z_add".
Extract Inlined Constant Z.sub => "z_sub".
Extract Inlined Constant Z.mul => "z_mul".
Extract Inlined Constant Z.opp => "z_opp".
Extract Inlined Constant Z.div => "z_div".
Extract Inlined Constant Z.modulo => "z_mod".
Extract Inlined Constant Z.pow => "z_pow".
Extract Inlined Constant Z.max => "z_max".
Extract Inlined Constant Z.min => "z_min".
Extract Inlined Constant Z.abs => "z_abs".
Extract Inlined Constant Z.sgn => "z_sgn".
Extract Inlined Constant Z.log2 => "z_log2".
Extract Inlined Constant Z.shiftl => "z_shl".
Extract Inlined Constant Z.shiftr => "z_shr".
Extract Inlined Constant Z.leb => "z_leb".
Extract Inlined Constant Z.ltb => "z_ltb".
Extract Inlined Constant Z.eqb => "z_eqb".
Extract Inlined Constant eqb => "b_eqb".
Extract Inlined Constant negb => "b_not".

Extraction "sbp_rebase.json"
  sbp4 sbp8 sbp16 Q11 zero nan bad disp16 up16 wput wneg wmul wadd sum16 dif16 ln16 exp16
  of_bin shift_of divide rim_code line_disp shift_code shift_at misses qcode lift lift_at wshift acc_add anum
  GAP LN2 DEPTH REACH delta swell span bpos bscale halvings near mput doublings brought back_pos top_of far rated ratio blk_for XTOP GRAIN offs x_far k_hi PTOP pfar moved PGRAIN PONE
  lsum16 logsig16 unlog wnum rms_pos wsilu rdiv
  soft_pos gelu_pos gelut_pos tanh_pos wexp wsoftplus wgelu wgelut wtanh wsigmoid wrelu sstep axpby.
