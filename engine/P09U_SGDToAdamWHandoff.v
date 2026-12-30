(*
 * P09U_SGDToAdamWHandoff.v — Formal Model of 50/50 SGD -> AdamW Handoff
 *   with Silent Moment Warmup on Native Polar8 (7:1) State.
 *
 * Reuses [P09R_FractalCNNTraining.tr_clamp_p71] directly.
 * Zero Admitted, zero Axiom, zero Parameter, zero Conjecture.
 *)
From Stdlib Require Import ZArith Lia.
From SBP Require Import P09R_FractalCNNTraining.

Open Scope Z_scope.

(* 1. Exact 50/50 schedule over total_epochs = 4 *)
Definition TOTAL_EPOCHS : Z := 4.
Definition HALF_EPOCHS  : Z := 2.

Inductive opt_phase := PhaseSGD | PhaseAdamW.

Definition phase_of_epoch (ep : Z) : opt_phase :=
  if ep <? HALF_EPOCHS then PhaseSGD else PhaseAdamW.

Theorem phase_split_exact :
  phase_of_epoch 0 = PhaseSGD /\
  phase_of_epoch 1 = PhaseSGD /\
  phase_of_epoch 2 = PhaseAdamW /\
  phase_of_epoch 3 = PhaseAdamW.
Proof.
  unfold phase_of_epoch, HALF_EPOCHS; simpl; repeat split; reflexivity.
Qed.

(* 2. Polar8 (7:1) valid signed range (reuses P09R_FractalCNNTraining.tr_clamp_p71) *)
Definition P71_MAX : Z := 63.

(* 3. State record mirroring sbp_ml_adamw_state_p8_71_t *)
Record opt_state := mk_opt {
  os_w : Z;
  os_m : Z;
  os_v : Z;
  os_t : Z
}.

(* Phase 1: apply SGD step to w while silently warming up (m, v, t) *)
Definition sgd_step_silent_warmup (st : opt_state) (g_sgd m_next v_next : Z) : opt_state :=
  mk_opt (tr_clamp_p71 (os_w st + g_sgd))
         (tr_clamp_p71 m_next)
         (tr_clamp_p71 v_next)
         (os_t st + 1).

Theorem silent_warmup_preserves_sgd_weight :
  forall st g_sgd m1 v1 m2 v2,
    os_w (sgd_step_silent_warmup st g_sgd m1 v1) =
    os_w (sgd_step_silent_warmup st g_sgd m2 v2).
Proof.
  intros; unfold sgd_step_silent_warmup; simpl; reflexivity.
Qed.

Theorem silent_warmup_keeps_moments_bounded :
  forall st g_sgd m_next v_next,
    let st' := sgd_step_silent_warmup st g_sgd m_next v_next in
    -P71_MAX <= os_w st' <= P71_MAX /\
    -P71_MAX <= os_m st' <= P71_MAX /\
    -P71_MAX <= os_v st' <= P71_MAX /\
    os_t st' = os_t st + 1.
Proof.
  intros st g_sgd mn vn; simpl.
  repeat split; try apply tr_clamp_p71_bounded; lia.
Qed.

(* Phase 2: apply AdamW update using primed (m, v) *)
Definition adamw_step_p71 (st : opt_state) (w_delta m_next v_next : Z) : opt_state :=
  mk_opt (tr_clamp_p71 (os_w st + w_delta))
         (tr_clamp_p71 m_next)
         (tr_clamp_p71 v_next)
         (os_t st + 1).

Theorem handoff_moments_primed_and_bounded :
  forall st g_sgd m1 v1 d2 m2 v2,
    0 <= os_t st ->
    let s1 := sgd_step_silent_warmup st g_sgd m1 v1 in
    let s2 := adamw_step_p71 s1 d2 m2 v2 in
    0 < os_t s1 /\
    os_t s2 = os_t st + 2 /\
    -P71_MAX <= os_w s2 <= P71_MAX /\
    -P71_MAX <= os_m s2 <= P71_MAX /\
    -P71_MAX <= os_v s2 <= P71_MAX.
Proof.
  intros st gs m1 v1 d2 m2 v2 Ht; simpl.
  repeat split; try apply tr_clamp_p71_bounded; lia.
Qed.

(* 4. Post-training P07L 4.50-bpe quantization bound (step = 4) *)
Theorem p07l_handoff_quant_error_bounded : forall d,
  -63 <= d <= 63 ->
  Z.abs (d - (d / 4) * 4) <= 3.
Proof.
  intros d Hd.
  pose proof (Z.div_mod d 4 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound d 4 ltac:(lia)) as Hmod.
  lia.
Qed.
