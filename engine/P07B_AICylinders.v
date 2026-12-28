(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07B_AICylinders.v — Verified P07 Series of AI Operator Cylinders
 *  on the SBP Two-Reading & Polar Mirror Lines.
 *
 *  Directly composes:
 *    - [P00_NumberLine]           ([omul_raw], [sbp_neg])
 *    - [P00A_WordStructure]       ([W.msb I L], [W.one I L])
 *    - [P00E_NumberLineOps]       ([line_add], [line_sub], [line_reflect])
 *    - [P00F_TwoReadings]         ([sadd], [ssub], [madd], [msub], [vadd],
 *                                  [the_two_adds_differ_by_the_mirror_gap],
 *                                  [geo_halve_is_sqrt], [geo_double_is_square])
 *    - [P00H_SignMirrorPlane]     ([pt])
 *    - [P00J_PolarMirrorCylinder] ([N02_RadialLogLine] x [N03_PhaseCircleLine]:
 *                                  [is_cyl_code], [is_cyl_finite], [Ft Wt], [Qt Wt],
 *                                  [cyl_rot90 Wt], [cyl_not_conj], [cyl_not_neg],
 *                                  [cyl_not_rad], [cyl_rot90_quarter_turn_laws])
 *
 *  Covers 8 AI operator cylinders (fixing every mirror-mix & phase bug
 *  found in the P00F audit of sdk/ml/):
 *    1. DenseMAC       (Linear / GEMV / GEMM / Conv2D)
 *    2. SoftmaxNorm    (Attention normalization — explicit mirror switch!)
 *    3. RMSNormCyl     (RMSNorm / LayerNorm — exact log-domain halving sqrt)
 *    4. GatedActCyl    (ReLU / LeakyReLU / SwiGLU — mirror-safe 1 - z)
 *    5. GRUCellCyl     (GRU / LSTM recurrence — no ONE-vs-MSB mixing)
 *    6. PolarAttnCyl   (RoPE & complex attention rotation on S^1_theta)
 *    7. PolarSSMCyl    (State-space decay & phase rotation on L_rho x S^1)
 *    8. OptimizerCyl   (SGD / Momentum / AdamW signed mirror update)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero hardcoded bit widths.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder.

Open Scope Z_scope.

Module W := P00A_WordStructure.

Section P07_AICylinders.

  Variables I L : Z.        (* SBP word structure: idx=I, lin=L (e.g. 2,6 for SBP8; 4,12 for SBP16) *)
  Variables Wr Wt : Z.      (* Polar cylinder widths: L_rho (Wr) x S^1_theta (Wt) *)
  Hypothesis HI : 2 <= I.
  Hypothesis HL : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  (** Core two-reading primitives on the SAME SBP word. *)
  Definition ai_msb : Z := W.msb I L.
  Definition ai_one : Z := W.one I L.
  Definition ai_gap : Z := ai_one - ai_msb.

  Definition ai_lin_add (a b : Z) : Z := sadd ai_msb a b.
  Definition ai_lin_sub (a b : Z) : Z := ssub ai_msb a b.
  Definition ai_lin_neg (a : Z) : Z   := line_reflect ai_msb a.

  Definition ai_geo_mul (a b : Z) : Z := madd I L a b.
  Definition ai_geo_div (a b : Z) : Z := msub I L a b.
  Definition ai_geo_rec (a : Z) : Z   := line_reflect ai_one a.

  (** Explicit reading-domain switches (eliminates ONE-vs-MSB mirror mixing). *)
  Definition ai_off_to_geo (a : Z) : Z := a + ai_gap.
  Definition ai_geo_to_off (a : Z) : Z := a - ai_gap.

  Theorem ai_switch_roundtrip_off : forall a,
    ai_geo_to_off (ai_off_to_geo a) = a.
  Proof. intros a. unfold ai_geo_to_off, ai_off_to_geo. lia. Qed.

  Theorem ai_switch_roundtrip_geo : forall a,
    ai_off_to_geo (ai_geo_to_off a) = a.
  Proof. intros a. unfold ai_off_to_geo, ai_geo_to_off. lia. Qed.

  Theorem ai_two_readings_gap : forall a b,
    ai_lin_add a b - ai_geo_mul a b = ai_gap.
  Proof.
    intros a b.
    unfold ai_lin_add, ai_geo_mul, ai_gap, ai_one, ai_msb.
    rewrite (the_two_adds_differ_by_the_mirror_gap I L a b). lia.
  Qed.

  Theorem ai_lin_neg_involutive : forall a,
    ai_lin_neg (ai_lin_neg a) = a.
  Proof. intros a. unfold ai_lin_neg. apply line_reflect_involutive. Qed.

  Theorem ai_geo_rec_involutive : forall a,
    ai_geo_rec (ai_geo_rec a) = a.
  Proof. intros a. unfold ai_geo_rec. apply line_reflect_involutive. Qed.

  (* ===================================================================== *)
  (* 1. DenseMAC Cylinder (Linear / GEMV / GEMM / Conv2D)                  *)
  (* ===================================================================== *)

  (** Multiply weight and activation on the geometric mirror [ai_one],
      explicitly switch back to the sign mirror [ai_msb], then accumulate. *)
  Definition ai_dense_mac (acc w x : Z) : Z :=
    ai_lin_add acc (ai_geo_to_off (ai_geo_mul w x)).

  Theorem ai_dense_mac_zero_term : forall acc,
    ai_dense_mac acc ai_one ai_one = acc.
  Proof.
    intros acc.
    unfold ai_dense_mac, ai_lin_add, ai_geo_to_off, ai_geo_mul, ai_gap, ai_one, ai_msb,
           sadd, madd, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Theorem ai_dense_mac_is_pure_offset_sum : forall acc w x,
    ai_dense_mac acc w x =
    acc + ((w - ai_one) + (x - ai_one)).
  Proof.
    intros acc w x.
    unfold ai_dense_mac, ai_lin_add, ai_geo_to_off, ai_geo_mul, ai_gap, ai_one, ai_msb,
           sadd, madd, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  (* ===================================================================== *)
  (* 2. SoftmaxNorm Cylinder (Attention Normalization, Mirror-Safe!)       *)
  (* ===================================================================== *)

  (** Subtract the max logit strictly on the sign mirror [ai_msb], switch
      to geometric reading [ai_one], and switch BACK to [ai_msb] before
      any offset accumulation — preventing the ONE-vs-MSB +Q drift bug. *)
  Definition ai_softmax_shift (x x_max : Z) : Z := ai_lin_sub x x_max.

  Definition ai_softmax_accum (sum_off g_geo : Z) : Z :=
    ai_lin_add sum_off (ai_geo_to_off g_geo).

  Theorem ai_softmax_shift_preserves_diff : forall x y x_max,
    ai_softmax_shift x x_max - ai_softmax_shift y x_max = x - y.
  Proof.
    intros x y x_max.
    unfold ai_softmax_shift, ai_lin_sub, ssub, line_sub.
    lia.
  Qed.

  Theorem ai_softmax_shift_max_at_mirror : forall x_max,
    ai_softmax_shift x_max x_max = ai_msb.
  Proof.
    intros x_max.
    unfold ai_softmax_shift, ai_lin_sub, ssub, line_sub.
    lia.
  Qed.

  Theorem ai_softmax_accum_no_mirror_mix : forall sum_off g_geo,
    ai_softmax_accum sum_off g_geo - ai_msb =
    (sum_off - ai_msb) + (g_geo - ai_one).
  Proof.
    intros sum_off g_geo.
    unfold ai_softmax_accum, ai_lin_add, ai_geo_to_off, ai_gap, ai_one, ai_msb,
           sadd, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Definition ai_softmax_norm (g_geo sum_geo : Z) : Z :=
    ai_geo_div g_geo sum_geo.

  Theorem ai_softmax_norm_self_is_one : forall g_geo,
    ai_softmax_norm g_geo g_geo = ai_one.
  Proof.
    intros g_geo.
    unfold ai_softmax_norm, ai_geo_div, msub, line_sub, ai_one.
    lia.
  Qed.

  (* ===================================================================== *)
  (* 3. RMSNormCyl (RMSNorm / LayerNorm — Exact Log-Domain Halving Sqrt)   *)
  (* ===================================================================== *)

  (** Halving displacement around [ai_one] is exact square root in log space;
      doubling displacement around [ai_one] is exact squaring. *)
  Definition ai_geo_sqrt (a : Z) : Z := ai_one + (a - ai_one) / 2.
  Definition ai_geo_sq   (a : Z) : Z := ai_geo_mul a a.

  Theorem ai_rmsnorm_sqrt_sq_exact : forall a,
    (a - ai_one) mod 2 = 0 ->
    ai_geo_sq (ai_geo_sqrt a) = a.
  Proof.
    intros a Heven.
    unfold ai_geo_sq, ai_geo_mul, ai_geo_sqrt, ai_one,
           madd, line_add, P00_NumberLine.omul_raw in *.
    pose proof (Z.div_exact (a - W.one I L) 2 ltac:(lia)) as Hde.
    apply Hde in Heven. lia.
  Qed.

  Theorem ai_rmsnorm_sqrt_unit :
    ai_geo_sqrt ai_one = ai_one.
  Proof.
    unfold ai_geo_sqrt, ai_one. replace (W.one I L - W.one I L) with 0 by lia.
    change (0 / 2) with 0. lia.
  Qed.

  Definition ai_rmsnorm_scale (x inv_rms gamma : Z) : Z :=
    ai_geo_mul (ai_geo_mul x inv_rms) gamma.

  Theorem ai_rmsnorm_scale_identity : forall x,
    ai_rmsnorm_scale x ai_one ai_one = x.
  Proof.
    intros x.
    unfold ai_rmsnorm_scale, ai_geo_mul, ai_one, madd, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  (* ===================================================================== *)
  (* 4. GatedActCyl (ReLU / LeakyReLU / SwiGLU — Mirror-Safe 1 - z)        *)
  (* ===================================================================== *)

  (** Gate complement strictly on the sign mirror [ai_msb] using an explicit
      unit displacement [unit_off] (NEVER subtracting from [ai_one]!). *)
  Definition ai_gate_comp (unit_off z : Z) : Z :=
    ai_lin_sub (ai_msb + unit_off) z.

  Theorem ai_gate_comp_involutive : forall unit_off z,
    ai_gate_comp unit_off (ai_gate_comp unit_off z) = z.
  Proof.
    intros unit_off z.
    unfold ai_gate_comp, ai_lin_sub, ssub, line_sub.
    lia.
  Qed.

  Theorem ai_gate_comp_at_zero : forall unit_off,
    ai_gate_comp unit_off ai_msb = ai_msb + unit_off.
  Proof.
    intros unit_off.
    unfold ai_gate_comp, ai_lin_sub, ssub, line_sub.
    lia.
  Qed.

  Theorem ai_gate_comp_at_one : forall unit_off,
    ai_gate_comp unit_off (ai_msb + unit_off) = ai_msb.
  Proof.
    intros unit_off.
    unfold ai_gate_comp, ai_lin_sub, ssub, line_sub.
    lia.
  Qed.

  (** Sign-mirror ReLU: clamps negative words (< ai_msb) to the mirror. *)
  Definition ai_relu (x : Z) : Z :=
    if x <? ai_msb then ai_msb else x.

  Theorem ai_relu_nonneg : forall x,
    ai_msb <= ai_relu x.
  Proof.
    intros x. unfold ai_relu.
    destruct (x <? ai_msb) eqn:H; lia.
  Qed.

  Theorem ai_relu_idempotent : forall x,
    ai_relu (ai_relu x) = ai_relu x.
  Proof.
    intros x. unfold ai_relu.
    destruct (x <? ai_msb) eqn:H.
    - replace (ai_msb <? ai_msb) with false by lia. reflexivity.
    - rewrite H. reflexivity.
  Qed.

  (* ===================================================================== *)
  (* 5. GRUCellCyl (GRU / LSTM Recurrence — Zero Mirror Mixing)            *)
  (* ===================================================================== *)

  (** Pure offset-domain linear blend: h_next = h + z * (h_tilde - h).
      Written with explicit sign-mirror displacement [z_off] relative to
      [ai_msb] and [unit_off], so z = 0 gives exact [h] and z = 1 gives
      exact [h_tilde]. *)
  Definition ai_gru_blend (unit_off h h_tilde z : Z) : Z :=
    let dz := z - ai_msb in
    let dh := ai_lin_sub h_tilde h - ai_msb in
    ai_msb + (h - ai_msb) + (dz * dh) / unit_off.

  Theorem ai_gru_identity_at_zero_gate : forall unit_off h h_tilde,
    unit_off > 0 ->
    ai_gru_blend unit_off h h_tilde ai_msb = h.
  Proof.
    intros unit_off h h_tilde Hpos.
    unfold ai_gru_blend. cbn.
    replace (ai_msb - ai_msb) with 0 by lia.
    replace (0 * (ai_lin_sub h_tilde h - ai_msb)) with 0 by lia.
    rewrite Z.div_0_l by lia.
    lia.
  Qed.

  Theorem ai_gru_replace_at_one_gate : forall unit_off h h_tilde,
    unit_off > 0 ->
    ai_gru_blend unit_off h h_tilde (ai_msb + unit_off) = h_tilde.
  Proof.
    intros unit_off h h_tilde Hpos.
    unfold ai_gru_blend, ai_lin_sub, ssub, line_sub. cbn.
    replace (ai_msb + unit_off - ai_msb) with unit_off by lia.
    rewrite Z.mul_comm, Z_div_mult by lia.
    lia.
  Qed.

  (* ===================================================================== *)
  (* 6. PolarAttnCyl (RoPE & Complex Attention on L_rho x S^1_theta)       *)
  (* ===================================================================== *)

  Definition ai_rope_turn (dtheta : Z) (p : pt) : pt :=
    (fst p, (snd p + dtheta) mod Ft Wt).

  Definition ai_attn_conj (p : pt) : pt := cyl_not_conj Wt p.

  Theorem ai_rope_preserves_rho : forall dtheta p,
    fst (ai_rope_turn dtheta p) = fst p.
  Proof. intros. reflexivity. Qed.

  Theorem ai_rope_preserves_cyl_code : forall dtheta p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (ai_rope_turn dtheta p).
  Proof.
    intros dtheta [r t] [Hr _].
    unfold is_cyl_code, ai_rope_turn. cbn.
    split; [exact Hr |].
    unfold is_phase_code.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem ai_rope_cancel : forall dtheta p,
    0 <= snd p < Ft Wt ->
    ai_rope_turn (-dtheta) (ai_rope_turn dtheta p) = p.
  Proof.
    intros dtheta [r t] Ht. cbn in Ht.
    unfold ai_rope_turn. cbn.
    f_equal.
    assert (HF : Ft Wt > 0) by (unfold Ft; pose proof (Z.pow_pos_nonneg 2 Wt ltac:(lia) ltac:(lia)); lia).
    rewrite Zplus_mod_idemp_l.
    replace (t + dtheta + -dtheta) with t by lia.
    apply Z.mod_small. exact Ht.
  Qed.

  Theorem ai_rope_qt_is_rot90 : forall p,
    ai_rope_turn (Qt Wt) p = cyl_rot90 Wt p.
  Proof. intros p. reflexivity. Qed.

  Theorem ai_rope_4qt_identity : forall p,
    0 <= snd p < Ft Wt ->
    ai_rope_turn (Qt Wt) (ai_rope_turn (Qt Wt) (ai_rope_turn (Qt Wt) (ai_rope_turn (Qt Wt) p))) = p.
  Proof.
    intros p Ht.
    rewrite !ai_rope_qt_is_rot90.
    exact (proj1 (proj2 (cyl_rot90_quarter_turn_laws Wt p HWt Ht))).
  Qed.

  (* ===================================================================== *)
  (* 7. PolarSSMCyl (State-Space Decay & Phase Rotation on L_rho x S^1)    *)
  (* ===================================================================== *)

  (** Single-mode SSM step: phase advances mod [Ft Wt], radius preserved
      when |A| = 1 (exact zero-drift oscillation on the unit cylinder!). *)
  Definition ai_ssm_unit_step (omega : Z) (state : pt) : pt :=
    ai_rope_turn omega state.

  Theorem ai_ssm_unit_zero_drift : forall omega state,
    fst (ai_ssm_unit_step omega state) = fst state.
  Proof. intros. reflexivity. Qed.

  Theorem ai_ssm_unit_preserves_code : forall omega state,
    is_cyl_code Wr Wt state ->
    is_cyl_code Wr Wt (ai_ssm_unit_step omega state).
  Proof. intros. apply ai_rope_preserves_cyl_code. assumption. Qed.

  Theorem ai_ssm_conj_preserves_finite : forall state,
    is_cyl_finite Wr Wt state ->
    is_cyl_finite Wr Wt (ai_attn_conj state).
  Proof.
    intros state Hf.
    unfold ai_attn_conj.
    exact (proj1 (proj2 (cyl_not_preserves_finite_and_swaps_disk Wr Wt state HWr HWt Hf))).
  Qed.

  (* ===================================================================== *)
  (* 8. OptimizerCyl (SGD / Momentum / AdamW Signed Mirror Update)         *)
  (* ===================================================================== *)

  (** Signed weight update strictly on the sign mirror [ai_msb]. *)
  Definition ai_opt_update (w decay_off step_off : Z) : Z :=
    ai_lin_sub w (ai_lin_add decay_off step_off).

  Theorem ai_opt_zero_step_exact : forall w,
    ai_opt_update w ai_msb ai_msb = w.
  Proof.
    intros w.
    unfold ai_opt_update, ai_lin_sub, ai_lin_add, ai_msb,
           ssub, sadd, line_sub, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Theorem ai_opt_antisym_step : forall w g,
    ai_opt_update w ai_msb g - w = -(ai_opt_update w ai_msb (ai_lin_neg g) - w).
  Proof.
    intros w g.
    unfold ai_opt_update, ai_lin_sub, ai_lin_add, ai_lin_neg, ai_msb,
           ssub, sadd, line_sub, line_add, line_reflect, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Theorem ai_opt_decay_and_step_add : forall w decay_off step_off,
    ai_opt_update w decay_off step_off - w =
    -((decay_off - ai_msb) + (step_off - ai_msb)).
  Proof.
    intros w decay_off step_off.
    unfold ai_opt_update, ai_lin_sub, ai_lin_add, ai_msb,
           ssub, sadd, line_sub, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

End P07_AICylinders.
