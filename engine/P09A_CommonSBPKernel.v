(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09A_CommonSBPKernel.v — Extracted Unified Common SBP ML/LLM Kernel.
 *
 *  Consolidates the shared primitive layer called across all sdk/ml/*.h files:
 *    - sbp_ai_cylinders.h, sbp_ai_cylinders_simd.h, sbp_ai_kernel.h,
 *      sbp_flash_attn.h, sbp_attn_ext.h, sbp_fused_act.h, sbp_altup.h,
 *      sbp_guardrail.h, sbp_mtp_affine.h, sbp_oracle.h, sbp_sparse_draft.h,
 *      sbp_cnn_rnn.h, sbp4_block.h, sbp8_train_tile.h.
 *
 *  Unifies the 4 key duplications found in sdk/ml/:
 *    1. Single format descriptor [sbp_kfmt] covering all 6 formats:
 *       SBP4, SBP8, SBP16, Polar4, Polar8, Polar16.
 *    2. Single [k_scale_signed_geo] (replaces 4 copies: dense_mac inline,
 *       sbp_fa_rescale_off, sbp_k_scale_signed_geo, swiglu inline).
 *    3. Single [k_softmax_geo_clamp] (replaces 3 copies in sbp_k_softmax,
 *       sbp_flash_attn_row, sbp_softmax_sink_sbp16).
 *    4. Single [k_lin_clamp_rebase] + [k_phase_turn] directly bridging
 *       [P00_NumberLine], [P00E_NumberLineOps], [P00F_TwoReadings], and
 *       [P09J_SuperblockScale].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import
  P00_NumberLine
  P00E_NumberLineOps
  P00F_TwoReadings
  N06_RebaseLine
  P09J_SuperblockScale.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Unified Format Descriptor (SBP4 / SBP8 / SBP16 / Polar4 / 8 / 16)      *)
(* ========================================================================= *)

Record sbp_kfmt : Type := mk_kfmt {
  kf_msb       : Z;    (* sign / radial mirror (half = 2^(W-1)) *)
  kf_one       : Z;    (* multiplicative mirror (3/4 word for SBP; msb for Polar) *)
  kf_q         : Z;    (* superblock / index stride *)
  kf_mask      : Z;    (* word bitmask 2^W - 1 *)
  kf_top       : Z;    (* max finite code (mask - 2 for SBP; mask for Polar) *)
  kf_phase_mod : Z;    (* 0 for SBP; 4 / 16 / 256 for Polar4 / 8 / 16 *)
  kf_signed    : bool  (* true for SBP, false for Polar *)
}.

Definition kf_gap (f : sbp_kfmt) : Z := kf_one f - kf_msb f.

Definition kfmt_sbp4    : sbp_kfmt := mk_kfmt 0x0008 0x000C 0x0004 0x000F 0x000D 0   true.
Definition kfmt_sbp8    : sbp_kfmt := mk_kfmt 0x0080 0x00C0 0x0040 0x00FF 0x00FD 0   true.
Definition kfmt_sbp16   : sbp_kfmt := mk_kfmt 0x8000 0xC000 0x4000 0xFFFF 0xFFFD 0   true.
Definition kfmt_polar4  : sbp_kfmt := mk_kfmt 0x0008 0x0008 4      0x000F 0x000F 4   false.
Definition kfmt_polar8  : sbp_kfmt := mk_kfmt 0x0080 0x0080 16     0x00FF 0x00FF 16  false.
Definition kfmt_polar16 : sbp_kfmt := mk_kfmt 0x8000 0x8000 256    0xFFFF 0xFFFF 256 false.

Theorem kfmt_sbp_matches_number_line :
  kf_msb kfmt_sbp8  = c_smallest_pos 128 /\
  kf_top kfmt_sbp8  = c_largest_pos 128  /\
  kf_mask kfmt_sbp8 = c_nan 128          /\
  kf_msb kfmt_sbp16 = c_smallest_pos H16 /\
  kf_top kfmt_sbp16 = c_largest_pos H16  /\
  kf_mask kfmt_sbp16 = c_nan H16.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

Theorem kfmt_polar_zero_gap :
  kf_gap kfmt_polar4 = 0 /\ kf_gap kfmt_polar8 = 0 /\ kf_gap kfmt_polar16 = 0.
Proof.
  repeat split; reflexivity.
Qed.

(* ========================================================================= *)
(* 2. Sentinel Guard, Reflection & Reading-Domain Switches                   *)
(* ========================================================================= *)

Definition k_is_sentinel (f : sbp_kfmt) (w : Z) : bool :=
  (w <=? 1) || (kf_top f <? w).

Definition k_neg_code (f : sbp_kfmt) (w : Z) : Z :=
  if k_is_sentinel f w then w else kf_mask f - w.

Theorem k_neg_code_involutive : forall f w,
  kf_mask f = kf_top f + 2 ->
  k_neg_code f (k_neg_code f w) = w.
Proof.
  intros f w Hmask; unfold k_neg_code, k_is_sentinel.
  destruct (w <=? 1) eqn:H1.
  - simpl. rewrite H1; reflexivity.
  - simpl. destruct (kf_top f <? w) eqn:H2.
    + rewrite H1, H2; reflexivity.
    + apply Z.leb_gt in H1; apply Z.ltb_ge in H2.
      assert (H3 : (kf_mask f - w <=? 1) = false) by (apply Z.leb_gt; lia).
      assert (H4 : (kf_top f <? kf_mask f - w) = false) by (apply Z.ltb_ge; lia).
      rewrite H3, H4; simpl; lia.
Qed.

Definition k_off_to_geo (f : sbp_kfmt) (a : Z) : Z := a + kf_gap f.
Definition k_geo_to_off (f : sbp_kfmt) (a : Z) : Z := a - kf_gap f.

Theorem k_switch_roundtrip_off : forall f a,
  k_geo_to_off f (k_off_to_geo f a) = a.
Proof.
  intros f a; unfold k_geo_to_off, k_off_to_geo; lia.
Qed.

Theorem k_switch_roundtrip_geo : forall f a,
  k_off_to_geo f (k_geo_to_off f a) = a.
Proof.
  intros f a; unfold k_off_to_geo, k_geo_to_off; lia.
Qed.

(* ========================================================================= *)
(* 3. Core Linear & Geometric Primitives (P00E / P00F)                       *)
(* ========================================================================= *)

Definition k_lin_add (f : sbp_kfmt) (a b : Z) : Z := line_add (kf_msb f) a b.
Definition k_lin_sub (f : sbp_kfmt) (a b : Z) : Z := line_sub (kf_msb f) a b.
Definition k_geo_mul (f : sbp_kfmt) (a b : Z) : Z := line_add (kf_one f) a b.
Definition k_geo_div (f : sbp_kfmt) (a b : Z) : Z := line_sub (kf_one f) a b.
Definition k_geo_rec (f : sbp_kfmt) (a : Z)   : Z := line_reflect (kf_one f) a.
Definition k_geo_sqrt (f : sbp_kfmt) (a : Z)  : Z := kf_one f + (a - kf_one f) / 2.

Theorem k_two_readings_gap : forall f a b,
  k_lin_add f a b - k_geo_mul f a b = kf_gap f.
Proof.
  intros f a b; unfold k_lin_add, k_geo_mul, kf_gap, line_add, omul_raw; lia.
Qed.

Theorem k_lin_add_sub_cancel : forall f a b,
  k_lin_sub f (k_lin_add f a b) b = a.
Proof.
  intros f a b; apply line_add_sub_cancel.
Qed.

Theorem k_geo_mul_div_cancel : forall f a b,
  k_geo_div f (k_geo_mul f a b) b = a.
Proof.
  intros f a b; apply line_add_sub_cancel.
Qed.

Theorem k_geo_sqrt_sq_exact : forall f a,
  (a - kf_one f) mod 2 = 0 ->
  k_geo_mul f (k_geo_sqrt f a) (k_geo_sqrt f a) = a.
Proof.
  intros f a Heven.
  unfold k_geo_mul, k_geo_sqrt, line_add, omul_raw.
  pose proof (Z.div_exact (a - kf_one f) 2 ltac:(lia)) as Hde.
  apply Hde in Heven; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3b. Reconciled Carry-In Thresholds (Both Valid for Their Mirror)          *)
(*     - Sign mirror      (sbp_ai_cylinders_simd.h:521): a + b >= 2 * mp     *)
(*     - Complement/one   (sbp_ai_cylinders.h:90):       a + b >= 2 * mp - 1 *)
(* ------------------------------------------------------------------------- *)

Definition k_carry_sign_mirror (mp a b : Z) : bool :=
  (2 * mp) <=? (a + b).

Definition k_carry_complement (mp a b : Z) : bool :=
  (2 * mp - 1) <=? (a + b).

(** Both carry thresholds agree on every pair except the exact complement
    diagonal [a + b = 2 * mp - 1]. *)
Theorem k_carry_thresholds_agree_off_diagonal : forall mp a b,
  a + b <> 2 * mp - 1 ->
  k_carry_sign_mirror mp a b = k_carry_complement mp a b.
Proof.
  intros mp a b Hne.
  unfold k_carry_sign_mirror, k_carry_complement.
  destruct (2 * mp <=? a + b) eqn:H1;
  destruct (2 * mp - 1 <=? a + b) eqn:H2;
    try reflexivity;
    try (apply Z.leb_le in H1; apply Z.leb_gt in H2; lia);
    try (apply Z.leb_gt in H1; apply Z.leb_le in H2; lia).
Qed.

(** On the complement diagonal [a + b = 2 * mp - 1] (i.e. [b = mask - a]),
    the complement carry fires ([true]) while the sign-mirror carry is [false]. *)
Theorem k_carry_thresholds_on_complement_diagonal : forall mp a,
  let b := (2 * mp - 1) - a in
  k_carry_complement mp a b = true /\
  k_carry_sign_mirror mp a b = false.
Proof.
  intros mp a b; unfold k_carry_complement, k_carry_sign_mirror, b.
  split; [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

(* ========================================================================= *)
(* 4. General SBP L_beta Rebase (N06_RebaseLine — ANY Base Ratio alpha > 0)  *)
(*    Reuses [rebase_compose], [rebase_ratio], [rebase_inv], [rebase_pow]    *)
(*    directly from [N06_RebaseLine]; NOT restricted to powers of two.       *)
(* ========================================================================= *)

Definition k_rebase_compose (Mb b1 b2 : Z) : Z := rebase_compose Mb b1 b2.
Definition k_rebase_ratio   (Mb b1 b2 : Z) : Z := rebase_ratio Mb b1 b2.
Definition k_rebase_inv     (Mb b : Z)     : Z := rebase_inv Mb b.
Definition k_rebase_pow     (Mb : Z) (n : nat) (b : Z) : Z := rebase_pow Mb n b.

Theorem k_rebase_laws : forall Mb b1 b2 b3,
  k_rebase_compose Mb b1 b2 = k_rebase_compose Mb b2 b1 /\
  k_rebase_compose Mb (k_rebase_compose Mb b1 b2) b3 =
    k_rebase_compose Mb b1 (k_rebase_compose Mb b2 b3) /\
  k_rebase_compose Mb b1 Mb = b1 /\
  k_rebase_ratio Mb (k_rebase_compose Mb b1 b2) b2 = b1 /\
  k_rebase_inv Mb (k_rebase_inv Mb b1) = b1 /\
  k_rebase_ratio Mb b1 b2 = k_rebase_compose Mb b1 (k_rebase_inv Mb b2).
Proof.
  intros Mb b1 b2 b3.
  exact (rebase_compose_laws Mb b1 b2 b3).
Qed.

(* ========================================================================= *)
(* 5. Unified Helpers Consolidating sdk/ml/*.h Duplications                  *)
(* ========================================================================= *)

(** Single signed offset-by-geometric scaler (replaces 4 duplicates:
    dense_mac inline, sbp_fa_rescale_off, sbp_k_scale_signed_geo, swiglu). *)
Definition k_scale_signed_geo (f : sbp_kfmt) (x_off fac_geo : Z) : Z :=
  if k_is_sentinel f x_off || (x_off =? kf_msb f) then kf_msb f
  else if fac_geo =? kf_one f then x_off
  else
    let neg := x_off <? kf_msb f in
    let mag_off := if neg then kf_mask f - x_off else x_off in
    let scaled_geo := k_geo_mul f (k_off_to_geo f mag_off) fac_geo in
    let scaled_off := k_geo_to_off f scaled_geo in
    if neg then kf_mask f - scaled_off else scaled_off.

Theorem k_scale_signed_geo_identity : forall f x_off,
  k_scale_signed_geo f x_off (kf_one f) =
  if k_is_sentinel f x_off then kf_msb f else x_off.
Proof.
  intros f x_off; unfold k_scale_signed_geo.
  destruct (k_is_sentinel f x_off) eqn:Hs; simpl; [reflexivity|].
  destruct (Z.eqb_spec x_off (kf_msb f)) as [Heq | _]; [subst; reflexivity|].
  rewrite Z.eqb_refl; reflexivity.
Qed.

Theorem k_scale_signed_geo_zero : forall f fac_geo,
  k_scale_signed_geo f (kf_msb f) fac_geo = kf_msb f.
Proof.
  intros f fac_geo; unfold k_scale_signed_geo.
  rewrite Z.eqb_refl, orb_true_r; reflexivity.
Qed.

(** Single Softmax underflow/sentinel clamp (replaces 3 duplicates:
    sbp_k_softmax, sbp_flash_attn_row, sbp_softmax_sink_sbp16). *)
Definition k_softmax_geo_clamp (f : sbp_kfmt) (g : Z) : Z :=
  if (g <? kf_msb f) || (kf_top f <? g) then 0 else g.

Theorem k_softmax_geo_clamp_spec : forall f g,
  (k_softmax_geo_clamp f g = 0 /\ (g < kf_msb f \/ kf_top f < g)) \/
  (k_softmax_geo_clamp f g = g /\ kf_msb f <= g <= kf_top f).
Proof.
  intros f g; unfold k_softmax_geo_clamp.
  destruct (g <? kf_msb f) eqn:H1; simpl.
  - apply Z.ltb_lt in H1; left; auto.
  - destruct (kf_top f <? g) eqn:H2.
    + apply Z.ltb_lt in H2; left; auto.
    + apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; right; auto.
Qed.

(* ========================================================================= *)
(* 6. Composite Operator Primitives (Shared Across All Kernels)              *)
(* ========================================================================= *)

Definition k_dense_mac (f : sbp_kfmt) (acc w x : Z) : Z :=
  k_lin_add f acc (k_geo_to_off f (k_geo_mul f w x)).

Definition k_softmax_shift (f : sbp_kfmt) (x x_max : Z) : Z :=
  k_lin_sub f x x_max.

Definition k_softmax_accum (f : sbp_kfmt) (sum_off g_geo : Z) : Z :=
  k_lin_add f sum_off (k_geo_to_off f g_geo).

Definition k_softmax_norm (f : sbp_kfmt) (g_geo sum_geo : Z) : Z :=
  k_geo_div f g_geo sum_geo.

Definition k_rmsnorm_scale (f : sbp_kfmt) (x inv_rms gamma : Z) : Z :=
  k_geo_mul f (k_geo_mul f x inv_rms) gamma.

Definition k_gate_comp (f : sbp_kfmt) (unit_off z : Z) : Z :=
  k_lin_sub f (kf_msb f + unit_off) z.

Definition k_relu (f : sbp_kfmt) (x : Z) : Z :=
  if x <? kf_msb f then kf_msb f else x.

Definition k_gru_blend (f : sbp_kfmt) (h h_tilde z_geo : Z) : Z :=
  k_lin_add f h (k_geo_to_off f (k_geo_mul f z_geo (k_off_to_geo f (k_lin_sub f h_tilde h)))).

Definition k_opt_update (f : sbp_kfmt) (w decay_off step_off : Z) : Z :=
  k_lin_sub f w (k_lin_add f decay_off step_off).

(** Wrap-free polar phase turn via [P00E_NumberLineOps.line_add_mod]. *)
Definition k_phase_turn (f : sbp_kfmt) (th dth : Z) : Z :=
  line_add_mod 0 (kf_phase_mod f) th dth.

Theorem k_dense_mac_exact : forall f acc w x,
  k_dense_mac f acc w x = acc + (w - kf_one f) + (x - kf_one f).
Proof.
  intros f acc w x.
  unfold k_dense_mac, k_lin_add, k_geo_to_off, k_geo_mul, kf_gap, line_add, omul_raw; lia.
Qed.

Theorem k_gru_blend_at_one : forall f h h_tilde,
  k_gru_blend f h h_tilde (kf_one f) = h_tilde.
Proof.
  intros f h h_tilde.
  unfold k_gru_blend, k_lin_add, k_lin_sub, k_geo_to_off, k_off_to_geo, k_geo_mul,
         kf_gap, line_add, line_sub, omul_raw; lia.
Qed.

Theorem k_phase_turn_bounded : forall f th dth,
  0 < kf_phase_mod f ->
  0 <= k_phase_turn f th dth < kf_phase_mod f.
Proof.
  intros f th dth Hpos.
  unfold k_phase_turn; rewrite line_add_mod_zero.
  apply Z.mod_pos_bound; exact Hpos.
Qed.
