(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09X_NextXDraftOracle.v — Formal Coq Specification of SBP ML/LLM
 *  NextX Transition, Keep Sparsifier / Draft Schedule, Ternary-Peel Sign
 *  Oracle, 8-Slot Self-MTP, Affine Ratio-Gated MTP, and Causal Block Diffusion.
 *
 *  Directly models:
 *    - sdk/ml/sbp_sparse_draft.h   (keep sparsifier, layer draft schedule, NextX stats)
 *    - sdk/ml/sbp_oracle.h         (32-lane ternary-peel sign oracle, tile4 dedup, top-K)
 *    - sdk/ml/sbp_self_mtp.h       (8-slot Self-MTP draft & verify state machine)
 *    - sdk/ml/sbp_mtp_affine.h     (Q8 affine calibration & ratio-gated acceptance)
 *    - sdk/ml/sbp_diffusion.h      (causal block-diffusion verify & lookahead cache)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps P00F_TwoReadings.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. NextX Transition + Keep Sparsifier + Draft-Pass Schedule               *)
(*    (sdk/ml/sbp_sparse_draft.h)                                            *)
(* ========================================================================= *)

Definition U32_MAX : Z := c_nan H32. (* 0xFFFFFFFF on the SBP32 number line *)

Definition sd_clamp_pct (pct : Z) : Z :=
  if pct <? 0 then 0 else if 100 <? pct then 100 else pct.

Theorem sd_clamp_pct_bounded : forall pct,
  0 <= sd_clamp_pct pct <= 100.
Proof.
  intro pct; unfold sd_clamp_pct.
  destruct (pct <? 0) eqn:H1; [lia|].
  destruct (100 <? pct) eqn:H2; [lia|].
  apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia.
Qed.

(** Saturating uint32 energy accumulation (no wrap-around). *)
Definition sd_sat_add_u32 (v e : Z) : Z :=
  if U32_MAX - v <? e then U32_MAX else v + e.

Theorem sd_sat_add_u32_bounded : forall v e,
  0 <= v <= U32_MAX ->
  0 <= e <= U32_MAX ->
  v <= sd_sat_add_u32 v e <= U32_MAX.
Proof.
  intros v e Hv He; unfold sd_sat_add_u32, U32_MAX in *.
  change (c_nan H32) with 4294967295 in *.
  destruct (4294967295 - v <? e) eqn:H;
    [lia | apply Z.ltb_ge in H; lia].
Qed.

Theorem sd_sat_add_u32_monotone : forall v e,
  v <= U32_MAX -> 0 <= e -> v <= sd_sat_add_u32 v e.
Proof.
  intros v e Hv He; unfold sd_sat_add_u32, U32_MAX in *.
  change (c_nan H32) with 4294967295 in *.
  destruct (4294967295 - v <? e) eqn:H; lia.
Qed.

(** Strided approximate draft-pass schedule. *)
Definition sd_layer_is_approx
  (draft_enabled draft_stride dense_tail n_layers layer_idx : Z) : bool :=
  if (draft_enabled =? 0) || (draft_stride <=? 0)
     || (layer_idx <? 0) || (n_layers <=? layer_idx)
     || (n_layers - dense_tail <=? layer_idx)
  then false
  else (layer_idx mod draft_stride =? 0).

Definition sd_layer_keep_pct
  (draft_enabled draft_pct draft_stride dense_tail n_layers layer_idx : Z) : Z :=
  if sd_layer_is_approx draft_enabled draft_stride dense_tail n_layers layer_idx
  then draft_pct
  else 100.

(** Top [dense_tail] layers are ALWAYS kept dense (never approximated). *)
Theorem sd_dense_tail_always_dense :
  forall en st dt nl idx,
    nl - dt <= idx ->
    sd_layer_is_approx en st dt nl idx = false.
Proof.
  intros en st dt nl idx Htail; unfold sd_layer_is_approx.
  assert (Hb : (nl - dt <=? idx) = true) by (apply Z.leb_le; exact Htail).
  rewrite Hb, orb_true_r. reflexivity.
Qed.

Theorem sd_dense_tail_keep_100 :
  forall en pct st dt nl idx,
    nl - dt <= idx ->
    sd_layer_keep_pct en pct st dt nl idx = 100.
Proof.
  intros en pct st dt nl idx Htail; unfold sd_layer_keep_pct.
  rewrite (sd_dense_tail_always_dense en st dt nl idx Htail).
  reflexivity.
Qed.

Theorem sd_disabled_always_dense :
  forall st dt nl idx,
    sd_layer_is_approx 0 st dt nl idx = false.
Proof.
  intros; unfold sd_layer_is_approx; simpl; reflexivity.
Qed.

Theorem sd_nonpositive_stride_always_dense :
  forall en st dt nl idx,
    st <= 0 ->
    sd_layer_is_approx en st dt nl idx = false.
Proof.
  intros en st dt nl idx Hst; unfold sd_layer_is_approx.
  assert (Hb : (st <=? 0) = true) by (apply Z.leb_le; exact Hst).
  rewrite Hb, orb_true_r; simpl; reflexivity.
Qed.

(** NextX transition counter invariant: drafted <= steps. *)
Record nextx_stats := mk_nextx_stats {
  nx_steps    : Z;
  nx_drafted  : Z;
  nx_accepted : Z
}.

Definition nextx_record_step (st : nextx_stats) (used_sparse : bool) : nextx_stats :=
  mk_nextx_stats (line_integrate (nx_steps st) 1%nat)
                 (line_integrate (nx_drafted st) (if used_sparse then 1%nat else 0%nat))
                 (nx_accepted st).

Theorem nextx_drafted_le_steps : forall st used_sparse,
  nx_drafted st <= nx_steps st ->
  nx_drafted (nextx_record_step st used_sparse) <=
  nx_steps (nextx_record_step st used_sparse).
Proof.
  intros st [] Hle; unfold nextx_record_step, line_integrate; simpl; lia.
Qed.

(* ========================================================================= *)
(* 2. Standalone 32-Lane Ternary-Peel Sign Oracle                            *)
(*    (sdk/ml/sbp_oracle.h)                                                  *)
(* ========================================================================= *)

Definition ORACLE_ROLE_ALTUP : Z := 2.
Definition ORACLE_ROLE_MOE   : Z := 3.
Definition ORACLE_ROLE_HEAD  : Z := 5.

Definition oracle_role_enabled (role_id : Z) : bool :=
  (role_id =? ORACLE_ROLE_MOE) || (role_id =? ORACLE_ROLE_HEAD).

Theorem oracle_role_spec :
  oracle_role_enabled ORACLE_ROLE_ALTUP = false /\
  oracle_role_enabled ORACLE_ROLE_MOE   = true  /\
  oracle_role_enabled ORACLE_ROLE_HEAD  = true.
Proof.
  repeat split; reflexivity.
Qed.

Definition oracle_should_refresh (period step_idx : Z) : bool :=
  if period <=? 0 then false else (step_idx mod period =? 0).

Theorem oracle_should_refresh_step0 : forall period,
  0 < period -> oracle_should_refresh period 0 = true.
Proof.
  intros period Hp; unfold oracle_should_refresh.
  assert (Hle : (period <=? 0) = false) by (apply Z.leb_gt; exact Hp).
  rewrite Hle, Z.mod_0_l by lia. reflexivity.
Qed.

Theorem oracle_should_refresh_disabled : forall period step_idx,
  period <= 0 -> oracle_should_refresh period step_idx = false.
Proof.
  intros period step_idx Hle; unfold oracle_should_refresh.
  assert (Hb : (period <=? 0) = true) by (apply Z.leb_le; exact Hle).
  rewrite Hb; reflexivity.
Qed.

Definition oracle_select_k (n_rows k_frac_q8 min_k max_k : Z) : Z :=
  if n_rows <=? 0 then 0
  else
    let q := if k_frac_q8 <? 1 then 1 else if 256 <? k_frac_q8 then 256 else k_frac_q8 in
    let k0 := (n_rows * q) / 256 in
    let k1 := if k0 <? min_k then min_k else k0 in
    let k2 := if max_k <? k1 then max_k else k1 in
    if n_rows <? k2 then n_rows else k2.

Theorem oracle_select_k_nonneg_le_rows : forall n_rows q min_k max_k,
  0 <= min_k ->
  0 <= max_k ->
  0 <= oracle_select_k n_rows q min_k max_k <= Z.max 0 n_rows.
Proof.
  intros n_rows q min_k max_k Hmin Hmax; unfold oracle_select_k.
  destruct (n_rows <=? 0) eqn:Hnr.
  - apply Z.leb_le in Hnr; lia.
  - apply Z.leb_gt in Hnr.
    set (q' := if q <? 1 then 1 else if 256 <? q then 256 else q).
    assert (Hq : 1 <= q' <= 256).
    { unfold q'. destruct (q <? 1) eqn:H1; [lia|].
      destruct (256 <? q) eqn:H2; [lia|].
      apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia. }
    set (k0 := (n_rows * q') / 256).
    assert (Hk0 : 0 <= k0) by (unfold k0; apply Z.div_pos; nia).
    set (k1 := if k0 <? min_k then min_k else k0).
    assert (Hk1 : 0 <= k1) by (unfold k1; destruct (k0 <? min_k) eqn:H; lia).
    set (k2 := if max_k <? k1 then max_k else k1).
    assert (Hk2 : 0 <= k2) by (unfold k2; destruct (max_k <? k1) eqn:H; lia).
    destruct (n_rows <? k2) eqn:Hk; try (apply Z.ltb_lt in Hk); try (apply Z.ltb_ge in Hk); lia.
Qed.

Definition oracle_c255_clamp (v : Z) : Z :=
  if v <? c_zero then c_zero else if c_nan 128 <? v then c_nan 128 else v.

Theorem oracle_c255_clamp_bounded : forall v,
  c_zero <= oracle_c255_clamp v <= c_nan 128.
Proof.
  intro v; unfold oracle_c255_clamp.
  change c_zero with 0.
  change (c_nan 128) with 255.
  destruct (v <? 0) eqn:H1; [lia|].
  destruct (255 <? v) eqn:H2; [lia|].
  apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia.
Qed.

(** 4-row tile ID/base mapping (row >> 2, tid << 2). *)
Definition oracle_tile4_id   (row : Z) : Z := row / 4.
Definition oracle_tile4_base (tid : Z) : Z := tid * 4.

Theorem oracle_tile4_roundtrip : forall tid,
  oracle_tile4_id (oracle_tile4_base tid) = tid.
Proof.
  intro tid; unfold oracle_tile4_id, oracle_tile4_base.
  apply Z.div_mul; lia.
Qed.

Theorem oracle_tile4_group_bounds : forall row,
  oracle_tile4_base (oracle_tile4_id row) <= row <
  oracle_tile4_base (oracle_tile4_id row) + 4.
Proof.
  intro row; unfold oracle_tile4_base, oracle_tile4_id.
  pose proof (Z.div_mod row 4 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound row 4 ltac:(lia)) as Hmb.
  lia.
Qed.

(** Ternary-peel lane weight is strictly in {-1, 0, 1}. *)
Definition oracle_lane_weight (keep sign : bool) : Z :=
  if keep then (if sign then -1 else 1) else 0.

Theorem oracle_lane_weight_ternary : forall keep sign,
  oracle_lane_weight keep sign = -1 \/
  oracle_lane_weight keep sign = 0  \/
  oracle_lane_weight keep sign = 1.
Proof.
  intros [] []; simpl; auto.
Qed.

(* ========================================================================= *)
(* 3. 8-Slot Self-MTP Draft & Verify State Machine                           *)
(*    (sdk/ml/sbp_self_mtp.h)                                                *)
(* ========================================================================= *)

Definition SELF_MTP_SLOTS : nat := 8%nat.

Definition self_mtp_next_count (is_draft : bool) (slot : Z) : Z :=
  if is_draft then slot + 1 else 0.

Definition self_mtp_rollback_pos (base_pos n_acc : Z) : Z :=
  line_integrate (base_pos + n_acc) 1%nat.

(** Prefix verification loop over drafted transitions vs exact target top-1. *)
Fixpoint self_mtp_verify_prefix
  (draft_toks fed_toks target_toks : list Z) : nat :=
  match draft_toks, fed_toks, target_toks with
  | drf :: drf', fed :: fed', tgt :: tgt' =>
      let ok := (fed =? drf) && (drf =? tgt) in
      if ok then S (self_mtp_verify_prefix drf' fed' tgt') else O
  | _, _, _ => O
  end.

Lemma self_mtp_verify_prefix_le_len : forall d f t,
  (self_mtp_verify_prefix d f t <= length d)%nat.
Proof.
  induction d as [| drf d' IH]; intros [| fed f'] [| tgt t']; simpl; try lia.
  destruct ((fed =? drf) && (drf =? tgt)); [specialize (IH f' t'); lia | lia].
Qed.

Corollary self_mtp_verify_max_7 : forall d f t,
  length d = 7%nat ->
  (self_mtp_verify_prefix d f t <= 7)%nat.
Proof.
  intros d f t Hlen.
  pose proof (self_mtp_verify_prefix_le_len d f t). lia.
Qed.

Theorem self_mtp_verify_ok_iff_fed_eq_draft_eq_target : forall drf fed tgt,
  ((fed =? drf) && (drf =? tgt)) = true <-> fed = drf /\ drf = tgt.
Proof.
  intros drf fed tgt.
  rewrite andb_true_iff, !Z.eqb_eq; tauto.
Qed.

Theorem self_mtp_rollback_advances_strictly : forall base_pos n_acc,
  0 <= n_acc -> base_pos < self_mtp_rollback_pos base_pos n_acc.
Proof.
  intros base_pos n_acc Hn; unfold self_mtp_rollback_pos, line_integrate; simpl; lia.
Qed.

(* ========================================================================= *)
(* 4. Affine Calibration & Ratio-Gated MTP Verify                            *)
(*    (sdk/ml/sbp_mtp_affine.h)                                              *)
(* ========================================================================= *)

Definition mtp_affine_apply (a_q8 b_q8 est : Z) : Z :=
  (a_q8 * est) / 256 + b_q8 / 256.

Theorem mtp_affine_identity : forall est,
  mtp_affine_apply 256 0 est = est.
Proof.
  intro est; unfold mtp_affine_apply.
  rewrite Z.mul_comm, Z.div_mul by lia.
  change (0 / 256) with 0; lia.
Qed.

(** SBP Two-Readings affine map [a_geo * est_off + b_off] on the SBP line. *)
Definition mtp_affine_sbp (I L a_geo b_off est_off : Z) : Z :=
  let gap := P00A_WordStructure.W.one I L - mp_pos I L in
  let est_geo := est_off + gap in
  let prod_off := madd I L est_geo a_geo - gap in
  sadd (mp_pos I L) prod_off b_off.

Theorem mtp_affine_sbp_identity : forall I L est_off,
  mtp_affine_sbp I L (P00A_WordStructure.W.one I L) (mp_pos I L) est_off = est_off.
Proof.
  intros I L est_off.
  unfold mtp_affine_sbp, madd, sadd, line_add, omul_raw.
  lia.
Qed.

Definition mtp_accept_ratio
  (draft_tok argmax_tok draft_score argmax_score max_gap : Z) : bool :=
  if draft_tok =? argmax_tok then true
  else
    let gap := argmax_score - draft_score in
    (0 <=? gap) && (gap <=? max_gap).

Theorem mtp_accept_exact_match : forall tok ds as_ mg,
  mtp_accept_ratio tok tok ds as_ mg = true.
Proof.
  intros; unfold mtp_accept_ratio; rewrite Z.eqb_refl; reflexivity.
Qed.

Theorem mtp_accept_gap_sound : forall dt at_ ds as_ mg,
  mtp_accept_ratio dt at_ ds as_ mg = true ->
  dt = at_ \/ (0 <= as_ - ds <= mg).
Proof.
  intros dt at_ ds as_ mg H; unfold mtp_accept_ratio in H.
  destruct (Z.eqb_spec dt at_) as [Heq | Hne]; [left; exact Heq |].
  right. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1; apply Z.leb_le in H2; lia.
Qed.

(* ========================================================================= *)
(* 5. Causal Block Diffusion & Lookahead Verification Cache                  *)
(*    (sdk/ml/sbp_diffusion.h)                                               *)
(* ========================================================================= *)

Definition DIFF_MAX_BLK : Z := 64.

Definition diff_clamp_block_len (n : Z) : Z :=
  if n <? 0 then 0 else if DIFF_MAX_BLK <? n then DIFF_MAX_BLK else n.

Theorem diff_clamp_block_len_bounded : forall n,
  0 <= diff_clamp_block_len n <= DIFF_MAX_BLK.
Proof.
  intro n; unfold diff_clamp_block_len, DIFF_MAX_BLK.
  destruct (n <? 0) eqn:H1; [lia|].
  destruct (64 <? n) eqn:H2; [lia|].
  apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia.
Qed.

Definition diff_rem_budget (block_len base n_pred : Z) : Z :=
  let rem := block_len - base in
  if (rem <=? 0) || (n_pred <=? 0) then 0
  else if rem <? n_pred then rem else n_pred.

Theorem diff_rem_budget_bounds : forall block_len base n_pred,
  0 <= diff_rem_budget block_len base n_pred <= Z.max 0 (block_len - base) /\
  diff_rem_budget block_len base n_pred <= Z.max 0 n_pred.
Proof.
  intros bl ba np; unfold diff_rem_budget.
  destruct (bl - ba <=? 0) eqn:H1.
  { simpl. split; lia. }
  destruct (np <=? 0) eqn:H2.
  { simpl. split; lia. }
  simpl.
  apply Z.leb_gt in H1; apply Z.leb_gt in H2.
  destruct (bl - ba <? np) eqn:H3;
    try (apply Z.ltb_lt in H3); try (apply Z.ltb_ge in H3); split; lia.
Qed.

Record diff_causal_cache := mk_diff_cc {
  dcc_base_pos  : Z;
  dcc_n_valid   : Z;
  dcc_cursor    : Z;
  dcc_hits      : Z;
  dcc_misses    : Z;
  dcc_rollbacks : Z
}.

Definition dcc_try_hit
  (c : diff_causal_cache) (pos tok exp_tok : Z) : bool * diff_causal_cache :=
  if dcc_n_valid c <=? dcc_cursor c then
    (false, mk_diff_cc (dcc_base_pos c) (dcc_n_valid c) (dcc_cursor c)
                       (dcc_hits c) (dcc_misses c + 1) (dcc_rollbacks c))
  else if (pos =? dcc_base_pos c + dcc_cursor c) && (tok =? exp_tok) then
    (true,  mk_diff_cc (dcc_base_pos c) (dcc_n_valid c) (dcc_cursor c + 1)
                       (dcc_hits c + 1) (dcc_misses c) (dcc_rollbacks c))
  else
    (false, mk_diff_cc (dcc_base_pos c) 0 0
                       (dcc_hits c) (dcc_misses c + 1) (dcc_rollbacks c + 1)).

Theorem dcc_try_hit_advances_cursor_on_hit : forall c pos tok exp_tok,
  fst (dcc_try_hit c pos tok exp_tok) = true ->
  let c' := snd (dcc_try_hit c pos tok exp_tok) in
  dcc_cursor c' = dcc_cursor c + 1 /\
  dcc_hits c'   = dcc_hits c + 1 /\
  dcc_cursor c' <= dcc_n_valid c'.
Proof.
  intros c pos tok exp_tok Hhit; unfold dcc_try_hit in *.
  destruct (dcc_n_valid c <=? dcc_cursor c) eqn:Hval; [discriminate|].
  apply Z.leb_gt in Hval.
  destruct ((pos =? dcc_base_pos c + dcc_cursor c) && (tok =? exp_tok));
    simpl in *; try discriminate.
  repeat split; lia.
Qed.

Theorem dcc_try_hit_mismatch_resets : forall c pos tok exp_tok,
  dcc_cursor c < dcc_n_valid c ->
  (pos <> dcc_base_pos c + dcc_cursor c \/ tok <> exp_tok) ->
  let c' := snd (dcc_try_hit c pos tok exp_tok) in
  dcc_n_valid c' = 0 /\
  dcc_cursor c' = 0 /\
  dcc_rollbacks c' = dcc_rollbacks c + 1 /\
  dcc_misses c' = dcc_misses c + 1.
Proof.
  intros c pos tok exp_tok Hlt Hmis; unfold dcc_try_hit; simpl.
  assert (Hv : (dcc_n_valid c <=? dcc_cursor c) = false) by (apply Z.leb_gt; exact Hlt).
  rewrite Hv.
  assert (Hm : ((pos =? dcc_base_pos c + dcc_cursor c) && (tok =? exp_tok)) = false).
  { destruct Hmis as [Hp | Ht].
    - apply Z.eqb_neq in Hp; rewrite Hp; reflexivity.
    - apply Z.eqb_neq in Ht; rewrite Ht, andb_false_r; reflexivity. }
  rewrite Hm; simpl; repeat split; reflexivity.
Qed.
