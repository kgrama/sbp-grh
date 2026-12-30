(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09Y_LLMRuntimeHelpers.v — Formal Coq Specification of SBP LLM Runtime
 *  Addressing, Routing, Guardrail, Attention-Extension, Radix Dedup, and
 *  Online FlashAttention Rescaling Helpers.
 *
 *  Directly models:
 *    - sdk/ml/sbp_altup.h      (3D AltUp layout bijection)
 *    - sdk/ml/sbp_moe.h        (3D MoE flat row bijection, group alignment, route count)
 *    - sdk/ml/sbp_guardrail.h  (argmax margin acceptance threshold)
 *    - sdk/ml/sbp_attn_ext.h   (clamped SwiGLU bounds, split-half RoPE, corr slot idx)
 *    - sdk/ml/sbp_radix_kv.h   (8-slot activation dedup round-robin eviction)
 *    - sdk/ml/sbp_flash_attn.h (online tile max-shift rescale composition)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings.
Import ListNotations.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. AltUp 3D Layout Bijection [n_embd, n_tokens, n_altup]                  *)
(*    (sdk/ml/sbp_altup.h)                                                   *)
(* ========================================================================= *)

Definition altup_idx   (ne nt s t c : Z) : Z := (s * nt + t) * ne + c.
Definition altup_inv_s (ne nt idx   : Z) : Z := idx / (nt * ne).
Definition altup_inv_t (ne nt idx   : Z) : Z := (idx / ne) mod nt.
Definition altup_inv_c (ne idx      : Z) : Z := idx mod ne.

Theorem altup_idx_bijection : forall ne nt s t c,
  0 < ne -> 0 < nt ->
  0 <= s -> 0 <= t < nt -> 0 <= c < ne ->
  altup_inv_s ne nt (altup_idx ne nt s t c) = s /\
  altup_inv_t ne nt (altup_idx ne nt s t c) = t /\
  altup_inv_c ne    (altup_idx ne nt s t c) = c.
Proof.
  intros ne nt s t c Hne Hnt Hs Ht Hc.
  unfold altup_idx, altup_inv_s, altup_inv_t, altup_inv_c.
  repeat split.
  - replace ((s * nt + t) * ne + c) with (s * (nt * ne) + (t * ne + c)) by ring.
    rewrite Z.add_comm, Z.div_add by nia.
    rewrite Z.div_small by nia. lia.
  - rewrite Z.add_comm, Z.div_add by nia.
    rewrite (Z.div_small c ne) by exact Hc.
    rewrite Z.add_0_l, Z.add_comm, Z.mod_add by nia.
    apply Z.mod_small; exact Ht.
  - rewrite Z.add_comm, Z.mod_add by nia.
    apply Z.mod_small; exact Hc.
Qed.

(* ========================================================================= *)
(* 2. 3D MoE Flat Expert Addressing & Route Conservation                     *)
(*    (sdk/ml/sbp_moe.h)                                                     *)
(* ========================================================================= *)

Definition moe_row_idx    (nr e r : Z) : Z := e * nr + r.
Definition moe_row_expert (nr flat : Z) : Z := flat / nr.
Definition moe_row_local  (nr flat : Z) : Z := flat mod nr.

Theorem moe_row_bijection : forall nr e r,
  0 < nr -> 0 <= r < nr ->
  moe_row_expert nr (moe_row_idx nr e r) = e /\
  moe_row_local  nr (moe_row_idx nr e r) = r.
Proof.
  intros nr e r Hnr Hr.
  unfold moe_row_idx, moe_row_expert, moe_row_local.
  split.
  - rewrite Z.add_comm, Z.div_add by nia.
    rewrite Z.div_small by exact Hr. lia.
  - rewrite Z.add_comm, Z.mod_add by nia.
    apply Z.mod_small; exact Hr.
Qed.

(** When [g_size | nr], every aligned group [g*g_size .. (g+1)*g_size - 1]
    stays strictly inside a single expert. *)
Theorem moe_group_stays_in_expert : forall nr g_size g offset,
  0 < g_size -> 0 < nr ->
  nr mod g_size = 0 ->
  0 <= g -> 0 <= offset < g_size ->
  moe_row_expert nr (g * g_size + offset) = moe_row_expert nr (g * g_size).
Proof.
  intros nr g_size g offset Hgs Hnr Hmod Hg Hoff.
  unfold moe_row_expert.
  pose proof (Z.div_exact nr g_size ltac:(lia)) as Hde.
  apply Hde in Hmod.
  set (k := nr / g_size) in *.
  assert (Hk : 0 < k) by nia.
  pose proof (Z.div_mod g k ltac:(lia)) as Hgdm.
  pose proof (Z.mod_pos_bound g k ltac:(lia)) as Hgmb.
  set (q := g / k). set (rem := g mod k).
  assert (Heq1 : g * g_size + offset = q * nr + (rem * g_size + offset)) by nia.
  assert (Heq2 : g * g_size = q * nr + rem * g_size) by nia.
  rewrite Heq1, Heq2.
  rewrite (Z.add_comm (q * nr)), (Z.add_comm (q * nr)).
  rewrite !Z.div_add by nia.
  rewrite (Z.div_small (rem * g_size + offset) nr) by nia.
  rewrite (Z.div_small (rem * g_size) nr) by nia.
  reflexivity.
Qed.

(** Route-count conservation: summing valid expert counts never exceeds
    the total number of routing entries. *)
Definition moe_count_one (e n_exp target : Z) : Z :=
  if (0 <=? e) && (e <? n_exp) && (e =? target) then 1 else 0.

Fixpoint moe_sum_list (xs : list Z) : Z :=
  match xs with [] => 0 | x :: rest => x + moe_sum_list rest end.

Theorem moe_valid_route_count_le_total : forall (ids : list Z) (n_exp : Z),
  Z.of_nat (length (filter (fun e => (0 <=? e) && (e <? n_exp)) ids)) <= Z.of_nat (length ids).
Proof.
  intros ids n_exp.
  rewrite <- Nat2Z.inj_le.
  induction ids as [| e rest IH]; simpl; try lia.
  destruct ((0 <=? e) && (e <? n_exp)); simpl; lia.
Qed.

(* ========================================================================= *)
(* 3. Guardrail Argmax-Margin Check                                          *)
(*    (sdk/ml/sbp_guardrail.h)                                               *)
(* ========================================================================= *)

Record argmax_margin := mk_margin {
  am_top1_idx : Z;
  am_top2_idx : Z;
  am_top1_val : Z;
  am_top2_val : Z;
  am_margin   : Z
}.

Definition guardrail_accept_margin (m : argmax_margin) (min_margin : Z) : bool :=
  (0 <=? am_top1_idx m) && (min_margin <=? am_margin m).

(** Rebase-aware SBP16 guardrail margin via [P00F_TwoReadings.ssub]. *)
Definition guardrail_margin_sbp (I L top1_val top2_val : Z) : Z :=
  ssub (mp_pos I L) top1_val top2_val - mp_pos I L.

Theorem guardrail_margin_sbp_exact : forall I L top1_val top2_val,
  guardrail_margin_sbp I L top1_val top2_val = top1_val - top2_val.
Proof.
  intros I L v1 v2.
  unfold guardrail_margin_sbp, ssub, line_sub.
  lia.
Qed.

Theorem guardrail_accept_sound : forall m min_m,
  guardrail_accept_margin m min_m = true ->
  0 <= am_top1_idx m /\ min_m <= am_margin m.
Proof.
  intros m min_m H; unfold guardrail_accept_margin in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1; apply Z.leb_le in H2; auto.
Qed.

Theorem guardrail_rejects_empty : forall t2 v1 v2 mg min_m,
  guardrail_accept_margin (mk_margin (-1) t2 v1 v2 mg) min_m = false.
Proof.
  intros; unfold guardrail_accept_margin; simpl; reflexivity.
Qed.

(* ========================================================================= *)
(* 4. Attention Extensions: Clamp, Split-Half RoPE & Corr Slots              *)
(*    (sdk/ml/sbp_attn_ext.h)                                                *)
(* ========================================================================= *)

Definition attn_clamp_sbp16 (x lo hi : Z) : Z :=
  if x <? lo then lo else if hi <? x then hi else x.

Theorem attn_clamp_sbp16_bounded : forall x lo hi,
  lo <= hi -> lo <= attn_clamp_sbp16 x lo hi <= hi.
Proof.
  intros x lo hi Hlohi; unfold attn_clamp_sbp16.
  destruct (x <? lo) eqn:H1; [lia|].
  destruct (hi <? x) eqn:H2; [lia|].
  apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia.
Qed.

Theorem attn_clamp_sbp16_idempotent : forall x lo hi,
  lo <= hi ->
  attn_clamp_sbp16 (attn_clamp_sbp16 x lo hi) lo hi = attn_clamp_sbp16 x lo hi.
Proof.
  intros x lo hi Hlohi.
  pose proof (attn_clamp_sbp16_bounded x lo hi Hlohi) as [Hlo Hhi].
  unfold attn_clamp_sbp16 at 1.
  destruct (attn_clamp_sbp16 x lo hi <? lo) eqn:H1; [apply Z.ltb_lt in H1; lia|].
  destruct (hi <? attn_clamp_sbp16 x lo hi) eqn:H2; [apply Z.ltb_lt in H2; lia|].
  reflexivity.
Qed.

Definition rope_split_half_partner (n_rot j : Z) : Z := j + n_rot / 2.
Definition rope_is_tail (n_rot idx : Z) : bool := n_rot <=? idx.

Theorem rope_partner_in_range : forall n_rot j,
  0 < n_rot -> n_rot mod 2 = 0 ->
  0 <= j < n_rot / 2 ->
  n_rot / 2 <= rope_split_half_partner n_rot j < n_rot /\
  rope_is_tail n_rot (rope_split_half_partner n_rot j) = false.
Proof.
  intros n_rot j Hpos Heven Hj.
  unfold rope_split_half_partner, rope_is_tail.
  pose proof (Z.div_exact n_rot 2 ltac:(lia)) as Hde.
  apply Hde in Heven.
  split; [lia | apply Z.leb_gt; lia].
Qed.

Definition corr_k_for_bpw (bpw : Z) : Z := if bpw <=? 3 then 4 else 1.
Definition corr_slot_idx (k row j : Z) : Z := row * k + j.

Theorem corr_slot_roundtrip : forall k row j,
  0 < k -> 0 <= j < k ->
  corr_slot_idx k row j / k = row /\
  corr_slot_idx k row j mod k = j.
Proof.
  intros k row j Hk Hj; unfold corr_slot_idx.
  split.
  - rewrite Z.add_comm, Z.div_add by nia.
    rewrite Z.div_small by exact Hj. lia.
  - rewrite Z.add_comm, Z.mod_add by nia.
    apply Z.mod_small; exact Hj.
Qed.

(* ========================================================================= *)
(* 5. Radix Activation Dedup Round-Robin Eviction                            *)
(*    (sdk/ml/sbp_radix_kv.h)                                                *)
(* ========================================================================= *)

Definition RADIX_DEDUP_SLOTS : Z := 8.

(** Round-robin eviction directly via [P00E_NumberLineOps.line_add_mod] at M = 0. *)
Definition radix_next_evict (cur : Z) : Z :=
  line_add_mod 0 RADIX_DEDUP_SLOTS cur 1.

Theorem radix_next_evict_eq_mod : forall cur,
  radix_next_evict cur = (cur + 1) mod RADIX_DEDUP_SLOTS.
Proof.
  intro cur; unfold radix_next_evict; apply line_add_mod_zero.
Qed.

Theorem radix_next_evict_bounded : forall cur,
  0 <= radix_next_evict cur < RADIX_DEDUP_SLOTS.
Proof.
  intro cur; rewrite radix_next_evict_eq_mod; unfold RADIX_DEDUP_SLOTS.
  apply Z.mod_pos_bound; lia.
Qed.

(* ========================================================================= *)
(* 6. Online FlashAttention Shift-Rescale Composition                        *)
(*    (sdk/ml/sbp_flash_attn.h)                                              *)
(* ========================================================================= *)

(** Rescaling [prev_count] accumulated SBP log-domain terms when tile max
    rises from [m_prev] to [m_new] shifts every term by [-(m_new - m_prev)]
    via [P00E_NumberLineOps.line_sub] at mirror 0. *)
Definition fa_online_shift (acc prev_count dm : Z) : Z :=
  line_sub 0 acc (prev_count * dm).

Theorem fa_online_shift_zero : forall acc prev_count,
  fa_online_shift acc prev_count 0 = acc.
Proof.
  intros; unfold fa_online_shift, line_sub; ring.
Qed.

(** Exact 0-LSB tile-size invariance: two sequential max-rises [dm1], [dm2]
    produce the exact same accumulator as one combined rise [dm1 + dm2]. *)
Theorem fa_online_shift_compose : forall acc prev_count dm1 dm2,
  fa_online_shift (fa_online_shift acc prev_count dm1) prev_count dm2 =
  fa_online_shift acc prev_count (dm1 + dm2).
Proof.
  intros; unfold fa_online_shift, line_sub; ring.
Qed.
