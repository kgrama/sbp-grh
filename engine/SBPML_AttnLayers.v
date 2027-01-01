(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_AttnLayers.v — Polar8 KV-cache Attention, causal/SWA/shared-KV masks,
    GRU/RNN Polar16 gate blend, Polar16 SSM step, bit-shift MoE expert addressing,
    and PLE gated residual injection. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        P00H_SignMirrorPlane P00J_PolarMirrorCylinder
                        P00M_RebaseCylinder N06_RebaseLine
                        SBPML_Formats SBPML_PolarOps SBPML_Convert
                        SBPML_Linear SBPML_Nonlin.

Open Scope Z_scope.

(** ** 1. Attention & Dynamic-Scale Polar8 KV Cache *)
Definition p16_hermitian_prod (q_p16 k_p16 : Z) : Z * Z :=
  p16_mul_rebased q_p16 (p16_conj k_p16).

Definition attn_kv_store_p8 (k_p16 beta : Z) : rcyl := p16_to_p8_rcyl k_p16 beta.
Definition attn_kv_load_p16 (q : rcyl) : Z := p8_rcyl_to_p16 q.

Definition attn_causal_allow (q_pos k_pos : Z) : bool := k_pos <=? q_pos.

Definition attn_swa_allow (q_pos k_pos win : Z) : bool :=
  ((k_pos <=? q_pos) && (q_pos - win <? k_pos))%bool.

Definition attn_shared_kv_layer (layer n_full : Z) : Z :=
  if layer <? n_full then layer else n_full - 1.

(** ** 2. GRU / RNN Cell (Polar16 Gate Blend + Geometric SBP8 State) *)
Definition gru_polar16_blend (h_s8 h_tilde_s8 z_p16 k : Z) : Z * Z :=
  let hp := s8_to_p16 h_s8 in
  let htp := s8_to_p16 h_tilde_s8 in
  let diff := p16_layernorm_center htp hp in
  let '(gd, _) := p16_mul_rebased z_p16 diff in
  s8_sadd_hs h_s8 (p16_to_s8 gd) k.

(** ** 3. Polar16 SSM Step (Phase Advance + Radial Decay) *)
Definition ssm_polar16_step (state_p16 omega decay_rho : Z) : Z * Z :=
  let rot := p16_ssm_step state_p16 omega in
  p16_mul_rebased rot (p16_pack (decay_rho, 0)).

(** ** 4. MoE Bit-Shift Expert Addressing (Power-of-2 Rows per Expert) *)
Definition moe_row_idx (expert local_row log2_rows : Z) : Z :=
  Z.lor (Z.shiftl expert log2_rows) local_row.

Definition moe_row_expert (idx log2_rows : Z) : Z := Z.shiftr idx log2_rows.

Definition moe_row_local (idx log2_rows : Z) : Z :=
  Z.land idx (Z.shiftl 1 log2_rows - 1).

(** ** 5. PLE (Per-Layer Embedding Gated Residual Injection) *)
Definition ple_inject_s8 (x_s8 emb_s8 gate_p16 k : Z) : Z * Z :=
  let '(g, _) := p16_mul_rebased (s8_to_p16 emb_s8) (p16_sigmoid gate_p16) in
  s8_sadd_hs x_s8 (p16_to_s8 g) k.

(** ** 6. Verified Properties *)
Local Lemma p16_pack_rho_eq : forall r t,
  0 <= r < 256 -> 0 <= t < 256 -> p16_rho (p16_pack (r, t)) = r.
Proof.
  intros r t Hr Ht.
  pose proof (p16_pack_unpack (r, t)) as H.
  unfold p16_unpack, is_cyl_code, is_rad_code, is_phase_code,
         P16_WR, P16_WT, Fr, Ft in H; cbn [fst snd] in H.
  specialize (H (conj Hr Ht)); injection H; auto.
Qed.

Theorem attn_causal_self : forall p, attn_causal_allow p p = true.
Proof. intro p; unfold attn_causal_allow; apply Z.leb_refl. Qed.

Theorem attn_causal_no_future : forall q k, q < k -> attn_causal_allow q k = false.
Proof. intros q k H; unfold attn_causal_allow; apply Z.leb_gt; exact H. Qed.

Theorem attn_swa_implies_causal : forall q k w,
  attn_swa_allow q k w = true -> attn_causal_allow q k = true.
Proof.
  intros q k w H; unfold attn_swa_allow, attn_causal_allow in *.
  destruct (k <=? q); [reflexivity | discriminate].
Qed.

Theorem attn_shared_kv_bounded : forall l n,
  0 <= l -> 0 < n -> 0 <= attn_shared_kv_layer l n < n.
Proof.
  intros l n Hl Hn; unfold attn_shared_kv_layer; destruct (Z.ltb_spec l n); lia.
Qed.

Theorem p16_hermitian_zero_r : forall q, p16_hermitian_prod q 0 = (0, 0).
Proof.
  intro q; unfold p16_hermitian_prod, p16_mul_rebased.
  replace (p16_rho (p16_conj 0)) with 0 by (vm_compute; reflexivity).
  rewrite Z.eqb_refl, Bool.orb_true_r; reflexivity.
Qed.

Theorem ssm_unit_decay_preserves_rho : forall st om,
  2 <= p16_rho st <= 253 ->
  p16_rho (fst (ssm_polar16_step st om P16_HR)) = p16_rho st.
Proof.
  intros st om Hst; unfold ssm_polar16_step, p16_ssm_step, p16_mul_rebased.
  change (p16_turn st om) with (p16_rope_turn st om).
  rewrite p16_rope_preserves_rho.
  replace (p16_rho (p16_pack (P16_HR, 0))) with P16_HR by (vm_compute; reflexivity).
  destruct (Z.eqb_spec (p16_rho st) 0); [lia |].
  change (P16_HR =? 0) with false; simpl.
  replace (line_add P16_HR (p16_rho st) P16_HR) with (p16_rho st)
    by (unfold line_add, omul_raw; lia).
  assert (Hreb : p16_rebase_rho (p16_rho st) = (p16_rho st, 0)).
  { unfold p16_rebase_rho, p16_rebase_step.
    repeat match goal with
    | |- context [?x <=? ?y] => destruct (Z.leb_spec x y); [lia |]
    end; reflexivity. }
  rewrite Hreb; cbn [fst]; apply p16_pack_rho_eq; [lia |].
  change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia.
Qed.

Theorem moe_row_bijection : forall e r lg,
  0 <= e -> 0 <= lg -> 0 <= r < Z.shiftl 1 lg ->
  moe_row_expert (moe_row_idx e r lg) lg = e /\
  moe_row_local (moe_row_idx e r lg) lg = r.
Proof.
  intros e r lg He Hlg Hr.
  assert (Hpow : Z.shiftl 1 lg = 2 ^ lg) by (rewrite Z.shiftl_1_l; reflexivity).
  assert (Hones : Z.shiftl 1 lg - 1 = Z.ones lg) by (rewrite Hpow, Z.ones_equiv; lia).
  assert (Hr_mask : Z.land r (Z.ones lg) = r)
    by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  assert (Hr_hi : forall n, lg <= n -> Z.testbit r n = false).
  { intros n Hn; rewrite <- Hr_mask, Z.land_spec, Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec n lg); [lia | apply Bool.andb_false_r]. }
  split; apply Z.bits_inj_iff; intro n;
    destruct (Z_lt_ge_dec n 0); try (rewrite !Z.testbit_neg_r by lia; reflexivity).
  - unfold moe_row_expert, moe_row_idx.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
    replace (n + lg - lg) with n by lia; rewrite Hr_hi by lia; apply Bool.orb_false_r.
  - unfold moe_row_local, moe_row_idx; rewrite Hones.
    rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec, Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec n lg).
    + rewrite Z.testbit_neg_r by lia; rewrite Bool.orb_false_l, Bool.andb_true_r; reflexivity.
    + rewrite Bool.andb_false_r, Hr_hi by lia; reflexivity.
Qed.
