(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AF_PerLayerEmbeddingCNN.v — Per-Layer Embeddings (PLE) via the
 *  Multi-Scale Boundary-Masked Fractal CNN Tokenizer on Finite SBP8 Words.
 *
 *  Models Gemma-4-style Per-Layer Embedding injection ([inp_gate] + compact
 *  per-layer residual embedding of width [d_ple << d_model]) directly on top
 *  of [P09Q_FractalCNNTokenizer], reusing the single virtual sign-mirror
 *  adder [P00F_TwoReadings.vadd] and finite SBP8 closure [P09N_SBP8TrainFinite].
 *
 *  Proves:
 *    1. Boundary-masked per-layer isolation: if a neighbor sits at or above
 *       cut depth [d_cut], its per-layer CNN embedding tap is exact zero and
 *       independent of the neighbor's content.
 *    2. Single-adder contract: every active per-layer tap delegates directly
 *       to [P00F_TwoReadings.vadd].
 *    3. Finite SBP8 closure & never-sentinel: every per-layer embedding word
 *       and gated residual output stays strictly in [2, 253].
 *    4. Structure preservation: PLE injection updates only [ft_content];
 *       [ft_depth], [ft_path], [ft_phase], and [ft_scale] are preserved.
 *    5. Exact [inp_gate] semantics: closed gate is an exact no-op; open gate
 *       with zero masked tap reduces to the base displacement; always finite.
 *    6. Multi-layer receptive-field monotonicity & radix-16 match at layer 4.
 *    7. Compact PLE parameter ratio: [d_ple < d_model] gives strict reduction
 *       for every [n_layers >= 1] (at Gemma-4-E4B dims 256 vs 2560, exact 10x).
 *    8. Layer phase-turn invariance: encoding layer index as a uniform phase
 *       rotation preserves all pairwise token phase differences.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00F_TwoReadings P09N_SBP8TrainFinite
                        P09O_FractalTokenizer P09Q_FractalCNNTokenizer.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Per-Layer Embedding CNN Tap (Reuses P09Q Boundary Mask + P00F vadd)    *)
(* ------------------------------------------------------------------------- *)

(** Per-layer embedding tap at layer [layer_id] (with finite SBP8 base [I, L]
    and structural cut depth [d_cut]). *)
Definition ple_cnn_tap (layer_id : nat) (I L d_cut : Z)
                       (center nbr : ftok) (cin : Z) : Z :=
  fcnn_masked_tap I L d_cut center nbr cin.

(** Construct the per-layer embedding token by applying the CNN displacement. *)
Definition ple_embed_tok (t : ftok) (ple_disp : Z) : ftok :=
  fcnn_apply_disp t ple_disp.

Theorem ple_no_cross_boundary_leak : forall layer_id I L d_cut center nbr cin,
  ft_depth nbr <= d_cut ->
  ple_cnn_tap layer_id I L d_cut center nbr cin = 0.
Proof.
  intros layer_id I L d_cut center nbr cin Hle.
  unfold ple_cnn_tap.
  apply fcnn_no_cross_boundary_leak; exact Hle.
Qed.

Theorem ple_active_tap_is_vadd : forall layer_id I L d_cut center nbr cin,
  d_cut < ft_depth nbr ->
  ple_cnn_tap layer_id I L d_cut center nbr cin =
    vadd I L (ft_content center) (ft_content nbr) cin.
Proof.
  intros layer_id I L d_cut center nbr cin Hlt.
  unfold ple_cnn_tap.
  apply fcnn_active_tap_is_vadd; exact Hlt.
Qed.

Corollary ple_masked_content_independent :
  forall layer_id I L d_cut center nbr1 nbr2 cin,
  ft_depth nbr1 <= d_cut ->
  ft_depth nbr2 <= d_cut ->
  ple_cnn_tap layer_id I L d_cut center nbr1 cin =
  ple_cnn_tap layer_id I L d_cut center nbr2 cin.
Proof.
  intros layer_id I L d_cut center nbr1 nbr2 cin H1 H2.
  unfold ple_cnn_tap.
  apply fcnn_masked_content_independent; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Finite SBP8 Closure & Exact Structure Preservation                     *)
(* ------------------------------------------------------------------------- *)

Theorem ple_output_always_finite : forall t ple_disp,
  is_finite_sbp8 (ft_content (ple_embed_tok t ple_disp)).
Proof.
  intros t ple_disp.
  unfold ple_embed_tok.
  apply fcnn_output_always_finite.
Qed.

Corollary ple_output_never_sentinel : forall t ple_disp,
  ~ is_sentinel_sbp8 (ft_content (ple_embed_tok t ple_disp)).
Proof.
  intros t ple_disp.
  unfold ple_embed_tok.
  apply fcnn_output_never_sentinel.
Qed.

Theorem ple_preserves_structure : forall t ple_disp,
  let t' := ple_embed_tok t ple_disp in
  ft_depth t' = ft_depth t /\
  ft_path  t' = ft_path  t /\
  ft_phase t' = ft_phase t /\
  ft_scale t' = ft_scale t.
Proof.
  intros t ple_disp.
  unfold ple_embed_tok.
  apply fcnn_preserves_structure.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Gated Per-Layer Residual Injection (Gemma-4 [inp_gate] Semantics)      *)
(* ------------------------------------------------------------------------- *)

(** Apply a boolean [inp_gate] to inject a per-layer CNN embedding displacement
    [p_disp] into the layer's hidden displacement [h_disp], clamping back into
    finite SBP8 [2, 253]. *)
Definition ple_gate_disp (gate : bool) (h_disp p_disp : Z) : Z :=
  if gate then h_disp + p_disp else h_disp.

Definition ple_gate_inject (gate : bool) (t : ftok) (h_disp p_disp : Z) : ftok :=
  ple_embed_tok t (ple_gate_disp gate h_disp p_disp).

Theorem ple_gate_closed_noop : forall t h_disp p_disp,
  ple_gate_inject false t h_disp p_disp = ple_embed_tok t h_disp.
Proof.
  intros t h_disp p_disp.
  unfold ple_gate_inject, ple_gate_disp.
  reflexivity.
Qed.

Theorem ple_gate_open_zero_noop : forall t h_disp,
  ple_gate_inject true t h_disp 0 = ple_embed_tok t h_disp.
Proof.
  intros t h_disp.
  unfold ple_gate_inject, ple_gate_disp.
  replace (h_disp + 0) with h_disp by lia.
  reflexivity.
Qed.

Theorem ple_gate_always_finite : forall gate t h_disp p_disp,
  is_finite_sbp8 (ft_content (ple_gate_inject gate t h_disp p_disp)).
Proof.
  intros gate t h_disp p_disp.
  unfold ple_gate_inject.
  apply ple_output_always_finite.
Qed.

Corollary ple_gate_never_sentinel : forall gate t h_disp p_disp,
  ~ is_sentinel_sbp8 (ft_content (ple_gate_inject gate t h_disp p_disp)).
Proof.
  intros gate t h_disp p_disp.
  unfold ple_gate_inject.
  apply ple_output_never_sentinel.
Qed.

Theorem ple_gate_preserves_structure : forall gate t h_disp p_disp,
  let t' := ple_gate_inject gate t h_disp p_disp in
  ft_depth t' = ft_depth t /\
  ft_path  t' = ft_path  t /\
  ft_phase t' = ft_phase t /\
  ft_scale t' = ft_scale t.
Proof.
  intros gate t h_disp p_disp.
  unfold ple_gate_inject.
  apply ple_preserves_structure.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Multi-Layer Receptive Field Growth & Compact PLE Dimension Ratio       *)
(* ------------------------------------------------------------------------- *)

Definition ple_rf (layer_id : nat) (k : Z) : Z := fcnn_rf layer_id k.

Theorem ple_rf_monotone : forall l1 l2 k,
  (l1 <= l2)%nat ->
  1 <= k ->
  ple_rf l1 k <= ple_rf l2 k.
Proof.
  intros l1 l2 k Hle Hk.
  unfold ple_rf.
  rewrite !fcnn_rf_closed_form.
  assert (Hpow : 2 ^ Z.of_nat l1 <= 2 ^ Z.of_nat l2).
  { apply Z.pow_le_mono_r; lia. }
  nia.
Qed.

Theorem ple_rf_layer4_matches_radix16 : ple_rf 4%nat 2 = 16.
Proof.
  unfold ple_rf.
  apply fcnn_rf_matches_branch16.
Qed.

(** Parameter count of per-layer embedding projections across [n_layers] with
    per-layer width [d_ple] compared to full hidden width [d_model]. *)
Definition ple_proj_size (n_layers d_ple : Z) : Z := n_layers * d_ple.

Theorem ple_strict_compression : forall n_layers d_ple d_model,
  0 < n_layers ->
  d_ple < d_model ->
  ple_proj_size n_layers d_ple < ple_proj_size n_layers d_model.
Proof.
  intros n_layers d_ple d_model Hn Hd.
  unfold ple_proj_size.
  nia.
Qed.

(** At Gemma-4-E4B dimensions ([42] layers, [d_ple = 256], [d_model = 2560]),
    per-layer embeddings are exactly 10x smaller than full-width tables. *)
Theorem ple_gemma4_e4b_10x_compact :
  10 * ple_proj_size 42 256 = ple_proj_size 42 2560.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Layer-Indexed Phase Turn Preserves Pairwise Token Phase Differences    *)
(* ------------------------------------------------------------------------- *)

Definition ple_layer_turn (mod_t : Z) (layer_id : nat) (t : ftok) : ftok :=
  fcnn_turn mod_t (Z.of_nat layer_id) t.

Theorem ple_layer_turn_preserves_phase_diff : forall mod_t layer_id a b,
  0 < mod_t ->
  (ft_phase (ple_layer_turn mod_t layer_id a) -
   ft_phase (ple_layer_turn mod_t layer_id b)) mod mod_t =
  (ft_phase a - ft_phase b) mod mod_t.
Proof.
  intros mod_t layer_id a b Hm.
  unfold ple_layer_turn.
  apply fcnn_turn_preserves_phase_diff; exact Hm.
Qed.
