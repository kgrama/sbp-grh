(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09W_DiffusionTensorRNN_CNN.v — Formal Diffusion Tensor of RNN and
 *  Diffusion Tensor of CNN over a Single Uniform SBP8 [2, 253] Tensor Type.
 *
 *  Directly reuses:
 *    - P09N_SBP8TrainFinite  (is_finite_sbp8, is_sentinel_sbp8, to_disp, from_disp,
 *                             from_disp_is_finite, finite_disjoint_sentinel, sym_shift)
 *    - P09S_Looped7LayerModel (loop_bwd residual non-vanishing gradient flow)
 *
 *  Zero [Admitted], zero [Axiom], zero [Parameter], zero [Conjecture].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import
  P09N_SBP8TrainFinite
  P09S_Looped7LayerModel.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Exact SBP8 [2, 253] Clamping & Zero-Shift Lemmas                       *)
(* ------------------------------------------------------------------------- *)

Definition clamp_sbp8 (w : Z) : Z :=
  if Z_lt_ge_dec w 2 then 2
  else if Z_le_gt_dec w SBP8_TOP_Z then w else SBP8_TOP_Z.

Lemma clamp_sbp8_is_finite : forall w, is_finite_sbp8 (clamp_sbp8 w).
Proof.
  intro w; unfold is_finite_sbp8, clamp_sbp8.
  change SBP8_TOP_Z with 253.
  destruct (Z_lt_ge_dec w 2); try lia.
  destruct (Z_le_gt_dec w 253); lia.
Qed.

Lemma clamp_sbp8_never_sentinel : forall w, ~ is_sentinel_sbp8 (clamp_sbp8 w).
Proof.
  intro w; apply finite_disjoint_sentinel; apply clamp_sbp8_is_finite.
Qed.

Lemma clamp_sbp8_id : forall w, is_finite_sbp8 w -> clamp_sbp8 w = w.
Proof.
  intros w Hw; unfold is_finite_sbp8, clamp_sbp8 in *.
  change SBP8_TOP_Z with 253 in *.
  destruct (Z_lt_ge_dec w 2); try lia.
  destruct (Z_le_gt_dec w 253); lia.
Qed.

Lemma sym_shift_zero : forall (k : nat), sym_shift 0 k = 0.
Proof.
  intro k; unfold sym_shift.
  destruct (Z_lt_ge_dec 0 0); try lia.
  apply Z.div_0_l.
  apply Z.pow_nonzero; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Diffusion Tensor of RNN (Single Uniform SBP8 Tensor Type)              *)
(* ------------------------------------------------------------------------- *)

Record diff_rnn_cell := {
  dr_z : Z;   (* noisy diffusion state in SBP8 [2, 253] *)
  dr_h : Z;   (* persistent RNN hidden state in SBP8 [2, 253] *)
}.

Definition is_finite_dr_cell (c : diff_rnn_cell) : Prop :=
  is_finite_sbp8 (dr_z c) /\ is_finite_sbp8 (dr_h c).

(** Single RNN-coupled diffusion denoising step over one SBP8 lane:
      1. h'  = clamp_sbp8 (h + sym_shift (wx * to_disp x + wh * to_disp h + b) sh)
      2. eps = wd * (to_disp z - to_disp h')
      3. z'  = clamp_sbp8 (z - sym_shift eps sh) *)
Definition diff_rnn_cell_step
  (wx wh b wd : Z) (sh : nat) (x : Z) (c : diff_rnn_cell) : diff_rnn_cell :=
  let pre := wx * to_disp x + wh * to_disp (dr_h c) + b in
  let h'  := clamp_sbp8 (dr_h c + sym_shift pre sh) in
  let eps := wd * (to_disp (dr_z c) - to_disp h') in
  let z'  := clamp_sbp8 (dr_z c - sym_shift eps sh) in
  {| dr_z := z'; dr_h := h' |}.

Lemma diff_rnn_cell_step_finite : forall wx wh b wd sh x c,
  is_finite_dr_cell (diff_rnn_cell_step wx wh b wd sh x c).
Proof.
  intros; unfold diff_rnn_cell_step, is_finite_dr_cell; simpl; split;
    apply clamp_sbp8_is_finite.
Qed.

Lemma diff_rnn_cell_step_no_sentinel : forall wx wh b wd sh x c,
  ~ is_sentinel_sbp8 (dr_z (diff_rnn_cell_step wx wh b wd sh x c)) /\
  ~ is_sentinel_sbp8 (dr_h (diff_rnn_cell_step wx wh b wd sh x c)).
Proof.
  intros; unfold diff_rnn_cell_step; simpl; split;
    apply clamp_sbp8_never_sentinel.
Qed.

(** Zero-noise fixed point: when [wd = 0], the diffusion state [dr_z] is unchanged. *)
Theorem diff_rnn_zero_noise_fixed_point : forall wx wh b (sh : nat) x c,
  is_finite_sbp8 (dr_z c) ->
  dr_z (diff_rnn_cell_step wx wh b 0 sh x c) = dr_z c.
Proof.
  intros wx wh b sh x c Hz.
  unfold diff_rnn_cell_step; simpl.
  rewrite sym_shift_zero.
  replace (dr_z c - 0) with (dr_z c) by lia.
  apply clamp_sbp8_id; exact Hz.
Qed.

Definition diff_rnn_tensor := list diff_rnn_cell.

Definition diff_rnn_tensor_step
  (wx wh b wd : Z) (sh : nat) (x : Z) (T : diff_rnn_tensor) : diff_rnn_tensor :=
  map (diff_rnn_cell_step wx wh b wd sh x) T.

Fixpoint diff_rnn_rollout
  (n : nat) (wx wh b wd : Z) (sh : nat) (x : Z) (T : diff_rnn_tensor) : diff_rnn_tensor :=
  match n with
  | O => T
  | S n' => diff_rnn_rollout n' wx wh b wd sh x
              (diff_rnn_tensor_step wx wh b wd sh x T)
  end.

Lemma diff_rnn_tensor_step_length : forall wx wh b wd sh x T,
  length (diff_rnn_tensor_step wx wh b wd sh x T) = length T.
Proof.
  intros; unfold diff_rnn_tensor_step; apply length_map.
Qed.

Theorem diff_rnn_rollout_length : forall n wx wh b wd sh x T,
  length (diff_rnn_rollout n wx wh b wd sh x T) = length T.
Proof.
  induction n as [| n' IH]; intros; simpl; try reflexivity.
  rewrite IH; apply diff_rnn_tensor_step_length.
Qed.

Lemma diff_rnn_tensor_step_finite : forall wx wh b wd sh x T,
  Forall is_finite_dr_cell (diff_rnn_tensor_step wx wh b wd sh x T).
Proof.
  intros; unfold diff_rnn_tensor_step; apply Forall_map.
  apply Forall_forall; intros c _; apply diff_rnn_cell_step_finite.
Qed.

Theorem diff_rnn_rollout_finite : forall n wx wh b wd sh x T,
  Forall is_finite_dr_cell T ->
  Forall is_finite_dr_cell (diff_rnn_rollout n wx wh b wd sh x T).
Proof.
  induction n as [| n' IH]; intros wx wh b wd sh x T HT; simpl; try exact HT.
  apply IH; apply diff_rnn_tensor_step_finite.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Diffusion Tensor of CNN (Single Uniform SBP8 Tensor Type)              *)
(* ------------------------------------------------------------------------- *)

Definition diff_cnn_tensor := list Z.

(** Causal 3-tap integer convolution score using [P09N_SBP8TrainFinite.to_disp]. *)
Definition conv3_score (k0 k1 k2 p2 p1 cur : Z) : Z :=
  k0 * to_disp cur + k1 * to_disp p1 + k2 * to_disp p2.

Fixpoint diff_cnn_sweep
  (k0 k1 k2 : Z) (sh : nat) (p2 p1 : Z) (T : diff_cnn_tensor) : diff_cnn_tensor :=
  match T with
  | [] => []
  | cur :: rest =>
      let eps := conv3_score k0 k1 k2 p2 p1 cur in
      let z'  := clamp_sbp8 (cur - sym_shift eps sh) in
      z' :: diff_cnn_sweep k0 k1 k2 sh p1 cur rest
  end.

Definition diff_cnn_step
  (k0 k1 k2 : Z) (sh : nat) (T : diff_cnn_tensor) : diff_cnn_tensor :=
  diff_cnn_sweep k0 k1 k2 sh SBP8_MSB_Z SBP8_MSB_Z T.

Fixpoint diff_cnn_rollout
  (n : nat) (k0 k1 k2 : Z) (sh : nat) (T : diff_cnn_tensor) : diff_cnn_tensor :=
  match n with
  | O => T
  | S n' => diff_cnn_rollout n' k0 k1 k2 sh (diff_cnn_step k0 k1 k2 sh T)
  end.

Lemma diff_cnn_sweep_length : forall k0 k1 k2 sh p2 p1 T,
  length (diff_cnn_sweep k0 k1 k2 sh p2 p1 T) = length T.
Proof.
  intros k0 k1 k2 sh p2 p1 T; revert p2 p1.
  induction T as [| cur rest IH]; intros p2 p1; simpl; try reflexivity.
  f_equal; apply IH.
Qed.

Theorem diff_cnn_rollout_length : forall n k0 k1 k2 sh T,
  length (diff_cnn_rollout n k0 k1 k2 sh T) = length T.
Proof.
  induction n as [| n' IH]; intros; simpl; try reflexivity.
  rewrite IH; unfold diff_cnn_step; apply diff_cnn_sweep_length.
Qed.

Lemma diff_cnn_sweep_finite : forall k0 k1 k2 sh p2 p1 T,
  Forall is_finite_sbp8 (diff_cnn_sweep k0 k1 k2 sh p2 p1 T).
Proof.
  intros k0 k1 k2 sh p2 p1 T; revert p2 p1.
  induction T as [| cur rest IH]; intros p2 p1; simpl; constructor.
  - apply clamp_sbp8_is_finite.
  - apply IH.
Qed.

Theorem diff_cnn_rollout_finite : forall n k0 k1 k2 sh T,
  Forall is_finite_sbp8 T ->
  Forall is_finite_sbp8 (diff_cnn_rollout n k0 k1 k2 sh T).
Proof.
  induction n as [| n' IH]; intros k0 k1 k2 sh T HT; simpl; try exact HT.
  apply IH; unfold diff_cnn_step; apply diff_cnn_sweep_finite.
Qed.

Theorem diff_cnn_rollout_no_sentinel : forall n k0 k1 k2 sh T,
  Forall (fun w => ~ is_sentinel_sbp8 w) T ->
  Forall (fun w => ~ is_sentinel_sbp8 w) (diff_cnn_rollout n k0 k1 k2 sh T).
Proof.
  intros n k0 k1 k2 sh T HT.
  destruct n as [| n'].
  - exact HT.
  - simpl.
    assert (HF : Forall is_finite_sbp8
                   (diff_cnn_rollout n' k0 k1 k2 sh (diff_cnn_step k0 k1 k2 sh T))).
    { apply diff_cnn_rollout_finite; unfold diff_cnn_step; apply diff_cnn_sweep_finite. }
    eapply Forall_impl; [| exact HF].
    intros w Hw; apply finite_disjoint_sentinel; exact Hw.
Qed.

Lemma diff_cnn_zero_kernel_sweep : forall (sh : nat) p2 p1 T,
  Forall is_finite_sbp8 T ->
  diff_cnn_sweep 0 0 0 sh p2 p1 T = T.
Proof.
  intros sh p2 p1 T; revert p2 p1.
  induction T as [| cur rest IH]; intros p2 p1 HT; simpl; try reflexivity.
  inversion HT as [| ? ? Hcur Hrest]; subst.
  unfold conv3_score; simpl.
  rewrite sym_shift_zero.
  replace (cur - 0) with cur by lia.
  rewrite clamp_sbp8_id by exact Hcur.
  f_equal; apply IH; exact Hrest.
Qed.

Theorem diff_cnn_zero_kernel_fixed_point : forall (sh : nat) T,
  Forall is_finite_sbp8 T ->
  diff_cnn_step 0 0 0 sh T = T.
Proof.
  intros sh T HT; unfold diff_cnn_step.
  apply diff_cnn_zero_kernel_sweep; exact HT.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Coupled Master Contract: Diffusion-RNN & Diffusion-CNN (Uniform SBP8)  *)
(* ------------------------------------------------------------------------- *)

Definition project_dr_z (T : diff_rnn_tensor) : diff_cnn_tensor :=
  map dr_z T.

Theorem coupled_diff_rnn_cnn_contract :
  (* (a) Diffusion-RNN tensor rollout preserves length & finite [2,253] bounds *)
  (forall n wx wh b wd sh x T,
     Forall is_finite_dr_cell T ->
     Forall is_finite_dr_cell (diff_rnn_rollout n wx wh b wd sh x T) /\
     length (diff_rnn_rollout n wx wh b wd sh x T) = length T) /\
  (* (b) Diffusion-CNN tensor rollout preserves length, bounds, and zero sentinels *)
  (forall n k0 k1 k2 sh T,
     Forall is_finite_sbp8 T ->
     Forall is_finite_sbp8 (diff_cnn_rollout n k0 k1 k2 sh T) /\
     length (diff_cnn_rollout n k0 k1 k2 sh T) = length T) /\
  (* (c) Zero-noise / zero-kernel denoising steps are exact fixed points *)
  (forall wx wh b (sh : nat) x c,
     is_finite_sbp8 (dr_z c) ->
     dr_z (diff_rnn_cell_step wx wh b 0 sh x c) = dr_z c) /\
  (forall (sh : nat) T,
     Forall is_finite_sbp8 T ->
     diff_cnn_step 0 0 0 sh T = T) /\
  (* (d) Residual backpropagation never vanishes on strictly positive gradients *)
  (forall n g, 0 < g -> 0 < loop_bwd n (fun y => y / 2) g).
Proof.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros; split.
    + apply diff_rnn_rollout_finite; assumption.
    + apply diff_rnn_rollout_length.
  - intros; split.
    + apply diff_cnn_rollout_finite; assumption.
    + apply diff_cnn_rollout_length.
  - exact diff_rnn_zero_noise_fixed_point.
  - exact diff_cnn_zero_kernel_fixed_point.
  - exact loop_bwd_no_vanish_pos.
Qed.
