(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09N_SBP8TrainFinite.v — Formal Proof That 8-Bit SBP8 Training Never
 *  Hits ZERO (0x00), -INF (0x01), +INF (0xFE), or NaN (0xFF).
 *
 *  Models [sdk/ml/sbp8_train_tile.h]:
 *    - Finite SBP8 word window: [2, 253] (0x02 .. 0xFD), strictly disjoint
 *      from all 4 sentinels: 0 (ZERO), 1 (-INF), 254 (+INF), 255 (NaN).
 *    - Exact virtual sign-mirror decode/encode ([to_disp], [from_disp]).
 *    - Symmetric sign-aware shift SGD ([sym_shift]): zero negative-gradient
 *      bias (fixes C's arithmetic right-shift toward -infinity).
 *    - Multi-step induction theorem ([train_steps_never_nan_or_zero]):
 *      starting from any finite weight vector, after ANY number of training
 *      steps with ANY gradients and ANY learning-rate shifts, every weight
 *      remains strictly finite (never 0, -INF, +INF, or NaN).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
From SBP Require Import P00_NumberLine.
Import ListNotations.

Open Scope Z_scope.

Definition SBP8_HALF_Z    : Z := 128.
Definition SBP8_ZERO_Z    : Z := c_zero.
Definition SBP8_NEG_INF_Z : Z := c_neg_inf.
Definition SBP8_MSB_Z     : Z := c_smallest_pos SBP8_HALF_Z.
Definition SBP8_TOP_Z     : Z := c_largest_pos SBP8_HALF_Z.
Definition SBP8_POS_INF_Z : Z := c_pos_inf SBP8_HALF_Z.
Definition SBP8_NAN_Z     : Z := c_nan SBP8_HALF_Z.

Definition is_finite_sbp8 (w : Z) : Prop :=
  2 <= w <= SBP8_TOP_Z.

Definition is_sentinel_sbp8 (w : Z) : Prop :=
  is_sentinel SBP8_HALF_Z w.

Lemma finite_disjoint_sentinel : forall w,
  is_finite_sbp8 w -> ~ is_sentinel_sbp8 w.
Proof.
  intros w Hf.
  apply (finite_not_sentinel SBP8_HALF_Z).
  - unfold SBP8_HALF_Z; lia.
  - unfold is_finite_sbp8, SBP8_TOP_Z, c_largest_pos, full, SBP8_HALF_Z in Hf.
    unfold is_finite_neg, is_finite_pos, full, SBP8_HALF_Z.
    lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 1. Virtual Sign-Mirror Decode / Clamped Encode                            *)
(* ------------------------------------------------------------------------- *)

Definition clamp_disp (d : Z) : Z :=
  if Z_lt_ge_dec d (-125) then -125
  else if Z_le_gt_dec d 125 then d else 125.

Definition to_disp (w : Z) : Z :=
  if Z_lt_ge_dec w SBP8_MSB_Z then w + 1 - SBP8_MSB_Z else w - SBP8_MSB_Z.

Definition from_disp (d : Z) : Z :=
  let c := clamp_disp d in
  if Z_lt_ge_dec c 0 then SBP8_MSB_Z - 1 + c else SBP8_MSB_Z + c.

Theorem from_disp_is_finite : forall d,
  is_finite_sbp8 (from_disp d).
Proof.
  intros d.
  unfold is_finite_sbp8, from_disp, clamp_disp,
    SBP8_MSB_Z, SBP8_TOP_Z, c_smallest_pos, c_largest_pos, full, SBP8_HALF_Z.
  destruct (Z_lt_ge_dec d (-125));
  try (destruct (Z_le_gt_dec d 125));
  destruct (Z_lt_ge_dec _ 0); lia.
Qed.

(** Direct corollary: for ANY displacement d (arbitrarily huge or negative),
    [from_disp d] can NEVER produce 0, -INF, +INF, or NaN. *)
Corollary from_disp_never_nan_or_zero : forall d,
  from_disp d <> SBP8_ZERO_Z /\
  from_disp d <> SBP8_NEG_INF_Z /\
  from_disp d <> SBP8_POS_INF_Z /\
  from_disp d <> SBP8_NAN_Z.
Proof.
  intros d.
  assert (H := finite_disjoint_sentinel (from_disp d) (from_disp_is_finite d)).
  unfold is_sentinel_sbp8, is_sentinel in H.
  unfold SBP8_ZERO_Z, SBP8_NEG_INF_Z, SBP8_POS_INF_Z, SBP8_NAN_Z.
  repeat split; intro Heq; apply H; auto.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Symmetric Sign-Aware Shift SGD (Zero Negative-Gradient Bias)           *)
(* ------------------------------------------------------------------------- *)

Definition sym_shift (g : Z) (k : nat) : Z :=
  let denom := 2 ^ Z.of_nat k in
  if Z_lt_ge_dec g 0 then -((-g) / denom) else g / denom.

(** Odd symmetry: negating a gradient negates the step identically. *)
Theorem sym_shift_odd : forall g k,
  sym_shift (-g) k = - sym_shift g k.
Proof.
  intros g k. unfold sym_shift.
  destruct (Z_lt_ge_dec (-g) 0) as [Hneg | Hnonneg];
  destruct (Z_lt_ge_dec g 0) as [Hgneg | Hgnonneg]; try lia.
  - replace (- - g) with g by lia. reflexivity.
  - assert (g = 0) by lia. subst g. simpl. rewrite Z.div_0_l by (apply Z.pow_nonzero; lia). lia.
Qed.

Definition sgd_step_word (w g : Z) (k : nat) : Z :=
  from_disp (to_disp w - sym_shift g k).

Theorem sgd_step_word_finite : forall w g k,
  is_finite_sbp8 (sgd_step_word w g k).
Proof.
  intros w g k. unfold sgd_step_word. apply from_disp_is_finite.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Multi-Step Inductive Safety Over Entire Weight Matrix                  *)
(* ------------------------------------------------------------------------- *)

Fixpoint sgd_step_vec (ws gs : list Z) (k : nat) : list Z :=
  match ws, gs with
  | w :: ws', g :: gs' => sgd_step_word w g k :: sgd_step_vec ws' gs' k
  | _, _ => []
  end.

Theorem sgd_step_vec_preserves_finite : forall ws gs k,
  Forall is_finite_sbp8 (sgd_step_vec ws gs k).
Proof.
  induction ws as [| w ws' IH]; intros [| g gs'] k; simpl.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
    + apply sgd_step_word_finite.
    + apply IH.
Qed.

(** Full T-step training schedule fold:
    each step supplies a gradient vector and a learning-rate shift k. *)
Fixpoint train_steps (ws : list Z) (schedule : list (list Z * nat)) : list Z :=
  match schedule with
  | [] => ws
  | (gs, k) :: rest => train_steps (sgd_step_vec ws gs k) rest
  end.

(** Master Safety Theorem: starting from any finite SBP8 weight vector [ws],
    after ANY number of training steps with ANY gradients and ANY learning-rate
    shifts, every single weight remains strictly finite — NEVER 0, -INF, +INF,
    or NaN. *)
Theorem train_steps_never_nan_or_zero : forall schedule ws,
  Forall is_finite_sbp8 ws ->
  Forall is_finite_sbp8 (train_steps ws schedule) /\
  Forall (fun w => ~ is_sentinel_sbp8 w) (train_steps ws schedule).
Proof.
  induction schedule as [| [gs k] rest IH]; intros ws Hfin; simpl.
  - split; [exact Hfin |].
    eapply Forall_impl; [| exact Hfin]. exact finite_disjoint_sentinel.
  - apply IH. apply sgd_step_vec_preserves_finite.
Qed.
