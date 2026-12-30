(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09Q_FractalCNNTokenizer.v — Multi-Scale Dilated Boundary-Masked
 *  Fractal CNN Tokenizer on Finite SBP8 Words (inherits
 *  [P09O_FractalTokenizer] and [P09N_SBP8TrainFinite]).
 *
 *  Proves:
 *    1. Single-adder contract: each conv tap combines tokens via the
 *       virtual sign-mirror adder [P00F_TwoReadings.vadd] across all four
 *       flank cases ([P00F_TwoReadings.virtual_sign_mirror_four_cases]).
 *    2. Boundary-masked isolation: if a neighbor sits at or above a cut
 *       depth [d_cut] (e.g., word/section break [ft_depth <= 2]), its tap
 *       contributes exact zero — no smearing across unrelated words/lines.
 *    3. Structure preservation: applying a fractal CNN update modifies only
 *       token content; [ft_depth], [ft_path], [ft_phase], and [ft_scale] are
 *       preserved identically.
 *    4. Exact multi-scale receptive field: for [L] layers with kernel width
 *       [K >= 1] and dilations [1, 2, 4, ..., 2^(L-1)],
 *         [rf L K = 1 + (K - 1) * (2^L - 1)].
 *       At [K = 2, L = 4], [rf = 16] matches the radix-16 branch factor
 *       of [P09O_FractalTokenizer].
 *    5. Finite SBP8 closure: every fused CNN token word is strictly finite
 *       in [2, 253] (NEVER 0, -INF, +INF, or NaN).
 *    6. Phase-turn invariance: rotating all tokens by a uniform angle [dth]
 *       leaves every pairwise role phase difference and boundary mask exact.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00F_TwoReadings P09N_SBP8TrainFinite P09O_FractalTokenizer.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. Boundary-Masked Conv Tap (No Cross-Word / Cross-Section Leakage)       *)
(*    Reuses universal virtual sign-mirror adder [P00F_TwoReadings.vadd].    *)
(* ------------------------------------------------------------------------- *)

(** Active neighbor iff its depth is strictly deeper than the structural cut
    (e.g. [d_cut = 2] masks out section breaks [depth = 1] and delimiters
    [depth = 2], keeping only intra-word bytes [depth > 2]). *)
Definition fcnn_same_span (d_cut : Z) (nbr : ftok) : bool :=
  Z.ltb d_cut (ft_depth nbr).

Definition fcnn_masked_tap (I L d_cut : Z) (center nbr : ftok) (cin : Z) : Z :=
  if fcnn_same_span d_cut nbr then
    vadd I L (ft_content center) (ft_content nbr) cin
  else
    0.

Theorem fcnn_no_cross_boundary_leak : forall I L d_cut center nbr cin,
  ft_depth nbr <= d_cut ->
  fcnn_masked_tap I L d_cut center nbr cin = 0.
Proof.
  intros I L d_cut center nbr cin Hle.
  unfold fcnn_masked_tap, fcnn_same_span.
  assert (H : Z.ltb d_cut (ft_depth nbr) = false).
  { apply Z.ltb_ge. exact Hle. }
  rewrite H. reflexivity.
Qed.

Theorem fcnn_active_tap_is_vadd : forall I L d_cut center nbr cin,
  d_cut < ft_depth nbr ->
  fcnn_masked_tap I L d_cut center nbr cin =
    vadd I L (ft_content center) (ft_content nbr) cin.
Proof.
  intros I L d_cut center nbr cin Hlt.
  unfold fcnn_masked_tap, fcnn_same_span.
  assert (H : Z.ltb d_cut (ft_depth nbr) = true).
  { apply Z.ltb_lt. exact Hlt. }
  rewrite H. reflexivity.
Qed.

(** Two neighbors with different contents on a masked boundary yield the exact
    same zero tap — content behind a word/section break cannot leak through. *)
Corollary fcnn_masked_content_independent : forall I L d_cut center nbr1 nbr2 cin,
  ft_depth nbr1 <= d_cut ->
  ft_depth nbr2 <= d_cut ->
  fcnn_masked_tap I L d_cut center nbr1 cin =
  fcnn_masked_tap I L d_cut center nbr2 cin.
Proof.
  intros I L d_cut center nbr1 nbr2 cin H1 H2.
  rewrite (fcnn_no_cross_boundary_leak I L d_cut center nbr1 cin H1).
  rewrite (fcnn_no_cross_boundary_leak I L d_cut center nbr2 cin H2).
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Finite SBP8 Closure & Exact Structure Preservation                     *)
(* ------------------------------------------------------------------------- *)

Definition fcnn_apply_disp (t : ftok) (disp : Z) : ftok :=
  mk_ftok (ft_depth t) (ft_path t) (ft_phase t) (from_disp disp) (ft_scale t).

Theorem fcnn_output_always_finite : forall t disp,
  is_finite_sbp8 (ft_content (fcnn_apply_disp t disp)).
Proof.
  intros t disp.
  unfold fcnn_apply_disp; simpl.
  apply from_disp_is_finite.
Qed.

Corollary fcnn_output_never_sentinel : forall t disp,
  ~ is_sentinel_sbp8 (ft_content (fcnn_apply_disp t disp)).
Proof.
  intros t disp.
  apply finite_disjoint_sentinel.
  apply fcnn_output_always_finite.
Qed.

Theorem fcnn_preserves_structure : forall t disp,
  let t' := fcnn_apply_disp t disp in
  ft_depth t' = ft_depth t /\
  ft_path  t' = ft_path  t /\
  ft_phase t' = ft_phase t /\
  ft_scale t' = ft_scale t.
Proof.
  intros t disp; unfold fcnn_apply_disp; simpl; repeat split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Multi-Scale Dilated Receptive Field (Matches Radix-16 Fractal Tree)    *)
(* ------------------------------------------------------------------------- *)

(** Recursive receptive field of [n] dilated 1D conv layers with kernel width
    [k] and exponential dilation [1, 2, 4, ..., 2^(n-1)]. *)
Fixpoint fcnn_rf (n : nat) (k : Z) : Z :=
  match n with
  | O => 1
  | S n' => fcnn_rf n' k + (k - 1) * (2 ^ Z.of_nat n')
  end.

Theorem fcnn_rf_closed_form : forall (n : nat) (k : Z),
  fcnn_rf n k = 1 + (k - 1) * (2 ^ Z.of_nat n - 1).
Proof.
  induction n as [| n' IH]; intros k.
  - change (fcnn_rf 0 k) with 1; change (Z.of_nat 0) with 0; rewrite Z.pow_0_r; lia.
  - simpl fcnn_rf.
    rewrite IH.
    rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by apply Nat2Z.is_nonneg.
    ring.
Qed.

(** At kernel width [k = 2] and [4] dilated layers ([d = 1, 2, 4, 8]), the
    receptive field is exact 16 — matching the radix-16 branch factor. *)
Theorem fcnn_rf_matches_branch16 : fcnn_rf 4%nat 2 = 16.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Uniform Phase-Turn Invariance                                          *)
(* ------------------------------------------------------------------------- *)

Definition fcnn_turn (mod_t dth : Z) (t : ftok) : ftok :=
  mk_ftok (ft_depth t) (ft_path t) ((ft_phase t + dth) mod mod_t)
          (ft_content t) (ft_scale t).

Theorem fcnn_turn_preserves_phase_diff : forall mod_t dth a b,
  0 < mod_t ->
  ftok_phase_diff mod_t (fcnn_turn mod_t dth a) (fcnn_turn mod_t dth b) =
  ftok_phase_diff mod_t a b.
Proof.
  intros mod_t dth a b Hm.
  unfold ftok_phase_diff, fcnn_turn; simpl.
  rewrite Zminus_mod.
  rewrite Zmod_mod, (Zmod_mod (ft_phase b + dth)).
  rewrite <- Zminus_mod.
  replace (ft_phase a + dth - (ft_phase b + dth)) with (ft_phase a - ft_phase b) by ring.
  reflexivity.
Qed.

Theorem fcnn_turn_preserves_boundary : forall mod_t dth d_cut t,
  fcnn_same_span d_cut (fcnn_turn mod_t dth t) = fcnn_same_span d_cut t.
Proof.
  intros; unfold fcnn_same_span, fcnn_turn; simpl; reflexivity.
Qed.
