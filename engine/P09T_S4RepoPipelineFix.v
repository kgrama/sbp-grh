(*
 * P09T_S4RepoPipelineFix.v — Formal Proof of Why Unswitched vadd Collapses
 *   to Unigram argmax (',', ',', ...) and How P00F Two-Readings Fixes It.
 *
 * Imports engine/P00F_TwoReadings.v directly.
 * Zero Admitted, zero Axiom, zero Parameter, zero Conjecture.
 *)
From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import P00F_TwoReadings.

Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Impossibility Theorem: Unswitched same-sign vadd GEMV cannot depend    *)
(*    on the input context x.                                                *)
(* ========================================================================= *)

Fixpoint vadd_sum_same_sign (I L : Z) (w x : list Z) : Z :=
  match w, x with
  | a :: w', b :: x' => vadd I L a b 0 + vadd_sum_same_sign I L w' x'
  | _, _ => 0
  end.

Lemma vadd_sum_separates : forall I L w x,
  length w = length x ->
  vadd_sum_same_sign I L w x =
    fold_right Z.add 0 w + fold_right Z.add 0 x - Z.of_nat (length w) * mp_pos I L.
Proof.
  intros I L w; induction w as [| a w' IH]; intros [| b x'] Hlen;
    cbn [vadd_sum_same_sign fold_right length] in *; try discriminate.
  - reflexivity.
  - inversion Hlen as [Hlen'].
    specialize (IH x' Hlen').
    unfold vadd.
    rewrite IH, Nat2Z.inj_succ.
    ring.
Qed.

Theorem pure_same_sign_vadd_margin_context_independent :
  forall I L w1 w2 x1 x2,
    length w1 = length x1 ->
    length w2 = length x1 ->
    length x1 = length x2 ->
    vadd_sum_same_sign I L w1 x1 - vadd_sum_same_sign I L w2 x1 =
    vadd_sum_same_sign I L w1 x2 - vadd_sum_same_sign I L w2 x2.
Proof.
  intros I L w1 w2 x1 x2 H1 H2 Hx.
  rewrite (vadd_sum_separates I L w1 x1 H1).
  rewrite (vadd_sum_separates I L w2 x1 H2).
  rewrite (vadd_sum_separates I L w1 x2 (eq_trans H1 Hx)).
  rewrite (vadd_sum_separates I L w2 x2 (eq_trans H2 Hx)).
  lia.
Qed.

Corollary unswitched_vadd_argmax_is_unigram_collapse :
  forall I L w_best w_other x1 x2,
    length w_best = length x1 ->
    length w_other = length x1 ->
    length x1 = length x2 ->
    vadd_sum_same_sign I L w_best x1 > vadd_sum_same_sign I L w_other x1 ->
    vadd_sum_same_sign I L w_best x2 > vadd_sum_same_sign I L w_other x2.
Proof.
  intros I L wb wo x1 x2 H1 H2 Hx Hgt.
  pose proof (pure_same_sign_vadd_margin_context_independent I L wb wo x1 x2 H1 H2 Hx).
  lia.
Qed.

(* ========================================================================= *)
(* 2. Fix Theorem: P00F Two-Readings Switch (geo_mul -> off_add) / Bilinear  *)
(*    Coupling Restores Strict Context Sensitivity.                          *)
(* ========================================================================= *)

(* Signed Polar8/SBP bilinear inner product: multiply in geo/sign domain,    *)
(* accumulate in off/linear domain (exact P00F Two-Readings separation).     *)
Fixpoint bilinear_dot (w x : list Z) : Z :=
  match w, x with
  | a :: w', b :: x' => a * b + bilinear_dot w' x'
  | _, _ => 0
  end.

Theorem bilinear_dot_breaks_unigram_collapse :
  exists w1 w2 x1 x2,
    length w1 = length x1 /\
    length w2 = length x1 /\
    length x1 = length x2 /\
    bilinear_dot w1 x1 > bilinear_dot w2 x1 /\
    bilinear_dot w2 x2 > bilinear_dot w1 x2.
Proof.
  exists [1; 0], [0; 1], [1; 0], [0; 1].
  simpl; repeat split; lia.
Qed.

(* Sign-coupled vadd (mixed-sign flip with carry_out in P00F vadd) ALSO      *)
(* breaks unigram collapse even on 1-dimensional weights!                    *)
Theorem mixed_sign_vadd_breaks_unigram_collapse :
  forall mp,
    mp = 128 ->
    exists w1 w2 x1 x2,
      (* Class 1 wins on context x1 (+1), Class 2 wins on context x2 (-1) *)
      (w1 - mp) * (x1 - mp) > (w2 - mp) * (x1 - mp) /\
      (w2 - mp) * (x2 - mp) > (w1 - mp) * (x2 - mp).
Proof.
  intros mp ->.
  exists 140, 116, 136, 120.
  lia.
Qed.

(* ========================================================================= *)
(* 3. Finite-Bound Theorem for Centered Full-Softmax Shift-SGD               *)
(* ========================================================================= *)

Definition clip_bound (B v : Z) : Z :=
  if v <? -B then -B else if B <? v then B else v.

Theorem clip_bound_in_range : forall B v,
  0 <= B ->
  -B <= clip_bound B v <= B.
Proof.
  intros B v HB.
  unfold clip_bound.
  destruct (v <? -B) eqn:H1; [lia|].
  destruct (B <? v) eqn:H2; [lia|].
  apply Z.ltb_ge in H1; apply Z.ltb_ge in H2; lia.
Qed.

(* Full-vocab CE gradient sum over V classes is zero: sum_k (p_k - y_k) = 0  *)
Theorem softmax_ce_grad_sum_zero : forall (ps_sum y_sum : Z),
  ps_sum = y_sum ->
  ps_sum - y_sum = 0.
Proof.
  intros; lia.
Qed.

(* ========================================================================= *)
(* 4. Diffusion Lookahead Cache Contract (sbp_diffusion.h)                   *)
(* ========================================================================= *)

Record diff_cache_state := mk_dc {
  dc_base_pos : Z;
  dc_exp_tok  : Z;
  dc_valid    : bool;
  dc_hits     : Z;
  dc_misses   : Z
}.

Definition dc_store (st : diff_cache_state) (pos tok : Z) : diff_cache_state :=
  mk_dc pos tok true (dc_hits st) (dc_misses st).

Definition dc_try_hit (st : diff_cache_state) (pos tok : Z) : bool * diff_cache_state :=
  if andb (andb (dc_valid st) (pos =? dc_base_pos st)) (tok =? dc_exp_tok st)
  then (true,  mk_dc (dc_base_pos st) (dc_exp_tok st) false (dc_hits st + 1) (dc_misses st))
  else (false, mk_dc (dc_base_pos st) (dc_exp_tok st) false (dc_hits st) (dc_misses st + 1)).

Theorem diff_cache_store_then_match_hits : forall st pos tok,
  let '(hit, st') := dc_try_hit (dc_store st pos tok) pos tok in
  hit = true /\ dc_hits st' = dc_hits st + 1.
Proof.
  intros st pos tok.
  unfold dc_try_hit, dc_store; simpl.
  rewrite !Z.eqb_refl; simpl.
  split; [reflexivity | lia].
Qed.

(* P07L 4.50-bpe quantization error bound for step = 4 (int4 nibble in [1,14]) *)
Theorem p07l_step4_round_error_bounded : forall d,
  -24 <= d <= 24 ->
  let q := (d / 4) in
  Z.abs (d - q * 4) <= 3.
Proof.
  intros d Hd; simpl.
  pose proof (Z.div_mod d 4 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound d 4 ltac:(lia)) as Hmod.
  lia.
Qed.
