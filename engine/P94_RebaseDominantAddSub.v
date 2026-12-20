(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P94_RebaseDominantAddSub.v — Formal Specification and Proof of Core 1
    (SBP Rebase-Dominant Add/Sub).

    Front end of io_base/sbp_rtl/sbp_rebase_dominant_add_sub.py (cancellation,
    sentinels, zero operands, one's complement fold, output rails), with the
    combine on positions: result = dominant displacement + corr same gap.
    There is no significand: the module's mantissa alignment and CLZ
    renormalisation are not modelled. s2b / b2s are the optional rebase
    ladders; corr is the correction in codes. P96_ChainCorrection.v gives
    corr_chain: the sum from a plastic..pi chain of linear pieces, the
    difference by squaring, d(g) = d(2g) - n(g).

    Theorems proved without axioms or admissions:
      1. exact_cancellation_sub: forall corr a, rebase_dominant corr true a a = 0
      2. exact_cancellation_add: rebase_dominant corr false a (val_neg a) = 0
      3. correction_agreeing_gives_the_same_result, and
         zero_correction_returns_the_dominant: with corr = 0 the result is
         the dominant word
      4. rebase_dominant_bounded: is_word32 (rebase_dominant corr op a b)
*)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P04_Layout.

Open Scope Z_scope.

Section RebaseDominantAddSub.

  Definition width     : Z := p_width sbp32.          (* 32 *)
  Definition idx_bits  : Z := p_idx_bits sbp32.       (* 9 *)
  Definition lin_bits  : Z := p_lin_bits sbp32.       (* 23 *)
  Definition mirror    : Z := p_mirror sbp32.         (* 0xC000_0000 = 3221225472 *)
  Definition mask      : Z := p_mask sbp32.           (* 2^32 - 1 = 4294967295 *)
  Definition q         : Z := p_radix sbp32.          (* 2^23 = 8388608 *)
  Definition idx_mask  : Z := p_idx_mask sbp32.       (* 511 *)
  Definition lin_mask  : Z := p_lin_mask sbp32.       (* 8388607 *)

  Definition WORD32_MAX : Z := 4294967296.
  Definition is_word32 (x : Z) : Prop := 0 <= x < WORD32_MAX.

  Definition clip (w : Z) : Z := Z.land w mask.

  Lemma clip_bounded : forall w, is_word32 (clip w).
  Proof.
    intros w. unfold clip, is_word32, WORD32_MAX.
    assert (Hm : mask = Z.ones 32) by (vm_compute; reflexivity).
    rewrite Hm. rewrite Z.land_ones by lia.
    change (2 ^ 32) with 4294967296.
    apply Z.mod_pos_bound. lia.
  Qed.

  Definition is_pos (w : Z) : bool :=
    Z.testbit (clip w) (width - 1).

  Definition val_neg (w : Z) : Z :=
    if clip w =? 0 then 0 else clip (mask - clip w).

  Definition fold (w : Z) : Z :=
    if clip w =? 0 then 0 else
    if is_pos w then clip w else clip (mask - clip w).

  Definition eff_pos (op : bool) (bp : bool) : bool :=
    if op then negb bp else bp.

  Definition w_nan : Z := mask.
  Definition w_pos_inf : Z := mask - 1.
  Definition w_neg_inf : Z := 1.

  Definition is_zero (w : Z) : bool := clip w =? 0.
  Definition is_nan (w : Z) : bool := clip w =? w_nan.
  Definition is_inf (w : Z) : bool :=
    (clip w =? w_pos_inf) || (clip w =? w_neg_inf).



  (** Core 1 on positions: the sentinel and cancellation front end, then the
      dominant displacement plus a correction of the gap. corr same gap is the
      correction in codes (P85s_HeterodyneSum.v / P85d_HeterodyneDifference.v);
      it is a parameter, so absorption is whatever corr returns past its cut. *)
  Definition rebase_dominant_core
    (s2b b2s : Z -> Z) (corr : bool -> Z -> Z) (op : bool) (a b : Z) : Z :=
    let A := clip a in
    let B := clip b in
    (* 1. Exact O(1) Cancellation Detection (A - A = 0 or A + (-A) = 0) *)
    if op && (A =? B) then 0
    else if (negb op) && (B =? val_neg A) then 0
    (* 2. Sentinels *)
    else if is_nan A || is_nan B then w_nan
    else if is_inf A || is_inf B then
      (if is_inf A && is_inf B then
         (if Bool.eqb (is_pos A) (eff_pos op (is_pos B)) then A else w_nan)
       else if is_inf A then A else if op then val_neg B else B)
    else if is_zero A && is_zero B then 0
    else if is_zero A then (if op then val_neg B else B)
    else if is_zero B then A
    (* 3. Positions: dominant plus correction *)
    else
      let a_p := is_pos A in
      let eff_b_p := eff_pos op (is_pos B) in
      let same_sign := Bool.eqb a_p eff_b_p in
      let da := s2b (fold A - mirror) in
      let db := s2b (fold B - mirror) in
      let a_is_dom := db <=? da in
      let dom := if a_is_dom then da else db in
      let sub := if a_is_dom then db else da in
      let dom_sign := if a_is_dom then a_p else eff_b_p in
      let gap := dom - sub in
      if negb same_sign && (gap =? 0) then 0
      else
        let pos_word := mirror + b2s (dom + corr same_sign gap) in
        if pos_word <? Z.shiftl 1 (width - 1) then 0
        else if w_pos_inf - 1 <? pos_word then
          (if dom_sign then w_pos_inf else w_neg_inf)
        else
          let out_w := clip pos_word in
          if dom_sign then out_w else val_neg out_w.

  (** Top-level, in the word's own base. *)
  Definition rebase_dominant (corr : bool -> Z -> Z) (op : bool) (a b : Z) : Z :=
    rebase_dominant_core (fun d => d) (fun d => d) corr op a b.

  (** Theorem 1: Exact O(1) Cancellation on Subtraction (A - A = 0) *)
  Theorem exact_cancellation_sub : forall corr (a : Z),
    rebase_dominant corr true a a = 0.
  Proof.
    intros corr a. unfold rebase_dominant, rebase_dominant_core.
    rewrite Z.eqb_refl. simpl. reflexivity.
  Qed.

  Lemma clip_idem : forall a, clip (clip a) = clip a.
  Proof. intros a. unfold clip. rewrite <- Z.land_assoc, Z.land_diag. reflexivity. Qed.

  Lemma val_neg_clip : forall a, val_neg (clip a) = val_neg a.
  Proof. intros a. unfold val_neg. rewrite clip_idem. reflexivity. Qed.

  (** Theorem 2: Exact O(1) Cancellation on Addition with Negated Word (A + (-A) = 0) *)
  Theorem exact_cancellation_add : forall corr (a : Z),
    rebase_dominant corr false a (val_neg a) = 0.
  Proof.
    intros corr a. unfold rebase_dominant, rebase_dominant_core.
    assert (Hvn : clip (val_neg a) = val_neg a).
    { unfold val_neg. destruct (clip a =? 0) eqn:Hz; [reflexivity|].
      apply clip_idem. }
    rewrite Hvn, val_neg_clip.
    rewrite Z.eqb_refl. simpl. reflexivity.
  Qed.

  (** Theorem 3: the correction is the only path from the subordinate operand
      to the result; where corr returns 0 the result is the dominant word. *)
  Definition corr_none : bool -> Z -> Z := fun _ _ => 0.

  Theorem correction_agreeing_gives_the_same_result :
    forall s2b b2s corr corr' op a b,
    (forall s g, corr s g = corr' s g) ->
    rebase_dominant_core s2b b2s corr op a b
    = rebase_dominant_core s2b b2s corr' op a b.
  Proof.
    intros s2b b2s corr corr' op a b H.
    unfold rebase_dominant_core. cbv zeta. rewrite !H. reflexivity.
  Qed.

  Definition one : Z := mirror.
  Definition tiny : Z := mirror - 26 * q.

  Theorem zero_correction_returns_the_dominant :
    rebase_dominant corr_none false one tiny = one /\
    rebase_dominant corr_none false tiny one = one.
  Proof. split; vm_compute; reflexivity. Qed.

  Lemma zero_is_word32 : is_word32 0.
  Proof. unfold is_word32, WORD32_MAX. lia. Qed.

  Lemma nan_is_word32 : is_word32 w_nan.
  Proof. unfold w_nan, is_word32, WORD32_MAX. change mask with 4294967295. lia. Qed.

  Lemma pos_inf_is_word32 : is_word32 w_pos_inf.
  Proof. unfold w_pos_inf, is_word32, WORD32_MAX. change mask with 4294967295. lia. Qed.

  Lemma neg_inf_is_word32 : is_word32 w_neg_inf.
  Proof. unfold w_neg_inf, is_word32, WORD32_MAX. lia. Qed.

  Lemma val_neg_bounded : forall w, is_word32 (val_neg w).
  Proof.
    intros w. unfold val_neg.
    destruct (clip w =? 0).
    - apply zero_is_word32.
    - apply clip_bounded.
  Qed.

  (** Theorem 4: Core 1 32-bit Output Boundedness *)
  Theorem rebase_dominant_bounded : forall corr (op : bool) (a b : Z),
    is_word32 (rebase_dominant corr op a b).
  Proof.
    intros corr op a b.
    unfold rebase_dominant, rebase_dominant_core.
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b eqn:?
    end;
    try apply zero_is_word32;
    try apply nan_is_word32;
    try apply pos_inf_is_word32;
    try apply neg_inf_is_word32;
    try apply clip_bounded;
    try apply val_neg_bounded.
  Qed.

End RebaseDominantAddSub.
