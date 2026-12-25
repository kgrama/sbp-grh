(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_MirrorAdder.v — Unsigned SBP Word and Carry-Free Mirror Half/Full
      Adders at Arbitrary Bitwidth W (4 <= W).

    Pure SBP structure:
      - `SbpWord W` is an unsigned W-bit code in `[0, 2^W)` (no sign bit,
        no signed-integer bridge, no carry bits).
      - Sentinels (`0`, `1`, `full - 2`, `full - 1`) are separated out from the
        finite number line (`2 .. H - 1` negative, `H .. full - 3` positive)
        via `sw_classify` and `sw_sign : SbpWord W -> option SbpSign`.
      - Same-sign testing uses **XNOR** (`sw_same_sign_xnor`), matching the
        MSB XNOR mirror test (`negb (xorb sa sb)`).
      - **Zero carry bits**: every half adder takes 2 `SbpWord W`s and returns
        1 `SbpWord W`; every full adder takes 3 `SbpWord W`s and returns 1
        `SbpWord W`, clamped monotonically inside its mirror window.
      - Subtraction at EITHER mirror uses that mirror's carry-free bitwise NOT:
          - `AxMult`: anchor `one = 3*Q`, window `[H, full - 3]`, `sw_not_mult`.
            Half add: `a + b - one`.
            Full add: `a + b + c - 2 * one`.
            Half sub: `a + not_mult b - one + 1 = a - b + one`.
            Full sub: `a + not_mult b + not_mult c - 2 * one + 2`.
          - `AxSign`: anchor `H = 2*Q`, window `[0, full - 1]`, `sw_not_sign`.
            Half add: `a + b - H`.
            Full add: `a + b + c - 2 * H`.
            Half sub: `a + not_sign b - H + 1 = a - b + H`.
            Full sub: `a + not_sign b + not_sign c - 2 * H + 2`.

    Real-value soundness for any `I:L` split (`W = I + L`, `2 <= I`, `2 <= L`)
    lives in Section 7 (`ValueBridge`).

    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Reals Lra Bool Eqdep_dec.
From SBP Require Import P00_NumberLine P00A_WordStructure
                        P00E_NumberLineOps N01_SignMirrorLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. STRUCTURAL TYPES: SENTINELS, SIGN, CLASS & XNOR                        *)
(** ========================================================================= *)

Inductive SbpSentinel : Type :=
  | SenZero
  | SenNegInf
  | SenPosInf
  | SenNaN.

Inductive SbpSign : Type :=
  | SignNeg
  | SignPos.

Definition flip_sign (s : SbpSign) : SbpSign :=
  match s with
  | SignNeg => SignPos
  | SignPos => SignNeg
  end.

Inductive SbpClass : Type :=
  | ClsSentinel : SbpSentinel -> SbpClass
  | ClsFinite   : SbpSign -> SbpClass.

(** XNOR gate for structural sign comparison (1 iff same side of mirror). *)
Definition bit_xnor (x y : bool) : bool := negb (xorb x y).

Lemma bit_xnor_true_iff : forall x y : bool,
  bit_xnor x y = true <-> x = y.
Proof. intros [] []; unfold bit_xnor; simpl; split; intro; try reflexivity; discriminate. Qed.

Lemma bit_xnor_comm : forall x y : bool,
  bit_xnor x y = bit_xnor y x.
Proof. intros [] []; reflexivity. Qed.

(** Bitwidth geometry (depends ONLY on W). *)
Definition w_quarter (W : Z) : Z := 2 ^ (W - 2).
Definition w_msb     (W : Z) : Z := 2 ^ (W - 1).
Definition w_full    (W : Z) : Z := 2 ^ W.
Definition w_one     (W : Z) : Z := 3 * w_quarter W.
Definition w_neg_one (W : Z) : Z := w_quarter W - 1.

Lemma w_geom : forall W,
  4 <= W ->
  4 <= w_quarter W /\
  w_msb W = 2 * w_quarter W /\
  w_full W = 2 * w_msb W /\
  w_full W = 4 * w_quarter W /\
  2 * w_one W = 3 * w_msb W /\
  w_neg_one W = w_full W - 1 - w_one W /\
  8 <= w_msb W /\
  w_msb W <= w_one W <= w_full W - 3 /\
  2 <= w_neg_one W <= w_msb W - 1.
Proof.
  intros W HW.
  assert (HQ : 4 <= w_quarter W).
  { unfold w_quarter. change 4 with (2 ^ 2). apply Z.pow_le_mono_r; lia. }
  assert (HH : w_msb W = 2 * w_quarter W).
  { unfold w_msb, w_quarter. replace (W - 1) with (Z.succ (W - 2)) by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  assert (HF : w_full W = 2 * w_msb W).
  { unfold w_full, w_msb. replace W with (Z.succ (W - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  unfold w_one, w_neg_one.
  repeat split; lia.
Qed.

(** ========================================================================= *)
(** 2. THE UNSIGNED SBP WORD AT ARBITRARY BITWIDTH W (4 <= W)                 *)
(** ========================================================================= *)

Section SbpWordW.

Variable W : Z.
Hypothesis HW : 4 <= W.

Let Q    := w_quarter W.
Let H    := w_msb W.
Let full := w_full W.
Let top  := full - 3.
Let one  := w_one W.
Let neg1 := w_neg_one W.

Record SbpWord : Type := mk_sbp_word {
  sw_code  : Z;
  sw_bound : (0 <=? sw_code) && (sw_code <? full) = true
}.

Lemma sw_range : forall w : SbpWord, 0 <= sw_code w < full.
Proof.
  intros w. pose proof (sw_bound w) as Hb.
  apply andb_true_iff in Hb as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
  lia.
Qed.

Theorem sw_eq : forall a b : SbpWord, sw_code a = sw_code b -> a = b.
Proof.
  intros [ca ba] [cb bb] Heq. simpl in Heq. subst cb.
  f_equal. apply UIP_dec. exact bool_dec.
Qed.

Lemma bound_proof : forall c,
  0 <= c < full -> (0 <=? c) && (c <? full) = true.
Proof.
  intros c [Hlo Hhi].
  apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; assumption.
Qed.

Definition sw_mk (c : Z) (Hc : 0 <= c < full) : SbpWord :=
  mk_sbp_word c (bound_proof c Hc).

Lemma sw_full_pos : 0 < full.
Proof. unfold full. pose proof (w_geom W HW). lia. Qed.

Definition sw_mod (c : Z) : SbpWord :=
  sw_mk (c mod full) (Z.mod_pos_bound c full sw_full_pos).

Lemma sw_mod_code : forall c, sw_code (sw_mod c) = c mod full.
Proof. reflexivity. Qed.

(** Sentinel / finite-line separation. Structural sign exists ONLY on the
    finite number line, never on any of the four sentinels. *)
Definition sw_classify (w : SbpWord) : SbpClass :=
  let c := sw_code w in
  if c =? c_zero then ClsSentinel SenZero
  else if c =? c_neg_inf then ClsSentinel SenNegInf
  else if c =? c_pos_inf H then ClsSentinel SenPosInf
  else if c =? c_nan H then ClsSentinel SenNaN
  else if c <? H then ClsFinite SignNeg
  else ClsFinite SignPos.

Definition sw_sign (w : SbpWord) : option SbpSign :=
  match sw_classify w with
  | ClsFinite s   => Some s
  | ClsSentinel _ => None
  end.

Definition sw_is_sentinel_b (w : SbpWord) : bool :=
  match sw_classify w with
  | ClsSentinel _ => true
  | ClsFinite _   => false
  end.

Definition sw_is_finite_b (w : SbpWord) : bool :=
  match sw_classify w with
  | ClsFinite _   => true
  | ClsSentinel _ => false
  end.

Definition sw_is_pos_half (w : SbpWord) : bool := H <=? sw_code w.

(** XNOR sign test: true iff both words sit on the same side of the mirror. *)
Definition sw_same_sign_xnor (a b : SbpWord) : bool :=
  bit_xnor (sw_is_pos_half a) (sw_is_pos_half b).

Theorem sw_same_sign_xnor_comm : forall a b : SbpWord,
  sw_same_sign_xnor a b = sw_same_sign_xnor b a.
Proof. intros a b. apply bit_xnor_comm. Qed.

Theorem sw_same_sign_xnor_refl : forall a : SbpWord,
  sw_same_sign_xnor a a = true.
Proof. intros a. unfold sw_same_sign_xnor. apply bit_xnor_true_iff. reflexivity. Qed.

Definition sw_is_finite_neg (w : SbpWord) : Prop := is_finite_neg H (sw_code w).
Definition sw_is_finite_pos (w : SbpWord) : Prop := is_finite_pos H (sw_code w).
Definition sw_is_finite (w : SbpWord) : Prop := sw_is_finite_neg w \/ sw_is_finite_pos w.
Definition sw_is_sentinel (w : SbpWord) : Prop := is_sentinel H (sw_code w).

Theorem sw_classify_finite_neg_iff : forall w : SbpWord,
  sw_classify w = ClsFinite SignNeg <-> sw_is_finite_neg w.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  unfold sw_classify, sw_is_finite_neg, is_finite_neg,
    c_zero, c_neg_inf, c_pos_inf, c_nan, P00_NumberLine.full in *.
  destruct (Z.eqb_spec (sw_code w) 0); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) 1); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 2)); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 1)); [split; [discriminate | lia] |].
  destruct (Z.ltb_spec (sw_code w) H); [split; [intros _; lia | reflexivity] |].
  split; [discriminate | lia].
Qed.

Theorem sw_classify_finite_pos_iff : forall w : SbpWord,
  sw_classify w = ClsFinite SignPos <-> sw_is_finite_pos w.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  unfold sw_classify, sw_is_finite_pos, is_finite_pos,
    c_zero, c_neg_inf, c_pos_inf, c_nan, P00_NumberLine.full in *.
  destruct (Z.eqb_spec (sw_code w) 0); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) 1); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 2)); [split; [discriminate | lia] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 1)); [split; [discriminate | lia] |].
  destruct (Z.ltb_spec (sw_code w) H); [split; [discriminate | lia] |].
  split; [intros _; lia | reflexivity].
Qed.

Theorem sw_sign_none_iff_sentinel : forall w : SbpWord,
  sw_sign w = None <-> sw_is_sentinel w.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  unfold sw_sign, sw_classify, sw_is_sentinel, is_sentinel,
    c_zero, c_neg_inf, c_pos_inf, c_nan, P00_NumberLine.full in *.
  destruct (Z.eqb_spec (sw_code w) 0); [split; [intros _; left; lia | reflexivity] |].
  destruct (Z.eqb_spec (sw_code w) 1); [split; [intros _; right; left; lia | reflexivity] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 2)); [split; [intros _; right; right; left; lia | reflexivity] |].
  destruct (Z.eqb_spec (sw_code w) (2 * H - 1)); [split; [intros _; right; right; right; lia | reflexivity] |].
  destruct (Z.ltb_spec (sw_code w) H); split;
    try discriminate; intros [|[|[|]]]; lia.
Qed.

(** On finite words, the XNOR test agrees exactly with `sw_sign`. *)
Theorem sw_same_sign_xnor_iff : forall (a b : SbpWord) (sa sb : SbpSign),
  sw_sign a = Some sa -> sw_sign b = Some sb ->
  (sw_same_sign_xnor a b = true <-> sa = sb).
Proof.
  intros a b sa sb Ha Hb.
  assert (Hca : sw_classify a = ClsFinite sa)
    by (unfold sw_sign in Ha; destruct (sw_classify a); congruence).
  assert (Hcb : sw_classify b = ClsFinite sb)
    by (unfold sw_sign in Hb; destruct (sw_classify b); congruence).
  unfold sw_same_sign_xnor. rewrite bit_xnor_true_iff.
  unfold sw_is_pos_half.
  destruct sa, sb.
  - apply sw_classify_finite_neg_iff in Hca, Hcb.
    unfold sw_is_finite_neg, is_finite_neg in Hca, Hcb.
    destruct (Z.leb_spec H (sw_code a)); destruct (Z.leb_spec H (sw_code b));
      split; congruence || lia.
  - apply sw_classify_finite_neg_iff in Hca. apply sw_classify_finite_pos_iff in Hcb.
    unfold sw_is_finite_neg, is_finite_neg in Hca.
    unfold sw_is_finite_pos, is_finite_pos in Hcb.
    destruct (Z.leb_spec H (sw_code a)); destruct (Z.leb_spec H (sw_code b));
      split; congruence || lia.
  - apply sw_classify_finite_pos_iff in Hca. apply sw_classify_finite_neg_iff in Hcb.
    unfold sw_is_finite_pos, is_finite_pos in Hca.
    unfold sw_is_finite_neg, is_finite_neg in Hcb.
    destruct (Z.leb_spec H (sw_code a)); destruct (Z.leb_spec H (sw_code b));
      split; congruence || lia.
  - apply sw_classify_finite_pos_iff in Hca, Hcb.
    unfold sw_is_finite_pos, is_finite_pos in Hca, Hcb.
    destruct (Z.leb_spec H (sw_code a)); destruct (Z.leb_spec H (sw_code b));
      split; congruence || lia.
Qed.

(** Named SBP words at bitwidth W. *)
Definition sw_zero : SbpWord :=
  sw_mk c_zero (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold c_zero; lia)).

Definition sw_neg_inf : SbpWord :=
  sw_mk c_neg_inf (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold c_neg_inf; lia)).

Definition sw_pos_inf : SbpWord :=
  sw_mk (c_pos_inf H)
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold c_pos_inf, P00_NumberLine.full; lia)).

Definition sw_nan : SbpWord :=
  sw_mk (c_nan H)
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold c_nan, P00_NumberLine.full; lia)).

Definition sw_msb : SbpWord :=
  sw_mk H (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia)).

Definition sw_smallest_neg : SbpWord :=
  sw_mk (H - 1) (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia)).

Definition sw_largest_pos : SbpWord :=
  sw_mk top (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

Definition sw_one : SbpWord :=
  sw_mk one (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full one in Hg; lia)).

Definition sw_neg_one : SbpWord :=
  sw_mk neg1 (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full neg1 in Hg; lia)).

Lemma sw_zero_code : sw_code sw_zero = 0. Proof. reflexivity. Qed.
Lemma sw_msb_code : sw_code sw_msb = H. Proof. reflexivity. Qed.
Lemma sw_one_code : sw_code sw_one = one. Proof. reflexivity. Qed.
Lemma sw_neg_one_code : sw_code sw_neg_one = neg1. Proof. reflexivity. Qed.
Lemma sw_smallest_neg_code : sw_code sw_smallest_neg = H - 1. Proof. reflexivity. Qed.
Lemma sw_largest_pos_code : sw_code sw_largest_pos = top. Proof. reflexivity. Qed.

(** Arithmetic law of `not_mult W` on each half, depending ONLY on W. *)
Lemma not_mult_halves_W : forall c,
  (0 <= c < H ->
     not_mult W c = (H - 1) - c /\
     not_mult W c = (2 * neg1 + 1) - c /\
     0 <= not_mult W c < H) /\
  (H <= c < full ->
     not_mult W c = (3 * H - 1) - c /\
     not_mult W c = (2 * one - 1) - c /\
     H <= not_mult W c < full).
Proof.
  intros c. pose proof (w_geom W HW) as Hg; fold Q H full one neg1 in Hg.
  split; intros Hc.
  - assert (Hm : not_mult W c = (H - 1) - c)
      by (unfold not_mult; rewrite sbp_not_is_complement by (unfold H, w_msb in *; lia);
          unfold H, w_msb; lia).
    rewrite Hm. repeat split; lia.
  - assert (Hadd_xor : forall v, 0 <= v < 2 ^ (W - 1) ->
              2 ^ (W - 1) + v = Z.lxor (2 ^ (W - 1)) v).
    { intros v Hv. apply Z.add_nocarry_lxor.
      apply Z.bits_inj. intros k.
      destruct (Z.ltb_spec k 0); [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.eq_dec k (W - 1)) as [-> | Hne].
      - rewrite Z.pow2_bits_true by lia.
        destruct (Z.eq_dec v 0) as [-> | Hvnz].
        + rewrite Z.testbit_0_l. reflexivity.
        + rewrite (Z.bits_above_log2 v (W - 1)); [reflexivity | lia |].
          apply Z.log2_lt_pow2; lia.
      - rewrite Z.pow2_bits_false by lia. reflexivity. }
    set (u := c - H).
    assert (Hu : 0 <= u < 2 ^ (W - 1)) by (unfold u, H, w_msb in *; lia).
    assert (Hc_xor : c = Z.lxor (2 ^ (W - 1)) u).
    { replace c with (2 ^ (W - 1) + u) by (unfold u, H, w_msb; lia).
      exact (Hadd_xor u Hu). }
    assert (Hm_u : sbp_not (W - 1) u = (2 ^ (W - 1) - 1) - u)
      by (apply sbp_not_is_complement; lia).
    assert (Hm : not_mult W c = 2 ^ (W - 1) + ((2 ^ (W - 1) - 1) - u)).
    { unfold not_mult, sbp_not in *. rewrite Hc_xor.
      replace (Z.lxor (Z.ones (W - 1)) (Z.lxor (2 ^ (W - 1)) u))
        with (Z.lxor (2 ^ (W - 1)) (Z.lxor (Z.ones (W - 1)) u))
        by (rewrite <- !Z.lxor_assoc, (Z.lxor_comm (Z.ones (W - 1)) (2 ^ (W - 1))); reflexivity).
      rewrite Hm_u. symmetry. apply Hadd_xor. unfold u, H, w_msb in *; lia. }
    unfold u in Hm.
    assert (HH_def : 2 ^ (W - 1) = H) by reflexivity.
    rewrite HH_def in Hm.
    rewrite Hm. repeat split; lia.
Qed.

(** Klein four-group bitwise NOT inversions lifted to `SbpWord W`. *)
Lemma sw_not_sign_range : forall w : SbpWord, 0 <= not_sign W (sw_code w) < full.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  unfold not_sign. rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
  unfold full, w_full in *. lia.
Qed.

Lemma sw_not_mult_range : forall w : SbpWord, 0 <= not_mult W (sw_code w) < full.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  destruct (not_mult_halves_W (sw_code w)) as [Hneg Hpos].
  destruct (Z.ltb_spec (sw_code w) H).
  - destruct (Hneg ltac:(lia)) as [_ [_ Hr]]. lia.
  - destruct (Hpos ltac:(lia)) as [_ [_ Hr]]. lia.
Qed.

Definition sw_not_sign (w : SbpWord) : SbpWord :=
  sw_mk (not_sign W (sw_code w)) (sw_not_sign_range w).

Definition sw_not_mult (w : SbpWord) : SbpWord :=
  sw_mk (not_mult W (sw_code w)) (sw_not_mult_range w).

Definition sw_not_msb (w : SbpWord) : SbpWord :=
  sw_not_sign (sw_not_mult w).

Definition sw_axis_not (ax : MirrorAxis) (w : SbpWord) : SbpWord :=
  match ax with
  | AxSign => sw_not_sign w
  | AxMult => sw_not_mult w
  end.

Lemma sw_not_sign_code : forall w, sw_code (sw_not_sign w) = not_sign W (sw_code w).
Proof. reflexivity. Qed.

Lemma sw_not_mult_code : forall w, sw_code (sw_not_mult w) = not_mult W (sw_code w).
Proof. reflexivity. Qed.

Lemma sw_axis_not_code : forall ax w,
  sw_code (sw_axis_not ax w) = axis_not W ax (sw_code w).
Proof. intros [] w; reflexivity. Qed.

Theorem sw_klein_four_group : forall w : SbpWord,
  sw_not_sign (sw_not_sign w) = w /\
  sw_not_mult (sw_not_mult w) = w /\
  sw_not_msb (sw_not_msb w) = w /\
  sw_not_sign (sw_not_mult w) = sw_not_mult (sw_not_sign w).
Proof.
  intros w.
  destruct (sbp_not_klein_four_group W (sw_code w) ltac:(lia)) as [H1 [H2 [H3 [H4 H5]]]].
  repeat split; apply sw_eq.
  - rewrite !sw_not_sign_code. exact H1.
  - rewrite !sw_not_mult_code. exact H2.
  - assert (Hnm : forall x, sw_code (sw_not_msb x) = not_msb W (sw_code x)).
    { intros x. unfold sw_not_msb. rewrite sw_not_sign_code, sw_not_mult_code.
      exact (proj1 (proj2 (proj2 (proj2 (sbp_not_klein_four_group W (sw_code x) ltac:(lia)))))). }
    rewrite !Hnm. exact H3.
  - rewrite sw_not_sign_code, sw_not_mult_code, sw_not_mult_code, sw_not_sign_code, H4, H5.
    reflexivity.
Qed.

Theorem sw_not_sign_flips_finite_sign : forall (w : SbpWord) (s : SbpSign),
  sw_sign w = Some s ->
  sw_sign (sw_not_sign w) = Some (flip_sign s).
Proof.
  intros w s Hs.
  pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  assert (Hcls : sw_classify w = ClsFinite s)
    by (unfold sw_sign in Hs; destruct (sw_classify w); congruence).
  unfold sw_sign.
  destruct s; simpl.
  - apply sw_classify_finite_neg_iff in Hcls.
    assert (Hp : sw_is_finite_pos (sw_not_sign w)).
    { unfold sw_is_finite_pos, is_finite_pos, P00_NumberLine.full.
      rewrite sw_not_sign_code. unfold not_sign.
      rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
      unfold sw_is_finite_neg, is_finite_neg in Hcls. unfold full, w_full in *. lia. }
    apply sw_classify_finite_pos_iff in Hp. rewrite Hp. reflexivity.
  - apply sw_classify_finite_pos_iff in Hcls.
    assert (Hn : sw_is_finite_neg (sw_not_sign w)).
    { unfold sw_is_finite_neg, is_finite_neg.
      rewrite sw_not_sign_code. unfold not_sign.
      rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
      unfold sw_is_finite_pos, is_finite_pos, P00_NumberLine.full in Hcls.
      unfold full, w_full in *. lia. }
    apply sw_classify_finite_neg_iff in Hn. rewrite Hn. reflexivity.
Qed.

Definition sw_mag (w : SbpWord) : SbpWord :=
  if sw_is_pos_half w then w else sw_not_sign w.

Definition sw_apply_sign (same : bool) (w : SbpWord) : SbpWord :=
  if same then w else sw_not_sign w.

Lemma sw_mag_pos_half : forall w : SbpWord, H <= sw_code (sw_mag w) < full.
Proof.
  intros w. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range w).
  unfold sw_mag, sw_is_pos_half.
  destruct (Z.leb_spec H (sw_code w)); [lia |].
  rewrite sw_not_sign_code. unfold not_sign.
  rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
  unfold full, w_full in *. lia.
Qed.

(** ========================================================================= *)
(** 3. CARRY-FREE WINDOW CLAMPING (NO CARRY BITS)                             *)
(** ========================================================================= *)

Definition clamp_window (lo hi raw : Z)
  (Hlo : 0 <= lo) (Hhi : hi < full) (Hlh : lo <= hi) : SbpWord :=
  match Z_lt_dec raw lo with
  | left _  => sw_mk lo ltac:(lia)
  | right _ =>
      match Z_lt_dec hi raw with
      | left _  => sw_mk hi ltac:(lia)
      | right _ => sw_mk raw ltac:(lia)
      end
  end.

Theorem clamp_window_in_range : forall lo hi raw Hlo Hhi Hlh,
  lo <= sw_code (clamp_window lo hi raw Hlo Hhi Hlh) <= hi.
Proof.
  intros lo hi raw Hlo Hhi Hlh. unfold clamp_window.
  destruct (Z_lt_dec raw lo); [cbn; lia |].
  destruct (Z_lt_dec hi raw); cbn; lia.
Qed.

Theorem clamp_window_exact : forall lo hi raw Hlo Hhi Hlh,
  lo <= raw <= hi ->
  sw_code (clamp_window lo hi raw Hlo Hhi Hlh) = raw.
Proof.
  intros lo hi raw Hlo Hhi Hlh Hrng. unfold clamp_window.
  destruct (Z_lt_dec raw lo); [lia |].
  destruct (Z_lt_dec hi raw); [lia |].
  reflexivity.
Qed.

(** Raw 2-word (half) and 3-word (full) mirror sums — ZERO carry bits. *)
Definition raw_half (M : Z) (a b : SbpWord) : Z :=
  sw_code a + sw_code b - M.

Definition raw_full (M : Z) (a b c : SbpWord) : Z :=
  sw_code a + sw_code b + sw_code c - 2 * M.

Lemma raw_half_comm : forall M a b, raw_half M a b = raw_half M b a.
Proof. intros. unfold raw_half. ring. Qed.

Lemma raw_full_id_c : forall M a b c, sw_code c = M -> raw_full M a b c = raw_half M a b.
Proof. intros M a b c Hc. unfold raw_full, raw_half. lia. Qed.

(** ========================================================================= *)
(** 4. MULTIPLICATIVE-MIRROR HALF & FULL ADDERS (XNOR SIGN, NO CARRY BITS)    *)
(** ========================================================================= *)

Definition clamp_pos (raw : Z) : SbpWord :=
  clamp_window H top raw
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; unfold top; lia)).

(** Positive-half adders / subtractors (SbpWord -> SbpWord, zero carry bits). *)
Definition mult_half_add_pos (a b : SbpWord) : SbpWord :=
  clamp_pos (raw_half one a b).

Definition mult_full_add_pos (a b c : SbpWord) : SbpWord :=
  clamp_pos (raw_full one a b c).

Definition mult_half_sub_pos (a b : SbpWord) : SbpWord :=
  clamp_pos (raw_half one a (sw_not_mult b) + 1).

Definition mult_full_sub_pos (a b c : SbpWord) : SbpWord :=
  clamp_pos (raw_full one a (sw_not_mult b) (sw_not_mult c) + 2).

Theorem mult_half_sub_raw_is_line_sub : forall a b : SbpWord,
  H <= sw_code b ->
  raw_half one a (sw_not_mult b) + 1 = line_sub one (sw_code a) (sw_code b).
Proof.
  intros a b Hb. pose proof (sw_range b).
  destruct (not_mult_halves_W (sw_code b)) as [_ Hpos].
  destruct (Hpos ltac:(lia)) as [_ [Em _]].
  unfold raw_half, line_sub. rewrite sw_not_mult_code, Em. ring.
Qed.

Theorem mult_full_add_pos_id_c : forall a b : SbpWord,
  mult_full_add_pos a b sw_one = mult_half_add_pos a b.
Proof.
  intros a b. unfold mult_full_add_pos, mult_half_add_pos.
  rewrite (raw_full_id_c one a b sw_one sw_one_code). reflexivity.
Qed.

Theorem mult_half_add_pos_exact : forall a b : SbpWord,
  H <= raw_half one a b <= top ->
  sw_code (mult_half_add_pos a b) = line_add one (sw_code a) (sw_code b).
Proof.
  intros a b Hrng. unfold mult_half_add_pos, clamp_pos.
  rewrite clamp_window_exact by exact Hrng.
  unfold raw_half, line_add, P00_NumberLine.omul_raw. ring.
Qed.

Theorem mult_half_sub_pos_exact : forall a b : SbpWord,
  H <= sw_code b ->
  H <= line_sub one (sw_code a) (sw_code b) <= top ->
  sw_code (mult_half_sub_pos a b) = line_sub one (sw_code a) (sw_code b).
Proof.
  intros a b Hb Hrng. unfold mult_half_sub_pos, clamp_pos.
  rewrite mult_half_sub_raw_is_line_sub by exact Hb.
  apply clamp_window_exact. exact Hrng.
Qed.

(** Full signed multiplicative-mirror half & full adders:
    sign is determined purely by **XNOR**, with **zero carry bits**. *)
Definition mult_half_add (a b : SbpWord) : SbpWord :=
  sw_apply_sign (sw_same_sign_xnor a b)
                (mult_half_add_pos (sw_mag a) (sw_mag b)).

Definition mult_full_add (a b c : SbpWord) : SbpWord :=
  let same_ab := sw_same_sign_xnor a b in
  let same_abc := bit_xnor same_ab (sw_is_pos_half c) in
  sw_apply_sign same_abc
                (mult_full_add_pos (sw_mag a) (sw_mag b) (sw_mag c)).

Definition mult_half_sub (a b : SbpWord) : SbpWord :=
  sw_apply_sign (sw_same_sign_xnor a b)
                (mult_half_sub_pos (sw_mag a) (sw_mag b)).

Definition mult_full_sub (a b c : SbpWord) : SbpWord :=
  let same_ab := sw_same_sign_xnor a b in
  let same_abc := bit_xnor same_ab (sw_is_pos_half c) in
  sw_apply_sign same_abc
                (mult_full_sub_pos (sw_mag a) (sw_mag b) (sw_mag c)).

Theorem mult_half_add_comm : forall a b : SbpWord,
  mult_half_add a b = mult_half_add b a.
Proof.
  intros a b. unfold mult_half_add.
  rewrite sw_same_sign_xnor_comm.
  unfold mult_half_add_pos.
  rewrite raw_half_comm. reflexivity.
Qed.

(** ========================================================================= *)
(** 5. SIGN-MIRROR HALF & FULL ADDERS (XNOR SIGN, NO CARRY BITS)              *)
(** ========================================================================= *)

Definition clamp_full (raw : Z) : SbpWord :=
  clamp_window 0 (full - 1) raw
    (ltac:(lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia))
    (ltac:(pose proof (w_geom W HW) as Hg; fold Q H full in Hg; lia)).

Definition sign_half_add (a b : SbpWord) : SbpWord :=
  clamp_full (raw_half H a b).

Definition sign_full_add (a b c : SbpWord) : SbpWord :=
  clamp_full (raw_full H a b c).

Definition sign_half_sub (a b : SbpWord) : SbpWord :=
  clamp_full (raw_half H a (sw_not_sign b) + 1).

Definition sign_full_sub (a b c : SbpWord) : SbpWord :=
  clamp_full (raw_full H a (sw_not_sign b) (sw_not_sign c) + 2).

Theorem sign_half_sub_raw_is_line_sub : forall a b : SbpWord,
  raw_half H a (sw_not_sign b) + 1 = line_sub H (sw_code a) (sw_code b).
Proof.
  intros a b. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range b).
  unfold raw_half, line_sub. rewrite sw_not_sign_code. unfold not_sign.
  rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
  unfold full, w_full in *. lia.
Qed.

Theorem sign_full_add_id_c : forall a b : SbpWord,
  sign_full_add a b sw_msb = sign_half_add a b.
Proof.
  intros a b. unfold sign_full_add, sign_half_add.
  rewrite (raw_full_id_c H a b sw_msb sw_msb_code). reflexivity.
Qed.

Theorem sign_half_add_comm : forall a b : SbpWord,
  sign_half_add a b = sign_half_add b a.
Proof.
  intros a b. unfold sign_half_add. rewrite raw_half_comm. reflexivity.
Qed.

Theorem sign_half_add_id_r : forall a : SbpWord,
  sign_half_add a sw_msb = a.
Proof.
  intros a. apply sw_eq. pose proof (sw_range a).
  unfold sign_half_add, clamp_full.
  rewrite clamp_window_exact.
  - unfold raw_half. rewrite sw_msb_code. ring.
  - unfold raw_half. rewrite sw_msb_code. lia.
Qed.

Theorem sign_half_sub_self : forall a : SbpWord,
  sign_half_sub a a = sw_msb.
Proof.
  intros a. apply sw_eq. pose proof (w_geom W HW) as Hg; fold Q H full in Hg.
  unfold sign_half_sub, clamp_full.
  rewrite sign_half_sub_raw_is_line_sub, line_sub_self.
  rewrite clamp_window_exact by lia.
  rewrite sw_msb_code. reflexivity.
Qed.

Theorem sign_mirror_cancel_half : forall a : SbpWord,
  sign_half_add a (sw_not_sign a) = sw_smallest_neg.
Proof.
  intros a. apply sw_eq. pose proof (w_geom W HW) as Hg; fold Q H full in Hg.
  pose proof (sw_range a).
  unfold sign_half_add, clamp_full.
  assert (Hr : raw_half H a (sw_not_sign a) = H - 1).
  { unfold raw_half. rewrite sw_not_sign_code. unfold not_sign.
    rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
    unfold full, w_full in *. lia. }
  rewrite Hr, clamp_window_exact by lia.
  rewrite sw_smallest_neg_code. reflexivity.
Qed.

(** XNOR-guarded mirror cancellation: opposite signs (`bit_xnor = false`)
    and complementary codes (`a + b = full - 1`) emit `sw_zero`. *)
Definition sign_cancel_zero (a b : SbpWord) : SbpWord :=
  if negb (sw_same_sign_xnor a b) && (sw_code a + sw_code b =? full - 1)
  then sw_zero
  else sign_half_add a b.

Theorem sign_cancel_zero_spec : forall a : SbpWord,
  sign_cancel_zero a (sw_not_sign a) = sw_zero.
Proof.
  intros a. pose proof (w_geom W HW) as Hg; fold Q H full in Hg. pose proof (sw_range a).
  unfold sign_cancel_zero.
  assert (Hopp : sw_same_sign_xnor a (sw_not_sign a) = false).
  { unfold sw_same_sign_xnor, sw_is_pos_half.
    rewrite sw_not_sign_code. unfold not_sign.
    rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
    destruct (Z.leb_spec H (sw_code a));
    destruct (Z.leb_spec H (2 ^ W - 1 - sw_code a));
    unfold full, w_full in *; try reflexivity; lia. }
  rewrite Hopp. cbn [negb andb].
  rewrite sw_not_sign_code. unfold not_sign.
  rewrite sbp_not_is_complement by (unfold full, w_full in *; lia).
  replace (sw_code a + (2 ^ W - 1 - sw_code a)) with (full - 1) by (unfold full, w_full; lia).
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** 6. UNIFIED DUAL-MIRROR INTERFACE (ZERO CARRY BITS)                        *)
(** ========================================================================= *)

Definition sbp_half_add (ax : MirrorAxis) (a b : SbpWord) : SbpWord :=
  match ax with
  | AxSign => sign_half_add a b
  | AxMult => mult_half_add a b
  end.

Definition sbp_full_add (ax : MirrorAxis) (a b c : SbpWord) : SbpWord :=
  match ax with
  | AxSign => sign_full_add a b c
  | AxMult => mult_full_add a b c
  end.

Definition sbp_half_sub (ax : MirrorAxis) (a b : SbpWord) : SbpWord :=
  match ax with
  | AxSign => sign_half_sub a b
  | AxMult => mult_half_sub a b
  end.

Definition sbp_full_sub (ax : MirrorAxis) (a b c : SbpWord) : SbpWord :=
  match ax with
  | AxSign => sign_full_sub a b c
  | AxMult => mult_full_sub a b c
  end.

End SbpWordW.

(** ========================================================================= *)
(** 7. REAL-VALUE BRIDGE FOR ANY I:L SPLIT OF W (W = I + L, 2 <= I, 2 <= L)   *)
(** ========================================================================= *)

Section ValueBridge.

Variables I L : Z.
Hypothesis HI : 2 <= I.
Hypothesis HL : 2 <= L.

Let W := I + L.
Lemma split_W_ge_4 : 4 <= W. Proof. unfold W; lia. Qed.

Lemma split_msb_eq : w_msb W = W.msb I L.
Proof. unfold w_msb, W. symmetry. apply W.msb_is_the_top_bit; lia. Qed.

Lemma split_one_eq : w_one W = W.one I L.
Proof.
  pose proof (W.half_split I HI) as Hhs.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (w_geom W split_W_ge_4)))))) as H2o.
  assert (H2w : 2 * W.one I L = 3 * W.msb I L)
    by (unfold W.one, W.word, W.idx_one, W.msb; rewrite Hhs; ring).
  rewrite split_msb_eq in H2o. lia.
Qed.

Open Scope R_scope.

Theorem mult_half_add_pos_val_exact : forall a b : SbpWord W,
  (w_msb W <= raw_half W (w_one W) a b <= w_full W - 3)%Z ->
  W.val I L (sw_code W (mult_half_add_pos W split_W_ge_4 a b)) =
    W.val I L (sw_code W a) * W.val I L (sw_code W b).
Proof.
  intros a b Hrng.
  rewrite (mult_half_add_pos_exact W split_W_ge_4 a b Hrng).
  unfold line_add, P00_NumberLine.omul_raw.
  rewrite split_one_eq.
  apply (W.val_mul I L HL).
Qed.

Theorem mult_half_sub_pos_val_exact : forall a b : SbpWord W,
  (w_msb W <= sw_code W b)%Z ->
  (w_msb W <= line_sub (w_one W) (sw_code W a) (sw_code W b) <= w_full W - 3)%Z ->
  W.val I L (sw_code W (mult_half_sub_pos W split_W_ge_4 a b)) =
    W.val I L (sw_code W a) / W.val I L (sw_code W b).
Proof.
  intros a b Hb Hrng.
  rewrite (mult_half_sub_pos_exact W split_W_ge_4 a b Hb Hrng).
  unfold line_sub. rewrite split_one_eq.
  apply (W.val_div I L HL).
Qed.

Close Scope R_scope.

End ValueBridge.

(** ========================================================================= *)
(** 8. CONCRETE EXAMPLES AT W = 8, 32, 64 (ZERO CARRY BITS, XNOR SIGN)        *)
(** ========================================================================= *)

Definition w8_1  : SbpWord 8 := sw_mod 8 ltac:(lia) 0xC0.
Definition w8_m1 : SbpWord 8 := sw_mod 8 ltac:(lia) 0x3F.
Definition w8_e  : SbpWord 8 := sw_mod 8 ltac:(lia) 0xE0.

Example w8_xnor_same_sign :
  sw_same_sign_xnor 8 w8_1 w8_e = true /\
  sw_same_sign_xnor 8 w8_1 w8_m1 = false.
Proof. split; vm_compute; reflexivity. Qed.

Example w8_mult_e_mul_e_clamped :
  sw_code 8 (mult_half_add 8 ltac:(lia) w8_e w8_e) = 0xFD.
Proof. vm_compute. reflexivity. Qed.

Example w8_mult_one_div_e :
  sw_code 8 (mult_half_sub 8 ltac:(lia) w8_1 w8_e) = 0xA0.
Proof. vm_compute. reflexivity. Qed.

Example w8_sign_cancel_zero :
  sw_code 8 (sign_cancel_zero 8 ltac:(lia) w8_1 w8_m1) = 0.
Proof. vm_compute. reflexivity. Qed.

Example w8_sign_sentinels_none :
  sw_sign 8 (sw_zero 8 ltac:(lia)) = None /\
  sw_sign 8 (sw_nan  8 ltac:(lia)) = None /\
  sw_sign 8 w8_1  = Some SignPos /\
  sw_sign 8 w8_m1 = Some SignNeg.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition w32_e  : SbpWord 32 := sw_mod 32 ltac:(lia) 0xC0800000.
Definition w32_e2 : SbpWord 32 := sw_mod 32 ltac:(lia) 0xC1000000.
Definition w32_e3 : SbpWord 32 := sw_mod 32 ltac:(lia) 0xC1800000.
Definition w32_1  : SbpWord 32 := sw_mod 32 ltac:(lia) 0xC0000000.
Definition w32_m1 : SbpWord 32 := sw_mod 32 ltac:(lia) 0x3FFFFFFF.

Example w32_mult_e_sq :
  sw_code 32 (mult_half_add 32 ltac:(lia) w32_e w32_e) = 0xC1000000.
Proof. vm_compute. reflexivity. Qed.

Example w32_mult_e_cubed_full :
  sw_code 32 (mult_full_add 32 ltac:(lia) w32_e w32_e w32_e) = 0xC1800000.
Proof. vm_compute. reflexivity. Qed.

Example w32_mult_e_sq_div_e :
  sw_code 32 (mult_half_sub 32 ltac:(lia) w32_e2 w32_e) = 0xC0800000.
Proof. vm_compute. reflexivity. Qed.

Example w32_mult_e_cubed_div_e_div_e :
  sw_code 32 (mult_full_sub 32 ltac:(lia) w32_e3 w32_e w32_e) = 0xC0800000.
Proof. vm_compute. reflexivity. Qed.

Example w32_sign_cancel_one :
  sw_code 32 (sign_half_add 32 ltac:(lia) w32_1 w32_m1) = 0x7FFFFFFF.
Proof. vm_compute. reflexivity. Qed.

Definition w64_1  : SbpWord 64 := sw_mod 64 ltac:(lia) 0xC000000000000000.
Definition w64_m1 : SbpWord 64 := sw_mod 64 ltac:(lia) 0x3FFFFFFFFFFFFFFF.

Example w64_sign_cancel_zero :
  sw_code 64 (sign_cancel_zero 64 ltac:(lia) w64_1 w64_m1) = 0.
Proof. vm_compute. reflexivity. Qed.
