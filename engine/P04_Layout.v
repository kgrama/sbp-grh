(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P04_Layout.v — one field layout record for every SBP width.

    The width table was written out three times: P74_Widths.v as six families
    of flat constants, P92_AddSubMethods.v as five local definitions at SBP32,
    and sbp-demos/sbp-resnet50/proof/R03_SbpWireSignal.v:36 as a record. This
    file carries the record, lifted from R03 unchanged so the demo tree keeps
    its own copy without a conflict, and the two main-tree files restate their
    constants as projections of it.

    constants.py:80 get_sbp_params is the source: idx_bits is the slot count's
    width, lin_bits the code count's, mirror is encode(1.0) and mask the
    width's low ones. Four widths are tabulated and the rest fall through to
    the generic branch, which takes idx_bits = ceil(0.28 * width).

    The line comes first: P00_NumberLine.v fixes the codes, the sentinels and
    the idx:lin split at any width, and a layout here is nothing but a choice
    of that line's two parameters. The last section instantiates it.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From SBP Require Import P00_NumberLine.
From SBP Require Import P00A_WordStructure.
From SBP Require Import P00B_NoSubnormals.
From Stdlib Require Import Reals.

Import ListNotations.
Open Scope Z_scope.

(** ** The record *)

Record SbpParams := {
  p_width    : Z;
  p_idx_bits : Z;
  p_lin_bits : Z;
  p_mirror   : Z;
  p_mask     : Z
}.

(** 1.0 is P00A_WordStructure.v's multiplicative mirror W.one: the middle of
    the positive half, index 3/4 of span with lin 0, the word 0xC0..0 at every
    width. Computed, not spelled out: 0xC000_0000_0000_0000 does not fit an
    OCaml int. *)
Definition mirror32 : Z := W.one 9 23.               (* 0xC000_0000 *)
Definition mirror48 : Z := W.one 12 36.              (* 0xC000_0000_0000 *)
Definition mirror64 : Z := W.one 16 48.              (* 0xC000_0000_0000_0000 *)
Definition mirror96 : Z := W.one 16 80.

(** The generic branch: idx_bits is ceil(0.28 * width), the mirror is W.one
    at that split. *)
Definition generic_params (width : Z) : SbpParams :=
  let idx_b := if width <=? 32 then width / 4 + 1 else width / 4 in
  let lin_b := width - idx_b in
  {| p_width := width; p_idx_bits := idx_b; p_lin_bits := lin_b;
     p_mirror := W.one idx_b lin_b;
     p_mask := 2 ^ width - 1 |}.

Definition sbp_params (width : Z) : SbpParams :=
  if width =? 32 then
    {| p_width := 32; p_idx_bits := 9; p_lin_bits := 23;
       p_mirror := mirror32; p_mask := 2 ^ 32 - 1 |}
  else if width =? 48 then
    {| p_width := 48; p_idx_bits := 12; p_lin_bits := 36;
       p_mirror := mirror48; p_mask := 2 ^ 48 - 1 |}
  else if width =? 64 then
    {| p_width := 64; p_idx_bits := 16; p_lin_bits := 48;
       p_mirror := mirror64; p_mask := 2 ^ 64 - 1 |}
  else if width =? 96 then
    {| p_width := 96; p_idx_bits := 16; p_lin_bits := 80;
       p_mirror := mirror96; p_mask := 2 ^ 96 - 1 |}
  else generic_params width.

Definition sbp4  : SbpParams := sbp_params 4.
Definition sbp6  : SbpParams := sbp_params 6.
Definition sbp8  : SbpParams := sbp_params 8.
Definition sbp16 : SbpParams := sbp_params 16.
Definition sbp24 : SbpParams := sbp_params 24.
Definition sbp28 : SbpParams := sbp_params 28.
Definition sbp32 : SbpParams := sbp_params 32.
Definition sbp48 : SbpParams := sbp_params 48.
Definition sbp64 : SbpParams := sbp_params 64.
Definition sbp96 : SbpParams := sbp_params 96.

(** ** Derived fields

    The radix is the codes per index slot, which P74_Widths.v tabulates as
    SBP<n>_RADIX; the MSB weight is the sign-by-position axis plus one half,
    which it tabulates as SBP<n>_MIRROR_WEIGHT. Neither is a stored field. *)

Definition p_radix (p : SbpParams) : Z := 2 ^ p_lin_bits p.
Definition p_msb_weight (p : SbpParams) : Z := 2 ^ (p_width p - 1).
Definition p_idx_mask (p : SbpParams) : Z := 2 ^ p_idx_bits p - 1.
Definition p_lin_mask (p : SbpParams) : Z := 2 ^ p_lin_bits p - 1.

Definition named_layouts : list SbpParams :=
  [sbp4; sbp6; sbp8; sbp16; sbp24; sbp28; sbp32; sbp48; sbp64; sbp96].

(** ** What holds at every named width *)

Ltac over_named :=
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin]; [rewrite <- Heq; vm_compute; reflexivity |]);
  contradiction.

Theorem fields_fill_the_word : forall p, In p named_layouts ->
  p_idx_bits p + p_lin_bits p = p_width p.
Proof. over_named. Qed.

Theorem mask_is_the_widths_ones : forall p, In p named_layouts ->
  p_mask p = 2 ^ p_width p - 1.
Proof. over_named. Qed.

(** Every named layout's mirror is P00A's W.one at its split. *)
Theorem mirror_is_W_one : forall p, In p named_layouts ->
  p_mirror p = W.one (p_idx_bits p) (p_lin_bits p).
Proof. over_named. Qed.

(** The mirror sits inside the word and above the sign axis: it is a positive
    code, so a displacement of zero reads as 1.0 in the positive half. *)
Theorem mirror_is_a_positive_code : forall p, In p named_layouts ->
  p_msb_weight p < p_mirror p < p_mask p.
Proof.
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin]; [rewrite <- Heq; vm_compute; split; reflexivity |]);
  contradiction.
Qed.

(** ** The tabulated widths and the generic branch

    4, 6, 8, 16, 24 and 28 fall through to generic_params; 32, 48, 64 and 96
    are tabulated. The narrow widths therefore follow the 0.28 ratio exactly
    as P74_Widths.v's comment states. *)

Theorem narrow_widths_are_generic :
  sbp4 = generic_params 4 /\ sbp6 = generic_params 6 /\
  sbp8 = generic_params 8 /\ sbp16 = generic_params 16 /\
  sbp24 = generic_params 24 /\ sbp28 = generic_params 28.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem narrow_splits :
  (p_idx_bits sbp4 = 2 /\ p_lin_bits sbp4 = 2) /\
  (p_idx_bits sbp6 = 2 /\ p_lin_bits sbp6 = 4) /\
  (p_idx_bits sbp8 = 3 /\ p_lin_bits sbp8 = 5) /\
  (p_idx_bits sbp16 = 5 /\ p_lin_bits sbp16 = 11) /\
  (p_idx_bits sbp24 = 7 /\ p_lin_bits sbp24 = 17) /\
  (p_idx_bits sbp28 = 8 /\ p_lin_bits sbp28 = 20).
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem wide_splits :
  (p_idx_bits sbp32 = 9 /\ p_lin_bits sbp32 = 23) /\
  (p_idx_bits sbp48 = 12 /\ p_lin_bits sbp48 = 36) /\
  (p_idx_bits sbp64 = 16 /\ p_lin_bits sbp64 = 48) /\
  (p_idx_bits sbp96 = 16 /\ p_lin_bits sbp96 = 80).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** The numbers the other files carry as literals *)

Theorem radix_table :
  p_radix sbp4 = 4 /\ p_radix sbp6 = 16 /\ p_radix sbp8 = 32 /\
  p_radix sbp16 = 2048 /\ p_radix sbp32 = 8388608 /\
  p_radix sbp48 = 68719476736.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem msb_weight_table :
  p_msb_weight sbp4 = 8 /\ p_msb_weight sbp6 = 32 /\
  p_msb_weight sbp8 = 128 /\ p_msb_weight sbp16 = 32768 /\
  p_msb_weight sbp32 = 2147483648 /\
  p_msb_weight sbp48 = 140737488355328.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Headroom between widths

    The lin field's growth is the guard the mixed-base pipeline spends on
    rebase error (P83_MixedBaseErrorBounds.v Section SubUlpAbsorption). *)

Theorem headroom_48_over_32 : p_lin_bits sbp48 - p_lin_bits sbp32 = 13.
Proof. vm_compute. reflexivity. Qed.

Theorem headroom_32_over_16 : p_lin_bits sbp32 - p_lin_bits sbp16 = 12.
Proof. vm_compute. reflexivity. Qed.

Theorem headroom_16_over_8 : p_lin_bits sbp16 - p_lin_bits sbp8 = 6.
Proof. vm_compute. reflexivity. Qed.

Theorem headroom_64_over_48 : p_lin_bits sbp64 - p_lin_bits sbp48 = 12.
Proof. vm_compute. reflexivity. Qed.

(** ** A layout is the number line at two parameters

    P00_NumberLine.v Section IdxLin is the word i * radix + l with radix =
    2^lin_bits and idx_span = 2^idx_bits. Everything below instantiates it at
    a layout's projections: the code count, the mask and the four sentinels
    are the line's, not this file's. *)

Definition p_full (p : SbpParams) : Z :=
  full_idxlin (p_idx_bits p) (p_lin_bits p).

Theorem radix_is_the_lines_radix : forall p,
  p_radix p = radix (p_lin_bits p).
Proof. intros p. reflexivity. Qed.

Theorem the_word_count_is_the_widths : forall p, In p named_layouts ->
  p_full p = 2 ^ p_width p.
Proof. over_named. Qed.

Theorem the_mask_is_the_top_code : forall p, In p named_layouts ->
  p_mask p = p_full p - 1.
Proof. over_named. Qed.

(** The sentinels of P00_NumberLine.v:389-392 at the SBP32 layout. *)
Theorem sbp32_sentinels :
  w_zero (p_lin_bits sbp32) = 0 /\
  w_neg_inf (p_lin_bits sbp32) = 1 /\
  w_pos_inf (p_idx_bits sbp32) (p_lin_bits sbp32) = p_mask sbp32 - 1 /\
  w_nan (p_idx_bits sbp32) (p_lin_bits sbp32) = p_mask sbp32.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** encode(1.0) at SBP32 is the line's identity position exactly: index
    3*span/4 with lin 0. *)
Theorem sbp32_mirror_is_the_lines_one :
  p_mirror sbp32 = w_one (p_idx_bits sbp32) (p_lin_bits sbp32).
Proof. vm_compute. reflexivity. Qed.

(** The generic branch puts the mirror at the identity position, like SBP32. *)
Theorem generic_mirrors_are_the_lines_one :
  p_mirror sbp4 = w_one (p_idx_bits sbp4) (p_lin_bits sbp4) /\
  p_mirror sbp6 = w_one (p_idx_bits sbp6) (p_lin_bits sbp6) /\
  p_mirror sbp8 = w_one (p_idx_bits sbp8) (p_lin_bits sbp8) /\
  p_mirror sbp16 = w_one (p_idx_bits sbp16) (p_lin_bits sbp16) /\
  p_mirror sbp24 = w_one (p_idx_bits sbp24) (p_lin_bits sbp24) /\
  p_mirror sbp28 = w_one (p_idx_bits sbp28) (p_lin_bits sbp28).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The tabulated wide widths put it there too. *)
Theorem wide_mirrors_are_the_lines_one :
  p_mirror sbp48 = w_one (p_idx_bits sbp48) (p_lin_bits sbp48) /\
  p_mirror sbp64 = w_one (p_idx_bits sbp64) (p_lin_bits sbp64) /\
  p_mirror sbp96 = w_one (p_idx_bits sbp96) (p_lin_bits sbp96).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The sign axis is half the span, which is the MSB weight over the radix. *)
Theorem the_axis_is_the_msb_weight : forall p, In p named_layouts ->
  idx_axis (p_idx_bits p) * p_radix p = p_msb_weight p.
Proof. over_named. Qed.

(** ** The minimum representation, and where 1.0 sits

    Both fields count toward the mirror, so the negative half is the one's
    complement of the whole word, index and lin together
    (P00_NumberLine.v:408 ones_complement_splits). The two codes flanking the
    virtual axis are therefore the smallest magnitudes of either sign, and
    they are each other's negation. They are not plus and minus one: 1.0 is
    encode(1.0), a quarter span further up, in the middle of the positive
    half. *)

Definition p_min_pos (p : SbpParams) : Z := p_msb_weight p.
Definition p_min_neg (p : SbpParams) : Z := p_full p - 1 - p_min_pos p.
Definition p_one (p : SbpParams) : Z := p_mirror p.
Definition p_neg_one (p : SbpParams) : Z := p_full p - 1 - p_mirror p.

(** The smallest positive magnitude is the axis slot with lin at the slot
    floor; the smallest negative is the slot below it with lin at the ceiling,
    which is lin 0 read complemented. *)
Theorem min_pos_is_the_axis_slot_floor : forall p, In p named_layouts ->
  p_min_pos p = word (p_lin_bits p) (idx_axis (p_idx_bits p)) 0.
Proof. over_named. Qed.

Theorem min_neg_is_the_slot_below_at_the_ceiling : forall p, In p named_layouts ->
  p_min_neg p
  = word (p_lin_bits p) (idx_axis (p_idx_bits p) - 1) (p_radix p - 1).
Proof. over_named. Qed.

(** They are each other's negation on the line, and adjacent: the axis between
    them carries no code. *)
Theorem the_minima_are_a_negation_pair : forall p, In p named_layouts ->
  sbp_neg (p_msb_weight p) (p_min_pos p) = p_min_neg p.
Proof. over_named. Qed.

Theorem the_minima_flank_the_axis : forall p, In p named_layouts ->
  p_min_pos p - p_min_neg p = 1.
Proof. over_named. Qed.

(** Neither flanking code is plus or minus one. *)
Theorem the_minima_are_not_one : forall p, In p named_layouts ->
  p_min_pos p <> p_one p /\ p_min_neg p <> p_neg_one p.
Proof.
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin];
          [rewrite <- Heq; split; vm_compute; discriminate |]);
  contradiction.
Qed.

(** -1.0 is 1.0's negation on the line: 0x3F..F, the middle of the negative
    half. *)
Theorem neg_one_is_the_complement_of_one : forall p, In p named_layouts ->
  sbp_neg (p_msb_weight p) (p_one p) = p_neg_one p.
Proof. over_named. Qed.

(** ** The index field at SBP32, in numbers

    These are the facts the per-claim files P01_NegInvolution.v,
    P02_NegFlipsSign.v, P06_IdxSymmetry.v, P09_SignByPosition.v,
    P11_Constants.v, P18_BitEfficiency.v and
    P25_InterpretationOrthogonality.v each stated at the 9:23 layout. They are
    instances of P00_NumberLine.v's width-general theorems, so they are
    recorded here as the layout's numbers rather than as separate claims. *)

(** P09 / P02: the sign is the index against the axis, and the halves are
    1..255 and 256..510 with slot 0 and slot 511 reserved. *)
Theorem sbp32_index_partition :
  idx_axis (p_idx_bits sbp32) = 256 /\
  2 ^ (p_idx_bits sbp32 - 1) - 1 = 255 /\
  (2 ^ p_idx_bits sbp32 - 2) - 2 ^ (p_idx_bits sbp32 - 1) + 1 = 255 /\
  1 + 255 + 255 + 1 = 2 ^ p_idx_bits sbp32.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** P01 / P06: index reflection is involutive and swaps the halves. At this
    width it is 511 - i, which is P00_NumberLine.v's index reflection with
    span = 512. *)
Theorem sbp32_index_reflection : forall i,
  2 ^ p_idx_bits sbp32 - 1 - (2 ^ p_idx_bits sbp32 - 1 - i) = i.
Proof. intros i. vm_compute (2 ^ p_idx_bits sbp32). lia. Qed.

Theorem sbp32_reflection_swaps_the_halves : forall i,
  256 <= i <= 510 -> 1 <= 2 ^ p_idx_bits sbp32 - 1 - i <= 255.
Proof. intros i H. vm_compute (2 ^ p_idx_bits sbp32). lia. Qed.

(** P18: the word count and the two reserved index slots, in words. The
    finite-code count is P84_WidthAndRange.v's usable_codes. *)
Theorem sbp32_word_counts :
  p_full sbp32 = 4294967296 /\
  2 * p_radix sbp32 = 16777216 /\
  p_full sbp32 - 2 * p_radix sbp32 = 4278190080.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** The minimum representation is a finite code at every named width: it is
    not in either reserved index group (P84_WidthAndRange.v:64-65), so the
    smallest magnitude is representable rather than flushed. *)
Theorem the_minima_are_finite_codes : forall p, In p named_layouts ->
  0 < p_min_neg p /\ p_min_pos p < p_full p - 2 /\
  0 < p_min_pos p / p_radix p < 2 ^ p_idx_bits p - 1 /\
  0 < p_min_neg p / p_radix p < 2 ^ p_idx_bits p - 1.
Proof.
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin];
          [rewrite <- Heq; repeat split; vm_compute; reflexivity |]);
  contradiction.
Qed.

(** ** No subnormals at any named width

    P00B_NoSubnormals.v proves for every split I:L with I, L >= 2 that one
    code is a factor e^(1/2^L) everywhere on the line and that every value in
    the finite window has a code within 1/2^(L+1) neper. Every named layout
    has such a split. *)

Theorem named_splits_at_least_2 : forall p, In p named_layouts ->
  2 <= p_idx_bits p /\ 2 <= p_lin_bits p.
Proof.
  intros p Hin; cbn in Hin;
  repeat (destruct Hin as [Heq | Hin]; [rewrite <- Heq; split; vm_compute; discriminate |]);
  contradiction.
Qed.

Theorem named_layouts_have_no_subnormals : forall p, In p named_layouts ->
  let I := p_idx_bits p in let L := p_lin_bits p in
  (forall w, W.val I L (w + 1) = (exp (/ IZR (W.rdx L)) * W.val I L w)%R) /\
  (forall x, (W.val I L (W.msb I L) <= x <= W.val I L (W.top I L))%R ->
     exists w, W.msb I L <= w <= W.top I L /\
       (Rabs (ln x - ln (W.val I L w)) <= / (2 * IZR (W.rdx L)))%R).
Proof.
  intros p Hin I L. destruct (named_splits_at_least_2 p Hin) as [HI HL].
  split; [intros w; apply code_ratio; exact HL | intros x Hx; apply nearest_code; assumption].
Qed.
