(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P74_Widths.v — Word widths, layout definitions and bit splittings for SBP.

    The word these widths split is P00A_WordStructure.v's: idx * 2^L + lin,
    sign mirror at 2^(W-1) - 1/2, 1.0 at W.one = 0xC0..0.
    widths_are_the_word_structure states each width's radix, MSB weight, code
    count and 1.0 as P00A's W.rdx, W.msb, W.full and W.one. *)

From Stdlib Require Import ZArith.
From SBP Require Import P00A_WordStructure.
From SBP Require Import P04_Layout.

Open Scope Z_scope.

(** Narrow widths follow the SBP32 index ratio (IDX = ceil(0.28 * WIDTH)). *)

Definition SBP4_WIDTH  : Z := 4.
Definition SBP4_IDX    : Z := 2.
Definition SBP4_LIN    : Z := 2.
Definition SBP4_RADIX  : Z := 4. (* 2^2 *)

Definition SBP6_WIDTH  : Z := 6.
Definition SBP6_IDX    : Z := 2.
Definition SBP6_LIN    : Z := 4.
Definition SBP6_RADIX  : Z := 16. (* 2^4 *)

Definition SBP8_WIDTH  : Z := 8.
Definition SBP8_IDX    : Z := 3.
Definition SBP8_LIN    : Z := 5.
Definition SBP8_RADIX  : Z := 32. (* 2^5 *)

Definition SBP16_WIDTH : Z := 16.
Definition SBP16_IDX   : Z := 5.
Definition SBP16_LIN   : Z := 11.
Definition SBP16_RADIX : Z := 2048. (* 2^11 *)

Definition SBP32_WIDTH : Z := 32.
Definition SBP32_IDX   : Z := 9.
Definition SBP32_LIN   : Z := 23.
Definition SBP32_RADIX : Z := 8388608. (* 2^23 *)

Definition SBP48_WIDTH : Z := 48.
Definition SBP48_IDX   : Z := 12.
Definition SBP48_LIN   : Z := 36.
Definition SBP48_RADIX : Z := 68719476736. (* 2^36 *)

(** The MSB weight, 2^(WIDTH-1). The sign-by-position axis is this value minus
    one half: it is virtual, no word is stored there, and the codes either side
    of it are MSB_WEIGHT-1 (smallest negative) and MSB_WEIGHT (smallest
    positive). The XNOR fold reflects the negative half across it
    (io_base/sbp_rtl/constants.py, SBP32_MIRROR_WEIGHT). *)

Definition SBP4_MIRROR_WEIGHT  : Z := 8.             (* 0x8 *)
Definition SBP6_MIRROR_WEIGHT  : Z := 32.            (* 0x20 *)
Definition SBP8_MIRROR_WEIGHT  : Z := 128.           (* 0x80 *)
Definition SBP16_MIRROR_WEIGHT : Z := 32768.         (* 0x8000 *)
Definition SBP32_MIRROR_WEIGHT : Z := 2147483648.    (* 0x8000_0000 *)
Definition SBP48_MIRROR_WEIGHT : Z := 140737488355328. (* 0x8000_0000_0000 *)

Theorem sbp4_partition : SBP4_IDX + SBP4_LIN = SBP4_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp6_partition : SBP6_IDX + SBP6_LIN = SBP6_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp8_partition : SBP8_IDX + SBP8_LIN = SBP8_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp16_partition : SBP16_IDX + SBP16_LIN = SBP16_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp32_partition : SBP32_IDX + SBP32_LIN = SBP32_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp48_partition : SBP48_IDX + SBP48_LIN = SBP48_WIDTH.
Proof. reflexivity. Qed.

Theorem sbp4_radix : SBP4_RADIX = 2 ^ SBP4_LIN.
Proof. reflexivity. Qed.

Theorem sbp6_radix : SBP6_RADIX = 2 ^ SBP6_LIN.
Proof. reflexivity. Qed.

Theorem sbp8_radix : SBP8_RADIX = 2 ^ SBP8_LIN.
Proof. reflexivity. Qed.

Theorem sbp16_radix : SBP16_RADIX = 2 ^ SBP16_LIN.
Proof. reflexivity. Qed.

Theorem sbp32_radix : SBP32_RADIX = 2 ^ SBP32_LIN.
Proof. reflexivity. Qed.

Theorem sbp48_radix : SBP48_RADIX = 2 ^ SBP48_LIN.
Proof. reflexivity. Qed.

(** The named constant is the MSB weight; the axis is that minus one half. *)

Theorem sbp4_mirror_weight_is_msb : SBP4_MIRROR_WEIGHT = 2 ^ (SBP4_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp6_mirror_weight_is_msb : SBP6_MIRROR_WEIGHT = 2 ^ (SBP6_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp8_mirror_weight_is_msb : SBP8_MIRROR_WEIGHT = 2 ^ (SBP8_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp16_mirror_weight_is_msb : SBP16_MIRROR_WEIGHT = 2 ^ (SBP16_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp32_mirror_weight_is_msb : SBP32_MIRROR_WEIGHT = 2 ^ (SBP32_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp48_mirror_weight_is_msb : SBP48_MIRROR_WEIGHT = 2 ^ (SBP48_WIDTH - 1).
Proof. reflexivity. Qed.

Theorem sbp48_headroom_bits : SBP48_LIN - SBP32_LIN = 13.
Proof. reflexivity. Qed.

Theorem sbp32_headroom_over_sbp16 : SBP32_LIN - SBP16_LIN = 12.
Proof. reflexivity. Qed.

Theorem sbp16_headroom_over_sbp8 : SBP16_LIN - SBP8_LIN = 6.
Proof. reflexivity. Qed.

(** ** The constants above are instances of P04_Layout.sbp_params

    get_sbp_params is one function of the width (constants.py:80, modelled in
    P04_Layout.v). The flat constants of this file are its projections, each
    checked by computation; the literals stay so that the downstream files
    which pattern-match on them are untouched. SBP<n>_RADIX is p_radix and
    SBP<n>_MIRROR_WEIGHT is p_msb_weight, neither of which is a stored
    field. *)

Theorem sbp4_is_the_layout_at_4 :
  SBP4_WIDTH = p_width sbp4 /\ SBP4_IDX = p_idx_bits sbp4 /\
  SBP4_LIN = p_lin_bits sbp4 /\ SBP4_RADIX = p_radix sbp4 /\
  SBP4_MIRROR_WEIGHT = p_msb_weight sbp4.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sbp6_is_the_layout_at_6 :
  SBP6_WIDTH = p_width sbp6 /\ SBP6_IDX = p_idx_bits sbp6 /\
  SBP6_LIN = p_lin_bits sbp6 /\ SBP6_RADIX = p_radix sbp6 /\
  SBP6_MIRROR_WEIGHT = p_msb_weight sbp6.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sbp8_is_the_layout_at_8 :
  SBP8_WIDTH = p_width sbp8 /\ SBP8_IDX = p_idx_bits sbp8 /\
  SBP8_LIN = p_lin_bits sbp8 /\ SBP8_RADIX = p_radix sbp8 /\
  SBP8_MIRROR_WEIGHT = p_msb_weight sbp8.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sbp16_is_the_layout_at_16 :
  SBP16_WIDTH = p_width sbp16 /\ SBP16_IDX = p_idx_bits sbp16 /\
  SBP16_LIN = p_lin_bits sbp16 /\ SBP16_RADIX = p_radix sbp16 /\
  SBP16_MIRROR_WEIGHT = p_msb_weight sbp16.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sbp32_is_the_layout_at_32 :
  SBP32_WIDTH = p_width sbp32 /\ SBP32_IDX = p_idx_bits sbp32 /\
  SBP32_LIN = p_lin_bits sbp32 /\ SBP32_RADIX = p_radix sbp32 /\
  SBP32_MIRROR_WEIGHT = p_msb_weight sbp32.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem sbp48_is_the_layout_at_48 :
  SBP48_WIDTH = p_width sbp48 /\ SBP48_IDX = p_idx_bits sbp48 /\
  SBP48_LIN = p_lin_bits sbp48 /\ SBP48_RADIX = p_radix sbp48 /\
  SBP48_MIRROR_WEIGHT = p_msb_weight sbp48.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** The same words as P00A_WordStructure.v

    Each width's radix is W.rdx, its MSB weight W.msb (the sign mirror plus one
    half), its code count W.full and its layout's 1.0 (P04 p_mirror) W.one, at
    that width's idx:lin split. *)

Theorem widths_are_the_word_structure :
  SBP4_RADIX = W.rdx SBP4_LIN /\ SBP4_MIRROR_WEIGHT = W.msb SBP4_IDX SBP4_LIN /\
  2 ^ SBP4_WIDTH = W.full SBP4_IDX SBP4_LIN /\ p_mirror sbp4 = W.one SBP4_IDX SBP4_LIN /\
  SBP6_RADIX = W.rdx SBP6_LIN /\ SBP6_MIRROR_WEIGHT = W.msb SBP6_IDX SBP6_LIN /\
  2 ^ SBP6_WIDTH = W.full SBP6_IDX SBP6_LIN /\ p_mirror sbp6 = W.one SBP6_IDX SBP6_LIN /\
  SBP8_RADIX = W.rdx SBP8_LIN /\ SBP8_MIRROR_WEIGHT = W.msb SBP8_IDX SBP8_LIN /\
  2 ^ SBP8_WIDTH = W.full SBP8_IDX SBP8_LIN /\ p_mirror sbp8 = W.one SBP8_IDX SBP8_LIN /\
  SBP16_RADIX = W.rdx SBP16_LIN /\ SBP16_MIRROR_WEIGHT = W.msb SBP16_IDX SBP16_LIN /\
  2 ^ SBP16_WIDTH = W.full SBP16_IDX SBP16_LIN /\ p_mirror sbp16 = W.one SBP16_IDX SBP16_LIN /\
  SBP32_RADIX = W.rdx SBP32_LIN /\ SBP32_MIRROR_WEIGHT = W.msb SBP32_IDX SBP32_LIN /\
  2 ^ SBP32_WIDTH = W.full SBP32_IDX SBP32_LIN /\ p_mirror sbp32 = W.one SBP32_IDX SBP32_LIN /\
  SBP48_RADIX = W.rdx SBP48_LIN /\ SBP48_MIRROR_WEIGHT = W.msb SBP48_IDX SBP48_LIN /\
  2 ^ SBP48_WIDTH = W.full SBP48_IDX SBP48_LIN /\ p_mirror sbp48 = W.one SBP48_IDX SBP48_LIN.
Proof. repeat split; vm_compute; reflexivity. Qed.
