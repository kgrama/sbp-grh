(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Formats.v — SBP4, SBP8, and block formats composed from core SBP. *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings P04_Layout N06_RebaseLine.

Open Scope Z_scope.

(** ** 1. SBP4 and SBP8 constants as projections of P04_Layout *)

Definition S4_I    : Z := p_idx_bits sbp4.
Definition S4_L    : Z := p_lin_bits sbp4.
Definition S4_HALF : Z := p_msb_weight sbp4.
Definition S4_ONE  : Z := p_mirror sbp4.
Definition S4_MASK : Z := p_mask sbp4.
Definition S4_Q    : Z := p_radix sbp4.
Definition S4_GAP  : Z := S4_ONE - S4_HALF.
Definition S4_TOP  : Z := c_largest_pos S4_HALF.

Definition S8_I    : Z := p_idx_bits sbp8.
Definition S8_L    : Z := p_lin_bits sbp8.
Definition S8_HALF : Z := p_msb_weight sbp8.
Definition S8_ONE  : Z := p_mirror sbp8.
Definition S8_MASK : Z := p_mask sbp8.
Definition S8_Q    : Z := p_radix sbp8.
Definition S8_GAP  : Z := S8_ONE - S8_HALF.
Definition S8_TOP  : Z := c_largest_pos S8_HALF.

(** ** 2. Sentinels, negation, sign, and geometric displacement *)

Definition s4_is_sentinel (w : Z) : bool :=
  (w =? c_zero) || (w =? c_neg_inf) ||
  (w =? c_pos_inf S4_HALF) || (w =? c_nan S4_HALF).

Definition s8_is_sentinel (w : Z) : bool :=
  (w =? c_zero) || (w =? c_neg_inf) ||
  (w =? c_pos_inf S8_HALF) || (w =? c_nan S8_HALF).

Definition s4_neg (w : Z) : Z := sbp_neg S4_HALF w.
Definition s8_neg (w : Z) : Z := sbp_neg S8_HALF w.

Definition s8_is_pos   (w : Z) : bool := sign_by_position S8_HALF w.
Definition s8_abs      (w : Z) : Z := if s8_is_pos w then w else s8_neg w.
Definition s8_geo_disp (w : Z) : Z := mdisp S8_I S8_L (s8_abs w).

Definition s4_is_pos   (w : Z) : bool := sign_by_position S4_HALF w.
Definition s4_abs      (w : Z) : Z := if s4_is_pos w then w else s4_neg w.
Definition s4_geo_disp (w : Z) : Z := mdisp S4_I S4_L (s4_abs w).

(** ** 3. 16-bit SBP4 dynamic rebase header packing (shifts and masks only) *)

Definition hdr_pack (bid soff : Z) : Z :=
  Z.lor (Z.shiftl (Z.land bid 15) 12) (Z.land soff 4095).

Definition hdr_base_id (h : Z) : Z := Z.land (Z.shiftr h 12) 15.
Definition hdr_s_off   (h : Z) : Z := Z.land h 4095.

(** ** 4. 32-element block records *)

Record sbp4_blk32   := mk_sbp4_blk   { s4_hdr  : Z; s4_qs : list Z }.
Record sbp8_blk32   := mk_sbp8_blk   { s8_beta : Z; s8_ws : list Z }.
Record polar8_blk32 := mk_polar8_blk { p8_beta : Z; p8_ks : list Z }.

(** ** 5. Verified properties *)

Theorem s4_params_values :
  S4_I = 2 /\ S4_L = 2 /\ S4_HALF = 8 /\ S4_ONE = 12 /\
  S4_GAP = 4 /\ S4_TOP = 13 /\ S4_MASK = 15 /\ S4_Q = 4.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem s8_params_values :
  S8_I = 3 /\ S8_L = 5 /\ S8_HALF = 128 /\ S8_ONE = 192 /\
  S8_GAP = 64 /\ S8_TOP = 253 /\ S8_MASK = 255 /\ S8_Q = 32.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem s4_neg_involutive : forall w,
  is_code S4_HALF w -> s4_neg (s4_neg w) = w.
Proof. intros w Hw. apply neg_involutive, Hw. Qed.

Theorem s8_neg_involutive : forall w,
  is_code S8_HALF w -> s8_neg (s8_neg w) = w.
Proof. intros w Hw. apply neg_involutive, Hw. Qed.

Theorem s8_geo_disp_one : s8_geo_disp S8_ONE = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem s4_geo_disp_one : s4_geo_disp S4_ONE = 0.
Proof. vm_compute. reflexivity. Qed.

Theorem hdr_pack_unpack : forall b s,
  0 <= b < 16 -> 0 <= s < 4096 ->
  hdr_base_id (hdr_pack b s) = b /\ hdr_s_off (hdr_pack b s) = s.
Proof.
  intros b s Hb Hs.
  assert (Hb_land : Z.land b 15 = b) by
    (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; apply Z.mod_small; exact Hb).
  assert (Hs_land : Z.land s 4095 = s) by
    (change 4095 with (Z.ones 12); rewrite Z.land_ones by lia; apply Z.mod_small; exact Hs).
  split.
  - rewrite <- Hb_land at 2. apply Z.bits_inj_iff. intros n.
    destruct (Z_lt_ge_dec n 0); [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    unfold hdr_base_id, hdr_pack; change 15 with (Z.ones 4); change 4095 with (Z.ones 12).
    rewrite Z.land_spec, Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, !Z.land_spec by lia.
    replace (n + 12 - 12) with n by lia.
    rewrite (Z.testbit_ones_nonneg 12 (n + 12)) by lia.
    destruct (Z.ltb_spec (n + 12) 12); [lia |].
    rewrite andb_false_r, orb_false_r, <- andb_assoc, andb_diag; reflexivity.
  - rewrite <- Hs_land at 2. apply Z.bits_inj_iff. intros n.
    destruct (Z_lt_ge_dec n 0); [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    unfold hdr_s_off, hdr_pack; change 4095 with (Z.ones 12).
    rewrite Z.land_spec, Z.lor_spec, !Z.land_spec.
    destruct (Z_lt_ge_dec n 12).
    + rewrite Z.shiftl_spec_low by lia; rewrite orb_false_l, <- andb_assoc, andb_diag; reflexivity.
    + rewrite (Z.testbit_ones_nonneg 12 n) by lia; destruct (Z.ltb_spec n 12); [lia |].
      rewrite !andb_false_r; reflexivity.
Qed.

Theorem hdr_pack_range : forall b s, 0 <= hdr_pack b s < 65536.
Proof.
  intros b s.
  assert (Hmask : hdr_pack b s = Z.land (hdr_pack b s) (Z.ones 16)).
  { apply Z.bits_inj_iff. intros n.
    destruct (Z_lt_ge_dec n 0); [rewrite !Z.testbit_neg_r by lia; reflexivity |].
    rewrite Z.land_spec, Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec n 16); [rewrite andb_true_r; reflexivity |].
    rewrite andb_false_r; unfold hdr_pack; change 15 with (Z.ones 4); change 4095 with (Z.ones 12).
    rewrite Z.lor_spec, Z.shiftl_spec, !Z.land_spec by lia.
    rewrite Z.testbit_ones_nonneg, (Z.testbit_ones_nonneg 12 n) by lia.
    destruct (Z.ltb_spec (n - 12) 4); [lia |]; destruct (Z.ltb_spec n 12); [lia |].
    rewrite !andb_false_r; reflexivity. }
  rewrite Hmask, Z.land_ones by lia. change 65536 with (2 ^ 16).
  apply Z.mod_pos_bound. lia.
Qed.
