(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09L_SBP4AdaptiveConvert.v — Verified SBP4 / Polar 3:1 & Polar 2:2
 *  Adaptive Superblock Conversion (exact 4.50 bpe = 18 bytes / 32 elements).
 *
 *  Formalizes:
 *    1. 4-bit SBP4 / Polar 3:1 nibble encode/decode:
 *         bit 3 = structural sign / phase {0, pi} (MSB = 8),
 *         bits 0..2 = log-offset magnitude m in [0, 7].
 *       Exact round-trip & carry-free reflection (15 - w negates sign).
 *    2. Exact 16-bit adaptive block header (4-bit base_id + 12-bit offset s):
 *         hdr = base_id * 4096 + s_off, keeping total size = 18 B / 32 elems.
 *    3. Zero-slot / clamp quantization of magnitude index m (monotone, bounded,
 *       exact identity on [0, 7]).
 *    4. Polar 2:2 adaptive angular window (theta0, dtheta) encode/decode:
 *         exact round-trip, range preservation, and 4x90 wrap-free identity.
 *    5. Direct bridge to [P09J_SuperblockScale.sb_pos] & hoisting law.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P09J_SuperblockScale.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. SBP4 / Polar 3:1 Nibble Pack, Unpack & Sign Reflection                 *)
(* ------------------------------------------------------------------------- *)

Definition SBP4_MSB_Z  : Z := 8.
Definition SBP4_MASK_Z : Z := 15.

Definition sbp4_pack (is_pos : bool) (mag : Z) : Z :=
  if is_pos then SBP4_MSB_Z + mag else 7 - mag.

Definition sbp4_is_pos (w : Z) : bool :=
  Z.leb SBP4_MSB_Z w.

Definition sbp4_mag (w : Z) : Z :=
  if sbp4_is_pos w then w - SBP4_MSB_Z else 7 - w.

Theorem sbp4_pack_range : forall p m,
  0 <= m <= 7 -> 0 <= sbp4_pack p m <= SBP4_MASK_Z.
Proof.
  intros [] m Hm; unfold sbp4_pack, SBP4_MSB_Z, SBP4_MASK_Z; lia.
Qed.

Theorem sbp4_pack_unpack_exact : forall p m,
  0 <= m <= 7 ->
  sbp4_is_pos (sbp4_pack p m) = p /\ sbp4_mag (sbp4_pack p m) = m.
Proof.
  intros [] m Hm.
  - assert (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7) by lia.
    decompose [or] H; subst; vm_compute; split; reflexivity.
  - assert (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7) by lia.
    decompose [or] H; subst; vm_compute; split; reflexivity.
Qed.

(** Carry-free reflection (15 - w) flips structural sign & preserves magnitude. *)
Theorem sbp4_reflect_flips_sign_preserves_mag : forall w,
  0 <= w <= SBP4_MASK_Z ->
  sbp4_is_pos (SBP4_MASK_Z - w) = negb (sbp4_is_pos w) /\
  sbp4_mag (SBP4_MASK_Z - w) = sbp4_mag w.
Proof.
  intros w Hw. unfold SBP4_MASK_Z in *.
  assert (w = 0 \/ w = 1 \/ w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/
          w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) by lia.
  decompose [or] H; subst; vm_compute; split; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Exact 16-bit Adaptive Block Header (4-bit base_id + 12-bit offset s)   *)
(* ------------------------------------------------------------------------- *)

Definition HDR_SCALE : Z := 4096. (* 2^12 *)

Definition hdr_pack (base_id s_off : Z) : Z :=
  base_id * HDR_SCALE + s_off.

Definition hdr_base_id (hdr : Z) : Z := hdr / HDR_SCALE.
Definition hdr_s_off   (hdr : Z) : Z := hdr mod HDR_SCALE.

Theorem hdr_pack_range : forall bid s,
  0 <= bid < 16 -> 0 <= s < HDR_SCALE ->
  0 <= hdr_pack bid s < 65536.
Proof.
  intros bid s Hb Hs. unfold hdr_pack, HDR_SCALE in *. lia.
Qed.

Theorem hdr_pack_unpack_exact : forall bid s,
  0 <= bid < 16 -> 0 <= s < HDR_SCALE ->
  hdr_base_id (hdr_pack bid s) = bid /\ hdr_s_off (hdr_pack bid s) = s.
Proof.
  intros bid s Hb Hs. unfold hdr_base_id, hdr_s_off, hdr_pack, HDR_SCALE in *.
  split.
  - rewrite Z.div_add_l by lia.
    rewrite (Z.div_small s 4096) by lia. lia.
  - rewrite Z.add_comm, Z.mod_add by lia.
    apply Z.mod_small; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Zero-Slot & Clamped Magnitude Quantization (m in [0, 7])               *)
(* ------------------------------------------------------------------------- *)

Definition sbp4_quant_mag (m : Z) : Z :=
  if Z_lt_ge_dec m 0 then 0
  else if Z_le_gt_dec m 7 then m else 7.

Theorem sbp4_quant_mag_range : forall m,
  0 <= sbp4_quant_mag m <= 7.
Proof.
  intros m; unfold sbp4_quant_mag.
  destruct (Z_lt_ge_dec m 0); [| destruct (Z_le_gt_dec m 7)]; lia.
Qed.

Theorem sbp4_quant_mag_id : forall m,
  0 <= m <= 7 -> sbp4_quant_mag m = m.
Proof.
  intros m Hm; unfold sbp4_quant_mag.
  destruct (Z_lt_ge_dec m 0); [| destruct (Z_le_gt_dec m 7)]; lia.
Qed.

Theorem sbp4_quant_mag_monotone : forall m1 m2,
  m1 <= m2 -> sbp4_quant_mag m1 <= sbp4_quant_mag m2.
Proof.
  intros m1 m2 H; unfold sbp4_quant_mag.
  destruct (Z_lt_ge_dec m1 0); destruct (Z_lt_ge_dec m2 0);
  try (destruct (Z_le_gt_dec m1 7)); try (destruct (Z_le_gt_dec m2 7)); lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Polar 2:2 Pack/Unpack & Adaptive Angular Window (theta0, dtheta)       *)
(* ------------------------------------------------------------------------- *)

Definition p22_pack (rho th : Z) : Z := rho * 4 + th.
Definition p22_rho  (w : Z) : Z := w / 4.
Definition p22_th   (w : Z) : Z := w mod 4.

Theorem p22_pack_range : forall r t,
  0 <= r < 4 -> 0 <= t < 4 -> 0 <= p22_pack r t < 16.
Proof.
  intros r t Hr Ht; unfold p22_pack; lia.
Qed.

Theorem p22_pack_unpack_exact : forall r t,
  0 <= r < 4 -> 0 <= t < 4 ->
  p22_rho (p22_pack r t) = r /\ p22_th (p22_pack r t) = t.
Proof.
  intros r t Hr Ht; unfold p22_rho, p22_th, p22_pack.
  split.
  - rewrite Z.div_add_l by lia.
    rewrite (Z.div_small t 4) by lia. lia.
  - rewrite Z.add_comm, Z.mod_add by lia.
    apply Z.mod_small; lia.
Qed.

Definition p22_decode_angle (theta0 dth k mod_t : Z) : Z :=
  (theta0 + k * dth) mod mod_t.

Theorem p22_decode_angle_range : forall theta0 dth k mod_t,
  0 < mod_t -> 0 <= p22_decode_angle theta0 dth k mod_t < mod_t.
Proof.
  intros theta0 dth k mod_t Hm; unfold p22_decode_angle.
  apply Z.mod_pos_bound; exact Hm.
Qed.

(** When dth = mod_t / 4 (exact quarter-turn window), k = 4 wraps back to theta0. *)
Theorem p22_window_4x90_exact : forall theta0 mod_t,
  0 < mod_t ->
  let q := mod_t / 4 in
  mod_t = 4 * q ->
  p22_decode_angle theta0 q 4 mod_t = theta0 mod mod_t.
Proof.
  intros theta0 mod_t Hm q Hdiv.
  unfold p22_decode_angle.
  replace (4 * q) with (1 * mod_t) by lia.
  exact (Z_mod_plus_full theta0 1 mod_t).
Qed.

(* ------------------------------------------------------------------------- *)
(* 5. Direct Bridge to SBP Superblock Number Line (P09J_SuperblockScale)     *)
(* ------------------------------------------------------------------------- *)

Definition sbp4_to_sb (hdr w : Z) : sb_num :=
  mk_sb (sbp4_mag w) (hdr_s_off hdr).

Theorem sbp4_decode_matches_sb_pos : forall Q bid s p m,
  0 <= bid < 16 ->
  0 <= s < HDR_SCALE ->
  0 <= m <= 7 ->
  sb_pos Q (sbp4_to_sb (hdr_pack bid s) (sbp4_pack p m)) = m + s * Q.
Proof.
  intros Q bid s p m Hb Hs Hm.
  unfold sb_pos, sbp4_to_sb; simpl.
  destruct (sbp4_pack_unpack_exact p m Hm) as [_ Hmag].
  destruct (hdr_pack_unpack_exact bid s Hb Hs) as [_ Hs_off].
  rewrite Hmag, Hs_off. reflexivity.
Qed.
