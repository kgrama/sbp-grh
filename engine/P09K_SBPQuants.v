(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09K_SBPQuants.v — SBP Superblock Quantization Kernel & Rebaseable
 *  4-Bit Formats (SBP4 and POLAR4) for Outlier Accommodation.
 *
 *  Directly inherits:
 *    - [P00E_NumberLineOps]       (canonical number-line primitives)
 *    - [P09J_SuperblockScale]     ([sb_num], [sb_pos], [sb_rebase], hoisting)
 *    - [P09L_SBP4AdaptiveConvert] ([sbp4_pack]/[sbp4_mag], [p22_pack]/[p22_rho]/[p22_th])
 *
 *  Contents:
 *    1. SBP superblock hoisting & 4-lane SIMD associativity.
 *    2. SBP4 (1-bit structural sign + 3-bit magnitude in [0, 7]) with
 *       superblock rebase to accommodate outliers without clipping or loss.
 *    3. POLAR4 (2-bit radial rho in [0, 3] + 2-bit phase theta in [0, 3])
 *       with radial superblock rebase to accommodate radial outliers and
 *       wrap-free phase decoding.
 *
 *  Zero non-SBP signed int8 Q8_0/Q8_K arithmetic.
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
Import ListNotations.
From SBP Require Import P00E_NumberLineOps P09J_SuperblockScale P09L_SBP4AdaptiveConvert.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. SBP Superblock Scale Hoisting & 4-Lane SIMD Determinism                *)
(* ------------------------------------------------------------------------- *)

(** Applying the superblock stride Q once outside the hot loop is exact. *)
Theorem sbp_quant_superblock_hoist : forall Q (xs : list sb_num),
  sb_sum_scaled Q xs = sb_sum_deltas xs + sb_sum_scales xs * Q.
Proof.
  intros Q xs. exact (sb_hoist_scale_out_of_loop Q xs).
Qed.

Theorem sbp_quant_block_gemm_hoist : forall Q (ws xs : list sb_num),
  sb_pos Q (mk_sb (sb_gemm_delta_dot ws xs) (sb_gemm_scale_dot ws xs))
  = sb_gemm_scaled_dot Q ws xs.
Proof.
  intros Q ws xs. exact (sb_gemm_hoisted_exact Q ws xs).
Qed.

Lemma sb_gemm_delta_dot_app : forall w1 x1 w2 x2,
  length w1 = length x1 ->
  sb_gemm_delta_dot (w1 ++ w2) (x1 ++ x2)
  = sb_gemm_delta_dot w1 x1 + sb_gemm_delta_dot w2 x2.
Proof.
  induction w1 as [| w w1' IH]; intros [| x x1'] w2 x2 Hlen; simpl in *; try lia.
  inversion Hlen as [Hlen']. rewrite (IH x1' w2 x2 Hlen'). lia.
Qed.

Theorem sbp_block_simd_4lane_exact : forall w0 x0 w1 x1 w2 x2 w3 x3,
  length w0 = length x0 ->
  length w1 = length x1 ->
  length w2 = length x2 ->
  sb_gemm_delta_dot (w0 ++ w1 ++ w2 ++ w3) (x0 ++ x1 ++ x2 ++ x3)
  = sb_gemm_delta_dot w0 x0 + sb_gemm_delta_dot w1 x1
    + sb_gemm_delta_dot w2 x2 + sb_gemm_delta_dot w3 x3.
Proof.
  intros w0 x0 w1 x1 w2 x2 w3 x3 H0 H1 H2.
  rewrite sb_gemm_delta_dot_app by exact H0.
  rewrite sb_gemm_delta_dot_app by exact H1.
  rewrite sb_gemm_delta_dot_app by exact H2.
  lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. SBP4 With Rebase for Outliers (1-bit sign + 3-bit mag + scale k)       *)
(* ------------------------------------------------------------------------- *)

Record sbp4_rebase_num : Type := mk_sbp4_r {
  s4_word  : Z;  (* 4-bit SBP4 nibble: bit 3 = sign, bits 0..2 = mag in [0, 7] *)
  s4_scale : Z   (* superblock rebase shift index k *)
}.

Definition sbp4_r_to_sb (x : sbp4_rebase_num) : sb_num :=
  mk_sb (sbp4_mag (s4_word x)) (s4_scale x).

Definition sbp4_r_pos (Q : Z) (x : sbp4_rebase_num) : Z :=
  sb_pos Q (sbp4_r_to_sb x).

(** Rebase an SBP4 magnitude [m] by superblock stride [Q = 8] so any
    nonnegative outlier [m >= 0] fits losslessly into a 3-bit magnitude [0, 7]
    plus a superblock rebase count [k = m / 8]. *)
Definition SBP4_MAG_RADIX : Z := 8.

Definition sbp4_encode_outlier (is_pos : bool) (m base_scale : Z) : sbp4_rebase_num :=
  let k := m / SBP4_MAG_RADIX in
  let r := m mod SBP4_MAG_RADIX in
  mk_sbp4_r (sbp4_pack is_pos r) (base_scale + k).

Theorem sbp4_outlier_fits_nibble : forall is_pos m base_scale,
  0 <= s4_word (sbp4_encode_outlier is_pos m base_scale) <= SBP4_MASK_Z /\
  0 <= sbp4_mag (s4_word (sbp4_encode_outlier is_pos m base_scale)) <= 7 /\
  sbp4_is_pos (s4_word (sbp4_encode_outlier is_pos m base_scale)) = is_pos.
Proof.
  intros is_pos m bs; unfold sbp4_encode_outlier; simpl.
  pose proof (Z.mod_pos_bound m SBP4_MAG_RADIX ltac:(unfold SBP4_MAG_RADIX; lia)) as Hr.
  unfold SBP4_MAG_RADIX in Hr.
  assert (Hr' : 0 <= m mod 8 <= 7) by lia.
  destruct (sbp4_pack_unpack_exact is_pos (m mod 8) Hr') as [Hp Hm].
  unfold SBP4_MAG_RADIX.
  repeat split.
  - exact (proj1 (sbp4_pack_range is_pos (m mod 8) Hr')).
  - exact (proj2 (sbp4_pack_range is_pos (m mod 8) Hr')).
  - rewrite Hm; lia.
  - rewrite Hm; lia.
  - exact Hp.
Qed.

(** Zero-loss outlier theorem: encoding any outlier magnitude [m] via rebase
    preserves its exact unified number-line position [m + base_scale * 8]. *)
Theorem sbp4_outlier_rebase_exact : forall is_pos m base_scale,
  sbp4_r_pos SBP4_MAG_RADIX (sbp4_encode_outlier is_pos m base_scale)
  = m + base_scale * SBP4_MAG_RADIX.
Proof.
  intros is_pos m bs.
  unfold sbp4_r_pos, sbp4_r_to_sb, sb_pos, sbp4_encode_outlier; simpl.
  pose proof (Z.mod_pos_bound m SBP4_MAG_RADIX ltac:(unfold SBP4_MAG_RADIX; lia)) as Hr.
  unfold SBP4_MAG_RADIX in *.
  assert (Hr' : 0 <= m mod 8 <= 7) by lia.
  destruct (sbp4_pack_unpack_exact is_pos (m mod 8) Hr') as [_ Hm].
  rewrite Hm.
  pose proof (Z.div_mod m 8 ltac:(lia)) as Hdm.
  lia.
Qed.

(** Carry-free sign reflection on a rebased SBP4 value flips sign while
    preserving both the stored magnitude and exact superblock position. *)
Theorem sbp4_rebase_reflect_preserves_pos : forall Q x,
  0 <= s4_word x <= SBP4_MASK_Z ->
  let rx := mk_sbp4_r (SBP4_MASK_Z - s4_word x) (s4_scale x) in
  sbp4_is_pos (s4_word rx) = negb (sbp4_is_pos (s4_word x)) /\
  sbp4_r_pos Q rx = sbp4_r_pos Q x.
Proof.
  intros Q [w s] Hw rx.
  cbn [s4_word s4_scale] in Hw.
  destruct (sbp4_reflect_flips_sign_preserves_mag w Hw) as [Hs Hm].
  split.
  - exact Hs.
  - unfold rx, sbp4_r_pos, sbp4_r_to_sb, sb_pos.
    cbn [s4_word s4_scale sb_delta sb_scale].
    rewrite Hm; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. POLAR4 With Rebase for Outliers (2-bit rho + 2-bit theta + scale kr)   *)
(* ------------------------------------------------------------------------- *)

Record polar4_rebase_num : Type := mk_polar4_r {
  p4_word  : Z;  (* 4-bit Polar 2:2 nibble: rho in [0, 3], theta in [0, 3] *)
  p4_scale : Z   (* radial superblock rebase shift index kr *)
}.

Definition polar4_r_to_sb (x : polar4_rebase_num) : sb_num :=
  mk_sb (p22_rho (p4_word x)) (p4_scale x).

Definition polar4_r_pos (Q : Z) (x : polar4_rebase_num) : Z :=
  sb_pos Q (polar4_r_to_sb x).

Definition POLAR4_RHO_RADIX : Z := 4.

(** Rebase a POLAR4 radial outlier [rho] by radial stride [Q = 4] while
    keeping phase [theta] in [0, 3] (wrapped modulo 4). *)
Definition polar4_encode_outlier (rho theta base_scale : Z) : polar4_rebase_num :=
  let k := rho / POLAR4_RHO_RADIX in
  let r := rho mod POLAR4_RHO_RADIX in
  let t := theta mod POLAR4_RHO_RADIX in
  mk_polar4_r (p22_pack r t) (base_scale + k).

Theorem polar4_outlier_fits_nibble : forall rho theta base_scale,
  let x := polar4_encode_outlier rho theta base_scale in
  0 <= p4_word x < 16 /\
  0 <= p22_rho (p4_word x) < 4 /\
  0 <= p22_th (p4_word x) < 4.
Proof.
  intros rho theta bs x; unfold x, polar4_encode_outlier; simpl.
  pose proof (Z.mod_pos_bound rho POLAR4_RHO_RADIX ltac:(unfold POLAR4_RHO_RADIX; lia)) as Hr.
  pose proof (Z.mod_pos_bound theta POLAR4_RHO_RADIX ltac:(unfold POLAR4_RHO_RADIX; lia)) as Ht.
  unfold POLAR4_RHO_RADIX in Hr, Ht.
  destruct (p22_pack_unpack_exact (rho mod 4) (theta mod 4) Hr Ht) as [Hrho Hth].
  unfold POLAR4_RHO_RADIX.
  repeat split.
  - exact (proj1 (p22_pack_range (rho mod 4) (theta mod 4) Hr Ht)).
  - exact (proj2 (p22_pack_range (rho mod 4) (theta mod 4) Hr Ht)).
  - rewrite Hrho; lia.
  - rewrite Hrho; lia.
  - rewrite Hth; lia.
  - rewrite Hth; lia.
Qed.

(** Zero-loss radial outlier theorem: encoding any radial magnitude [rho] via
    rebase preserves its exact radial number-line position [rho + base_scale * 4]. *)
Theorem polar4_outlier_rebase_exact : forall rho theta base_scale,
  polar4_r_pos POLAR4_RHO_RADIX (polar4_encode_outlier rho theta base_scale)
  = rho + base_scale * POLAR4_RHO_RADIX.
Proof.
  intros rho theta bs.
  unfold polar4_r_pos, polar4_r_to_sb, sb_pos, polar4_encode_outlier; simpl.
  pose proof (Z.mod_pos_bound rho POLAR4_RHO_RADIX ltac:(unfold POLAR4_RHO_RADIX; lia)) as Hr.
  pose proof (Z.mod_pos_bound theta POLAR4_RHO_RADIX ltac:(unfold POLAR4_RHO_RADIX; lia)) as Ht.
  unfold POLAR4_RHO_RADIX in *.
  destruct (p22_pack_unpack_exact (rho mod 4) (theta mod 4) Hr Ht) as [Hrho _].
  rewrite Hrho.
  pose proof (Z.div_mod rho 4 ltac:(lia)) as Hdm.
  lia.
Qed.

(** Phase rotation on POLAR4 preserves the rebased radial magnitude exactly
    and wraps phase cleanly modulo 4 via [P00E_NumberLineOps.line_add_mod]. *)
Definition polar4_rotate_phase (dth : Z) (x : polar4_rebase_num) : polar4_rebase_num :=
  let r := p22_rho (p4_word x) in
  let t := line_add_mod 0 POLAR4_RHO_RADIX (p22_th (p4_word x)) dth in
  mk_polar4_r (p22_pack r t) (p4_scale x).

Theorem polar4_rotate_preserves_rho_and_pos : forall Q dth x,
  0 <= p22_rho (p4_word x) < 4 ->
  let rx := polar4_rotate_phase dth x in
  p22_rho (p4_word rx) = p22_rho (p4_word x) /\
  polar4_r_pos Q rx = polar4_r_pos Q x.
Proof.
  intros Q dth [w s] Hr rx.
  unfold rx, polar4_rotate_phase, polar4_r_pos, polar4_r_to_sb, sb_pos; simpl in *.
  pose proof (Z.mod_pos_bound (p22_th w + dth) POLAR4_RHO_RADIX
                ltac:(unfold POLAR4_RHO_RADIX; lia)) as Ht.
  rewrite line_add_mod_zero.
  unfold POLAR4_RHO_RADIX in *.
  destruct (p22_pack_unpack_exact (p22_rho w) ((p22_th w + dth) mod 4) Hr Ht) as [Hrho _].
  rewrite Hrho; split; reflexivity.
Qed.
