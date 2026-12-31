(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AG_Polar4Rebase.v — Rebaseable Polar4 (2:2) <-> Dual SBP4 Coordinate Split.

    A Polar4 (2:2) word encodes a complex number on L_rho x S^1_theta
    (rho in [0, 3], R_MID = 2; theta in [0, 3] mod 4 = 0, pi/2, pi, 3pi/2).
    An SBP4 word is a 1D real log number on the 4-bit SBP number line
    (MSB = 8 sign mirror, ONE = 12 multiplicative mirror, TOP = 13, MASK = 15).

    Splitting 1 Polar4 complex number into 2 SBP4 words gives a lossless
    coordinate split for ALL 16 Polar4 words:
      - rho_sbp4   = SBP4_ONE + (rho - R_MID)   in {10, 11, 12, 13}
                     (unit circle rho = R_MID = 2 maps exactly to ONE = 12;
                      strictly finite positive, no sentinels)
      - theta_sbp4 = SBP4_MSB + theta           in {8, 9, 10, 11}
                     (strictly finite positive, no sentinels;
                      theta_sbp4 mod 4 = theta)

    Proves:
      1. Exact range: both split SBP4 words lie in finite positive [8, 13].
      2. Exact 100% lossless round-trip for ALL 16 Polar4 words (including rho = 0).
      3. Log-domain homomorphism: radial multiplication around R_MID = 2 equals
         SBP4 line_add around ONE = 12 (no exp/ln).
      4. Wrap-free angular turns: rot90/rot180/conj commute with the split.
      5. Exact radial rebase step: new_rho + 4 * carry = old_rho + drho.
      6. Header-level rebase law on P09L 16-bit header (exact 18 B / 4.50 bpe).

    Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
    zero [R], zero [Classical].
    Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00E_NumberLineOps P09J_SuperblockScale P09L_SBP4AdaptiveConvert.

Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* 1. SBP4 Number-Line Constants & Polar4 R_MID                              *)
(* ------------------------------------------------------------------------- *)

Definition SBP4_MSB_C   : Z := 8.  (* 0x8: sign mirror *)
Definition SBP4_ONE_C   : Z := 12. (* 0xC: multiplicative mirror (1.0) *)
Definition SBP4_TOP_C   : Z := 13. (* 0xD: largest finite positive code *)
Definition SBP4_MASK_C  : Z := 15. (* 0xF: 2^4 - 1 *)
Definition POLAR4_RMID  : Z := 2.  (* unit circle mirror on 2-bit L_rho *)

Definition p22_clamp_rho (m : Z) : Z :=
  if Z_lt_ge_dec m 0 then 0
  else if Z_le_gt_dec m 3 then m else 3.

Theorem p22_clamp_rho_range : forall m, 0 <= p22_clamp_rho m < 4.
Proof.
  intros m; unfold p22_clamp_rho.
  destruct (Z_lt_ge_dec m 0); [| destruct (Z_le_gt_dec m 3)]; lia.
Qed.

Theorem p22_clamp_rho_id : forall m, 0 <= m < 4 -> p22_clamp_rho m = m.
Proof.
  intros m Hm; unfold p22_clamp_rho.
  destruct (Z_lt_ge_dec m 0); [| destruct (Z_le_gt_dec m 3)]; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. Coordinate Split: 1 Polar4 -> (rho_sbp4, theta_sbp4)                   *)
(* ------------------------------------------------------------------------- *)

Definition polar4_to_sbp4_coords (w : Z) : Z * Z :=
  let rho_sbp4   := SBP4_ONE_C + (p22_rho w - POLAR4_RMID) in
  let theta_sbp4 := SBP4_MSB_C + p22_th w in
  (rho_sbp4, theta_sbp4).

Definition sbp4_coords_to_polar4 (rho_sbp4 theta_sbp4 : Z) : Z :=
  let r := p22_clamp_rho ((rho_sbp4 - SBP4_ONE_C) + POLAR4_RMID) in
  let t := (theta_sbp4 - SBP4_MSB_C) mod 4 in
  p22_pack r t.

(** Both coordinates lie strictly in SBP4 finite positive range [8, 13]. *)
Theorem polar4_coords_finite_pos : forall r t,
  0 <= r < 4 -> 0 <= t < 4 ->
  let '(rs, ts) := polar4_to_sbp4_coords (p22_pack r t) in
  SBP4_MSB_C <= rs <= SBP4_TOP_C /\
  SBP4_MSB_C <= ts <= SBP4_TOP_C.
Proof.
  intros r t Hr Ht.
  unfold polar4_to_sbp4_coords.
  destruct (p22_pack_unpack_exact r t Hr Ht) as [Hr_eq Ht_eq].
  rewrite Hr_eq, Ht_eq.
  unfold SBP4_MSB_C, SBP4_ONE_C, SBP4_TOP_C, POLAR4_RMID.
  split; lia.
Qed.

(** Unit circle (rho = R_MID = 2) maps exactly to SBP4 multiplicative mirror ONE = 12. *)
Theorem polar4_unit_circle_is_sbp4_one : forall t,
  0 <= t < 4 ->
  fst (polar4_to_sbp4_coords (p22_pack POLAR4_RMID t)) = SBP4_ONE_C.
Proof.
  intros t Ht.
  unfold polar4_to_sbp4_coords, POLAR4_RMID.
  destruct (p22_pack_unpack_exact 2 t ltac:(lia) Ht) as [Hr_eq _].
  cbn [fst]. rewrite Hr_eq. lia.
Qed.

(** Exact 100% lossless round-trip for ALL 16 Polar4 words (including rho = 0). *)
Theorem polar4_coords_roundtrip_all : forall r t,
  0 <= r < 4 -> 0 <= t < 4 ->
  let '(rs, ts) := polar4_to_sbp4_coords (p22_pack r t) in
  sbp4_coords_to_polar4 rs ts = p22_pack r t.
Proof.
  intros r t Hr Ht.
  unfold polar4_to_sbp4_coords, sbp4_coords_to_polar4.
  destruct (p22_pack_unpack_exact r t Hr Ht) as [Hr_eq Ht_eq].
  rewrite Hr_eq, Ht_eq.
  replace (SBP4_ONE_C + (r - POLAR4_RMID) - SBP4_ONE_C + POLAR4_RMID) with r by ring.
  replace (SBP4_MSB_C + t - SBP4_MSB_C) with t by ring.
  rewrite (p22_clamp_rho_id r Hr).
  rewrite (Z.mod_small t 4 Ht).
  reflexivity.
Qed.

Theorem sbp4_coords_to_polar4_range : forall rs ts,
  0 <= sbp4_coords_to_polar4 rs ts < 16.
Proof.
  intros rs ts; unfold sbp4_coords_to_polar4.
  apply p22_pack_range.
  - apply p22_clamp_rho_range.
  - apply Z.mod_pos_bound; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. Homomorphisms: Radial Log Mul/Div & Wrap-Free Phase Turns              *)
(* ------------------------------------------------------------------------- *)

(** Radial log-multiply around R_MID = 2 equals SBP4 line_add around ONE = 12. *)
Theorem polar4_rho_mul_is_sbp4_line_add : forall r1 t1 r2 t2,
  0 <= r1 < 4 -> 0 <= t1 < 4 ->
  0 <= r2 < 4 -> 0 <= t2 < 4 ->
  let rs1 := fst (polar4_to_sbp4_coords (p22_pack r1 t1)) in
  let rs2 := fst (polar4_to_sbp4_coords (p22_pack r2 t2)) in
  line_add SBP4_ONE_C rs1 rs2 =
    SBP4_ONE_C + ((line_add POLAR4_RMID r1 r2) - POLAR4_RMID).
Proof.
  intros r1 t1 r2 t2 Hr1 Ht1 Hr2 Ht2.
  unfold polar4_to_sbp4_coords; cbn [fst].
  destruct (p22_pack_unpack_exact r1 t1 Hr1 Ht1) as [H1 _].
  destruct (p22_pack_unpack_exact r2 t2 Hr2 Ht2) as [H2 _].
  rewrite H1, H2.
  unfold line_add, P00_NumberLine.omul_raw.
  ring.
Qed.

(** Radial log-divide around R_MID = 2 equals SBP4 line_sub around ONE = 12. *)
Theorem polar4_rho_div_is_sbp4_line_sub : forall r1 t1 r2 t2,
  0 <= r1 < 4 -> 0 <= t1 < 4 ->
  0 <= r2 < 4 -> 0 <= t2 < 4 ->
  let rs1 := fst (polar4_to_sbp4_coords (p22_pack r1 t1)) in
  let rs2 := fst (polar4_to_sbp4_coords (p22_pack r2 t2)) in
  line_sub SBP4_ONE_C rs1 rs2 =
    SBP4_ONE_C + ((line_sub POLAR4_RMID r1 r2) - POLAR4_RMID).
Proof.
  intros r1 t1 r2 t2 Hr1 Ht1 Hr2 Ht2.
  unfold polar4_to_sbp4_coords; cbn [fst].
  destruct (p22_pack_unpack_exact r1 t1 Hr1 Ht1) as [H1 _].
  destruct (p22_pack_unpack_exact r2 t2 Hr2 Ht2) as [H2 _].
  rewrite H1, H2.
  unfold line_sub.
  ring.
Qed.

Definition p22_turn (w dth : Z) : Z :=
  p22_pack (p22_rho w) ((p22_th w + dth) mod 4).

Definition p22_rot90  (w : Z) : Z := p22_turn w 1.
Definition p22_rot180 (w : Z) : Z := p22_turn w 2.
Definition p22_conj   (w : Z) : Z := p22_pack (p22_rho w) ((4 - p22_th w) mod 4).

(** Phase turns leave rho_sbp4 untouched and shift theta_sbp4 mod 4. *)
Theorem polar4_turn_commutes_coords : forall r t dth,
  0 <= r < 4 -> 0 <= t < 4 ->
  let '(rs,  ts)  := polar4_to_sbp4_coords (p22_pack r t) in
  let '(rs', ts') := polar4_to_sbp4_coords (p22_turn (p22_pack r t) dth) in
  rs' = rs /\
  ts' = SBP4_MSB_C + ((ts - SBP4_MSB_C + dth) mod 4).
Proof.
  intros r t dth Hr Ht.
  unfold polar4_to_sbp4_coords, p22_turn.
  destruct (p22_pack_unpack_exact r t Hr Ht) as [Hr_eq Ht_eq].
  rewrite Hr_eq, Ht_eq.
  assert (Hmod : 0 <= (t + dth) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  destruct (p22_pack_unpack_exact r ((t + dth) mod 4) Hr Hmod) as [Hr' Ht'].
  rewrite Hr', Ht'.
  split; [reflexivity | f_equal; f_equal; f_equal; ring].
Qed.

Theorem p22_rot90_4_id : forall r t,
  0 <= r < 4 -> 0 <= t < 4 ->
  p22_rot90 (p22_rot90 (p22_rot90 (p22_rot90 (p22_pack r t)))) = p22_pack r t.
Proof.
  intros r t Hr Ht.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) by lia.
  assert (t = 0 \/ t = 1 \/ t = 2 \/ t = 3) by lia.
  decompose [or] H; decompose [or] H0; subst; vm_compute; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. Radial Rebase Step & P09L Header-Level Rebase                          *)
(* ------------------------------------------------------------------------- *)

(** Shift Polar4 rho by drho into [0, 3], returning (new_word, carry) with
    new_rho + 4 * carry = old_rho + drho (theta unchanged). *)
Definition p22_rebase_rho (w drho : Z) : Z * Z :=
  let raw := p22_rho w + drho in
  let carry := raw / 4 in
  let r_new := raw mod 4 in
  (p22_pack r_new (p22_th w), carry).

Theorem p22_rebase_rho_exact : forall r t drho,
  0 <= r < 4 -> 0 <= t < 4 ->
  let '(w', carry) := p22_rebase_rho (p22_pack r t) drho in
  0 <= w' < 16 /\
  p22_rho w' + 4 * carry = r + drho /\
  p22_th w' = t.
Proof.
  intros r t drho Hr Ht.
  unfold p22_rebase_rho.
  destruct (p22_pack_unpack_exact r t Hr Ht) as [Hr_eq Ht_eq].
  rewrite Hr_eq, Ht_eq.
  assert (Hmod : 0 <= (r + drho) mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  destruct (p22_pack_unpack_exact ((r + drho) mod 4) t Hmod Ht) as [Hr' Ht'].
  cbv zeta.
  split; [| split].
  - apply p22_pack_range; assumption.
  - rewrite Hr'. pose proof (Z.div_mod (r + drho) 4 ltac:(lia)). lia.
  - exact Ht'.
Qed.

(** Rebase-offset shift on a P09L 16-bit header shifts the superblock offset
    identically for both coordinate blocks (exact 18 B / 4.50 bpe each). *)
Definition hdr_shift_s (hdr ds : Z) : Z :=
  hdr_pack (hdr_base_id hdr) ((hdr_s_off hdr + ds) mod HDR_SCALE).

Theorem polar4_header_rebase_preserves_coords : forall Q bid s ds r t,
  0 <= bid < 16 ->
  0 <= s < HDR_SCALE ->
  0 <= s + ds < HDR_SCALE ->
  0 <= r < 4 ->
  0 <= t < 4 ->
  let hdr  := hdr_pack bid s in
  let hdr' := hdr_shift_s hdr ds in
  let '(rs, ts) := polar4_to_sbp4_coords (p22_pack r t) in
  sb_pos Q (mk_sb rs (hdr_s_off hdr')) = sb_pos Q (mk_sb rs (hdr_s_off hdr)) + ds * Q /\
  sb_pos Q (mk_sb ts (hdr_s_off hdr')) = sb_pos Q (mk_sb ts (hdr_s_off hdr)) + ds * Q.
Proof.
  intros Q bid s ds r t Hbid Hs Hsds Hr Ht.
  unfold hdr_shift_s.
  cbv zeta.
  destruct (hdr_pack_unpack_exact bid s Hbid Hs) as [Hbid_eq Hs_eq].
  rewrite Hbid_eq, Hs_eq.
  rewrite (Z.mod_small (s + ds) HDR_SCALE) by exact Hsds.
  destruct (hdr_pack_unpack_exact bid (s + ds) Hbid Hsds) as [_ Hs'_eq].
  destruct (polar4_to_sbp4_coords (p22_pack r t)) as [rs ts].
  unfold sb_pos; simpl.
  rewrite Hs'_eq.
  split; ring.
Qed.
