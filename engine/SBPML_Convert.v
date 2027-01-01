(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Convert.v — Verified bit-shift converters between SBP4, geometric SBP8,
    Polar16 (Wr=8, Wt=8), and dynamic-scale Polar8 (P00M_RebaseCylinder, Wr=4, Wt=4). *)

From Stdlib Require Import ZArith Lia List Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        P00H_SignMirrorPlane P00J_PolarMirrorCylinder
                        P00M_RebaseCylinder N02_RadialLogLine
                        N03_PhaseCircleLine N06_RebaseLine
                        SBPML_Formats SBPML_PolarOps.

Open Scope Z_scope.

(** ** 1. SBP4 <-> Geometric SBP8 converters (shift-by-3 displacement scaling) *)
Definition s4_to_s8 (w : Z) : Z :=
  if w =? 0 then 0 else if w =? 1 then 1 else if w =? 14 then 254 else if w =? 15 then 255
  else if S4_HALF <=? w then S8_ONE + Z.shiftl (s4_geo_disp w) 3
  else if 2 <=? w then s8_neg (S8_ONE + Z.shiftl (s4_geo_disp w) 3) else 0.

Definition s8_clamp_s4_pos (raw : Z) : Z :=
  if raw <? S4_HALF then S4_HALF else if S4_TOP <? raw then S4_TOP else raw.

Definition s8_to_s4_with_off (w soff : Z) : Z :=
  if w =? 0 then 0 else if w =? 1 then 1 else if w =? 254 then 14 else if w =? 255 then 15
  else let m := s8_clamp_s4_pos (S4_ONE + Z.shiftr (s8_geo_disp w - soff) 3) in
       if s8_is_pos w then m else s4_neg m.

Definition s8_max_abs_disp (ws : list Z) : Z :=
  fold_right (fun w acc => Z.max (if s8_is_sentinel w then 0 else s8_geo_disp w) acc) 0 ws.

Definition s8_blk_to_s4_blk (b : sbp8_blk32) : sbp4_blk32 :=
  let soff := Z.max 0 (s8_max_abs_disp (s8_ws b) - 8) in
  let hdr_off := Z.land (soff + Z.shiftl (s8_beta b) 5) 4095 in
  mk_sbp4_blk (hdr_pack 0 hdr_off) (map (fun w => s8_to_s4_with_off w soff) (s8_ws b)).

(** ** 2. Geometric SBP8 <-> Polar16 (real-axis embedding via N02 quarter shift) *)
Definition s8_to_p16 (w : Z) : Z :=
  if w =? 0 then p16_pack (0, 0) else if w =? 1 then p16_pack (1, 0)
  else if w =? 254 then p16_pack (254, 0) else if w =? 255 then p16_pack (255, 0)
  else if S8_HALF <=? w then p16_pack (Z.land (w - S8_GAP) 255, 0)
  else p16_pack (Z.land (s8_neg w - S8_GAP) 255, P16_HT).

Definition s8_clamp_pos (raw : Z) : Z :=
  if raw <? S8_HALF then S8_HALF else if S8_TOP <? raw then S8_TOP else raw.

Definition p16_to_s8 (w : Z) : Z :=
  let r := p16_rho w in let t := p16_theta w in
  if r =? 0 then 0 else if r =? 1 then 1 else if r =? 254 then 254 else if r =? 255 then 255
  else let pos_w := s8_clamp_pos (line_add 0 r S8_GAP) in
       if ((P16_QT <=? t) && (t <? P16_QT + P16_HT))%bool then s8_neg pos_w else pos_w.

(** ** 3. Polar16 <-> Dynamic-Scale Polar8 (P00M_RebaseCylinder transport) *)
Definition p16_to_p8_rcyl (w beta : Z) : rcyl :=
  let r := p16_rho w in let t := p16_theta w in
  if r =? 0 then ((0, 0), beta) else if r =? 1 then ((1, 0), beta)
  else if r =? 254 then ((14, 0), beta) else if r =? 255 then ((15, 0), beta)
  else let r4_raw := P8_HR + Z.shiftr (r - P16_HR) 4 in
       let '(r4, b') := p8_rebase_rho r4_raw beta in ((r4, Z.shiftr t 4), b').

Definition p8_rcyl_to_p16 (q : rcyl) : Z :=
  let r := rc_rho q in let t := rc_theta q in let b := rc_beta q in
  if r =? 0 then p16_pack (0, 0) else if r =? 1 then p16_pack (1, 0)
  else if r =? 14 then p16_pack (254, 0) else if r =? 15 then p16_pack (255, 0)
  else let r8_raw := P16_HR + Z.shiftl (r - P8_HR) 4 + Z.shiftl b 6 in
       let '(r8, _) := p16_rebase_rho r8_raw in p16_pack (r8, Z.shiftl t 4).

(** ** 4. Verified properties *)
Local Lemma land_255 : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof. intros x Hx; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; change (2 ^ 8) with 256; apply Z.mod_small; exact Hx. Qed.

Local Lemma s8_neg_finite : forall w, 2 <= w <= 253 -> s8_neg w = 255 - w.
Proof.
  intros w Hw; unfold s8_neg, sbp_neg, c_zero, c_nan, full; destruct s8_params_values as (_ & _ & HH & _); rewrite HH.
  destruct (Z.eqb_spec w 0); [lia |]; destruct (Z.eqb_spec w (2 * 128 - 1)); lia.
Qed.

Local Lemma s8_clamp_pos_id : forall x, 128 <= x <= 253 -> s8_clamp_pos x = x.
Proof.
  intros x Hx; unfold s8_clamp_pos; destruct s8_params_values as (_ & _ & HH & _ & _ & HT & _ & _); rewrite HH, HT.
  destruct (Z.ltb_spec x 128); [lia |]; destruct (Z.ltb_spec 253 x); lia.
Qed.

Local Lemma p16_rho_theta_pack : forall r t,
  0 <= r < 256 -> 0 <= t < 256 -> p16_rho (p16_pack (r, t)) = r /\ p16_theta (p16_pack (r, t)) = t.
Proof.
  intros r t Hr Ht; pose proof (p16_pack_unpack (r, t)) as H.
  unfold p16_unpack, is_cyl_code, is_rad_code, is_phase_code, P16_WR, P16_WT, Fr, Ft in H.
  cbn [fst snd] in H; specialize (H (conj Hr Ht)); injection H; auto.
Qed.

Theorem s4_to_s8_sentinels :
  s4_to_s8 0 = 0 /\ s4_to_s8 1 = 1 /\ s4_to_s8 14 = 254 /\ s4_to_s8 15 = 255.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem s4_to_s8_one : s4_to_s8 S4_ONE = S8_ONE.
Proof. vm_compute; reflexivity. Qed.

Theorem s4_to_s8_neg_equiv : forall w,
  (2 <= w <= 7 \/ 8 <= w <= 13) -> s4_to_s8 (s4_neg w) = s8_neg (s4_to_s8 w).
Proof.
  intros w Hw; assert (H : w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/
                           w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13) by lia.
  repeat (destruct H as [-> | H]; [vm_compute; reflexivity |]); subst; vm_compute; reflexivity.
Qed.

Theorem s8_to_p16_one : s8_to_p16 S8_ONE = p16_pack (P16_HR, 0).
Proof. vm_compute; reflexivity. Qed.

Theorem s8_to_p16_matches_N02 : forall w,
  128 <= w <= 253 -> p16_rho (s8_to_p16 w) = scalar_pos_to_polar_rho 8 w.
Proof.
  intros w Hw; unfold s8_to_p16, scalar_pos_to_polar_rho; destruct s8_params_values as (_ & _ & HH & _ & HG & _ & _ & _); rewrite HH, HG.
  repeat match goal with |- context [w =? ?y] => destruct (Z.eqb_spec w y); [lia |] end.
  destruct (Z.leb_spec 128 w); [| lia]; rewrite land_255 by lia; change (2 ^ 8) with 256; change (2 ^ (8 - 2)) with 64.
  rewrite Z.mod_small by lia; exact (proj1 (p16_rho_theta_pack (w - 64) 0 ltac:(lia) ltac:(lia))).
Qed.

Theorem p16_s8_roundtrip : forall w,
  (2 <= w <= 127 \/ 128 <= w <= 253) -> p16_to_s8 (s8_to_p16 w) = w.
Proof.
  intros w Hw; unfold s8_to_p16, p16_to_s8; destruct s8_params_values as (_ & _ & HH & _ & HG & _ & _ & _); rewrite HH, HG.
  change P16_QT with 64; change P16_HT with 128; repeat match goal with |- context [w =? ?y] => destruct (Z.eqb_spec w y); [lia |] end.
  destruct Hw as [Hneg | Hpos]; [destruct (Z.leb_spec 128 w); [lia |] | destruct (Z.leb_spec 128 w); [| lia]].
  - rewrite s8_neg_finite, land_255 by lia; destruct (p16_rho_theta_pack (255 - w - 64) 128 ltac:(lia) ltac:(lia)) as [Hr Ht].
    rewrite Hr, Ht; replace ((64 <=? 128) && (128 <? 64 + 128))%bool with true by reflexivity.
    repeat match goal with |- context [(255 - w - 64) =? ?y] => destruct (Z.eqb_spec (255 - w - 64) y); [lia |] end.
    unfold line_add, omul_raw; rewrite s8_clamp_pos_id, s8_neg_finite by lia; lia.
  - rewrite land_255 by lia; destruct (p16_rho_theta_pack (w - 64) 0 ltac:(lia) ltac:(lia)) as [Hr Ht].
    rewrite Hr, Ht; replace ((64 <=? 0) && (0 <? 64 + 128))%bool with false by reflexivity.
    repeat match goal with |- context [(w - 64) =? ?y] => destruct (Z.eqb_spec (w - 64) y); [lia |] end.
    unfold line_add, omul_raw; rewrite s8_clamp_pos_id by lia; lia.
Qed.

Theorem p8_p16_roundtrip_zero_beta : forall r t,
  2 <= r <= 13 -> 0 <= t < 16 -> p16_to_p8_rcyl (p8_rcyl_to_p16 ((r, t), 0)) 0 = ((r, t), 0).
Proof.
  intros r t Hr Ht; unfold p8_rcyl_to_p16, p16_to_p8_rcyl, rc_rho, rc_theta, rc_beta, rc_cyl; cbn [fst snd].
  change P16_HR with 128; change P8_HR with 8; repeat match goal with |- context [r =? ?y] => destruct (Z.eqb_spec r y); [lia |] end.
  assert (Hsh_r : Z.shiftl (r - 8) 4 = 16 * (r - 8)) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 4) with 16; lia).
  assert (Hsh_t : Z.shiftl t 4 = 16 * t) by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 4) with 16; lia).
  rewrite Z.shiftl_0_l, Z.add_0_r.
  assert (Hreb16 : p16_rebase_rho (128 + Z.shiftl (r - 8) 4) = (128 + Z.shiftl (r - 8) 4, 0)) by
    (unfold p16_rebase_rho, p16_rebase_step; rewrite Hsh_r;
     repeat match goal with |- context [?x <=? ?y] => destruct (Z.leb_spec x y); [lia |] end; reflexivity).
  rewrite Hreb16; destruct (p16_rho_theta_pack (128 + Z.shiftl (r - 8) 4) (Z.shiftl t 4) ltac:(lia) ltac:(lia)) as [Hr16 Ht16].
  rewrite Hr16, Ht16; repeat match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y); [lia |] end.
  replace (128 + Z.shiftl (r - 8) 4 - 128) with (Z.shiftl (r - 8) 4) by lia.
  rewrite !Z.shiftr_shiftl_l by lia; rewrite Z.sub_diag, !Z.shiftl_0_r; replace (8 + (r - 8)) with r by lia.
  assert (Hreb8 : p8_rebase_rho r 0 = (r, 0)) by
    (unfold p8_rebase_rho, p8_rebase_step;
     repeat match goal with |- context [?x <=? ?y] => destruct (Z.leb_spec x y); [lia |] end; reflexivity).
  rewrite Hreb8; reflexivity.
Qed.
