(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_Nonlin.v — Polar16 (Wr=8, Wt=8) Non-Linear Functions:
    Softmax, RMSNorm, LayerNorm, and S^1 phase-mapped activations
    (tanh, softcap, sigmoid, SiLU, SwiGLU, GELU, GeGLU, ReLU). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder N02_RadialLogLine
                        N03_PhaseCircleLine SBPML_PolarOps.

Open Scope Z_scope.

(** 1. Radial Clamping & Polar16 Softmax *)
Definition p16_clamp_rad (r lo hi : Z) : Z :=
  if r <? lo then lo else if hi <? r then hi else r.

Definition p16_softmax_shift (x x_max : Z) : Z :=
  if p16_is_sentinel x then x
  else p16_pack (p16_clamp_rad (line_sub P16_HR (p16_rho x) (p16_rho x_max)) 2 P16_HR, 0).

Definition p16_softmax_accum_hs (sum_w g_w k : Z) : Z * Z :=
  if p16_rho sum_w =? 0 then (g_w, 0)
  else if p16_rho g_w =? 0 then (sum_w, 0)
  else let rs := P16_HR + Z.shiftr (p16_rho sum_w - P16_HR) k in
       let rg := P16_HR + Z.shiftr (p16_rho g_w - P16_HR) k in
       let raw := P16_HR + Z.shiftl (line_add P16_HR rs rg - P16_HR) k in
       let '(r', db) := p16_rebase_rho raw in (p16_pack (r', 0), db).

Definition p16_softmax_norm (g_w sum_w : Z) : Z * Z := p16_div_rebased g_w sum_w.

(** 2. Polar16 RMSNorm & LayerNorm *)
Definition p16_rad_sq (w : Z) : Z * Z :=
  if p16_is_sentinel w then (w, 0)
  else let raw := P16_HR + Z.shiftl (p16_rho w - P16_HR) 1 in
       let '(r', db) := p16_rebase_rho raw in (p16_pack (r', 0), db).

Definition p16_rmsnorm_inv_rms (mean_sq_w : Z) : Z := p16_recip (p16_sqrt mean_sq_w).

Definition p16_rmsnorm_scale (x inv_rms gamma : Z) : Z * Z :=
  let '(t, db1) := p16_mul_rebased x inv_rms in
  let '(y, db2) := p16_mul_rebased t gamma in (y, db1 + db2).

Definition p16_layernorm_center (x mean : Z) : Z :=
  if p16_is_sentinel x then x
  else p16_pack (p16_clamp_rad (line_sub P16_HR (p16_rho x) (p16_rho mean)) 2 P16_RTOP, p16_theta x).

(** 3. Polar16 S^1 Phase-Mapped Activations *)
Definition p16_clamp_qtr (d : Z) : Z := p16_clamp_rad d 0 (P16_QT - 1).
Definition p16_is_neg_half (t : Z) : bool := ((P16_QT <=? t) && (t <? P16_QT + P16_HT))%bool.

Definition p16_tanh (w : Z) : Z :=
  if p16_is_sentinel w then w
  else let r := p16_rho w in let t := p16_theta w in
       let sat := p16_clamp_qtr (Z.shiftr r 2) in
       let r_out := P16_HR - (P16_QT - 1 - sat) in
       p16_pack (r_out, if p16_is_neg_half t then P16_HT else 0).

Definition p16_softcap (w cap_r : Z) : Z :=
  if p16_is_sentinel w then w
  else let r := p16_rho w in let t := p16_theta w in
       let sat := p16_clamp_qtr (Z.shiftr r 2) in
       let cap := p16_clamp_rad cap_r 66 P16_RTOP in
       let r_out := cap - (P16_QT - 1 - sat) in
       p16_pack (r_out, if p16_is_neg_half t then P16_HT else 0).

Definition p16_sigmoid (w : Z) : Z :=
  if p16_is_sentinel w then (if p16_rho w =? 0 then p16_pack (P16_HR - 32, 0) else w)
  else let r := p16_rho w in let t := p16_theta w in
       let sat := p16_clamp_rad (Z.shiftr r 3) 0 31 in
       let r_out := if p16_is_neg_half t then (P16_HR - 32) - sat else (P16_HR - 32) + sat in
       p16_pack (r_out, 0).

Definition p16_silu (w : Z) : Z * Z := p16_mul_rebased w (p16_sigmoid w).

Definition p16_swiglu (gate up : Z) : Z * Z :=
  let '(sg, db1) := p16_silu gate in
  let '(y, db2) := p16_mul_rebased sg up in (y, db1 + db2).

Definition p16_gelu (w : Z) : Z * Z :=
  let w_s := if p16_is_sentinel w then w
             else p16_pack (p16_clamp_rad (line_add P16_HR (p16_rho w) (P16_HR + 16)) 2 P16_RTOP, p16_theta w) in
  p16_mul_rebased w (p16_sigmoid w_s).

Definition p16_geglu (gate up : Z) : Z * Z :=
  let '(gg, db1) := p16_gelu gate in
  let '(y, db2) := p16_mul_rebased gg up in (y, db1 + db2).

Definition p16_relu (w : Z) : Z :=
  if p16_is_sentinel w then (if p16_rho w =? 1 then 0 else w)
  else if p16_is_neg_half (p16_theta w) then 0 else w.

(** 4. Verified Properties *)
Local Lemma p16_rho_range : forall w, 0 <= p16_rho w < 256.
Proof.
  intro w; unfold p16_rho; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia.
Qed.

Local Lemma p16_pack_rho_theta : forall r t, 0 <= r < 256 -> 0 <= t < 256 ->
  p16_rho (p16_pack (r, t)) = r /\ p16_theta (p16_pack (r, t)) = t.
Proof.
  intros r t Hr Ht; assert (Hc : is_cyl_code P16_WR P16_WT (r, t))
    by (unfold is_cyl_code, is_rad_code, is_phase_code, P16_WR, P16_WT, Fr, Ft; cbn; lia).
  pose proof (p16_pack_unpack (r, t) Hc) as H; unfold p16_unpack in H; injection H; intros; split; assumption.
Qed.

Local Lemma p16_clamp_rad_bounds : forall r lo hi, lo <= hi -> lo <= p16_clamp_rad r lo hi <= hi.
Proof.
  intros r lo hi H; unfold p16_clamp_rad; destruct (Z.ltb_spec r lo); [lia |]; destruct (Z.ltb_spec hi r); lia.
Qed.

Local Lemma p16_neg_real_step : forall w r_out, 0 <= r_out < 256 ->
  (p16_theta w = 0 \/ p16_theta w = P16_HT) ->
  p16_rho (p16_neg w) = p16_rho w /\
  p16_pack (r_out, if p16_is_neg_half (p16_theta (p16_neg w)) then P16_HT else 0) =
  p16_neg (p16_pack (r_out, if p16_is_neg_half (p16_theta w) then P16_HT else 0)).
Proof.
  intros w r_out Hro [Ht | Ht]; unfold p16_neg, p16_neg_pt, p16_unpack, cyl_not_neg; rewrite Ht; cbn [fst snd].
  - change (not_msb P16_WT 0) with P16_HT; change (p16_is_neg_half 0) with false.
    destruct (p16_pack_rho_theta (p16_rho w) P16_HT (p16_rho_range w) ltac:(change P16_HT with 128; lia)) as [Hr' Ht'].
    destruct (p16_pack_rho_theta r_out 0 Hro ltac:(lia)) as [Hro' Hto'].
    rewrite Hr', Ht', Hro', Hto'; change (p16_is_neg_half P16_HT) with true; change (not_msb P16_WT 0) with P16_HT; auto.
  - change (not_msb P16_WT P16_HT) with 0; change (p16_is_neg_half P16_HT) with true.
    destruct (p16_pack_rho_theta (p16_rho w) 0 (p16_rho_range w) ltac:(lia)) as [Hr' Ht'].
    destruct (p16_pack_rho_theta r_out P16_HT Hro ltac:(change P16_HT with 128; lia)) as [Hro' Hto'].
    rewrite Hr', Ht', Hro', Hto'; change (p16_is_neg_half 0) with false; change (not_msb P16_WT P16_HT) with 0; auto.
Qed.

Local Lemma p16_finite_not_sentinel : forall w, 2 <= p16_rho w <= 253 -> p16_is_sentinel w = false.
Proof.
  intros w H; unfold p16_is_sentinel; cbv zeta.
  destruct (Z.eqb_spec (p16_rho w) 0), (Z.eqb_spec (p16_rho w) 1),
           (Z.eqb_spec (p16_rho w) 254), (Z.eqb_spec (p16_rho w) 255); try lia; reflexivity.
Qed.

Theorem p16_softmax_shift_self_unit : forall x,
  2 <= p16_rho x <= 253 -> p16_rho (p16_softmax_shift x x) = P16_HR.
Proof.
  intros x Hx; unfold p16_softmax_shift; rewrite (p16_finite_not_sentinel x Hx), line_sub_self; vm_compute; reflexivity.
Qed.

Theorem p16_softmax_norm_self_unit : forall g,
  2 <= p16_rho g <= 253 -> p16_rho (fst (p16_softmax_norm g g)) = P16_HR.
Proof.
  intros g Hg; unfold p16_softmax_norm, p16_div_rebased.
  destruct (Z.eqb_spec (p16_rho g) 0); [lia |]; rewrite !line_sub_self; vm_compute; reflexivity.
Qed.

Theorem p16_tanh_odd : forall w,
  0 <= w < 65536 -> (p16_theta w = 0 \/ p16_theta w = P16_HT) ->
  ~ (p16_is_sentinel w = true) -> p16_tanh (p16_neg w) = p16_neg (p16_tanh w).
Proof.
  intros w _ Ht Hns; set (sat := p16_clamp_qtr (Z.shiftr (p16_rho w) 2)).
  assert (Hsat : 0 <= sat <= 63) by (unfold sat, p16_clamp_qtr; change (P16_QT - 1) with 63; apply p16_clamp_rad_bounds; lia).
  set (r_out := P16_HR - (P16_QT - 1 - sat)).
  assert (Hro : 0 <= r_out < 256) by (unfold r_out; change P16_HR with 128; change P16_QT with 64; lia).
  destruct (p16_neg_real_step w r_out Hro Ht) as [Hrn Hodd].
  assert (Hsf : p16_is_sentinel w = false) by (destruct (p16_is_sentinel w); [contradiction | reflexivity]).
  assert (Hsfn : p16_is_sentinel (p16_neg w) = false) by (unfold p16_is_sentinel in *; rewrite Hrn; exact Hsf).
  unfold p16_tanh; rewrite Hsf, Hsfn, Hrn; exact Hodd.
Qed.

Theorem p16_tanh_bounded_disk : forall w,
  p16_is_sentinel w = false -> 2 <= p16_rho (p16_tanh w) <= P16_HR.
Proof.
  intros w Hsf; unfold p16_tanh; rewrite Hsf.
  set (sat := p16_clamp_qtr (Z.shiftr (p16_rho w) 2)).
  assert (Hsat : 0 <= sat <= 63) by (unfold sat, p16_clamp_qtr; change (P16_QT - 1) with 63; apply p16_clamp_rad_bounds; lia).
  set (r_out := P16_HR - (P16_QT - 1 - sat)).
  assert (Hro : 2 <= r_out <= P16_HR) by (unfold r_out; change P16_HR with 128; change P16_QT with 64; lia).
  destruct (p16_pack_rho_theta r_out (if p16_is_neg_half (p16_theta w) then P16_HT else 0)
    ltac:(change P16_HR with 128 in Hro; lia) ltac:(destruct (p16_is_neg_half _); [change P16_HT with 128 |]; lia)) as [Hr _].
  rewrite Hr; exact Hro.
Qed.

Theorem p16_softcap_odd : forall w cap_r,
  0 <= w < 65536 -> (p16_theta w = 0 \/ p16_theta w = P16_HT) ->
  ~ (p16_is_sentinel w = true) -> p16_softcap (p16_neg w) cap_r = p16_neg (p16_softcap w cap_r).
Proof.
  intros w cap_r _ Ht Hns; set (sat := p16_clamp_qtr (Z.shiftr (p16_rho w) 2)).
  assert (Hsat : 0 <= sat <= 63) by (unfold sat, p16_clamp_qtr; change (P16_QT - 1) with 63; apply p16_clamp_rad_bounds; lia).
  set (cap := p16_clamp_rad cap_r 66 P16_RTOP).
  assert (Hcap : 66 <= cap <= 253)
    by (unfold cap; change P16_RTOP with 253; apply p16_clamp_rad_bounds; lia).
  set (r_out := cap - (P16_QT - 1 - sat)).
  assert (Hro : 0 <= r_out < 256) by (unfold r_out; change P16_QT with 64; lia).
  destruct (p16_neg_real_step w r_out Hro Ht) as [Hrn Hodd].
  assert (Hsf : p16_is_sentinel w = false) by (destruct (p16_is_sentinel w); [contradiction | reflexivity]).
  assert (Hsfn : p16_is_sentinel (p16_neg w) = false) by (unfold p16_is_sentinel in *; rewrite Hrn; exact Hsf).
  unfold p16_softcap; rewrite Hsf, Hsfn, Hrn; exact Hodd.
Qed.

Theorem p16_sigmoid_pos_ray : forall w,
  p16_is_sentinel w = false ->
  p16_theta (p16_sigmoid w) = 0 /\ 2 <= p16_rho (p16_sigmoid w) <= P16_HR.
Proof.
  intros w Hsf; unfold p16_sigmoid; rewrite Hsf.
  set (sat := p16_clamp_rad (Z.shiftr (p16_rho w) 3) 0 31).
  assert (Hsat : 0 <= sat <= 31) by (unfold sat; apply p16_clamp_rad_bounds; lia).
  set (r_out := if p16_is_neg_half (p16_theta w) then (P16_HR - 32) - sat else (P16_HR - 32) + sat).
  assert (Hro : 2 <= r_out <= P16_HR) by (unfold r_out; change P16_HR with 128; destruct (p16_is_neg_half _); lia).
  destruct (p16_pack_rho_theta r_out 0 ltac:(change P16_HR with 128 in Hro; lia) ltac:(lia)) as [Hr Ht].
  rewrite Hr, Ht; split; [reflexivity | exact Hro].
Qed.

Theorem p16_relu_idempotent : forall w,
  0 <= w < 65536 -> p16_relu (p16_relu w) = p16_relu w.
Proof.
  intros w _; unfold p16_relu; destruct (p16_is_sentinel w) eqn:Hs.
  - destruct (p16_rho w =? 1) eqn:H1; [vm_compute; reflexivity | rewrite Hs, H1; reflexivity].
  - destruct (p16_is_neg_half (p16_theta w)) eqn:Hn; [vm_compute; reflexivity | rewrite Hs, Hn; reflexivity].
Qed.

Theorem p16_relu_kills_neg_real : forall r,
  2 <= r <= 253 -> p16_relu (p16_pack (r, P16_HT)) = 0.
Proof.
  intros r Hr; unfold p16_relu.
  destruct (p16_pack_rho_theta r P16_HT ltac:(lia) ltac:(change P16_HT with 128; lia)) as [Hpr Hpt].
  rewrite p16_finite_not_sentinel by lia; rewrite Hpt; change (p16_is_neg_half P16_HT) with true; reflexivity.
Qed.
