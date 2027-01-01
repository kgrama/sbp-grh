(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBPML_PolarOps.v — Polar16 (Wr=8, Wt=8) and Dynamic-Scale Polar8 (Wr=4, Wt=4)
    bit-shift codecs, NOT-group symmetries, quarter-turn rotations, radial sqrt,
    dynamic N06 radial rebasing, RoPE turns, and SSM steps. *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00H_SignMirrorPlane P00J_PolarMirrorCylinder
                        P00M_RebaseCylinder N02_RadialLogLine
                        N03_PhaseCircleLine N06_RebaseLine.

Open Scope Z_scope.

(** 1. Polar16 (Wr=8, Wt=8) & Polar8 (Wr=4, Wt=4) Parameters *)
Definition P16_WR    : Z := 8.
Definition P16_WT    : Z := 8.
Definition P16_HR    : Z := Hr 8.
Definition P16_FR    : Z := Fr 8.
Definition P16_FT    : Z := Ft 8.
Definition P16_QT    : Z := Qt 8.
Definition P16_HT    : Z := Ht 8.
Definition P16_RMASK : Z := P16_FR - 1.
Definition P16_TMASK : Z := P16_FT - 1.
Definition P16_RTOP  : Z := c_largest_pos P16_HR.

Definition P8_WR     : Z := 4.
Definition P8_WT     : Z := 4.
Definition P8_HR     : Z := Hr 4.
Definition P8_FR     : Z := Fr 4.
Definition P8_FT     : Z := Ft 4.
Definition P8_QT     : Z := Qt 4.
Definition P8_HT     : Z := Ht 4.
Definition P8_RMASK  : Z := P8_FR - 1.
Definition P8_TMASK  : Z := P8_FT - 1.
Definition P8_RTOP   : Z := c_largest_pos P8_HR.

(** 2. Bit-Shift Pack / Unpack & Sentinel Predicates *)
Definition p16_pack (p : pt) : Z := Z.lor (Z.shiftl (Z.land (fst p) 255) 8) (Z.land (snd p) 255).
Definition p16_rho (w : Z) : Z := Z.land (Z.shiftr w 8) 255.
Definition p16_theta (w : Z) : Z := Z.land w 255.
Definition p16_unpack (w : Z) : pt := (p16_rho w, p16_theta w).
Definition p16_is_sentinel (w : Z) : bool :=
  let r := p16_rho w in ((r =? 0) || (r =? 1) || (r =? 254) || (r =? 255))%bool.

Definition p8_pack (p : pt) : Z := Z.lor (Z.shiftl (Z.land (fst p) 15) 4) (Z.land (snd p) 15).
Definition p8_rho (w : Z) : Z := Z.land (Z.shiftr w 4) 15.
Definition p8_theta (w : Z) : Z := Z.land w 15.
Definition p8_unpack (w : Z) : pt := (p8_rho w, p8_theta w).
Definition p8_is_sentinel (w : Z) : bool :=
  let r := p8_rho w in ((r =? 0) || (r =? 1) || (r =? 14) || (r =? 15))%bool.

(** 3. Polar16 Cylinder Operations, Rebasing & Packed Kernels *)
Definition p16_conj_pt (p : pt) : pt := cyl_not_conj P16_WT p.
Definition p16_neg_pt (p : pt) : pt := cyl_not_neg P16_WT p.
Definition p16_rad_recip_pt (p : pt) : pt := cyl_not_rad P16_WR p.
Definition p16_recip_pt (p : pt) : pt := cyl_not_recip P16_WR P16_WT p.
Definition p16_turn_pt (dth : Z) (p : pt) : pt := (fst p, Z.land (line_add 0 (snd p) dth) 255).
Definition p16_rot90_pt (p : pt) : pt := p16_turn_pt P16_QT p.
Definition p16_sqrt_pt (p : pt) : pt := (P16_HR + Z.shiftr (fst p - P16_HR) 1, Z.shiftr (snd p) 1).

Definition p16_rebase_step (r db : Z) : Z * Z :=
  if 254 <=? r then (r - 64, db + 1) else if r <=? 1 then (r + 64, db - 1) else (r, db).
Definition p16_rebase_rho (r : Z) : Z * Z :=
  let '(r1, b1) := p16_rebase_step r 0 in let '(r2, b2) := p16_rebase_step r1 b1 in
  let '(r3, b3) := p16_rebase_step r2 b2 in p16_rebase_step r3 b3.

Definition p16_conj (w : Z) : Z := p16_pack (p16_conj_pt (p16_unpack w)).
Definition p16_neg (w : Z) : Z := p16_pack (p16_neg_pt (p16_unpack w)).
Definition p16_recip (w : Z) : Z :=
  if p16_is_sentinel w then w else p16_pack (p16_recip_pt (p16_unpack w)).
Definition p16_turn (w dth : Z) : Z := p16_pack (p16_turn_pt dth (p16_unpack w)).
Definition p16_rot90 (w : Z) : Z := p16_turn w P16_QT.
Definition p16_sqrt (w : Z) : Z :=
  if p16_is_sentinel w then w else p16_pack (p16_sqrt_pt (p16_unpack w)).

Definition p16_mul_rebased (a b : Z) : Z * Z :=
  if ((p16_rho a =? 0) || (p16_rho b =? 0))%bool then (0, 0)
  else let '(r', db) := p16_rebase_rho (line_add P16_HR (p16_rho a) (p16_rho b)) in
       (p16_pack (r', Z.land (line_add 0 (p16_theta a) (p16_theta b)) 255), db).

Definition p16_div_rebased (a b : Z) : Z * Z :=
  if p16_rho b =? 0 then (p16_pack (255, 0), 0)
  else if p16_rho a =? 0 then (0, 0)
  else let '(r', db) := p16_rebase_rho (line_sub P16_HR (p16_rho a) (p16_rho b)) in
       (p16_pack (r', Z.land (line_sub 0 (p16_theta a) (p16_theta b)) 255), db).

Definition p16_rope_turn (w dth : Z) : Z := p16_turn w dth.
Definition p16_ssm_step (state omega : Z) : Z := p16_turn state omega.

(** 4. Dynamic-Scale Polar8 (P00M_RebaseCylinder, Wr=4, Wt=4) *)
Definition p8_rebase_step (r b : Z) : Z * Z :=
  if 14 <=? r then (r - 4, b + 1) else if r <=? 1 then (r + 4, b - 1) else (r, b).
Definition p8_rebase_rho (r b : Z) : Z * Z :=
  let '(r1, b1) := p8_rebase_step r b in let '(r2, b2) := p8_rebase_step r1 b1 in
  let '(r3, b3) := p8_rebase_step r2 b2 in p8_rebase_step r3 b3.
Definition p8_turn_rc (dth : Z) (q : rcyl) : rcyl :=
  ((rc_rho q, Z.land (line_add 0 (rc_theta q) dth) 15), rc_beta q).
Definition p8_conj_rc (q : rcyl) : rcyl := (cyl_not_conj P8_WT (rc_cyl q), rc_beta q).

(** 5. Verified Properties *)
Local Lemma bit_unpack_hi_lo : forall n r t, 0 <= n ->
  Z.land (Z.shiftr (Z.lor (Z.shiftl (Z.land r (Z.ones n)) n) (Z.land t (Z.ones n))) n) (Z.ones n) =
    Z.land r (Z.ones n) /\
  Z.land (Z.lor (Z.shiftl (Z.land r (Z.ones n)) n) (Z.land t (Z.ones n))) (Z.ones n) =
    Z.land t (Z.ones n).
Proof.
  intros n r t Hn. split; apply Z.bits_inj; intro i; destruct (Z.lt_ge_cases i 0) as [Hi | Hi];
    try (rewrite !Z.testbit_neg_r by lia; reflexivity).
  - rewrite Z.land_spec, Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec, !Z.land_spec by lia.
    replace (i + n - n) with i by lia; rewrite (Z.testbit_ones_nonneg n (i + n)) by lia.
    destruct (Z.ltb_spec (i + n) n); [lia |].
    rewrite Bool.andb_false_r, Bool.orb_false_r, <- Bool.andb_assoc, Bool.andb_diag; reflexivity.
  - rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec, !Z.land_spec by lia.
    destruct (Z.ltb_spec i n) as [Hlt | Hge].
    + rewrite (Z.testbit_neg_r _ (i - n)) by lia;
      rewrite Bool.orb_false_l, <- Bool.andb_assoc, Bool.andb_diag; reflexivity.
    + rewrite (Z.testbit_ones_nonneg n i) by lia; destruct (Z.ltb_spec i n); [lia |].
      rewrite !Bool.andb_false_r; reflexivity.
Qed.

Theorem p16_pack_unpack : forall p, is_cyl_code P16_WR P16_WT p -> p16_unpack (p16_pack p) = p.
Proof.
  intros [r t] [Hr Ht]; unfold p16_unpack, p16_pack, p16_rho, p16_theta, is_rad_code, is_phase_code,
    Fr, Ft, P16_WR, P16_WT in *; cbn [fst snd] in *; change 255 with (Z.ones 8).
  destruct (bit_unpack_hi_lo 8 r t ltac:(lia)) as [Hhi Hlo].
  rewrite Hhi, Hlo, !Z.land_ones, !Z.mod_small by lia; reflexivity.
Qed.

Theorem p8_pack_unpack : forall p, is_cyl_code P8_WR P8_WT p -> p8_unpack (p8_pack p) = p.
Proof.
  intros [r t] [Hr Ht]; unfold p8_unpack, p8_pack, p8_rho, p8_theta, is_rad_code, is_phase_code,
    Fr, Ft, P8_WR, P8_WT in *; cbn [fst snd] in *; change 15 with (Z.ones 4).
  destruct (bit_unpack_hi_lo 4 r t ltac:(lia)) as [Hhi Hlo].
  rewrite Hhi, Hlo, !Z.land_ones, !Z.mod_small by lia; reflexivity.
Qed.

Theorem p16_not_group_involutive : forall p,
  p16_conj_pt (p16_conj_pt p) = p /\ p16_neg_pt (p16_neg_pt p) = p /\ p16_recip_pt (p16_recip_pt p) = p.
Proof.
  intro p; destruct (cyl_not_boolean_group8 P16_WR P16_WT p ltac:(unfold P16_WR; lia)
    ltac:(unfold P16_WT; lia)) as (_ & Hc & Hr & Hn & _); unfold p16_conj_pt, p16_neg_pt, p16_recip_pt; auto.
Qed.

Theorem p16_rot90_4_id : forall p, is_cyl_code P16_WR P16_WT p ->
  p16_rot90_pt (p16_rot90_pt (p16_rot90_pt (p16_rot90_pt p))) = p.
Proof.
  intros p [_ Ht]; assert (Hstep : forall q, p16_rot90_pt q = cyl_rot90 P16_WT q).
  { intro q; unfold p16_rot90_pt, p16_turn_pt, cyl_rot90, line_add, omul_raw, P16_QT, P16_WT, Qt, Ft.
    f_equal; change 255 with (Z.ones 8); rewrite Z.land_ones by lia; f_equal; lia. }
  rewrite !Hstep; destruct (cyl_rot90_quarter_turn_laws P16_WT p ltac:(unfold P16_WT; lia) Ht) as (_ & H4 & _); exact H4.
Qed.

Theorem p16_rope_preserves_rho : forall w dth, p16_rho (p16_rope_turn w dth) = p16_rho w.
Proof.
  intros w dth; unfold p16_rope_turn, p16_turn, p16_turn_pt, p16_pack, p16_unpack, p16_rho; cbn [fst snd].
  change 255 with (Z.ones 8); destruct (bit_unpack_hi_lo 8 (Z.land (Z.shiftr w 8) (Z.ones 8))
    (Z.land (line_add 0 (p16_theta w) dth) (Z.ones 8)) ltac:(lia)) as [Hhi _].
  rewrite Hhi, <- Z.land_assoc, Z.land_diag; reflexivity.
Qed.

Theorem p16_sqrt_unit : p16_sqrt_pt (P16_HR, 0) = (P16_HR, 0).
Proof. vm_compute; reflexivity. Qed.

Theorem p16_rebase_step_conserves : forall r db,
  let '(r', db') := p16_rebase_step r db in r' + Z.shiftl db' 6 = r + Z.shiftl db 6.
Proof.
  intros r db; unfold p16_rebase_step; destruct (254 <=? r); [| destruct (r <=? 1)];
    rewrite !Z.shiftl_mul_pow2 by lia; change (2 ^ 6) with 64; lia.
Qed.

Theorem p8_rebase_step_conserves : forall r b,
  let '(r', b') := p8_rebase_step r b in r' + Z.shiftl b' 2 = r + Z.shiftl b 2.
Proof.
  intros r b; unfold p8_rebase_step; destruct (14 <=? r); [| destruct (r <=? 1)];
    rewrite !Z.shiftl_mul_pow2 by lia; change (2 ^ 2) with 4; lia.
Qed.
