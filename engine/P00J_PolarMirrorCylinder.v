(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00J_PolarMirrorCylinder.v — The SBP Polar Mirror Cylinder (L_rho x S^1_theta),
    composed from N02_RadialLogLine (L_rho) and N03_PhaseCircleLine (S^1_theta).

    All 1D radial properties live in N02_RadialLogLine.v and all 1D phase-circle
    properties live in N03_PhaseCircleLine.v; this file composes them into the
    2-line Polar Mirror Cylinder with packed layout, (Z2)^3 NOT group, 8-octant
    transitivity, quarter-turn rotation, and 0-ULP complex semantics.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00C_Integers
                        P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        P00H_SignMirrorPlane P00I_MirrorIntersections.
From SBP Require Export N02_RadialLogLine N03_PhaseCircleLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. CYLINDER TOPOLOGY (N02_RadialLogLine x N03_PhaseCircleLine) & PACKING  *)
(** ========================================================================= *)

Section PolarCylinderTopology.

  Variables Wr Wt : Z.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition is_cyl_code (p : pt) : Prop :=
    is_rad_code Wr (fst p) /\ is_phase_code Wt (snd p).

  Definition is_cyl_finite (p : pt) : Prop :=
    is_rad_finite Wr (fst p) /\ is_phase_code Wt (snd p).

  Definition is_cyl_disk (p : pt) : Prop :=
    is_rad_disk Wr (fst p) /\ is_phase_code Wt (snd p).

  Definition is_cyl_exterior (p : pt) : Prop :=
    is_rad_exterior Wr (fst p) /\ is_phase_code Wt (snd p).

  Definition is_cyl_sentinel (p : pt) : Prop :=
    is_rad_sentinel Wr (fst p) /\ is_phase_code Wt (snd p).

  Theorem cyl_partition : forall p,
    is_cyl_code p ->
    is_cyl_sentinel p \/ is_cyl_disk p \/ is_cyl_exterior p.
  Proof.
    intros [r t] [Hr_c Ht_c]; simp_pt.
    destruct (rad_partition Wr HWr r Hr_c) as [Hs | [Hn | Hp]].
    - left. split; assumption.
    - right; left. split; assumption.
    - right; right. split; assumption.
  Qed.

  Theorem cyl_state_accounting :
    let disk_card := (Hr Wr - 2) * Ft Wt in
    let ext_card  := (Hr Wr - 2) * Ft Wt in
    let sent_card := 4 * Ft Wt in
    0 < disk_card /\
    disk_card = ext_card /\
    disk_card + ext_card + sent_card = Fr Wr * Ft Wt.
  Proof.
    destruct (rad_state_accounting Wr HWr) as [Hr2 Hrf].
    pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt).
    repeat split; nia.
  Qed.

  Definition cyl_disp2 (p : pt) : Z * Z :=
    (disp2 (Hr Wr) (fst p), 2 * (snd p) + 1).

  Theorem unit_circle_and_real_axis_virtual : forall p,
    fst (cyl_disp2 p) <> 0 /\
    (snd (cyl_disp2 p)) mod Ft Wt <> 0 /\
    Z.odd (fst (cyl_disp2 p)) = true /\
    Z.odd (snd (cyl_disp2 p)) = true.
  Proof.
    intros [r t]; unfold cyl_disp2; simp_pt.
    destruct (rad_unit_circle_virtual Wr r) as [Hr0 Hro].
    destruct (phase_real_axis_virtual Wt HWt t) as [Ht0 Hto].
    repeat split; assumption.
  Qed.

  Definition unit_po : pt := (Hr Wr, 0).
  Definition unit_no : pt := (Hr Wr - 1, 0).
  Definition unit_ni : pt := (Hr Wr - 1, Ft Wt - 1).
  Definition unit_pi : pt := (Hr Wr, Ft Wt - 1).

  Theorem unit_real_corners_flank_plus_one :
    is_cyl_exterior unit_po /\
    is_cyl_disk unit_no /\
    is_cyl_disk unit_ni /\
    is_cyl_exterior unit_pi /\
    cyl_disp2 unit_po = (1, 1) /\
    cyl_disp2 unit_no = (-1, 1) /\
    fst (cyl_disp2 unit_ni) = -1 /\ (snd (cyl_disp2 unit_ni)) mod (2 * Ft Wt) = 2 * Ft Wt - 1 /\
    fst (cyl_disp2 unit_pi) = 1  /\ (snd (cyl_disp2 unit_pi)) mod (2 * Ft Wt) = 2 * Ft Wt - 1.
  Proof.
    pose proof (Hr_ge_4 Wr HWr). pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt).
    unfold unit_po, unit_no, unit_ni, unit_pi,
           is_cyl_exterior, is_cyl_disk, is_rad_exterior, is_rad_disk, is_phase_code,
           is_finite_pos, is_finite_neg, cyl_disp2, disp2, full; simp_pt.
    rewrite Z.mod_small by lia.
    repeat split; try lia; f_equal; lia.
  Qed.

  Definition pack_polar (p : pt) : Z := (fst p) * Ft Wt + (snd p).
  Definition unpack_polar (w : Z) : pt := (w / Ft Wt, w mod Ft Wt).

  Theorem unpack_pack_polar : forall p,
    is_cyl_code p ->
    0 <= pack_polar p < 2 ^ (Wr + Wt) /\
    unpack_polar (pack_polar p) = p.
  Proof.
    intros [r t] [Hr_c Ht_c]; unfold is_rad_code, is_phase_code, pack_polar, unpack_polar in *; simp_pt.
    pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt).
    assert (Hpow : 2 ^ (Wr + Wt) = Fr Wr * Ft Wt)
      by (unfold Fr, Ft; apply Z.pow_add_r; lia).
    split; [nia |].
    assert (Hd : (r * Ft Wt + t) / Ft Wt = r).
    { rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hm : (r * Ft Wt + t) mod Ft Wt = t).
    { rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hd, Hm. reflexivity.
  Qed.

  Theorem pack_polar_orders_by_mag : forall p1 p2,
    is_cyl_code p1 -> is_cyl_code p2 ->
    fst p1 < fst p2 ->
    pack_polar p1 < pack_polar p2.
  Proof.
    intros [r1 t1] [r2 t2] [_ Ht1] [_ Ht2] Hlt;
      unfold is_phase_code, pack_polar in *; simp_pt.
    pose proof (Qt_pos Wt HWt). pose proof (Ft_is_4Qt Wt HWt). nia.
  Qed.

End PolarCylinderTopology.

(** ========================================================================= *)
(** 2. BITWISE NOT BOOLEAN GROUP ON THE POLAR CYLINDER (ZERO CARRY CHAIN)     *)
(** ========================================================================= *)

Definition cyl_not_rad   (Wr : Z) (p : pt) : pt := (not_sign Wr (fst p), snd p).
Definition cyl_not_conj  (Wt : Z) (p : pt) : pt := (fst p, not_sign Wt (snd p)).
Definition cyl_not_recip (Wr Wt : Z) (p : pt) : pt := (not_sign Wr (fst p), not_sign Wt (snd p)).
Definition cyl_not_neg   (Wt : Z) (p : pt) : pt := (fst p, not_msb Wt (snd p)).
Definition cyl_not_imag  (Wt : Z) (p : pt) : pt := (fst p, not_mult Wt (snd p)).
Definition cyl_rot90     (Wt : Z) (p : pt) : pt := (fst p, (snd p + Qt Wt) mod Ft Wt).

Theorem cyl_not_boolean_group8 : forall Wr Wt p,
  1 <= Wr -> 1 <= Wt ->
  cyl_not_rad Wr (cyl_not_rad Wr p) = p /\
  cyl_not_conj Wt (cyl_not_conj Wt p) = p /\
  cyl_not_recip Wr Wt (cyl_not_recip Wr Wt p) = p /\
  cyl_not_neg Wt (cyl_not_neg Wt p) = p /\
  cyl_not_imag Wt (cyl_not_imag Wt p) = p /\
  cyl_not_rad Wr (cyl_not_conj Wt p) = cyl_not_recip Wr Wt p /\
  cyl_not_conj Wt (cyl_not_rad Wr p) = cyl_not_recip Wr Wt p /\
  cyl_not_conj Wt (cyl_not_neg Wt p) = cyl_not_imag Wt p /\
  cyl_not_neg Wt (cyl_not_conj Wt p) = cyl_not_imag Wt p /\
  cyl_not_conj Wt (cyl_not_imag Wt p) = cyl_not_neg Wt p.
Proof.
  intros Wr Wt [r t] HWr HWt.
  destruct (sbp_not_klein_four_group Wr r HWr) as (Hr_inv & _).
  destruct (sbp_not_klein_four_group Wt t HWt)
    as (Ht_s & Ht_m & Ht_msb & Hsm & Hms).
  unfold cyl_not_rad, cyl_not_conj, cyl_not_recip, cyl_not_neg, cyl_not_imag; simp_pt.
  assert (Hsn_msb : not_sign Wt (not_msb Wt t) = not_mult Wt t).
  { unfold not_sign, not_msb, not_mult, sbp_not.
    rewrite <- (ones_xor_prev_is_msb Wt HWt).
    apply Z.bits_inj; intro i; rewrite !Z.lxor_spec.
    destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.ones (Wt - 1)) i), (Z.testbit t i);
    reflexivity. }
  assert (Hmsb_sn : not_msb Wt (not_sign Wt t) = not_mult Wt t).
  { unfold not_msb, not_sign, not_mult, sbp_not.
    rewrite <- (ones_xor_prev_is_msb Wt HWt).
    apply Z.bits_inj; intro i; rewrite !Z.lxor_spec.
    destruct (Z.testbit (Z.ones Wt) i), (Z.testbit (Z.ones (Wt - 1)) i), (Z.testbit t i);
    reflexivity. }
  repeat split; f_equal; try assumption; reflexivity.
Qed.

Theorem pack_polar_not_is_recip : forall Wr Wt p,
  3 <= Wr -> 2 <= Wt ->
  is_cyl_code Wr Wt p ->
  sbp_not (Wr + Wt) (pack_polar Wt p) =
    pack_polar Wt (cyl_not_recip Wr Wt p).
Proof.
  intros Wr Wt [r t] HWr HWt [Hr_c Ht_c].
  destruct (unpack_pack_polar Wr Wt HWr HWt (r, t) (conj Hr_c Ht_c)) as [Hpk _].
  unfold is_rad_code, is_phase_code, pack_polar, cyl_not_recip, not_sign, Fr, Ft in *; simp_pt.
  rewrite (sbp_not_is_complement (Wr + Wt)) by lia.
  rewrite (sbp_not_is_complement Wr r) by lia.
  rewrite (sbp_not_is_complement Wt t) by lia.
  replace (2 ^ (Wr + Wt)) with (2 ^ Wr * 2 ^ Wt)
    by (symmetry; apply Z.pow_add_r; lia).
  ring.
Qed.

Theorem cyl_not_preserves_finite_and_swaps_disk : forall Wr Wt p,
  3 <= Wr -> 2 <= Wt ->
  is_cyl_finite Wr Wt p ->
  is_cyl_finite Wr Wt (cyl_not_rad Wr p) /\
  is_cyl_finite Wr Wt (cyl_not_conj Wt p) /\
  is_cyl_finite Wr Wt (cyl_not_recip Wr Wt p) /\
  is_cyl_finite Wr Wt (cyl_not_neg Wt p) /\
  is_cyl_finite Wr Wt (cyl_not_imag Wt p) /\
  (is_cyl_disk Wr Wt p <-> is_cyl_exterior Wr Wt (cyl_not_rad Wr p)).
Proof.
  intros Wr Wt [r t] HWr HWt [Hfr Ht_c]; simp_pt.
  pose proof (Hr_ge_4 Wr HWr) as H4.
  pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
  unfold is_rad_finite, is_phase_code in *.
  apply (proj1 (is_finite_line_bounds (Hr Wr) r H4)) in Hfr.
  unfold is_cyl_finite, is_cyl_disk, is_cyl_exterior,
         is_rad_finite, is_rad_disk, is_rad_exterior, is_phase_code,
         cyl_not_rad, cyl_not_conj, cyl_not_recip, cyl_not_neg, cyl_not_imag,
         not_sign, not_mult, not_msb, Ft, Fr in *; simp_pt.
  assert (Hr_not : sbp_not Wr r = 2 ^ Wr - 1 - r)
    by (apply sbp_not_is_complement; unfold full in *; lia).
  assert (Ht_not : 0 <= sbp_not Wt t < 2 ^ Wt)
    by (apply sbp_not_preserves_word_range; lia).
  assert (Ht_mnot : 0 <= sbp_not (Wt - 1) t < 2 ^ Wt).
  { destruct (Z.ltb_spec t (2 ^ (Wt - 1))) as [Hlt | Hge].
    - rewrite (sbp_not_is_complement (Wt - 1) t) by lia.
      pose proof (Ft_is_2Ht Wt HWt) as H2; unfold Ft, Ht in H2; lia.
    - set (u := t - 2 ^ (Wt - 1)).
      pose proof (Ft_is_2Ht Wt HWt) as H2; unfold Ft, Ht in H2.
      assert (Hu : 0 <= u < 2 ^ (Wt - 1)) by (unfold u; lia).
      assert (Hx : t = Z.lxor (2 ^ (Wt - 1)) u)
        by (replace t with (2 ^ (Wt - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
      unfold sbp_not. rewrite Hx.
      replace (Z.lxor (Z.ones (Wt - 1)) (Z.lxor (2 ^ (Wt - 1)) u))
        with (Z.lxor (2 ^ (Wt - 1)) (sbp_not (Wt - 1) u))
        by (unfold sbp_not; rewrite <- !Z.lxor_assoc, (Z.lxor_comm (Z.ones (Wt - 1)) (2 ^ (Wt - 1))); reflexivity).
      rewrite (sbp_not_is_complement (Wt - 1) u) by lia.
      rewrite <- add_pow2_is_lxor by lia. lia. }
  assert (Ht_msb : 0 <= Z.lxor (2 ^ (Wt - 1)) t < 2 ^ Wt).
  { pose proof (Ft_is_2Ht Wt HWt) as H2; unfold Ft, Ht in H2.
    destruct (Z.ltb_spec t (2 ^ (Wt - 1))) as [Hlt | Hge].
    - rewrite <- add_pow2_is_lxor by lia. lia.
    - set (u := t - 2 ^ (Wt - 1)).
      assert (Hu : 0 <= u < 2 ^ (Wt - 1)) by (unfold u; lia).
      assert (Hx : t = Z.lxor (2 ^ (Wt - 1)) u)
        by (replace t with (2 ^ (Wt - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
      rewrite Hx, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. lia. }
  assert (Hfr_not : is_finite_line (Hr Wr) (sbp_not Wr r))
    by (apply (proj2 (is_finite_line_bounds (Hr Wr) (sbp_not Wr r) H4)); lia).
  assert (Hfr_orig : is_finite_line (Hr Wr) r)
    by (apply (proj2 (is_finite_line_bounds (Hr Wr) r H4)); lia).
  split; [exact (conj Hfr_not Ht_c) |].
  split; [exact (conj Hfr_orig Ht_not) |].
  split; [exact (conj Hfr_not Ht_not) |].
  split; [exact (conj Hfr_orig Ht_msb) |].
  split; [exact (conj Hfr_orig Ht_mnot) |].
  unfold is_finite_neg, is_finite_pos, full in *.
  rewrite Hr_not. split; intros [H1 H2]; split; lia.
Qed.

Definition cyl_octant3 (Wr Wt : Z) (p : pt) : bool * (bool * bool) :=
  (Z.testbit (fst p) (Wr - 1), line_chamber2 Wt (snd p)).

Definition cyl_not_group8 (Wr Wt : Z) (sr st mt : bool) (p : pt) : pt :=
  (if sr then not_sign Wr (fst p) else fst p,
   line_not_group Wt st mt (snd p)).

Theorem cyl_not_group8_transitive_on_octants :
  forall Wr Wt p (tr tt1 tt0 : bool),
  2 <= Wr -> 2 <= Wt ->
  exists sr st mt : bool,
    cyl_octant3 Wr Wt (cyl_not_group8 Wr Wt sr st mt p) = (tr, (tt1, tt0)).
Proof.
  intros Wr Wt [r t] tr tt1 tt0 HWr HWt.
  destruct (line_not_group_transitive Wt t tt1 tt0 HWt) as [st [mt Et]].
  exists (xorb (Z.testbit r (Wr - 1)) tr), st, mt.
  unfold cyl_octant3, cyl_not_group8, not_sign; simp_pt.
  rewrite Et. f_equal.
  pose proof (sbp_not_bit Wr r (Wr - 1) ltac:(lia)) as Hb.
  destruct (Z.testbit r (Wr - 1)) eqn:Ebr, tr; simpl; rewrite ?Hb, ?Ebr; reflexivity.
Qed.

Theorem cyl_rot90_quarter_turn_laws : forall Wt p,
  2 <= Wt -> 0 <= snd p < Ft Wt ->
  cyl_rot90 Wt (cyl_rot90 Wt p) = cyl_not_neg Wt p /\
  cyl_rot90 Wt (cyl_rot90 Wt (cyl_rot90 Wt (cyl_rot90 Wt p))) = p /\
  cyl_not_imag Wt (cyl_rot90 Wt p) = cyl_rot90 Wt (cyl_not_conj Wt p).
Proof.
  intros Wt [r t] HWt Ht_b; simp_pt.
  destruct (phase_rot90_laws Wt HWt t Ht_b) as (Hsq & H4 & Hconj).
  unfold cyl_rot90, cyl_not_neg, cyl_not_imag, cyl_not_conj; simp_pt.
  repeat split; f_equal; assumption.
Qed.

(** ========================================================================= *)
(** 3. EXACT 0-ULP COMPLEX SEMANTICS (COMPOSED FROM N02 x N03)                *)
(** ========================================================================= *)

Section ComplexCylinderSemantics.

  Local Open Scope R_scope.

  Variables Q lnB : R.
  Hypothesis HQ : 0 < Q.

  Variables Wr Wt : Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.

  Definition cyl_re (p : pt) : R := cyl_mag Q lnB Wr (fst p) * cos (cyl_ang Wt (snd p)).
  Definition cyl_im (p : pt) : R := cyl_mag Q lnB Wr (fst p) * sin (cyl_ang Wt (snd p)).

  Theorem cyl_not_rad_exact : forall p,
    (0 <= fst p < Fr Wr)%Z ->
    cyl_mag Q lnB Wr (fst (cyl_not_rad Wr p)) = / cyl_mag Q lnB Wr (fst p) /\
    cyl_ang Wt (snd (cyl_not_rad Wr p)) = cyl_ang Wt (snd p).
  Proof.
    intros [r t] Hr_c; unfold cyl_not_rad; simp_pt.
    split; [apply (rad_not_exact_reciprocal Q lnB HQ Wr HWr r Hr_c) | reflexivity].
  Qed.

  Theorem cyl_not_conj_exact : forall p,
    (0 <= snd p < Ft Wt)%Z ->
    cyl_re (cyl_not_conj Wt p) = cyl_re p /\
    cyl_im (cyl_not_conj Wt p) = - cyl_im p.
  Proof.
    intros [r t] Ht_c; unfold cyl_not_conj, cyl_re, cyl_im; simp_pt.
    destruct (phase_not_conj_trig Wt HWt t Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cyl_not_recip_exact : forall p,
    is_cyl_code Wr Wt p ->
    let m2 := cyl_mag Q lnB Wr (fst p) * cyl_mag Q lnB Wr (fst p) in
    cyl_re (cyl_not_recip Wr Wt p) = cyl_re p / m2 /\
    cyl_im (cyl_not_recip Wr Wt p) = - cyl_im p / m2.
  Proof.
    intros [r t] [Hr_c Ht_c] m2; unfold is_rad_code, is_phase_code in *; simp_pt.
    assert (Hpos : 0 < cyl_mag Q lnB Wr r) by (unfold cyl_mag, geo; apply exp_pos).
    unfold cyl_not_recip, cyl_re, cyl_im, m2; simp_pt.
    rewrite (rad_not_exact_reciprocal Q lnB HQ Wr HWr r Hr_c).
    destruct (phase_not_conj_trig Wt HWt t Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; field; lra.
  Qed.

  Theorem cyl_rot90_exact : forall p,
    (0 <= snd p < Ft Wt)%Z ->
    cyl_re (cyl_rot90 Wt p) = - cyl_im p /\
    cyl_im (cyl_rot90 Wt p) = cyl_re p.
  Proof.
    intros [r t] Ht_c; unfold cyl_rot90, cyl_re, cyl_im; simp_pt.
    destruct (phase_rot90_trig Wt HWt t Ht_c) as [Hc Hs].
    unfold phase_rot90 in Hc, Hs.
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cyl_not_neg_exact : forall p,
    (0 <= snd p < Ft Wt)%Z ->
    cyl_re (cyl_not_neg Wt p) = - cyl_re p /\
    cyl_im (cyl_not_neg Wt p) = - cyl_im p.
  Proof.
    intros [r t] Ht_c; unfold cyl_not_neg, cyl_re, cyl_im; simp_pt.
    destruct (phase_not_neg_trig Wt HWt t Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cyl_not_imag_exact : forall p,
    (0 <= snd p < Ft Wt)%Z ->
    cyl_re (cyl_not_imag Wt p) = - cyl_re p /\
    cyl_im (cyl_not_imag Wt p) = cyl_im p.
  Proof.
    intros [r t] Ht_c; unfold cyl_not_imag, cyl_re, cyl_im; simp_pt.
    destruct (phase_not_imag_trig Wt HWt t Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

End ComplexCylinderSemantics.

(** ========================================================================= *)
(** 4. BRIDGE TO CODE-ANCHORED POLAR (+1 GAP)                                 *)
(** ========================================================================= *)

Theorem code_anchored_polar_has_plus_one_carry : forall W c,
  2 <= W ->
  let H := 2 ^ (W - 1) in
  let F := 2 ^ W in
  1 <= c < F ->
  line_sub_mod H F H c = not_sign W c + 1 /\
  line_reflect_mod 0 F c = not_sign W c + 1.
Proof.
  intros W c HW H F Hc.
  assert (HF : F = 2 * H).
  { unfold F, H. replace W with (Z.succ (W - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. ring. }
  unfold not_sign.
  rewrite (sbp_not_is_complement W c) by (unfold F in *; lia).
  unfold line_sub_mod, line_sub.
  rewrite line_reflect_mod_zero.
  replace (H - c + H) with (F - c) by lia.
  replace (- c) with ((F - c) + (-1) * F) by ring.
  rewrite Z.mod_add by lia.
  rewrite (Z.mod_small (F - c) F) by lia.
  fold F. lia.
Qed.

Example polar32_cylinder_not_gates_check :
  let p := (0x8000, 0x0000) in
  pack_polar 16 p = 0x80000000 /\
  sbp_not 32 (pack_polar 16 p) = 0x7FFFFFFF /\
  unpack_polar 16 0x7FFFFFFF = (0x7FFF, 0xFFFF) /\
  cyl_not_recip 16 16 p = (0x7FFF, 0xFFFF) /\
  cyl_not_conj 16 p = (0x8000, 0xFFFF) /\
  cyl_not_neg 16 p = (0x8000, 0x8000) /\
  cyl_not_imag 16 p = (0x8000, 0x7FFF) /\
  cyl_rot90 16 p = (0x8000, 0x4000).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** 5. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE POLAR CYLINDER             *)
(** ========================================================================= *)

Section PolarCylinderMirrorInterceptBounds.

  Variables Wr Wt : Z.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  (** Doubled virtual mirror intercepts on L_rho x S^1_theta:
      - Radial unit-circle mirror at Hr - 1/2 (doubled: 2 * Hr - 1).
      - Phase real-axis mirror between Ft - 1 and 0 / antipodal at Ht - 1/2
        (doubled conjugation midpoint: Ft - 1). *)
  Definition cyl_rad_intercept2 : Z := 2 * Hr Wr - 1.
  Definition cyl_phase_intercept2 : Z := Ft Wt - 1.

  Definition is_cyl_upper_half (p : pt) : Prop :=
    is_rad_code Wr (fst p) /\ 0 <= snd p < Ht Wt.

  Definition is_cyl_lower_half (p : pt) : Prop :=
    is_rad_code Wr (fst p) /\ Ht Wt <= snd p < Ft Wt.

  Lemma odd_diff_abs_ge_1 : forall x y,
    2 * x - (2 * y - 1) <> 0 /\ 1 <= Z.abs (2 * x - (2 * y - 1)).
  Proof.
    intros x y.
    destruct (Z.le_gt_cases y x).
    - rewrite Z.abs_eq by lia. lia.
    - rewrite Z.abs_neq by lia. lia.
  Qed.

  (** 5.1 Radial unit-circle virtual mirror intercept (Hr - 1/2) bounds. *)

  Theorem cyl_radial_mirror_intercept_bounds : forall p,
    2 * fst p - cyl_rad_intercept2 <> 0 /\
    1 <= Z.abs (2 * fst p - cyl_rad_intercept2) /\
    (is_cyl_disk Wr Wt p ->
       2 <= fst p <= Hr Wr - 1 /\
       -(2 * Hr Wr - 5) <= 2 * fst p - cyl_rad_intercept2 <= -1 /\
       is_cyl_exterior Wr Wt (cyl_not_rad Wr p)) /\
    (is_cyl_exterior Wr Wt p ->
       Hr Wr <= fst p <= 2 * Hr Wr - 3 /\
       1 <= 2 * fst p - cyl_rad_intercept2 <= 2 * Hr Wr - 5 /\
       is_cyl_disk Wr Wt (cyl_not_rad Wr p)).
  Proof.
    intros [r t].
    pose proof (Hr_ge_4 Wr HWr) as H4.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    pose proof (odd_diff_abs_ge_1 r (Hr Wr)) as [Hne Habs].
    unfold cyl_rad_intercept2, is_cyl_disk, is_cyl_exterior,
           is_rad_disk, is_rad_exterior, is_finite_neg, is_finite_pos,
           is_phase_code, cyl_not_rad, not_sign, Fr, full in *; simp_pt.
    split; [exact Hne | split; [exact Habs | split]].
    - intros [Hdisk Ht_c]. split; [lia | split; [lia |]].
      rewrite (sbp_not_is_complement Wr r) by lia.
      split; [lia | exact Ht_c].
    - intros [Hext Ht_c]. split; [lia | split; [lia |]].
      rewrite (sbp_not_is_complement Wr r) by lia.
      split; [lia | exact Ht_c].
  Qed.

  Theorem cyl_radial_mirror_reflection_bounds : forall p,
    is_cyl_finite Wr Wt p ->
    fst p + fst (cyl_not_rad Wr p) = cyl_rad_intercept2 /\
    2 * fst (cyl_not_rad Wr p) - cyl_rad_intercept2 =
      - (2 * fst p - cyl_rad_intercept2) /\
    1 <= Z.abs (2 * fst p - cyl_rad_intercept2) <= 2 * Hr Wr - 5 /\
    Z.abs (2 * fst (cyl_not_rad Wr p) - cyl_rad_intercept2) =
      Z.abs (2 * fst p - cyl_rad_intercept2) /\
    (is_cyl_disk Wr Wt p <-> is_cyl_exterior Wr Wt (cyl_not_rad Wr p)) /\
    (is_cyl_exterior Wr Wt p <-> is_cyl_disk Wr Wt (cyl_not_rad Wr p)).
  Proof.
    intros [r t] [Hfr Ht_c]; simp_pt.
    pose proof (Hr_ge_4 Wr HWr) as H4.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    unfold is_rad_finite in Hfr.
    apply (proj1 (is_finite_line_bounds (Hr Wr) r H4)) in Hfr.
    unfold cyl_rad_intercept2, is_cyl_disk, is_cyl_exterior,
           is_rad_disk, is_rad_exterior, is_finite_neg, is_finite_pos,
           is_phase_code, cyl_not_rad, not_sign, Fr, full in *; simp_pt.
    rewrite (sbp_not_is_complement Wr r) by lia.
    destruct (Z.le_gt_cases (Hr Wr) r).
    - rewrite (Z.abs_eq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      repeat split; lia.
    - rewrite (Z.abs_neq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      repeat split; lia.
  Qed.

  Theorem cyl_radial_mirror_intercept_R_bounds : forall p,
    ((/ 2 <= Rabs (IZR (fst p) - (IZR (Hr Wr) - / 2)))%R /\
     (is_cyl_disk Wr Wt p -> (IZR (fst p) <= IZR (Hr Wr) - 1 /\
                              IZR (fst p) < IZR (Hr Wr) - / 2)%R) /\
     (is_cyl_exterior Wr Wt p -> (IZR (Hr Wr) - / 2 < IZR (fst p) /\
                                  IZR (Hr Wr) <= IZR (fst p))%R)).
  Proof.
    intros [r t]; simp_pt.
    split; [| split].
    - destruct (Z.le_gt_cases (Hr Wr) r) as [Hge | Hlt].
      + apply IZR_le in Hge.
        rewrite Rabs_pos_eq by lra. lra.
      + assert (Hle : (r <= Hr Wr - 1)%Z) by lia.
        apply IZR_le in Hle. rewrite minus_IZR in Hle. simpl in Hle.
        rewrite Rabs_left1 by lra. lra.
    - intros [Hdisk _].
      unfold is_rad_disk, is_finite_neg in Hdisk; simp_pt.
      assert (Hr_le : (r <= Hr Wr - 1)%Z) by lia.
      apply IZR_le in Hr_le. rewrite minus_IZR in Hr_le. simpl in Hr_le. split; lra.
    - intros [Hext _].
      unfold is_rad_exterior, is_finite_pos in Hext; simp_pt.
      assert (Hr_ge : (Hr Wr <= r)%Z) by lia.
      apply IZR_le in Hr_ge. split; lra.
  Qed.

  (** 5.2 Phase real-axis virtual mirror intercept (between Ft - 1 and 0) bounds. *)

  Theorem cyl_phase_mirror_intercept_bounds : forall p,
    2 * snd p - cyl_phase_intercept2 <> 0 /\
    1 <= Z.abs (2 * snd p - cyl_phase_intercept2) /\
    (is_cyl_code Wr Wt p ->
       snd p + snd (cyl_not_conj Wt p) = cyl_phase_intercept2 /\
       2 * snd (cyl_not_conj Wt p) - cyl_phase_intercept2 =
         - (2 * snd p - cyl_phase_intercept2) /\
       1 <= Z.abs (2 * snd p - cyl_phase_intercept2) <= cyl_phase_intercept2 /\
       1 <= 2 * snd p + 1 <= 2 * Ft Wt - 1 /\
       (2 * snd p + 1) mod Ft Wt <> 0 /\
       (is_cyl_upper_half p <-> is_cyl_lower_half (cyl_not_conj Wt p)) /\
       (is_cyl_lower_half p <-> is_cyl_upper_half (cyl_not_conj Wt p)) /\
       (is_cyl_upper_half p ->
          - cyl_phase_intercept2 <= 2 * snd p - cyl_phase_intercept2 <= -1) /\
       (is_cyl_lower_half p ->
          1 <= 2 * snd p - cyl_phase_intercept2 <= cyl_phase_intercept2)).
  Proof.
    intros [r t].
    pose proof (Qt_pos Wt HWt) as HQ.
    pose proof (Ht_is_2Qt Wt HWt) as HH.
    pose proof (Ft_is_4Qt Wt HWt) as HF.
    pose proof (Ft_is_2Ht Wt HWt) as HF2.
    pose proof (odd_diff_abs_ge_1 t (Ht Wt)) as [Hne Habs].
    unfold cyl_phase_intercept2, is_cyl_code, is_cyl_upper_half, is_cyl_lower_half,
           is_rad_code, is_phase_code, cyl_not_conj, not_sign in *; simp_pt.
    rewrite HF2 in *.
    split; [exact Hne | split; [exact Habs |]].
    intros [Hr_c Ht_c].
    assert (Ht_not : sbp_not Wt t = 2 * Ht Wt - 1 - t).
    { rewrite <- HF2. unfold Ft in *. apply sbp_not_is_complement; lia. }
    rewrite Ht_not.
    destruct (phase_real_axis_virtual Wt HWt t) as [Hmod _].
    rewrite HF2 in Hmod.
    destruct (Z.le_gt_cases (Ht Wt) t).
    - rewrite (Z.abs_eq (2 * t - (2 * Ht Wt - 1))) by lia.
      repeat split; try lia; assumption.
    - rewrite (Z.abs_neq (2 * t - (2 * Ht Wt - 1))) by lia.
      repeat split; try lia; assumption.
  Qed.

  (** 5.3 Orthogonality and distinctness of radial vs. phase mirror intercepts. *)

  Theorem cyl_mirror_intercepts_distinct_and_orthogonal :
    (forall p,
       snd (cyl_not_rad Wr p) = snd p /\
       fst (cyl_not_conj Wt p) = fst p) /\
    (forall p,
       is_cyl_code Wr Wt p ->
       fst (cyl_not_rad Wr p) <> fst p /\
       snd (cyl_not_conj Wt p) <> snd p /\
       cyl_not_rad Wr p <> p /\
       cyl_not_conj Wt p <> p /\
       cyl_not_rad Wr p <> cyl_not_conj Wt p) /\
    (-1 < cyl_rad_intercept2) /\
    (Wr <> Wt -> cyl_rad_intercept2 <> cyl_phase_intercept2).
  Proof.
    pose proof (Hr_ge_4 Wr HWr) as H4.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    pose proof (Qt_pos Wt HWt) as HQ.
    pose proof (Ft_is_4Qt Wt HWt) as HF.
    split; [| split; [| split]].
    - intros [r t]; split; reflexivity.
    - intros [r t] [Hr_c Ht_c].
      unfold is_rad_code, is_phase_code, cyl_not_rad, cyl_not_conj, not_sign, Fr, Ft, full in *; simp_pt.
      rewrite (sbp_not_is_complement Wr r) by lia.
      rewrite (sbp_not_is_complement Wt t) by lia.
      repeat split; try lia; intro Heq; inversion Heq; lia.
    - unfold cyl_rad_intercept2; lia.
    - intros Hneq Heq.
      unfold cyl_rad_intercept2, cyl_phase_intercept2, Ft, Fr, full in *.
      assert (Hpow : 2 ^ Wr = 2 ^ Wt) by lia.
      destruct (Z.lt_total Wr Wt) as [Hlt | [Heqw | Hgt]].
      + pose proof (Z.pow_lt_mono_r 2 Wr Wt ltac:(lia) ltac:(lia) Hlt). lia.
      + contradiction.
      + pose proof (Z.pow_lt_mono_r 2 Wt Wr ltac:(lia) ltac:(lia) Hgt). lia.
  Qed.

  (** 5.4 Combined radial/phase intercept sandwich bound on finite cylinder codes. *)

  Theorem cyl_finite_intercept_sandwich_bounds : forall p,
    is_cyl_finite Wr Wt p ->
    let dr := Z.abs (2 * fst p - cyl_rad_intercept2) in
    let dt := Z.abs (2 * snd p - cyl_phase_intercept2) in
    2 <= fst p <= 2 * Hr Wr - 3 /\
    0 <= snd p <= Ft Wt - 1 /\
    1 <= dr <= 2 * Hr Wr - 5 /\
    1 <= dt <= Ft Wt - 1 /\
    1 <= 2 * snd p + 1 <= 2 * Ft Wt - 1 /\
    2 <= dr + dt <= (2 * Hr Wr - 5) + (Ft Wt - 1) /\
    Z.abs (2 * fst (cyl_not_recip Wr Wt p) - cyl_rad_intercept2) = dr /\
    Z.abs (2 * snd (cyl_not_recip Wr Wt p) - cyl_phase_intercept2) = dt.
  Proof.
    intros [r t] [Hfr Ht_c] dr dt; simp_pt.
    pose proof (Hr_ge_4 Wr HWr) as H4.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr_full.
    pose proof (Qt_pos Wt HWt) as HQ.
    pose proof (Ft_is_4Qt Wt HWt) as HF.
    pose proof (Ft_is_2Ht Wt HWt) as HF2.
    unfold is_rad_finite in Hfr.
    apply (proj1 (is_finite_line_bounds (Hr Wr) r H4)) in Hfr.
    unfold dr, dt, cyl_rad_intercept2, cyl_phase_intercept2,
           is_phase_code, cyl_not_recip, not_sign, Fr, Ft, full in *; simp_pt.
    rewrite (sbp_not_is_complement Wr r) by lia.
    rewrite (sbp_not_is_complement Wt t) by lia.
    destruct (Z.le_gt_cases (Hr Wr) r); destruct (Z.le_gt_cases (Ht Wt) t).
    - rewrite (Z.abs_eq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_eq (2 * t - (2 ^ Wt - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wt - 1 - t) - (2 ^ Wt - 1))) by lia.
      repeat split; lia.
    - rewrite (Z.abs_eq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_neq (2 * t - (2 ^ Wt - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wt - 1 - t) - (2 ^ Wt - 1))) by lia.
      repeat split; lia.
    - rewrite (Z.abs_neq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_eq (2 * t - (2 ^ Wt - 1))) by lia.
      rewrite (Z.abs_neq (2 * (2 ^ Wt - 1 - t) - (2 ^ Wt - 1))) by lia.
      repeat split; lia.
    - rewrite (Z.abs_neq (2 * r - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wr - 1 - r) - (2 * Hr Wr - 1))) by lia.
      rewrite (Z.abs_neq (2 * t - (2 ^ Wt - 1))) by lia.
      rewrite (Z.abs_eq (2 * (2 ^ Wt - 1 - t) - (2 ^ Wt - 1))) by lia.
      repeat split; lia.
  Qed.

End PolarCylinderMirrorInterceptBounds.
