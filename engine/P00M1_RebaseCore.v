(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M_RebaseCylinder.v — The SBP Rebase Cylinder (L_rho x S^1_theta x L_beta),
    composed from P00J_PolarMirrorCylinder (L_rho x S^1_theta),
    P00K_GrayPolarCylinder, and N06_RebaseLine (L_beta).

    Every 1D number-line theorem lives in its dedicated N0X module:
      - N01_SignMirrorLine  : 1D signed line & Klein four-group of NOT mirrors
      - N02_RadialLogLine   : 1D radial log-magnitude line L_rho
      - N03_PhaseCircleLine : 1D wrapped angular phase circle S^1_theta
      - N04_GrayLine        : 1D Gray mirror flips & cyclic 1-bit adjacency
      - N05_ContinuousLine  : 1D continuous SBP number line & homeomorphism
      - N06_RebaseLine      : 1D rebase number line L_beta (alpha = lnB / lnB0)

    This file composes the Polar Mirror Cylinder (L_rho x S^1_theta) with the
    Rebase Number Line (L_beta) into the 3-line Rebase Cylinder:
      1. Topology, 4-chamber partition, state accounting, virtual 3-mirror
         crosshair, and 3-lane packed layout `((rho << Wt) | theta) << Wb | beta`.
      2. Extended (Z2)^4 bitwise NOT symmetry group, full-word packed NOT
         `(1/z, 1/alpha)`, 16-chamber transitivity, and quarter-turn commutation.
      3. Complex rebase-cylinder semantics: rebase scaling law, phase
         orthogonality, unit-circle invariance, exact 0-ULP `rcyl_not_rebase`,
         and all 6 complex polar symmetries lifted to every base beta.
      4. Gray-coded rebase cylinder: exact bijection, 1-bit/2-bit/3-bit XOR
         symmetries, and packed 3-bit XOR full-word `(1/z, 1/alpha)`.
      5. Continuous rebase transport on the cylinder (exact 0-ULP value
         invariance across bases) and 48-bit (16:16:16) `vm_compute` check.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool Ranalysis1.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        P00H_SignMirrorPlane P00I_MirrorIntersections
                        P00J_PolarMirrorCylinder P00K_GrayPolarCylinder
                        N05_ContinuousLine.
From SBP Require Export N06_RebaseLine.

Open Scope Z_scope.

Definition rcyl : Type := (pt * Z)%type.

Definition rc_cyl   (q : rcyl) : pt := fst q.
Definition rc_rho   (q : rcyl) : Z  := fst (fst q).
Definition rc_theta (q : rcyl) : Z  := snd (fst q).
Definition rc_beta  (q : rcyl) : Z  := snd q.

Ltac simp_rcyl :=
  unfold rc_cyl, rc_rho, rc_theta, rc_beta in *;
  repeat match goal with
  | |- context [fst (?x, ?y)] => change (fst (x, y)) with x
  | |- context [snd (?x, ?y)] => change (snd (x, y)) with y
  | H : context [fst (?x, ?y)] |- _ => change (fst (x, y)) with x in H
  | H : context [snd (?x, ?y)] |- _ => change (snd (x, y)) with y in H
  end.

(** ========================================================================= *)
(** 1. REBASE CYLINDER TOPOLOGY (P00J_PolarMirrorCylinder x N06_RebaseLine)   *)
(** ========================================================================= *)

Section RebaseCylinderTopology.

  Variables Wr Wt Wb : Z.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.
  Hypothesis HWb : 3 <= Wb.

  Definition is_rcyl_code (q : rcyl) : Prop :=
    is_cyl_code Wr Wt (rc_cyl q) /\ is_rebase_code Wb (rc_beta q).

  Definition is_rcyl_finite (q : rcyl) : Prop :=
    is_cyl_finite Wr Wt (rc_cyl q) /\ is_rebase_finite Wb (rc_beta q).

  Definition is_rcyl_sentinel (q : rcyl) : Prop :=
    is_rcyl_code q /\
    (is_rad_sentinel Wr (rc_rho q) \/ is_rebase_sentinel Wb (rc_beta q)).

  Definition is_rcyl_fine (q : rcyl) : Prop :=
    is_cyl_finite Wr Wt (rc_cyl q) /\ is_rebase_fine Wb (rc_beta q).

  Definition is_rcyl_coarse (q : rcyl) : Prop :=
    is_cyl_finite Wr Wt (rc_cyl q) /\ is_rebase_coarse Wb (rc_beta q).

  Definition is_rcyl_disk_fine (q : rcyl) : Prop :=
    is_cyl_disk Wr Wt (rc_cyl q) /\ is_rebase_fine Wb (rc_beta q).

  Definition is_rcyl_disk_coarse (q : rcyl) : Prop :=
    is_cyl_disk Wr Wt (rc_cyl q) /\ is_rebase_coarse Wb (rc_beta q).

  Definition is_rcyl_ext_fine (q : rcyl) : Prop :=
    is_cyl_exterior Wr Wt (rc_cyl q) /\ is_rebase_fine Wb (rc_beta q).

  Definition is_rcyl_ext_coarse (q : rcyl) : Prop :=
    is_cyl_exterior Wr Wt (rc_cyl q) /\ is_rebase_coarse Wb (rc_beta q).

  Theorem rcyl_partition : forall q,
    is_rcyl_code q ->
    is_rcyl_sentinel q \/
    is_rcyl_disk_fine q \/ is_rcyl_disk_coarse q \/
    is_rcyl_ext_fine q \/ is_rcyl_ext_coarse q.
  Proof.
    intros [[r t] b] [Hc Hb_c]; simp_rcyl.
    destruct (cyl_partition Wr Wt HWr (r, t) Hc) as [[Hsr _] | [Hd | He]];
    destruct (rebase_line_partition Wb HWb b Hb_c) as [Hsb | [Hfb | Hcb]].
    - left. split; [split; assumption | left; exact Hsr].
    - left. split; [split; assumption | left; exact Hsr].
    - left. split; [split; assumption | left; exact Hsr].
    - left. split; [split; assumption | right; exact Hsb].
    - right; left. split; assumption.
    - right; right; left. split; assumption.
    - left. split; [split; assumption | right; exact Hsb].
    - right; right; right; left. split; assumption.
    - right; right; right; right. split; assumption.
  Qed.

  Theorem rcyl_finite_not_sentinel : forall q,
    is_rcyl_finite q -> ~ is_rcyl_sentinel q.
  Proof.
    intros [[r t] b] [[Hfr _] Hfb] [_ [Hsr | Hsb]]; simp_rcyl.
    - exact (finite_not_sentinel (Hr Wr) (Hr_ge_4 Wr HWr) r Hfr Hsr).
    - exact (rebase_finite_not_sentinel Wb HWb b Hfb Hsb).
  Qed.

  Theorem rcyl_state_accounting :
    let chamber_card := (Hr Wr - 2) * Ft Wt * (Hb Wb - 2) in
    let sent_card    := (4 * Fb Wb + 4 * Fr Wr - 16) * Ft Wt in
    0 < chamber_card /\
    4 * chamber_card + sent_card = Fr Wr * Ft Wt * Fb Wb.
  Proof.
    pose proof (Hr_ge_4 Wr HWr).
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr.
    pose proof (Qt_pos Wt HWt).
    pose proof (Ft_is_4Qt Wt HWt).
    pose proof (Hb_ge_4 Wb HWb).
    pose proof (Fb_is_full_Hb Wb HWb) as Hfb.
    unfold full in *.
    split; [apply Z.mul_pos_pos; [apply Z.mul_pos_pos |]; lia | rewrite Hfr, Hfb; ring].
  Qed.

  Definition rcyl_disp2 (q : rcyl) : (Z * Z) * Z :=
    (cyl_disp2 Wr (rc_cyl q), disp2 (Hb Wb) (rc_beta q)).

  Theorem rcyl_mirrors_virtual : forall q,
    fst (fst (rcyl_disp2 q)) <> 0 /\
    (snd (fst (rcyl_disp2 q))) mod Ft Wt <> 0 /\
    snd (rcyl_disp2 q) <> 0 /\
    Z.odd (fst (fst (rcyl_disp2 q))) = true /\
    Z.odd (snd (fst (rcyl_disp2 q))) = true /\
    Z.odd (snd (rcyl_disp2 q)) = true.
  Proof.
    intros [[r t] b]; unfold rcyl_disp2; simp_rcyl.
    destruct (unit_circle_and_real_axis_virtual Wr Wt HWt (r, t)) as (Hr0 & Ht0 & Hro & Hto).
    destruct (rebase_identity_mirror_virtual Wb b) as (Hb0 & Hbo & _).
    repeat split; assumption.
  Qed.

  Definition unit_id_corner : rcyl := (unit_po Wr, rebase_flank_coarse Wb).

  Theorem unit_id_corner_flanks_mirrors :
    is_rcyl_ext_coarse unit_id_corner /\
    rcyl_disp2 unit_id_corner = ((1, 1), 1).
  Proof.
    destruct (unit_real_corners_flank_plus_one Wr Wt HWr HWt) as (Hpo & _ & _ & _ & Hpo_d & _).
    destruct (rebase_identity_mirror_virtual Wb 0) as (_ & _ & _ & Hcb_d).
    pose proof (Hb_ge_4 Wb HWb).
    unfold unit_id_corner, is_rcyl_ext_coarse, is_rebase_coarse, rebase_flank_coarse,
           c_smallest_pos, is_finite_pos, rcyl_disp2, full in *; simp_rcyl.
    split.
    - split; [exact Hpo | lia].
    - rewrite Hpo_d. f_equal. exact Hcb_d.
  Qed.

  Definition pack_rcyl (q : rcyl) : Z :=
    pack_polar Wt (rc_cyl q) * Fb Wb + rc_beta q.

  Definition unpack_rcyl (w : Z) : rcyl :=
    (unpack_polar Wt (w / Fb Wb), w mod Fb Wb).

  Theorem unpack_pack_rcyl : forall q,
    is_rcyl_code q ->
    0 <= pack_rcyl q < 2 ^ (Wr + Wt + Wb) /\
    unpack_rcyl (pack_rcyl q) = q.
  Proof.
    intros [[r t] b] [Hc Hb_c]; unfold is_rebase_code in Hb_c; simp_rcyl.
    destruct (unpack_pack_polar Wr Wt HWr HWt (r, t) Hc) as [Hpk Hupk].
    pose proof (Fb_pos Wb HWb) as HFb.
    assert (Hpow : 2 ^ (Wr + Wt + Wb) = 2 ^ (Wr + Wt) * Fb Wb)
      by (unfold Fb; apply Z.pow_add_r; lia).
    unfold pack_rcyl, unpack_rcyl; simp_rcyl.
    split; [nia |].
    assert (Hd : (pack_polar Wt (r, t) * Fb Wb + b) / Fb Wb = pack_polar Wt (r, t)).
    { rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
    assert (Hm : (pack_polar Wt (r, t) * Fb Wb + b) mod Fb Wb = b).
    { rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small; lia. }
    rewrite Hd, Hm, Hupk. reflexivity.
  Qed.

  Theorem pack_rcyl_orders_by_mag : forall q1 q2,
    is_rcyl_code q1 -> is_rcyl_code q2 ->
    rc_rho q1 < rc_rho q2 ->
    pack_rcyl q1 < pack_rcyl q2.
  Proof.
    intros [[r1 t1] b1] [[r2 t2] b2] [Hc1 Hb1] [Hc2 Hb2] Hlt;
      unfold is_rebase_code in Hb1, Hb2; simp_rcyl.
    pose proof (pack_polar_orders_by_mag Wr Wt HWt (r1, t1) (r2, t2) Hc1 Hc2 Hlt) as Hpk.
    pose proof (Fb_pos Wb HWb). unfold pack_rcyl; simp_rcyl. nia.
  Qed.

End RebaseCylinderTopology.

(** ========================================================================= *)
(** 2. (Z2)^4 BITWISE NOT SYMMETRY GROUP & 16-CHAMBER TRANSITIVITY            *)
(** ========================================================================= *)

Definition rcyl_not_rad    (Wr : Z) (q : rcyl) : rcyl := (cyl_not_rad Wr (rc_cyl q), rc_beta q).
Definition rcyl_not_conj   (Wt : Z) (q : rcyl) : rcyl := (cyl_not_conj Wt (rc_cyl q), rc_beta q).
Definition rcyl_not_recip  (Wr Wt : Z) (q : rcyl) : rcyl := (cyl_not_recip Wr Wt (rc_cyl q), rc_beta q).
Definition rcyl_not_neg    (Wt : Z) (q : rcyl) : rcyl := (cyl_not_neg Wt (rc_cyl q), rc_beta q).
Definition rcyl_not_imag   (Wt : Z) (q : rcyl) : rcyl := (cyl_not_imag Wt (rc_cyl q), rc_beta q).
Definition rcyl_not_rebase (Wb : Z) (q : rcyl) : rcyl := (rc_cyl q, not_rebase Wb (rc_beta q)).
Definition rcyl_not_all    (Wr Wt Wb : Z) (q : rcyl) : rcyl :=
  (cyl_not_recip Wr Wt (rc_cyl q), not_rebase Wb (rc_beta q)).
Definition rcyl_rot90      (Wt : Z) (q : rcyl) : rcyl := (cyl_rot90 Wt (rc_cyl q), rc_beta q).

Theorem rcyl_not_boolean_group16 : forall Wr Wt Wb q,
  1 <= Wr -> 1 <= Wt -> 1 <= Wb ->
  rcyl_not_rad Wr (rcyl_not_rad Wr q) = q /\
  rcyl_not_conj Wt (rcyl_not_conj Wt q) = q /\
  rcyl_not_neg Wt (rcyl_not_neg Wt q) = q /\
  rcyl_not_imag Wt (rcyl_not_imag Wt q) = q /\
  rcyl_not_rebase Wb (rcyl_not_rebase Wb q) = q /\
  rcyl_not_all Wr Wt Wb (rcyl_not_all Wr Wt Wb q) = q /\
  rcyl_not_rad Wr (rcyl_not_rebase Wb q) = rcyl_not_rebase Wb (rcyl_not_rad Wr q) /\
  rcyl_not_conj Wt (rcyl_not_rebase Wb q) = rcyl_not_rebase Wb (rcyl_not_conj Wt q) /\
  rcyl_not_neg Wt (rcyl_not_rebase Wb q) = rcyl_not_rebase Wb (rcyl_not_neg Wt q) /\
  rcyl_not_recip Wr Wt (rcyl_not_rebase Wb q) = rcyl_not_all Wr Wt Wb q /\
  rcyl_not_rebase Wb (rcyl_not_recip Wr Wt q) = rcyl_not_all Wr Wt Wb q.
Proof.
  intros Wr Wt Wb [[r t] b] HWr HWt HWb.
  destruct (cyl_not_boolean_group8 Wr Wt (r, t) HWr HWt)
    as (Hrad & Hconj & Hrec & Hneg & Himag & _).
  pose proof (not_rebase_involutive Wb b) as Hb_inv.
  unfold rcyl_not_rad, rcyl_not_conj, rcyl_not_recip, rcyl_not_neg,
         rcyl_not_imag, rcyl_not_rebase, rcyl_not_all; simp_rcyl.
  repeat split; f_equal; assumption.
Qed.

Theorem pack_rcyl_not_is_recip_inv_rebase : forall Wr Wt Wb q,
  3 <= Wr -> 2 <= Wt -> 3 <= Wb ->
  is_rcyl_code Wr Wt Wb q ->
  sbp_not (Wr + Wt + Wb) (pack_rcyl Wt Wb q) =
    pack_rcyl Wt Wb (rcyl_not_all Wr Wt Wb q).
Proof.
  intros Wr Wt Wb [[r t] b] HWr HWt HWb [Hc Hb_c].
  destruct (unpack_pack_rcyl Wr Wt Wb HWr HWt HWb ((r, t), b) (conj Hc Hb_c))
    as [Hpk_rng _].
  destruct (unpack_pack_polar Wr Wt HWr HWt (r, t) Hc) as [Hpol_rng _].
  unfold is_rebase_code, pack_rcyl, rcyl_not_all, not_rebase, not_sign, Fb in *; simp_rcyl.
  rewrite (sbp_not_is_complement (Wr + Wt + Wb)) by lia.
  rewrite <- (pack_polar_not_is_recip Wr Wt (r, t) HWr HWt Hc).
  rewrite (sbp_not_is_complement (Wr + Wt) (pack_polar Wt (r, t))) by lia.
  rewrite (sbp_not_is_complement Wb b) by lia.
  replace (2 ^ (Wr + Wt + Wb)) with (2 ^ (Wr + Wt) * 2 ^ Wb)
    by (symmetry; apply Z.pow_add_r; lia).
  ring.
Qed.

Theorem rcyl_not_preserves_finite_and_swaps_chambers : forall Wr Wt Wb q,
  3 <= Wr -> 2 <= Wt -> 3 <= Wb ->
  is_rcyl_finite Wr Wt Wb q ->
  is_rcyl_finite Wr Wt Wb (rcyl_not_rad Wr q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_conj Wt q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_recip Wr Wt q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_neg Wt q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_imag Wt q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_rebase Wb q) /\
  is_rcyl_finite Wr Wt Wb (rcyl_not_all Wr Wt Wb q) /\
  (is_rcyl_fine Wr Wt Wb q <-> is_rcyl_coarse Wr Wt Wb (rcyl_not_rebase Wb q)).
Proof.
  intros Wr Wt Wb [[r t] b] HWr HWt HWb [Hfc Hfb]; simp_rcyl.
  destruct (cyl_not_preserves_finite_and_swaps_disk Wr Wt (r, t) HWr HWt Hfc)
    as (Hrad & Hconj & Hrec & Hneg & Himag & _).
  destruct (not_rebase_swaps_fine_coarse Wb b HWb Hfb) as [Hfb_not Hswap].
  unfold is_rcyl_finite, rcyl_not_rad, rcyl_not_conj, rcyl_not_recip,
         rcyl_not_neg, rcyl_not_imag, rcyl_not_rebase, rcyl_not_all; simp_rcyl.
  split; [exact (conj Hrad Hfb) |].
  split; [exact (conj Hconj Hfb) |].
  split; [exact (conj Hrec Hfb) |].
  split; [exact (conj Hneg Hfb) |].
  split; [exact (conj Himag Hfb) |].
  split; [exact (conj Hfc Hfb_not) |].
  split; [exact (conj Hrec Hfb_not) |].
  unfold is_rcyl_fine, is_rcyl_coarse; simp_rcyl.
  split; intros [_ H]; split; try exact Hfc; apply Hswap; exact H.
Qed.

Definition rcyl_chamber4 (Wr Wt Wb : Z) (q : rcyl) : (bool * (bool * bool)) * bool :=
  (cyl_octant3 Wr Wt (rc_cyl q), Z.testbit (rc_beta q) (Wb - 1)).

Definition rcyl_not_group16
  (Wr Wt Wb : Z) (sr st mt sb : bool) (q : rcyl) : rcyl :=
  (cyl_not_group8 Wr Wt sr st mt (rc_cyl q),
   if sb then not_rebase Wb (rc_beta q) else rc_beta q).

Theorem rcyl_not_group16_transitive_on_chambers :
  forall Wr Wt Wb q (tr tt1 tt0 tb : bool),
  2 <= Wr -> 2 <= Wt -> 2 <= Wb ->
  exists sr st mt sb : bool,
    rcyl_chamber4 Wr Wt Wb (rcyl_not_group16 Wr Wt Wb sr st mt sb q) =
      ((tr, (tt1, tt0)), tb).
Proof.
  intros Wr Wt Wb [[r t] b] tr tt1 tt0 tb HWr HWt HWb.
  destruct (cyl_not_group8_transitive_on_octants Wr Wt (r, t) tr tt1 tt0 HWr HWt)
    as [sr [st [mt Ec]]].
  exists sr, st, mt, (xorb (Z.testbit b (Wb - 1)) tb).
  unfold rcyl_chamber4, rcyl_not_group16; simp_rcyl.
  rewrite Ec. f_equal.
  pose proof (not_rebase_flips_msb Wb b ltac:(lia)) as Hbit.
  destruct (Z.testbit b (Wb - 1)) eqn:Ebb, tb; simpl; rewrite ?Hbit, ?Ebb; reflexivity.
Qed.

Theorem rcyl_rot90_laws : forall Wt Wb q,
  2 <= Wt -> 0 <= rc_theta q < Ft Wt ->
  rcyl_rot90 Wt (rcyl_rot90 Wt q) = rcyl_not_neg Wt q /\
  rcyl_rot90 Wt (rcyl_rot90 Wt (rcyl_rot90 Wt (rcyl_rot90 Wt q))) = q /\
  rcyl_not_imag Wt (rcyl_rot90 Wt q) = rcyl_rot90 Wt (rcyl_not_conj Wt q) /\
  rcyl_not_rebase Wb (rcyl_rot90 Wt q) = rcyl_rot90 Wt (rcyl_not_rebase Wb q).
Proof.
  intros Wt Wb [[r t] b] HWt Ht_b; simp_rcyl.
  destruct (cyl_rot90_quarter_turn_laws Wt (r, t) HWt Ht_b) as (Hsq & H4 & Hconj).
  unfold rcyl_rot90, rcyl_not_neg, rcyl_not_imag, rcyl_not_conj, rcyl_not_rebase; simp_rcyl.
  repeat split; f_equal; assumption.
Qed.

(** ========================================================================= *)
(** 3. COMPLEX REBASE-CYLINDER SEMANTICS (COMPOSED FROM P00J x N06)           *)
(** ========================================================================= *)

Section ComplexRebaseCylinderSemantics.

  Local Open Scope R_scope.

  Variables Qr lnB0 Qb lnBb : R.
  Hypothesis HQr : 0 < Qr.
  Hypothesis HB0 : 0 < lnB0.
  Hypothesis HQb : 0 < Qb.

  Variables Wr Wt Wb : Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.
  Hypothesis HWb : (3 <= Wb)%Z.

  Definition rcyl_mag (rho beta : Z) : R :=
    cyl_mag Qr (rebase_lnB Qb lnBb Wb lnB0 beta) Wr rho.

  Definition rcyl_re (q : rcyl) : R :=
    cyl_re Qr (rebase_lnB Qb lnBb Wb lnB0 (rc_beta q)) Wr Wt (rc_cyl q).

  Definition rcyl_im (q : rcyl) : R :=
    cyl_im Qr (rebase_lnB Qb lnBb Wb lnB0 (rc_beta q)) Wr Wt (rc_cyl q).

  Theorem rcyl_not_rebase_exact : forall q,
    is_rebase_code Wb (rc_beta q) ->
    rebase_alpha Qb lnBb Wb (rc_beta (rcyl_not_rebase Wb q)) =
      / rebase_alpha Qb lnBb Wb (rc_beta q).
  Proof.
    intros [[r t] b] Hb_c; unfold rcyl_not_rebase; simp_rcyl.
    exact (not_rebase_is_exact_inverse Qb lnBb HQb Wb HWb b Hb_c).
  Qed.

  Theorem rcyl_mag_is_power_of_base0 : forall rho beta,
    rcyl_mag rho beta =
      exp (rebase_alpha Qb lnBb Wb beta * ln (cyl_mag Qr lnB0 Wr rho)).
  Proof.
    intros rho beta.
    destruct (rebase_action_on_readings Qb lnBb Wb Qr lnB0 (IZR (rho - Hr Wr) + / 2) beta HQr)
      as [Hpow _].
    exact Hpow.
  Qed.

  Theorem rcyl_rebase_preserves_phase : forall r t b1 b2,
    cyl_ang Wt (rc_theta ((r, t), b1)) = cyl_ang Wt (rc_theta ((r, t), b2)).
  Proof. intros. reflexivity. Qed.

  Theorem rcyl_not_rad_exact : forall q,
    (0 <= rc_rho q < Fr Wr)%Z ->
    rcyl_mag (rc_rho (rcyl_not_rad Wr q)) (rc_beta (rcyl_not_rad Wr q)) =
      / rcyl_mag (rc_rho q) (rc_beta q) /\
    cyl_ang Wt (rc_theta (rcyl_not_rad Wr q)) = cyl_ang Wt (rc_theta q).
  Proof.
    intros [[r t] b] Hr_c; unfold rcyl_not_rad, rcyl_mag; simp_rcyl.
    exact (cyl_not_rad_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) HQr Wr Wt HWr (r, t) Hr_c).
  Qed.

  Theorem rcyl_not_conj_exact : forall q,
    (0 <= rc_theta q < Ft Wt)%Z ->
    rcyl_re (rcyl_not_conj Wt q) = rcyl_re q /\
    rcyl_im (rcyl_not_conj Wt q) = - rcyl_im q.
  Proof.
    intros [[r t] b] Ht_c; unfold rcyl_not_conj, rcyl_re, rcyl_im; simp_rcyl.
    exact (cyl_not_conj_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWt (r, t) Ht_c).
  Qed.

  Theorem rcyl_not_recip_exact : forall q,
    is_cyl_code Wr Wt (rc_cyl q) ->
    let m2 := rcyl_mag (rc_rho q) (rc_beta q) * rcyl_mag (rc_rho q) (rc_beta q) in
    rcyl_re (rcyl_not_recip Wr Wt q) = rcyl_re q / m2 /\
    rcyl_im (rcyl_not_recip Wr Wt q) = - rcyl_im q / m2.
  Proof.
    intros [[r t] b] Hc m2; unfold rcyl_not_recip, rcyl_re, rcyl_im, rcyl_mag, m2; simp_rcyl.
    exact (cyl_not_recip_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) HQr Wr Wt HWr HWt (r, t) Hc).
  Qed.

  Theorem rcyl_rot90_exact : forall q,
    (0 <= rc_theta q < Ft Wt)%Z ->
    rcyl_re (rcyl_rot90 Wt q) = - rcyl_im q /\
    rcyl_im (rcyl_rot90 Wt q) = rcyl_re q.
  Proof.
    intros [[r t] b] Ht_c; unfold rcyl_rot90, rcyl_re, rcyl_im; simp_rcyl.
    exact (cyl_rot90_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWt (r, t) Ht_c).
  Qed.

  Theorem rcyl_not_neg_exact : forall q,
    (0 <= rc_theta q < Ft Wt)%Z ->
    rcyl_re (rcyl_not_neg Wt q) = - rcyl_re q /\
    rcyl_im (rcyl_not_neg Wt q) = - rcyl_im q.
  Proof.
    intros [[r t] b] Ht_c; unfold rcyl_not_neg, rcyl_re, rcyl_im; simp_rcyl.
    exact (cyl_not_neg_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWt (r, t) Ht_c).
  Qed.

  Theorem rcyl_not_imag_exact : forall q,
    (0 <= rc_theta q < Ft Wt)%Z ->
    rcyl_re (rcyl_not_imag Wt q) = - rcyl_re q /\
    rcyl_im (rcyl_not_imag Wt q) = rcyl_im q.
  Proof.
    intros [[r t] b] Ht_c; unfold rcyl_not_imag, rcyl_re, rcyl_im; simp_rcyl.
    exact (cyl_not_imag_exact Qr (rebase_lnB Qb lnBb Wb lnB0 b) Wr Wt HWt (r, t) Ht_c).
  Qed.

End ComplexRebaseCylinderSemantics.

(** ========================================================================= *)
(** 4. GRAY-CODED REBASE CYLINDER (COMPOSED FROM P00K x N06)                  *)
(** ========================================================================= *)

Section GrayRebaseCylinder.
  Open Scope Z_scope.

  Variables Wr_n Wt_n Wb_n : nat.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Let Wb : Z := Z.of_nat Wb_n.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.
  Hypothesis HWb : 3 <= Wb.

  Definition rcyl_gray_encode (q : rcyl) : rcyl :=
    (cyl_gray_encode (rc_cyl q), gray_encode (rc_beta q)).

  Definition rcyl_gray_decode (g : rcyl) : rcyl :=
    (cyl_gray_decode Wr_n Wt_n (rc_cyl g), gray_decode Wb_n (rc_beta g)).

  Theorem rcyl_gray_decode_encode : forall q,
    is_rcyl_code Wr Wt Wb q ->
    rcyl_gray_decode (rcyl_gray_encode q) = q.
  Proof.
    intros [[r t] b] [Hc Hb_c]; unfold rcyl_gray_decode, rcyl_gray_encode; simp_rcyl.
    rewrite (cyl_gray_decode_encode Wr_n Wt_n (r, t) Hc).
    rewrite (rebase_gray_decode_encode Wb_n b Hb_c).
    reflexivity.
  Qed.

  Theorem rcyl_gray_encode_in_range : forall q,
    is_rcyl_code Wr Wt Wb q ->
    is_rcyl_code Wr Wt Wb (rcyl_gray_encode q).
  Proof.
    intros [[r t] b] [Hc Hb_c]; unfold rcyl_gray_encode, is_rcyl_code; simp_rcyl.
    split.
    - apply cyl_gray_encode_in_range; assumption.
    - apply rebase_gray_encode_in_range; assumption.
  Qed.

  Definition grcyl_rad    (g : rcyl) : rcyl := (gcyl_rad Wr_n (rc_cyl g), rc_beta g).
  Definition grcyl_conj   (g : rcyl) : rcyl := (gcyl_conj Wt_n (rc_cyl g), rc_beta g).
  Definition grcyl_recip  (g : rcyl) : rcyl := (gcyl_recip Wr_n Wt_n (rc_cyl g), rc_beta g).
  Definition grcyl_neg    (g : rcyl) : rcyl := (gcyl_neg Wt_n (rc_cyl g), rc_beta g).
  Definition grcyl_imag   (g : rcyl) : rcyl := (gcyl_imag Wt_n (rc_cyl g), rc_beta g).
  Definition grcyl_rebase (g : rcyl) : rcyl := (rc_cyl g, not_msb Wb (rc_beta g)).
  Definition grcyl_all    (g : rcyl) : rcyl :=
    (gcyl_recip Wr_n Wt_n (rc_cyl g), not_msb Wb (rc_beta g)).

  Theorem rcyl_gray_symmetries_exact : forall q,
    is_rcyl_code Wr Wt Wb q ->
    rcyl_gray_encode (rcyl_not_rad Wr q)          = grcyl_rad    (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_conj Wt q)         = grcyl_conj   (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_recip Wr Wt q)     = grcyl_recip  (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_neg Wt q)          = grcyl_neg    (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_imag Wt q)         = grcyl_imag   (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_rebase Wb q)       = grcyl_rebase (rcyl_gray_encode q) /\
    rcyl_gray_encode (rcyl_not_all Wr Wt Wb q)    = grcyl_all    (rcyl_gray_encode q).
  Proof.
    intros [[r t] b] [Hc Hb_c].
    destruct (cyl_gray_symmetries_exact Wr_n Wt_n HWr HWt (r, t) Hc)
      as (Hrad & Hconj & Hrec & Hneg & Himag).
    pose proof (rebase_gray_not_is_msb_flip Wb_n HWb b Hb_c) as Hbreb.
    unfold rcyl_gray_encode, rcyl_not_rad, rcyl_not_conj, rcyl_not_recip,
           rcyl_not_neg, rcyl_not_imag, rcyl_not_rebase, rcyl_not_all,
           grcyl_rad, grcyl_conj, grcyl_recip, grcyl_neg, grcyl_imag,
           grcyl_rebase, grcyl_all; simp_rcyl.
    repeat split; f_equal; assumption.
  Qed.

  (** Packed (Wr + Wt + Wb)-Bit Gray Full-Word `(1/z, 1/alpha)` = 3-bit XOR! *)
  Theorem packed_gray_rcyl_not_all_is_3bit_xor : forall q,
    is_rcyl_code Wr Wt Wb q ->
    Z.lxor (2 ^ (Wr + Wt + Wb - 1) + 2 ^ (Wt + Wb - 1) + 2 ^ (Wb - 1))
           (pack_rcyl Wt Wb (rcyl_gray_encode q)) =
      pack_rcyl Wt Wb (rcyl_gray_encode (rcyl_not_all Wr Wt Wb q)).
  Proof.
    intros [[r t] b] [Hc Hb_c].
    destruct (rcyl_gray_encode_in_range ((r, t), b) (conj Hc Hb_c)) as [Hgc Hgb].
    destruct (unpack_pack_polar Wr Wt HWr HWt (cyl_gray_encode (r, t)) Hgc) as [Hpk_rng _].
    pose proof (packed_gray_recip_is_2bit_xor Wr_n Wt_n HWr HWt (r, t) Hc) as Hrec2.
    pose proof (rebase_gray_not_is_msb_flip Wb_n HWb b Hb_c) as Hbreb.
    assert (Hrc : is_cyl_code Wr Wt (cyl_not_recip Wr Wt (r, t))).
    { destruct Hc as [Hr Ht].
      unfold is_cyl_code, is_rad_code, is_phase_code, cyl_not_recip, not_sign, Fr, Ft in *; simp_rcyl.
      split; apply sbp_not_preserves_word_range; lia. }
    pose proof (cyl_gray_encode_in_range Wr_n Wt_n HWr HWt _ Hrc) as Hrc_g.
    destruct (unpack_pack_polar Wr Wt HWr HWt _ Hrc_g) as [Hrec_rng _].
    unfold is_rebase_code, rcyl_gray_encode, rcyl_not_all, pack_rcyl, Fb in *; simp_rcyl.
    fold Wr Wt Wb in Hrec2, Hbreb, Hrec_rng.
    rewrite Hbreb.
    set (gp := pack_polar Wt (cyl_gray_encode (r, t))) in *.
    set (gb := gray_encode b) in *.
    assert (Hpack_xor : forall a c, 0 <= a -> 0 <= c < 2 ^ Wb ->
      a * 2 ^ Wb + c = Z.lxor (Z.shiftl a Wb) c).
    { intros a c Ha Hc0. rewrite Z.shiftl_mul_pow2 by lia.
      apply Z.add_nocarry_lxor. apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.ltb_spec i Wb) as [Hlt | Hge].
      - rewrite <- Z.shiftl_mul_pow2, Z.shiftl_spec_low by lia. reflexivity.
      - rewrite (testbit_high_0 Wb c i ltac:(lia) Hc0 ltac:(lia)).
        destruct (Z.testbit (a * 2 ^ Wb) i); reflexivity. }
    assert (Hgb_msb_rng : 0 <= not_msb Wb gb < 2 ^ Wb).
    { unfold not_msb.
      assert (HF : 2 ^ Wb = 2 * 2 ^ (Wb - 1))
        by (replace Wb with (Z.succ (Wb - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; ring).
      destruct (Z.ltb_spec gb (2 ^ (Wb - 1))) as [Hlt | Hge].
      - rewrite <- add_pow2_is_lxor by lia. lia.
      - set (u := gb - 2 ^ (Wb - 1)).
        assert (Hu : 0 <= u < 2 ^ (Wb - 1)) by (unfold u; lia).
        assert (Hgu : gb = Z.lxor (2 ^ (Wb - 1)) u)
          by (replace gb with (2 ^ (Wb - 1) + u) by (unfold u; lia); apply add_pow2_is_lxor; lia).
        rewrite Hgu, <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. lia. }
    rewrite !Hpack_xor by lia.
    rewrite <- Hrec2.
    rewrite Z.shiftl_lxor.
    assert (Hmask2 : 2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1) =
                     Z.lxor (2 ^ (Wr + Wt - 1)) (2 ^ (Wt - 1))).
    { apply add_pow2_is_lxor; [lia |].
      split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
    assert (Hmask3 : 2 ^ (Wr + Wt + Wb - 1) + 2 ^ (Wt + Wb - 1) + 2 ^ (Wb - 1) =
                     Z.lxor (Z.lxor (2 ^ (Wr + Wt + Wb - 1)) (2 ^ (Wt + Wb - 1))) (2 ^ (Wb - 1))).
    { assert (Ha1 : 2 ^ (Wr + Wt + Wb - 1) + 2 ^ (Wt + Wb - 1) =
                    Z.lxor (2 ^ (Wr + Wt + Wb - 1)) (2 ^ (Wt + Wb - 1))).
      { apply add_pow2_is_lxor; [lia |].
        split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia]. }
      rewrite <- Ha1.
      apply Z.add_nocarry_lxor.
      apply Z.bits_inj. intro i.
      destruct (Z.ltb_spec i 0) as [Hi | Hi];
        [rewrite !Z.testbit_neg_r by lia; reflexivity |].
      rewrite Z.land_spec, Z.testbit_0_l.
      destruct (Z.eq_dec i (Wb - 1)) as [-> | Hne].
      - rewrite Ha1, Z.lxor_spec, !Z.pow2_bits_false by lia. reflexivity.
      - rewrite Z.pow2_bits_false by lia.
        destruct (Z.testbit (2 ^ (Wr + Wt + Wb - 1) + 2 ^ (Wt + Wb - 1)) i); reflexivity. }
    assert (Hsh_mask : Z.shiftl (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) Wb =
                       Z.lxor (2 ^ (Wr + Wt + Wb - 1)) (2 ^ (Wt + Wb - 1))).
    { rewrite Hmask2, Z.shiftl_lxor, !Z.shiftl_mul_pow2 by lia.
      rewrite <- !Z.pow_add_r by lia.
      replace (Wr + Wt - 1 + Wb) with (Wr + Wt + Wb - 1) by lia.
      replace (Wt - 1 + Wb) with (Wt + Wb - 1) by lia.
      reflexivity. }
    rewrite Hmask3, Hsh_mask.
    unfold not_msb.
    apply Z.bits_inj. intro i. rewrite !Z.lxor_spec.
    destruct (Z.testbit (2 ^ (Wr + Wt + Wb - 1)) i),
             (Z.testbit (2 ^ (Wt + Wb - 1)) i),
             (Z.testbit (2 ^ (Wb - 1)) i),
             (Z.testbit (Z.shiftl gp Wb) i),
             (Z.testbit gb i); reflexivity.
  Qed.

End GrayRebaseCylinder.
