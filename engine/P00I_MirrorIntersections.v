(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00I_MirrorIntersections.v — Planes and axes intersecting at different
    sign and multiplicative mirrors, with EVERY mirror inversion as bitwise NOT.

    On a W-bit SBP number line (W = I + L, half = 2^(W-1), quarter = 2^(W-2),
    full = 2^W, one = 3/4 * full, neg_one = 1/4 * full - 1), BOTH sign inversion
    and multiplicative inversion (reciprocal) are pure carry-free bitwise NOTs:

      not_sign W c = Z.lxor (Z.ones W) c       (NOT all W bits [W-1:0])
      not_mult W c = Z.lxor (Z.ones (W - 1)) c (NOT sub-MSB bits [W-2:0], keep MSB)
      not_msb  W c = Z.lxor (2 ^ (W - 1)) c    (NOT MSB [W-1] only = not_sign o not_mult)

    What this establishes for intersecting lines and planes:

      1. Klein Four-Group (Z2 x Z2) of NOT Masks on One SBP Line (Section 1):
         - not_sign reflects across the virtual Sign Mirror at half - 1/2.
         - not_mult preserves the sign bit (MSB) and reflects the positive half
           across the virtual Positive Multiplicative Mirror at one - 1/2
           (pairing one - 1 <-> one and keeping [half + 2, full - 3] inside
           finite positives) while simultaneously reflecting the negative half
           across the virtual Negative Multiplicative Mirror at quarter - 1/2
           (pairing neg_one <-> neg_one + 1 and keeping [2, half - 3] inside
           finite negatives).
         - Relative to the virtual unit midpoint one - 1/2, not_mult is the
           0-ULP exact reciprocal v_mid(not_mult W c) = 1 / v_mid(c).
         - Quarter-Shift NOT Conjugacy: adding quarter = 2^(W-2) (a 2-bit op on
           [W-1:W-2] only, wire-through on all lower W-2 bits) conjugates
           not_sign into not_mult across the entire W-bit ring:
             not_mult W ((c + quarter) mod full) = (not_sign W c + quarter) mod full.

      2. Planes Intersecting at Different Sign & Mult Mirrors (Section 2):
         - Unified plane inversion plane_mirror_not Wx Wy kx ky for all four
           axis combinations (AxSign, AxSign), (AxMult, AxMult), (AxMult, AxSign),
           and (AxSign, AxMult) — every inversion is a pure XOR/NOT bitmask!
         - Also models code-anchored (M+, M+) (origin (one_x, one_y), product
           plane_madd) and semi-virtual Mixed (M+, S) (2-code dipole at the
           intersection, semidirect product-sum plane_ms_add).

      3. Transverse Intersection of Sign & Mult Mirrors on One Plane (Section 3):
         - The top 2 bits (c[W-1], c[W-2]) directly index the 4 sign/unit-scale
           chambers: 00 (v < -1), 01 (-1 < v < 0), 10 (0 < v < 1), 11 (v > 1).
         - On a 2-line plane, the 16-element Boolean NOT group (Z2)^4 generated
           by (not_sign_x, not_mult_x, not_sign_y, not_mult_y) acts transitively
           on all 16 sign/magnitude chambers!

      4. Two Planes Pi_1 and Pi_2 Intersecting in Space at Different Mirrors (Section 4):
         - Toroidal Quarter-Shift Map: conjugates Pi_1's Sign-Mirror NOT into
           Pi_2's Mult-Mirror NOT on all (x, y) in [0, 2^Wx) x [0, 2^Wy).
         - Two-Sided Virtual Sign-to-Mult Map s2m_not_plane: maps Pi_1's virtual
           sign crosshair directly onto Pi_2's virtual mult crosshair (sending
           Pi_1's 4 origin corners to Pi_2's 4 unit-flanking corners) and turns
           not_sign on Pi_1 into exact not_mult on Pi_2 for ANY magnitude remap r!
         - Flank-pinned exponential chart & 3D hinge-line plane intersections.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import N05_ContinuousLine N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00_NumberLine P00A_WordStructure P00C_Integers
                        P00E_NumberLineOps P00F_TwoReadings P00H_SignMirrorPlane.
From SBP Require Export N01_SignMirrorLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. UNIFIED MIRROR-INTERSECTION PLANES: (S,S), (M,M), (M,S), AND (S,M)     *)
(**    (Composed from N01_SignMirrorLine's Klein Four-Group)                  *)
(** ========================================================================= *)

Definition plane_mirror_not (Wx Wy : Z) (kx ky : MirrorAxis) (p : pt) : pt :=
  (axis_not Wx kx (fst p), axis_not Wy ky (snd p)).

Theorem plane_mirror_not_involutive : forall Wx Wy kx ky p,
  1 <= Wx -> 1 <= Wy ->
  plane_mirror_not Wx Wy kx ky (plane_mirror_not Wx Wy kx ky p) = p.
Proof.
  intros Wx Wy kx ky [x y] HWx HWy.
  unfold plane_mirror_not, axis_not; simp_pt.
  destruct kx, ky; unfold not_sign, not_mult; rewrite !sbp_not_involutive; reflexivity.
Qed.

(** Code-anchored Multiplicative Plane (M+, M+) and Mixed (M+, S) Plane *)
Section PlaneMirrorOps.

  Variables Ix Lx Iy Ly : Z.
  Hypothesis HIx : 2 <= Ix.
  Hypothesis HLx : 2 <= Lx.
  Hypothesis HIy : 2 <= Iy.
  Hypothesis HLy : 2 <= Ly.

  Let Hx := W.msb Ix Lx.
  Let Hy := W.msb Iy Ly.
  Let onex := W.one Ix Lx.
  Let oney := W.one Iy Ly.

  Definition mult_origin : pt := (onex, oney).

  Definition plane_mdisp (p : pt) : Z * Z :=
    (mdisp Ix Lx (fst p), mdisp Iy Ly (snd p)).

  Definition plane_madd (a b : pt) : pt :=
    het_prod onex oney (fst a) (snd a) (fst b) (snd b).

  Definition plane_mreflect (p : pt) : pt :=
    (line_reflect onex (fst p), line_reflect oney (snd p)).

  Definition plane_ms_add (mpy : Z) (a b : pt) : pt :=
    het_prod onex mpy (fst a) (snd a) (fst b) (snd b).

  (** Relationship between carry-chain 2*one - w (plane_mreflect) and carry-free
      bitwise NOT (not_mult): on the positive half they differ by exactly (1, 1),
      because not_mult reflects across the virtual mirror (one - 1/2). *)
  Theorem plane_not_mult_vs_mreflect : forall p,
    Hx <= fst p < W.full Ix Lx ->
    Hy <= snd p < W.full Iy Ly ->
    let p_not := plane_mirror_not (Ix + Lx) (Iy + Ly) AxMult AxMult p in
    fst p_not = fst (plane_mreflect p) - 1 /\
    snd p_not = snd (plane_mreflect p) - 1.
  Proof.
    intros [x y] Hxp Hyp p_not; simp_pt.
    destruct (not_mult_arithmetic_on_halves Ix Lx (Ix + Lx) x HIx HLx eq_refl) as [_ Hpx].
    destruct (not_mult_arithmetic_on_halves Iy Ly (Iy + Ly) y HIy HLy eq_refl) as [_ Hpy].
    destruct (Hpx Hxp) as [_ [Ex _]].
    destruct (Hpy Hyp) as [_ [Ey _]].
    unfold p_not, plane_mirror_not, axis_not, plane_mreflect, line_reflect, onex, oney; simp_pt.
    lia.
  Qed.

  Section PlaneMirrorRealReadings.
    Local Open Scope R_scope.

    Theorem plane_madd_is_componentwise_product : forall a b,
      W.val Ix Lx (fst (plane_madd a b)) = W.val Ix Lx (fst a) * W.val Ix Lx (fst b) /\
      W.val Iy Ly (snd (plane_madd a b)) = W.val Iy Ly (snd a) * W.val Iy Ly (snd b).
    Proof.
      intros [ax ay] [bx by_].
      unfold plane_madd, het_prod, line_add, omul_raw, onex, oney; simp_pt.
      split; [apply (W.val_mul Ix Lx HLx) | apply (W.val_mul Iy Ly HLy)].
    Qed.

    Theorem mixed_plane_mul_and_sum :
      forall Qx lnBx Qy lnBy mpy a b,
      0 < Qx -> 0 < Qy ->
      let r := plane_ms_add mpy a b in
      geo Qx lnBx (IZR (mdisp Ix Lx (fst r))) =
        geo Qx lnBx (IZR (mdisp Ix Lx (fst a))) * geo Qx lnBx (IZR (mdisp Ix Lx (fst b))) /\
      off Qy lnBy (IZR (sdisp mpy (snd r))) =
        off Qy lnBy (IZR (sdisp mpy (snd a))) + off Qy lnBy (IZR (sdisp mpy (snd b))).
    Proof.
      intros Qx lnBx Qy lnBy mpy [ax ay] [bx by_] HQx HQy r.
      unfold r, plane_ms_add, het_prod, onex; simp_pt.
      destruct (mult_mirror_add_is_product Qx lnBx HQx Ix Lx ax bx) as [_ Hx_m].
      destruct (sign_mirror_add_is_sum Qy lnBy HQy mpy ay by_) as [_ Hy_s].
      unfold madd in Hx_m; unfold sadd in Hy_s.
      exact (conj Hx_m Hy_s).
    Qed.
  End PlaneMirrorRealReadings.

End PlaneMirrorOps.

(** ========================================================================= *)
(** 2. TRANSVERSE SIGN & MULT MIRRORS ON ONE PLANE: TOP-2-BIT 16-CHAMBER GRID *)
(** ========================================================================= *)

(** On a 2-number-line plane, the 4-bit chamber tag (line_chamber2 Wx x, line_chamber2 Wy y)
    partitions the plane into 16 sign/unit-scale chambers, and the 4-bit Boolean
    NOT group (sx, mx, sy, my) acts simply transitively on all 16 chambers! *)
Definition plane_chamber4 (Wx Wy : Z) (p : pt) : (bool * bool) * (bool * bool) :=
  (line_chamber2 Wx (fst p), line_chamber2 Wy (snd p)).

Definition plane_not_group16
  (Wx Wy : Z) (sx mx sy my : bool) (p : pt) : pt :=
  (line_not_group Wx sx mx (fst p), line_not_group Wy sy my (snd p)).

Theorem plane_not_group16_transitive_on_chambers :
  forall Wx Wy p (tx1 tx0 ty1 ty0 : bool),
  2 <= Wx -> 2 <= Wy ->
  exists sx mx sy my : bool,
    plane_chamber4 Wx Wy (plane_not_group16 Wx Wy sx mx sy my p) =
      ((tx1, tx0), (ty1, ty0)).
Proof.
  intros Wx Wy [x y] tx1 tx0 ty1 ty0 HWx HWy.
  destruct (line_not_group_transitive Wx x tx1 tx0 HWx) as [sx [mx Ex]].
  destruct (line_not_group_transitive Wy y ty1 ty0 HWy) as [sy [my Ey]].
  exists sx, mx, sy, my.
  unfold plane_chamber4, plane_not_group16; simp_pt.
  rewrite Ex, Ey. reflexivity.
Qed.

(** ========================================================================= *)
(** 4. TWO PLANES INTERSECTING IN SPACE AT DIFFERENT SIGN & MULT MIRRORS      *)
(** ========================================================================= *)

(** ** 4A. Toroidal Quarter-Shift Map Between Sign-Plane Pi_1 and Mult-Plane Pi_2:
           Conjugates Sign-Mirror NOT into Mult-Mirror NOT on EVERY plane word! *)

Definition plane_s2m_wrap (Wx Wy : Z) (p1 : pt) : pt :=
  ((fst p1 + 2 ^ (Wx - 2)) mod 2 ^ Wx,
   (snd p1 + 2 ^ (Wy - 2)) mod 2 ^ Wy).

Theorem plane_s2m_wrap_conjugates_not : forall Wx Wy p1,
  2 <= Wx -> 2 <= Wy ->
  0 <= fst p1 < 2 ^ Wx -> 0 <= snd p1 < 2 ^ Wy ->
  plane_mirror_not Wx Wy AxMult AxMult (plane_s2m_wrap Wx Wy p1) =
    plane_s2m_wrap Wx Wy (plane_mirror_not Wx Wy AxSign AxSign p1).
Proof.
  intros Wx Wy [x1 y1] HWx HWy Hx1 Hy1.
  unfold plane_mirror_not, plane_s2m_wrap, axis_not; simp_pt.
  rewrite !quarter_shift_conjugates_not_sign_to_not_mult by assumption.
  reflexivity.
Qed.

(** ** 4B. Two-Sided Virtual Sign-to-Mult Seam Map (s2m_not_plane):
           Pins Pi_1's virtual sign mirror (H1 - 1 | H1) directly to Pi_2's
           virtual multiplicative mirror (one2 - 1 | one2), applying an
           arbitrary magnitude remap rx, ry (such as csd_rebase in P07B).
           Turns Pi_1's not_sign into EXACT Pi_2 not_mult! *)

Definition s2m_not_plane
  (rx ry : Z -> Z) (H1x H1y one2x one2y : Z) (p1 : pt) : pt :=
  (s2m_not_axis rx H1x one2x (fst p1),
   s2m_not_axis ry H1y one2y (snd p1)).

Theorem s2m_not_plane_not_sign_is_not_mult :
  forall (rx ry : Z -> Z) W1x W1y I2x L2x I2y L2y p1,
  2 <= W1x -> 2 <= W1y ->
  2 <= I2x -> 2 <= L2x -> 2 <= I2y -> 2 <= L2y ->
  let H1x := 2 ^ (W1x - 1) in
  let H1y := 2 ^ (W1y - 1) in
  let one2x := W.one I2x L2x in
  let one2y := W.one I2y L2y in
  0 <= fst p1 < 2 ^ W1x -> 0 <= snd p1 < 2 ^ W1y ->
  W.msb I2x L2x <= fst (s2m_not_plane rx ry H1x H1y one2x one2y p1) < W.full I2x L2x ->
  W.msb I2y L2y <= snd (s2m_not_plane rx ry H1x H1y one2x one2y p1) < W.full I2y L2y ->
  s2m_not_plane rx ry H1x H1y one2x one2y
    (plane_mirror_not W1x W1y AxSign AxSign p1) =
  plane_mirror_not (I2x + L2x) (I2y + L2y) AxMult AxMult
    (s2m_not_plane rx ry H1x H1y one2x one2y p1).
Proof.
  intros rx ry W1x W1y I2x L2x I2y L2y [x1 y1]
         HW1x HW1y HI2x HL2x HI2y HL2y H1x H1y one2x one2y Hx1 Hy1 Hrx Hry.
  unfold H1x, H1y, one2x, one2y, s2m_not_plane, plane_mirror_not, axis_not in *; simp_pt.
  rewrite (s2m_not_axis_intertwines_not rx W1x I2x L2x (I2x + L2x) x1) by (lia || exact Hrx).
  rewrite (s2m_not_axis_intertwines_not ry W1y I2y L2y (I2y + L2y) y1) by (lia || exact Hry).
  reflexivity.
Qed.

(** Zero-fixing remaps map Pi_1's 4 sign-origin corners directly onto Pi_2's
    4 virtual-multiplicative-mirror corners (one - 1 | one) x (one - 1 | one)! *)
Theorem s2m_not_plane_maps_origin_corners :
  forall (rx ry : Z -> Z) H1x H1y one2x one2y,
  rx 0 = 0 -> ry 0 = 0 ->
  s2m_not_plane rx ry H1x H1y one2x one2y (corner_pp H1x H1y) = (one2x, one2y) /\
  s2m_not_plane rx ry H1x H1y one2x one2y (corner_np H1x H1y) = (one2x - 1, one2y) /\
  s2m_not_plane rx ry H1x H1y one2x one2y (corner_nn H1x H1y) = (one2x - 1, one2y - 1) /\
  s2m_not_plane rx ry H1x H1y one2x one2y (corner_pn H1x H1y) = (one2x, one2y - 1).
Proof.
  intros rx ry H1x H1y one2x one2y Hrx0 Hry0.
  unfold s2m_not_plane, s2m_not_axis,
         corner_pp, corner_np, corner_nn, corner_pn,
         c_smallest_pos, c_smallest_neg; simp_pt.
  destruct (Z.ltb_spec H1x H1x); try lia.
  destruct (Z.ltb_spec (H1x - 1) H1x); try lia.
  destruct (Z.ltb_spec H1y H1y); try lia.
  destruct (Z.ltb_spec (H1y - 1) H1y); try lia.
  replace (H1x - H1x) with 0 by lia.
  replace (H1x - 1 - (H1x - 1)) with 0 by lia.
  replace (H1y - H1y) with 0 by lia.
  replace (H1y - 1 - (H1y - 1)) with 0 by lia.
  rewrite Hrx0, Hry0.
  repeat split; f_equal; lia.
Qed.

(** ** 4C. Flank-Pinned Exponential Chart & 3D Hinge-Line Intersections *)

Definition chart_s2m_flank (mpx1 mpy1 one2x one2y : Z) (p1 : pt) : pt :=
  (one2x + (fst p1 - mpx1), one2y + (snd p1 - mpy1)).

Theorem chart_s2m_flank_homomorphism :
  forall mpx1 mpy1 I2x L2x I2y L2y a b,
  chart_s2m_flank mpx1 mpy1 (W.one I2x L2x) (W.one I2y L2y) (plane_sadd mpx1 mpy1 a b) =
  plane_madd I2x L2x I2y L2y
    (chart_s2m_flank mpx1 mpy1 (W.one I2x L2x) (W.one I2y L2y) a)
    (chart_s2m_flank mpx1 mpy1 (W.one I2x L2x) (W.one I2y L2y) b).
Proof.
  intros mpx1 mpy1 I2x L2x I2y L2y [ax ay] [bx by_].
  unfold chart_s2m_flank, plane_sadd, plane_madd, het_prod, line_add, omul_raw; simp_pt.
  f_equal; ring.
Qed.

Theorem chart_s2m_flank_is_exponential :
  forall (Qx lnBx Qy lnBy : R) mpx1 mpy1 I2x L2x I2y L2y p1,
  let p2 := chart_s2m_flank mpx1 mpy1 (W.one I2x L2x) (W.one I2y L2y) p1 in
  geo Qx lnBx (IZR (mdisp I2x L2x (fst p2))) =
    exp (fst (plane_off Qx lnBx Qy lnBy mpx1 mpy1 p1)) /\
  geo Qy lnBy (IZR (mdisp I2y L2y (snd p2))) =
    exp (snd (plane_off Qx lnBx Qy lnBy mpx1 mpy1 p1)).
Proof.
  intros Qx lnBx Qy lnBy mpx1 mpy1 I2x L2x I2y L2y [x1 y1] p2.
  unfold p2, chart_s2m_flank, mdisp, plane_off, sdisp, geo, off; simp_pt.
  replace (W.one I2x L2x + (x1 - mpx1) - W.one I2x L2x) with (x1 - mpx1) by ring.
  replace (W.one I2y L2y + (y1 - mpy1) - W.one I2y L2y) with (y1 - mpy1) by ring.
  split; reflexivity.
Qed.

(** Dual-Anchor Hinge Stepping along a shared line Lx between a Sign-Mirror
    Plane Pi_1 and a Multiplicative-Mirror Plane Pi_2: *)
Theorem hinge_dual_anchor_step :
  forall (Qx lnBx : R) Ix Lx x (k : nat),
  (0 < Qx)%R ->
  sdisp (W.msb Ix Lx) x - mdisp Ix Lx x = W.quarter Ix * W.rdx Lx /\
  off Qx lnBx (IZR (sdisp (W.msb Ix Lx) (line_integrate x k))) =
    (off Qx lnBx (IZR (sdisp (W.msb Ix Lx) x)) + INR k * off Qx lnBx 1)%R /\
  geo Qx lnBx (IZR (mdisp Ix Lx (line_integrate x k))) =
    (geo Qx lnBx (IZR (mdisp Ix Lx x)) * geo Qx lnBx (INR k))%R.
Proof.
  intros Qx lnBx Ix Lx x k HQx.
  split; [| split].
  - unfold sdisp, mdisp, W.one, W.msb, W.word, W.idx_one. ring.
  - unfold line_integrate, sdisp, off.
    replace (x + Z.of_nat k - W.msb Ix Lx) with ((x - W.msb Ix Lx) + Z.of_nat k) by ring.
    rewrite plus_IZR, <- INR_IZR_INZ. field. lra.
  - unfold line_integrate, mdisp.
    replace (x + Z.of_nat k - W.one Ix Lx) with ((x - W.one Ix Lx) + Z.of_nat k) by ring.
    rewrite plus_IZR, <- INR_IZR_INZ.
    apply (geo_add_is_product Qx lnBx HQx).
Qed.

Example sbp16_not_mirrors_check :
  not_sign 16 0x7FFF = 0x8000 /\
  not_mult 16 0xBFFF = 0xC000 /\
  not_mult 16 0xC000 = 0xBFFF /\
  not_mult 16 0x3FFF = 0x4000 /\
  not_msb  16 0x4000 = 0xC000 /\
  plane_s2m_wrap 16 16 (0x7FFF, 0x8000) = (0xBFFF, 0xC000).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** 5. COUPLED IDELE-SPECTRAL PLANE & ORTHOGONAL MIRROR INTERSECTION          *)
(** ========================================================================= *)

Section IdeleSpectralMirrorIntersection.
  Local Open Scope R_scope.

  Definition is_idele_mirror (p : finite_idele * (R * R)) : finite_idele * (R * R) :=
    (idele_inv (fst p), snd p).

  Definition is_spec_mirror (p : finite_idele * (R * R)) : finite_idele * (R * R) :=
    (fst p, spec_mirror (snd p)).

  Definition is_joint_mirror (p : finite_idele * (R * R)) : finite_idele * (R * R) :=
    (idele_inv (fst p), spec_mirror (snd p)).

  Theorem is_mirrors_invol_and_commute : forall p : finite_idele * (R * R),
    is_idele_mirror (is_idele_mirror p) = p /\
    is_spec_mirror (is_spec_mirror p) = p /\
    is_joint_mirror (is_joint_mirror p) = p /\
    is_idele_mirror (is_spec_mirror p) = is_joint_mirror p /\
    is_spec_mirror (is_idele_mirror p) = is_joint_mirror p /\
    is_idele_mirror (is_spec_mirror p) = is_spec_mirror (is_idele_mirror p).
  Proof.
    intros [a z].
    unfold is_idele_mirror, is_spec_mirror, is_joint_mirror; simpl.
    repeat split; rewrite ?idele_inv_invol, ?spec_mirror_invol; reflexivity.
  Qed.

  Theorem is_joint_intercept_iff : forall p : finite_idele * (R * R),
    idele_log_norm (fst (is_idele_mirror p)) = idele_log_norm (fst p) /\
    snd (is_spec_mirror p) = snd p <->
    idele_log_norm (fst p) = 0 /\ spec_on_real_line (snd p).
  Proof.
    intros [a z].
    unfold is_idele_mirror, is_spec_mirror; simpl.
    rewrite idele_inv_fixed_iff, (proj2 (spec_on_real_line_iff 0 0 z)).
    tauto.
  Qed.

  Theorem is_principal_real_line_collapse :
    forall (f : R -> R) (xs : list (nat * Z)) (t : R),
    let p := (idele_principal xs, spec_coord u_sign_mirror t) in
    idele_log_norm (fst p) = 0 /\
    spec_on_real_line (snd p) /\
    idele_log_norm (fst (is_idele_mirror p)) = idele_log_norm (fst p) /\
    snd (is_spec_mirror p) = snd p /\
    idele_spectral_even_eval f (idele_principal xs) = 2 * f 0.
  Proof.
    intros f xs t p.
    assert (Hid : idele_log_norm (fst p) = 0).
    { unfold p; simpl. exact (proj1 (idele_principal_collapses_to_intercept xs)). }
    assert (Hsp : spec_on_real_line (snd p)).
    { unfold p; simpl.
      apply (proj2 (proj1 (spec_on_real_line_iff u_sign_mirror t (0, 0)))).
      reflexivity. }
    destruct (proj2 (is_joint_intercept_iff p) (conj Hid Hsp)) as [Hmi Hms].
    repeat split; try assumption.
    apply idele_spectral_even_principal.
  Qed.

  Theorem is_plane_intercept_bounds : forall (a : finite_idele) (sg t : R),
    in_unit_closed sg ->
    (- idele_total_norm a <= idele_log_norm a <= idele_total_norm a) /\
    (0 <= Rabs (snd (spec_coord sg t)) <= 1 / 2).
  Proof.
    intros a sg t Hsg.
    split.
    - apply idele_log_norm_bounds.
    - apply (proj2 (spec_collapse_dist_sym (0, 0) sg t) Hsg).
  Qed.

End IdeleSpectralMirrorIntersection.
