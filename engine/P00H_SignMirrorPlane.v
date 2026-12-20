(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00H_SignMirrorPlane.v — The two-number-line plane intersecting at the
    sign mirror, with SBP inversion as bitwise NOT.

    On a W-bit SBP number line (half = 2^(W-1), full = 2^W), sign inversion
    across the virtual sign mirror (half - 1/2) is bitwise NOT on all W wires:

      sbp_not W c = Z.lxor (Z.ones W) c = (2^W - 1) - c

    Two SBP number lines Lx (width Wx, half Hx) and Ly (width Wy, half Hy)
    intersecting orthogonally at their virtual sign mirrors form the Sign-Mirror
    Plane, centered at (Hx - 1/2, Hy - 1/2):

      1. Bitwise NOT foundation: sbp_not W is a pure W-wire inverter (flipping
         every bit 0 .. W-1 with zero carry chain), involutive on all Z, equal
         to (full - 1) - c on [0, full), and agreeing with sentinel-safe sbp_neg
         everywhere off 0 and NaN.
      2. Virtual crosshair & virtual origin: no plane code (x, y) lies on either
         sign-mirror axis or at the intersection origin; in doubled coordinates
         disp2, every code sits on the odd lattice (2*Z + 1) x (2*Z + 1).
      3. Strict 4-quadrant partition: every finite code pair falls into a unique
         quadrant (++, -+, --, +-) decoded by the 2-bit MSB pair, with all four
         quadrants having identical cardinality (Hx - 2) * (Hy - 2) even when
         Wx <> Wy.
      4. Origin-flanking 4-corner quad: (Hx, Hy), (Hx-1, Hy), (Hx-1, Hy-1),
         (Hx, Hy-1) sit at (+-1, +-1) and uniquely minimize L1 distance (= 2).
      5. NOT-gate dihedral symmetries: X-mirror, Y-mirror, and origin inversions
         are pure bitmask NOTs (plane_not_x, plane_not_y, plane_not), upgrading
         on equal-width planes (Wx = Wy = W) to exact D4 quarter-turn rotation
         plane_rot90_not W (x, y) = (sbp_not W y, x) — wire swap + W inverters,
         exact order 4 on ALL integer pairs without side conditions.
      6. 2D Gray 1-bit adjacency, (Z \ {0})^2 bijection, virtual sign-mirror
         vector addition (plane_vadd / plane_sadd), and 90-degree Euclidean
         rotation in real values (plane_sval).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00A_WordStructure P00C_Integers
                        P00E_NumberLineOps P00F_TwoReadings.
From SBP Require Export N01_SignMirrorLine.

Open Scope Z_scope.

Ltac simp_pt :=
  repeat match goal with
  | |- context [fst (?x, ?y)] => change (fst (x, y)) with x
  | |- context [snd (?x, ?y)] => change (snd (x, y)) with y
  | H : context [fst (?x, ?y)] |- _ => change (fst (x, y)) with x in H
  | H : context [snd (?x, ?y)] |- _ => change (snd (x, y)) with y in H
  end.

(** ========================================================================= *)
(** 1. PLANE CODES, VIRTUAL SIGN-MIRROR CROSSHAIR, AND 4-QUADRANT PARTITION   *)
(**    (Composed from N01_SignMirrorLine x N01_SignMirrorLine)                *)
(** ========================================================================= *)

Definition pt : Type := (Z * Z)%type.

Section SignMirrorPlane.

  Variables Hx Hy : Z.
  Hypothesis Hx_big : 4 <= Hx.
  Hypothesis Hy_big : 4 <= Hy.

  Definition is_plane_code (p : pt) : Prop :=
    is_code Hx (fst p) /\ is_code Hy (snd p).

  Definition is_plane_finite (p : pt) : Prop :=
    is_finite_line Hx (fst p) /\ is_finite_line Hy (snd p).

  Definition is_plane_sentinel (p : pt) : Prop :=
    is_sentinel Hx (fst p) \/ is_sentinel Hy (snd p).

  Theorem plane_code_partition : forall p,
    is_plane_code p ->
    is_plane_sentinel p \/ is_plane_finite p.
  Proof.
    intros [x y] [Hx_c Hy_c]; simp_pt.
    destruct (line_partition Hx x Hx_c) as [Hsx | Hfx];
    destruct (line_partition Hy y Hy_c) as [Hsy | Hfy].
    - left. left. exact Hsx.
    - left. left. exact Hsx.
    - left. right. exact Hsy.
    - right. split; assumption.
  Qed.

  Theorem plane_finite_not_sentinel : forall p,
    is_plane_finite p -> ~ is_plane_sentinel p.
  Proof.
    intros [x y] [Hfx Hfy] [Hsx | Hsy]; simp_pt.
    - exact (finite_not_sentinel Hx Hx_big x Hfx Hsx).
    - exact (finite_not_sentinel Hy Hy_big y Hfy Hsy).
  Qed.

  Definition plane_disp2 (p : pt) : Z * Z :=
    (disp2 Hx (fst p), disp2 Hy (snd p)).

  Definition plane_signed (p : pt) : Z * Z :=
    (signed_int Hx (fst p), signed_int Hy (snd p)).

  (** Virtual Crosshair Theorem: neither sign-mirror axis nor their intersection
      origin carries any code. *)
  Theorem sign_mirror_axes_virtual_disp2 : forall p,
    fst (plane_disp2 p) <> 0 /\ snd (plane_disp2 p) <> 0.
  Proof.
    intros [x y]; unfold plane_disp2, disp2, full; simp_pt.
    split; lia.
  Qed.

  Theorem sign_mirror_axes_virtual_signed : forall p,
    fst (plane_signed p) <> 0 /\ snd (plane_signed p) <> 0.
  Proof.
    intros [x y]; unfold plane_signed; simp_pt.
    split; [apply signed_int_never_zero | apply signed_int_never_zero].
  Qed.

  Theorem plane_disp2_odd_lattice : forall p,
    plane_disp2 p = (2 * (fst p - Hx) + 1, 2 * (snd p - Hy) + 1) /\
    Z.odd (fst (plane_disp2 p)) = true /\
    Z.odd (snd (plane_disp2 p)) = true.
  Proof.
    intros [x y]; unfold plane_disp2, disp2, full; simp_pt.
    assert (Ex : 2 * x - (2 * Hx - 1) = 2 * (x - Hx) + 1) by ring.
    assert (Ey : 2 * y - (2 * Hy - 1) = 2 * (y - Hy) + 1) by ring.
    rewrite Ex, Ey; simp_pt.
    split; [reflexivity |].
    rewrite !Z.odd_add, !Z.odd_mul.
    cbn; split; reflexivity.
  Qed.

  (** ** The four quadrants determined by the intersecting sign mirrors. *)

  Definition quad_pp (p : pt) : Prop :=
    is_finite_pos Hx (fst p) /\ is_finite_pos Hy (snd p).

  Definition quad_np (p : pt) : Prop :=
    is_finite_neg Hx (fst p) /\ is_finite_pos Hy (snd p).

  Definition quad_nn (p : pt) : Prop :=
    is_finite_neg Hx (fst p) /\ is_finite_neg Hy (snd p).

  Definition quad_pn (p : pt) : Prop :=
    is_finite_pos Hx (fst p) /\ is_finite_neg Hy (snd p).

  Theorem plane_quadrant_partition : forall p,
    is_plane_finite p ->
    quad_pp p \/ quad_np p \/ quad_nn p \/ quad_pn p.
  Proof.
    intros [x y] [[Hxn | Hxp] [Hyn | Hyp]];
      unfold quad_pp, quad_np, quad_nn, quad_pn; simp_pt.
    - right; right; left; split; assumption.
    - right; left; split; assumption.
    - right; right; right; split; assumption.
    - left; split; assumption.
  Qed.

  Theorem quadrants_pairwise_disjoint : forall p,
    ~ (quad_pp p /\ quad_np p) /\
    ~ (quad_pp p /\ quad_nn p) /\
    ~ (quad_pp p /\ quad_pn p) /\
    ~ (quad_np p /\ quad_nn p) /\
    ~ (quad_np p /\ quad_pn p) /\
    ~ (quad_nn p /\ quad_pn p).
  Proof.
    intros [x y].
    unfold quad_pp, quad_np, quad_nn, quad_pn, is_finite_pos, is_finite_neg; simp_pt.
    repeat split; lia.
  Qed.

  Definition plane_msb_quad (p : pt) : bool * bool :=
    (sign_by_position Hx (fst p), sign_by_position Hy (snd p)).

  Theorem quadrant_iff_msb_pair : forall p,
    is_plane_finite p ->
    (quad_pp p <-> plane_msb_quad p = (true, true)) /\
    (quad_np p <-> plane_msb_quad p = (false, true)) /\
    (quad_nn p <-> plane_msb_quad p = (false, false)) /\
    (quad_pn p <-> plane_msb_quad p = (true, false)).
  Proof.
    intros [x y] [Hfx Hfy]; simp_pt.
    destruct (line_pos_neg_iff_msb Hx x Hx_big Hfx) as [Hxp Hxn].
    destruct (line_pos_neg_iff_msb Hy y Hy_big Hfy) as [Hyp Hyn].
    unfold quad_pp, quad_np, quad_nn, quad_pn, plane_msb_quad; simp_pt.
    rewrite Hxp, Hxn, Hyp, Hyn.
    split; [| split; [| split]].
    all: split; intros Hq;
         destruct (sign_by_position Hx x), (sign_by_position Hy y);
         try reflexivity; try discriminate;
         try (destruct Hq; discriminate);
         split; reflexivity.
  Qed.

  (** ** The four origin-flanking corner codes around the virtual intersection. *)

  Definition corner_pp : pt := (c_smallest_pos Hx, c_smallest_pos Hy).
  Definition corner_np : pt := (c_smallest_neg Hx, c_smallest_pos Hy).
  Definition corner_nn : pt := (c_smallest_neg Hx, c_smallest_neg Hy).
  Definition corner_pn : pt := (c_smallest_pos Hx, c_smallest_neg Hy).

  Theorem origin_corners_in_quadrants :
    quad_pp corner_pp /\ quad_np corner_np /\
    quad_nn corner_nn /\ quad_pn corner_pn.
  Proof.
    unfold corner_pp, corner_np, corner_nn, corner_pn,
           quad_pp, quad_np, quad_nn, quad_pn,
           c_smallest_pos, c_smallest_neg, is_finite_pos, is_finite_neg, full; simp_pt.
    repeat split; lia.
  Qed.

  Theorem origin_corners_unit_coords :
    plane_disp2 corner_pp = (1, 1) /\ plane_signed corner_pp = (1, 1) /\
    plane_disp2 corner_np = (-1, 1) /\ plane_signed corner_np = (-1, 1) /\
    plane_disp2 corner_nn = (-1, -1) /\ plane_signed corner_nn = (-1, -1) /\
    plane_disp2 corner_pn = (1, -1) /\ plane_signed corner_pn = (1, -1).
  Proof.
    pose proof (disp2_flanking Hx) as [Hdxn Hdxp].
    pose proof (disp2_flanking Hy) as [Hdyn Hdyp].
    pose proof (signed_int_flanking_mirror Hx) as [Hsxn Hsxp].
    pose proof (signed_int_flanking_mirror Hy) as [Hsyn Hsyp].
    unfold corner_pp, corner_np, corner_nn, corner_pn, plane_disp2, plane_signed; simp_pt.
    rewrite Hdxn, Hdxp, Hdyn, Hdyp, Hsxn, Hsxp, Hsyn, Hsyp.
    repeat split; reflexivity.
  Qed.

  Theorem origin_corners_minimize_l1 : forall p,
    2 <= Z.abs (fst (plane_signed p)) + Z.abs (snd (plane_signed p)) /\
    (Z.abs (fst (plane_signed p)) + Z.abs (snd (plane_signed p)) = 2 <->
     p = corner_pp \/ p = corner_np \/ p = corner_nn \/ p = corner_pn).
  Proof.
    intros [x y].
    unfold plane_signed, signed_int, corner_pp, corner_np, corner_nn, corner_pn,
           c_smallest_pos, c_smallest_neg; simp_pt.
    split.
    - destruct (Z.ltb_spec x Hx), (Z.ltb_spec y Hy); lia.
    - split.
      + intros Heq.
        assert (Hx_eq : x = Hx - 1 \/ x = Hx)
          by (destruct (Z.ltb_spec x Hx), (Z.ltb_spec y Hy); lia).
        assert (Hy_eq : y = Hy - 1 \/ y = Hy)
          by (destruct (Z.ltb_spec x Hx), (Z.ltb_spec y Hy); lia).
        destruct Hx_eq as [-> | ->], Hy_eq as [-> | ->];
        first [left; reflexivity
              | right; left; reflexivity
              | right; right; left; reflexivity
              | right; right; right; reflexivity].
      + destruct (Z.ltb_spec x Hx), (Z.ltb_spec y Hy);
        intros [Heq | [Heq | [Heq | Heq]]]; inversion Heq; lia.
  Qed.

  Definition quadrant_card : Z := (Hx - 2) * (Hy - 2).
  Definition sentinel_border_card : Z := 4 * full Hy + 4 * full Hx - 16.

  Theorem plane_state_accounting :
    0 < quadrant_card /\
    4 * quadrant_card + sentinel_border_card = full Hx * full Hy.
  Proof.
    unfold quadrant_card, sentinel_border_card, full.
    split; [nia | ring].
  Qed.

  (** ======================================================================= *)
  (** 3. MIRROR REFLECTIONS (GUARDED & PURE NOT) AND (Z \ {0})^2 BIJECTION    *)
  (** ======================================================================= *)

  Definition reflect_x_axis (p : pt) : pt := (fst p, sbp_neg Hy (snd p)).
  Definition reflect_y_axis (p : pt) : pt := (sbp_neg Hx (fst p), snd p).
  Definition plane_neg (p : pt) : pt := (sbp_neg Hx (fst p), sbp_neg Hy (snd p)).

  Theorem mirror_reflections_commute : forall p,
    reflect_x_axis (reflect_y_axis p) = plane_neg p /\
    reflect_y_axis (reflect_x_axis p) = plane_neg p.
  Proof.
    intros [x y]; split; reflexivity.
  Qed.

  Theorem mirror_reflections_involutive : forall p,
    is_plane_code p ->
    reflect_x_axis (reflect_x_axis p) = p /\
    reflect_y_axis (reflect_y_axis p) = p /\
    plane_neg (plane_neg p) = p.
  Proof.
    intros [x y] [Hcx Hcy]; unfold reflect_x_axis, reflect_y_axis, plane_neg; simp_pt.
    rewrite (neg_involutive Hx x Hcx), (neg_involutive Hy y Hcy).
    repeat split; reflexivity.
  Qed.

  Theorem plane_sentinel_fixpoints_and_infinities :
    plane_neg (c_zero, c_zero) = (c_zero, c_zero) /\
    plane_neg (c_nan Hx, c_nan Hy) = (c_nan Hx, c_nan Hy) /\
    plane_neg (c_neg_inf, c_neg_inf) = (c_pos_inf Hx, c_pos_inf Hy) /\
    plane_neg (c_neg_inf, c_pos_inf Hy) = (c_pos_inf Hx, c_neg_inf).
  Proof.
    unfold plane_neg; simp_pt.
    rewrite !neg_zero_noop, (neg_nan_noop Hx Hx_big), (neg_nan_noop Hy Hy_big).
    rewrite (neg_inf_pairs Hx Hx_big), (neg_inf_pairs Hy Hy_big),
            (neg_pos_inf_pairs Hy Hy_big).
    repeat split; reflexivity.
  Qed.

  Theorem mirror_reflections_swap_quadrants : forall p,
    (quad_pp p -> quad_pn (reflect_x_axis p)) /\
    (quad_pp p -> quad_np (reflect_y_axis p)) /\
    (quad_pp p -> quad_nn (plane_neg p)) /\
    (quad_np p -> quad_pn (plane_neg p)).
  Proof.
    intros [x y]; unfold quad_pp, quad_np, quad_nn, quad_pn,
                         reflect_x_axis, reflect_y_axis, plane_neg; simp_pt.
    split; [| split; [| split]]; intros [H1 H2]; split;
    try (apply neg_maps_pos_to_neg; assumption);
    try (apply neg_maps_neg_to_pos; assumption);
    assumption.
  Qed.

  Theorem mirror_reflections_signed_coords : forall p,
    is_plane_finite p ->
    plane_signed (reflect_x_axis p) = (fst (plane_signed p), - snd (plane_signed p)) /\
    plane_signed (reflect_y_axis p) = (- fst (plane_signed p), snd (plane_signed p)) /\
    plane_signed (plane_neg p) = (- fst (plane_signed p), - snd (plane_signed p)).
  Proof.
    intros [x y] [Hfx Hfy]; unfold plane_signed, reflect_x_axis, reflect_y_axis, plane_neg; simp_pt.
    rewrite (signed_int_neg Hx Hx_big x Hfx), (signed_int_neg Hy Hy_big y Hfy).
    repeat split; reflexivity.
  Qed.

  Definition of_plane_signed (k : Z * Z) : pt :=
    (of_signed_int Hx (fst k), of_signed_int Hy (snd k)).

  Theorem plane_signed_bijection_to_box : forall p,
    is_plane_finite p ->
    let '(kx, ky) := plane_signed p in
    (-(Hx - 2) <= kx <= Hx - 2 /\ kx <> 0) /\
    (-(Hy - 2) <= ky <= Hy - 2 /\ ky <> 0) /\
    of_plane_signed (kx, ky) = p.
  Proof.
    intros [x y] [Hfx Hfy]; unfold plane_signed; simp_pt.
    pose proof (signed_int_never_zero Hx x) as Hx0.
    pose proof (signed_int_never_zero Hy y) as Hy0.
    assert (Hxb : -(Hx - 2) <= signed_int Hx x <= Hx - 2).
    { destruct Hfx as [Hn | Hp];
      [apply finite_neg_signed_range in Hn | apply finite_pos_signed_range in Hp]; lia. }
    assert (Hyb : -(Hy - 2) <= signed_int Hy y <= Hy - 2).
    { destruct Hfy as [Hn | Hp];
      [apply finite_neg_signed_range in Hn | apply finite_pos_signed_range in Hp]; lia. }
    repeat split; try lia.
    unfold of_plane_signed, of_signed_int, signed_int; simp_pt.
    f_equal;
    [destruct (Z.ltb_spec x Hx); [destruct (Z.ltb_spec (x - Hx) 0) | destruct (Z.ltb_spec (x - Hx + 1) 0)]; lia
    |destruct (Z.ltb_spec y Hy); [destruct (Z.ltb_spec (y - Hy) 0) | destruct (Z.ltb_spec (y - Hy + 1) 0)]; lia].
  Qed.

  Theorem of_plane_signed_roundtrip : forall kx ky,
    -(Hx - 2) <= kx <= Hx - 2 -> kx <> 0 ->
    -(Hy - 2) <= ky <= Hy - 2 -> ky <> 0 ->
    is_plane_finite (of_plane_signed (kx, ky)) /\
    plane_signed (of_plane_signed (kx, ky)) = (kx, ky).
  Proof.
    intros kx ky Hkx Hkx0 Hky Hky0.
    unfold of_plane_signed, is_plane_finite, plane_signed; simp_pt.
    assert (Hx_rt : is_finite_line Hx (of_signed_int Hx kx) /\
                    signed_int Hx (of_signed_int Hx kx) = kx).
    { destruct (Z.ltb_spec kx 0).
      - destruct (signed_int_roundtrip_neg Hx kx ltac:(lia)) as [Hf Hs].
        split; [left; exact Hf | exact Hs].
      - destruct (signed_int_roundtrip_pos Hx kx ltac:(lia)) as [Hf Hs].
        split; [right; exact Hf | exact Hs]. }
    assert (Hy_rt : is_finite_line Hy (of_signed_int Hy ky) /\
                    signed_int Hy (of_signed_int Hy ky) = ky).
    { destruct (Z.ltb_spec ky 0).
      - destruct (signed_int_roundtrip_neg Hy ky ltac:(lia)) as [Hf Hs].
        split; [left; exact Hf | exact Hs].
      - destruct (signed_int_roundtrip_pos Hy ky ltac:(lia)) as [Hf Hs].
        split; [right; exact Hf | exact Hs]. }
    destruct Hx_rt as [Hfx Hsx], Hy_rt as [Hfy Hsy].
    split; [split; assumption | rewrite Hsx, Hsy; reflexivity].
  Qed.

End SignMirrorPlane.

(** ** Pure wireline NOT inversions and D4 quarter-turn on the plane *)

Definition plane_not_x (Wx : Z) (p : pt) : pt := (sbp_not Wx (fst p), snd p).
Definition plane_not_y (Wy : Z) (p : pt) : pt := (fst p, sbp_not Wy (snd p)).
Definition plane_not (Wx Wy : Z) (p : pt) : pt := (sbp_not Wx (fst p), sbp_not Wy (snd p)).

(** On every finite point, plane_neg is literally (sbp_not Wx x, sbp_not Wy y). *)
Theorem plane_neg_is_bitwise_not : forall Wx Wy Hx Hy p,
  3 <= Wx -> 3 <= Wy ->
  Hx = 2 ^ (Wx - 1) -> Hy = 2 ^ (Wy - 1) ->
  is_plane_finite Hx Hy p ->
  plane_neg Hx Hy p = plane_not Wx Wy p.
Proof.
  intros Wx Wy Hx Hy [x y] HWx HWy HHx HHy [Hfx Hfy].
  assert (Hx4 : 4 <= Hx) by (rewrite HHx; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  assert (Hy4 : 4 <= Hy) by (rewrite HHy; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  simp_pt.
  apply (proj1 (is_finite_line_bounds Hx x Hx4)) in Hfx.
  apply (proj1 (is_finite_line_bounds Hy y Hy4)) in Hfy.
  unfold plane_neg, plane_not; simp_pt.
  rewrite (sbp_neg_is_guarded_not Wx Hx x) by (unfold c_zero, c_nan, full in *; lia).
  rewrite (sbp_neg_is_guarded_not Wy Hy y) by (unfold c_zero, c_nan, full in *; lia).
  reflexivity.
Qed.

(** Pure wireline 90-degree rotation on a W x W plane: swap wires and NOT one lane!
    Involutive/order-4 on ALL (x, y) : Z * Z unconditionally. *)
Definition plane_rot90_not (W : Z) (p : pt) : pt := (sbp_not W (snd p), fst p).
Definition plane_rot270_not (W : Z) (p : pt) : pt := (snd p, sbp_not W (fst p)).

Theorem plane_rot90_not_d4_group : forall W p,
  plane_rot90_not W (plane_rot90_not W p) = plane_not W W p /\
  plane_rot90_not W (plane_rot90_not W (plane_rot90_not W (plane_rot90_not W p))) = p /\
  plane_rot90_not W (plane_rot270_not W p) = p /\
  plane_rot270_not W (plane_rot90_not W p) = p /\
  plane_not_x W (plane_rot90_not W p) = plane_rot270_not W (plane_not_x W p).
Proof.
  intros W [x y]; unfold plane_rot90_not, plane_rot270_not, plane_not, plane_not_x; simp_pt.
  rewrite !sbp_not_involutive.
  repeat split; reflexivity.
Qed.

(** ========================================================================= *)
(** 4. GUARDED EQUAL-WIDTH D4 QUARTER-TURN ROTATION                           *)
(** ========================================================================= *)

Section SquareSignMirrorPlane.

  Variable H : Z.
  Hypothesis H_big : 4 <= H.

  Definition plane_rot90 (p : pt) : pt := (sbp_neg H (snd p), fst p).
  Definition plane_rot270 (p : pt) : pt := (snd p, sbp_neg H (fst p)).

  Theorem rot90_twice_is_plane_neg : forall p,
    plane_rot90 (plane_rot90 p) = plane_neg H H p.
  Proof. intros [x y]; reflexivity. Qed.

  Theorem rot90_order_four : forall p,
    is_plane_code H H p ->
    plane_rot90 (plane_rot90 (plane_rot90 (plane_rot90 p))) = p.
  Proof.
    intros p Hp. rewrite !rot90_twice_is_plane_neg.
    apply (mirror_reflections_involutive H H p Hp).
  Qed.

  Theorem rot90_rot270_inverse : forall p,
    is_plane_code H H p ->
    plane_rot90 (plane_rot270 p) = p /\
    plane_rot270 (plane_rot90 p) = p.
  Proof.
    intros [x y] [Hcx Hcy]; unfold plane_rot90, plane_rot270; simp_pt.
    rewrite (neg_involutive H x Hcx), (neg_involutive H y Hcy).
    split; reflexivity.
  Qed.

  Theorem dihedral_d4_presentation : forall p,
    is_plane_code H H p ->
    reflect_y_axis H (plane_rot90 p) = plane_rot270 (reflect_y_axis H p).
  Proof.
    intros [x y] [Hcx Hcy]; unfold reflect_y_axis, plane_rot90, plane_rot270; simp_pt.
    rewrite (neg_involutive H x Hcx), (neg_involutive H y Hcy).
    reflexivity.
  Qed.

  Theorem rot90_signed_coords : forall p,
    is_plane_finite H H p ->
    plane_signed H H (plane_rot90 p) =
      (- snd (plane_signed H H p), fst (plane_signed H H p)).
  Proof.
    intros [x y] [_ Hfy]; unfold plane_signed, plane_rot90; simp_pt.
    rewrite (signed_int_neg H H_big y Hfy).
    reflexivity.
  Qed.

  Theorem rot90_cycles_quadrants : forall p,
    (quad_pp H H p -> quad_np H H (plane_rot90 p)) /\
    (quad_np H H p -> quad_nn H H (plane_rot90 p)) /\
    (quad_nn H H p -> quad_pn H H (plane_rot90 p)) /\
    (quad_pn H H p -> quad_pp H H (plane_rot90 p)).
  Proof.
    intros [x y]; unfold quad_pp, quad_np, quad_nn, quad_pn, plane_rot90; simp_pt.
    split; [| split; [| split]]; intros [H1 H2]; split;
    try (apply neg_maps_pos_to_neg; assumption);
    try (apply neg_maps_neg_to_pos; assumption);
    assumption.
  Qed.

  Theorem rot90_cycles_origin_corners :
    plane_rot90 (corner_pp H H) = corner_np H H /\
    plane_rot90 (corner_np H H) = corner_nn H H /\
    plane_rot90 (corner_nn H H) = corner_pn H H /\
    plane_rot90 (corner_pn H H) = corner_pp H H.
  Proof.
    unfold plane_rot90, corner_pp, corner_np, corner_nn, corner_pn; simp_pt.
    pose proof (neg_smallest_pairs H H_big) as Hns.
    assert (Hsn : sbp_neg H (c_smallest_pos H) = c_smallest_neg H).
    { rewrite <- Hns at 1.
      apply (neg_involutive H (c_smallest_neg H)).
      unfold is_code, c_smallest_neg, full; lia. }
    rewrite Hns, Hsn.
    repeat split; reflexivity.
  Qed.

End SquareSignMirrorPlane.

(** ========================================================================= *)
(** 5. 2D GRAY ADJACENCY, VECTOR ADDITION, AND REAL VALUE ROTATION            *)
(** ========================================================================= *)

Definition plane_gray_pp (Hx Hy nx ny : Z) : pt :=
  (gray_pos Hx nx, gray_pos Hy ny).

Theorem plane_gray_1bit_step_x : forall Wx Hx Hy nx ny,
  3 <= Wx -> Hx = 2 ^ (Wx - 1) -> 0 <= nx -> nx + 1 < Hx ->
  let p1 := plane_gray_pp Hx Hy nx ny in
  let p2 := plane_gray_pp Hx Hy (nx + 1) ny in
  let dx := Z.lxor (fst p1) (fst p2) in
  let dy := Z.lxor (snd p1) (snd p2) in
  dx <> 0 /\ Z.land dx (dx - 1) = 0 /\ dy = 0.
Proof.
  intros Wx Hx Hy nx ny HWx HHx Hnx Hnx1 p1 p2 dx dy.
  assert (Hx4 : 4 <= Hx)
    by (rewrite HHx; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  destruct (gray_pos_1bit_step Hx Hx4 Wx nx ltac:(lia) HHx Hnx Hnx1) as [Hnz Hpow].
  unfold dy, p1, p2, plane_gray_pp; simp_pt.
  rewrite Z.lxor_nilpotent.
  exact (conj Hnz (conj Hpow eq_refl)).
Qed.

Theorem plane_gray_1bit_step_y : forall Wy Hx Hy nx ny,
  3 <= Wy -> Hy = 2 ^ (Wy - 1) -> 0 <= ny -> ny + 1 < Hy ->
  let p1 := plane_gray_pp Hx Hy nx ny in
  let p2 := plane_gray_pp Hx Hy nx (ny + 1) in
  let dx := Z.lxor (fst p1) (fst p2) in
  let dy := Z.lxor (snd p1) (snd p2) in
  dx = 0 /\ dy <> 0 /\ Z.land dy (dy - 1) = 0.
Proof.
  intros Wy Hx Hy nx ny HWy HHy Hny Hny1 p1 p2 dx dy.
  assert (Hy4 : 4 <= Hy)
    by (rewrite HHy; change 4 with (2 ^ 2); apply Z.pow_le_mono_r; lia).
  destruct (gray_pos_1bit_step Hy Hy4 Wy ny ltac:(lia) HHy Hny Hny1) as [Hnz Hpow].
  unfold dx, p1, p2, plane_gray_pp; simp_pt.
  rewrite Z.lxor_nilpotent.
  exact (conj eq_refl (conj Hnz Hpow)).
Qed.

Definition plane_sadd (mpx mpy : Z) (a b : pt) : pt :=
  het_prod mpx mpy (fst a) (snd a) (fst b) (snd b).

Definition plane_ssub (mpx mpy : Z) (a b : pt) : pt :=
  (line_sub mpx (fst a) (fst b), line_sub mpy (snd a) (snd b)).

Definition plane_vadd (Ix Lx Iy Ly : Z) (a b : pt) (cx cy : Z) : pt :=
  (vadd Ix Lx (fst a) (fst b) cx, vadd Iy Ly (snd a) (snd b) cy).

Theorem plane_vadd_cross_quadrant : forall Ix Lx Iy Ly dx1 dx2 dy1 dy2,
  plane_vadd Ix Lx Iy Ly
    (mp_pos Ix Lx + dx1, mp_neg Iy Ly - dy1)
    (mp_neg Ix Lx - dx2, mp_pos Iy Ly + dy2) 1 0 =
  (mp_pos Ix Lx + (dx1 - dx2), mp_neg Iy Ly - (dy1 - dy2)).
Proof.
  intros.
  destruct (virtual_sign_mirror_four_cases Ix Lx 0 0 dx1 dx2) as (_ & _ & Hx_c & _).
  destruct (virtual_sign_mirror_four_cases Iy Ly 0 0 dy2 dy1) as (_ & _ & _ & Hy_c).
  unfold plane_vadd; simp_pt.
  rewrite Hx_c. f_equal.
  unfold vadd, mp_pos, mp_neg in *. ring.
Qed.

Section SignPlaneReadings.

  Local Open Scope R_scope.

  Definition plane_off (Qx lnBx Qy lnBy : R) (mpx mpy : Z) (p : pt) : R * R :=
    (off Qx lnBx (IZR (sdisp mpx (fst p))),
     off Qy lnBy (IZR (sdisp mpy (snd p)))).

  Theorem plane_sadd_is_vector_sum :
    forall Qx lnBx Qy lnBy mpx mpy a b,
    0 < Qx -> 0 < Qy ->
    plane_off Qx lnBx Qy lnBy mpx mpy (plane_sadd mpx mpy a b) =
    (fst (plane_off Qx lnBx Qy lnBy mpx mpy a) + fst (plane_off Qx lnBx Qy lnBy mpx mpy b),
     snd (plane_off Qx lnBx Qy lnBy mpx mpy a) + snd (plane_off Qx lnBx Qy lnBy mpx mpy b)).
  Proof.
    intros Qx lnBx Qy lnBy mpx mpy [ax ay] [bx by_] HQx HQy.
    unfold plane_off, plane_sadd, het_prod; simp_pt.
    destruct (sign_mirror_add_is_sum Qx lnBx HQx mpx ax bx) as [_ Hx].
    destruct (sign_mirror_add_is_sum Qy lnBy HQy mpy ay by_) as [_ Hy].
    unfold sadd in Hx, Hy.
    rewrite Hx, Hy. reflexivity.
  Qed.

  Definition plane_sval (Ix Lx Iy Ly : Z) (p : pt) : R * R :=
    (W.sval Ix Lx (fst p), W.sval Iy Ly (snd p)).

  Theorem plane_rot90_is_euclidean_90deg :
    forall I L p,
    (2 <= I)%Z -> (2 <= L)%Z ->
    is_plane_finite (W.msb I L) (W.msb I L) p ->
    plane_sval I L I L (plane_rot90 (W.msb I L) p) =
      (- snd (plane_sval I L I L p), fst (plane_sval I L I L p)).
  Proof.
    intros I L [x y] HI HL [_ Hfy]; simp_pt.
    pose proof (W.rdx_ge_4 L HL) as Hr.
    pose proof (W.half_ge_2 I HI) as Hh.
    assert (Hmsb : (4 <= W.msb I L)%Z) by (unfold W.msb; nia).
    apply (proj1 (is_finite_line_bounds (W.msb I L) y Hmsb)) in Hfy.
    pose proof (W.full_split I L HI) as Hfs.
    unfold plane_sval, plane_rot90; simp_pt.
    rewrite (neg_off_sentinels (W.msb I L) y)
      by (unfold c_zero, c_nan, full in *; lia).
    unfold full. rewrite <- Hfs.
    rewrite (W.sval_complement I L HI y) by (unfold W.top, full in *; lia).
    reflexivity.
  Qed.

End SignPlaneReadings.

Example sbp16_plane_origin_corners :
  corner_pp H16 H16 = (32768, 32768) /\
  corner_np H16 H16 = (32767, 32768) /\
  corner_nn H16 H16 = (32767, 32767) /\
  corner_pn H16 H16 = (32768, 32767) /\
  plane_rot90_not 16 (32768, 32768) = (32767, 32768) /\
  plane_not 16 16 (32768, 32768) = (32767, 32767).
Proof. repeat split; vm_compute; reflexivity. Qed.
