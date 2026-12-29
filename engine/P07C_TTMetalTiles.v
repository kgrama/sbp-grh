(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07C_TTMetalTiles.v — Verified TT-Metalium SBP16 & Polar16 Tile Laws.
 *
 *  Directly composes:
 *    - [P00_NumberLine]           ([omul_raw])
 *    - [P00A_WordStructure]       ([W.msb I L], [W.one I L])
 *    - [P00E_NumberLineOps]       ([line_add], [line_sub], [line_reflect])
 *    - [P00F_TwoReadings]         ([sadd], [ssub], [madd], [msub],
 *                                  [the_two_adds_differ_by_the_mirror_gap])
 *    - [P00H_SignMirrorPlane]     ([pt])
 *    - [P00J_PolarMirrorCylinder] ([is_cyl_code], [is_cyl_finite], [Ft Wt], [Qt Wt],
 *                                  [cyl_rot90 Wt], [cyl_not_conj],
 *                                  [cyl_rot90_quarter_turn_laws],
 *                                  [cyl_not_preserves_finite_and_swaps_disk])
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero hardcoded bit widths.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00_NumberLine P00A_WordStructure P00E_NumberLineOps
                        P00F_TwoReadings P00H_SignMirrorPlane
                        P00J_PolarMirrorCylinder.

Open Scope Z_scope.

Module W := P00A_WordStructure.

Section P07C_TTMetalTiles.

  Variables I L : Z.        (* SBP word structure: idx=I, lin=L (e.g. 4,12 for SBP16) *)
  Variables Wr Wt : Z.      (* Polar cylinder widths: L_rho (Wr) x S^1_theta (Wt) *)
  Hypothesis HI : 2 <= I.
  Hypothesis HL : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Definition tt_msb : Z := W.msb I L.
  Definition tt_one : Z := W.one I L.
  Definition tt_gap : Z := tt_one - tt_msb.

  (* --------------------------------------------------------------------- *)
  (* 1. Elementwise Two Readings on a Tensix Tile                          *)
  (* --------------------------------------------------------------------- *)

  Definition tt_add (a b : Z) : Z := sadd tt_msb a b.
  Definition tt_sub (a b : Z) : Z := ssub tt_msb a b.
  Definition tt_mul (a b : Z) : Z := madd I L a b.
  Definition tt_div (a b : Z) : Z := msub I L a b.

  Theorem tt_tile_two_readings_gap : forall a b,
    tt_add a b - tt_mul a b = tt_gap.
  Proof.
    intros a b.
    unfold tt_add, tt_mul, tt_gap, tt_one, tt_msb.
    rewrite (the_two_adds_differ_by_the_mirror_gap I L a b). lia.
  Qed.

  Theorem tt_mul_div_roundtrip : forall a b,
    tt_div (tt_mul a b) b = a.
  Proof.
    intros a b.
    unfold tt_div, tt_mul, msub, madd, line_sub, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  Theorem tt_add_sub_roundtrip : forall a b,
    tt_sub (tt_add a b) b = a.
  Proof.
    intros a b.
    unfold tt_sub, tt_add, ssub, sadd, line_sub, line_add, P00_NumberLine.omul_raw.
    lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 2. Constant-Step +/-Q Rebase Invariant (Exact Unbounded Scale)        *)
  (* --------------------------------------------------------------------- *)

  Definition tt_unbounded (Q w beta : Z) : Z := w + beta * Q.
  Definition tt_rebase_hi (Q w beta : Z) : Z * Z := (w - Q, beta + 1).
  Definition tt_rebase_lo (Q w beta : Z) : Z * Z := (w + Q, beta - 1).

  Theorem tt_rebase_hi_preserves_val : forall Q w beta,
    let '(w', b') := tt_rebase_hi Q w beta in
    tt_unbounded Q w' b' = tt_unbounded Q w beta.
  Proof.
    intros Q w beta. unfold tt_rebase_hi, tt_unbounded. cbn. lia.
  Qed.

  Theorem tt_rebase_lo_preserves_val : forall Q w beta,
    let '(w', b') := tt_rebase_lo Q w beta in
    tt_unbounded Q w' b' = tt_unbounded Q w beta.
  Proof.
    intros Q w beta. unfold tt_rebase_lo, tt_unbounded. cbn. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 3. Exact Log-Domain Halving Square Root                               *)
  (* --------------------------------------------------------------------- *)

  Definition tt_geo_sqrt (a : Z) : Z := tt_one + (a - tt_one) / 2.

  Theorem tt_geo_sqrt_sq_exact : forall a,
    (a - tt_one) mod 2 = 0 ->
    tt_mul (tt_geo_sqrt a) (tt_geo_sqrt a) = a.
  Proof.
    intros a Heven.
    unfold tt_mul, madd, line_add, P00_NumberLine.omul_raw, tt_geo_sqrt, tt_one in *.
    pose proof (Z.div_exact (a - W.one I L) 2 ltac:(lia)) as Hde.
    apply Hde in Heven. lia.
  Qed.

  Theorem tt_geo_sqrt_unit :
    tt_geo_sqrt tt_one = tt_one.
  Proof.
    unfold tt_geo_sqrt, tt_one.
    replace (W.one I L - W.one I L) with 0 by lia.
    change (0 / 2) with 0. lia.
  Qed.

  (* --------------------------------------------------------------------- *)
  (* 4. 2D 5-Point PDE Stencil on a Tensix Tile (Zero Relaxers)            *)
  (* --------------------------------------------------------------------- *)

  Definition tt_lap5 (uc un us uw ue : Z) : Z :=
    let dc := uc - tt_msb in
    let dn := un - tt_msb in
    let ds := us - tt_msb in
    let dw := uw - tt_msb in
    let de := ue - tt_msb in
    (dn + ds + dw + de) - 4 * dc.

  Definition tt_stencil5_step (alpha_shift uc un us uw ue : Z) : Z :=
    tt_msb + (uc - tt_msb) + (tt_lap5 uc un us uw ue) / (2 ^ alpha_shift).

  Theorem tt_lap5_zero_at_const : forall c,
    tt_lap5 c c c c c = 0.
  Proof. intros c. unfold tt_lap5. lia. Qed.

  Theorem tt_stencil5_preserves_const : forall alpha_shift c,
    0 <= alpha_shift ->
    tt_stencil5_step alpha_shift c c c c c = c.
  Proof.
    intros alpha_shift c Ha.
    unfold tt_stencil5_step.
    rewrite tt_lap5_zero_at_const.
    assert (Hp : 2 ^ alpha_shift > 0) by (pose proof (Z.pow_pos_nonneg 2 alpha_shift ltac:(lia) Ha); lia).
    rewrite Z.div_0_l by lia.
    lia.
  Qed.

  Theorem tt_stencil5_preserves_mirror : forall alpha_shift,
    0 <= alpha_shift ->
    tt_stencil5_step alpha_shift tt_msb tt_msb tt_msb tt_msb tt_msb = tt_msb.
  Proof. intros. apply tt_stencil5_preserves_const. assumption. Qed.

  (* --------------------------------------------------------------------- *)
  (* 5. Polar16 Tile Rotation & Symmetry Laws (L_rho x S^1_theta)          *)
  (* --------------------------------------------------------------------- *)

  Definition tt_polar_turn (dtheta : Z) (p : pt) : pt :=
    (fst p, (snd p + dtheta) mod Ft Wt).

  Definition tt_polar_conj (p : pt) : pt := cyl_not_conj Wt p.

  Theorem tt_polar_turn_preserves_rho : forall dtheta p,
    fst (tt_polar_turn dtheta p) = fst p.
  Proof. intros. reflexivity. Qed.

  Theorem tt_polar_turn_preserves_code : forall dtheta p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (tt_polar_turn dtheta p).
  Proof.
    intros dtheta [r t] [Hr _].
    unfold is_cyl_code, tt_polar_turn. cbn.
    split; [exact Hr |].
    unfold is_phase_code.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem tt_polar_4qt_identity : forall p,
    0 <= snd p < Ft Wt ->
    tt_polar_turn (Qt Wt) (tt_polar_turn (Qt Wt) (tt_polar_turn (Qt Wt) (tt_polar_turn (Qt Wt) p))) = p.
  Proof.
    intros p Ht.
    exact (proj1 (proj2 (cyl_rot90_quarter_turn_laws Wt p HWt Ht))).
  Qed.

  Theorem tt_polar_conj_preserves_finite : forall p,
    is_cyl_finite Wr Wt p ->
    is_cyl_finite Wr Wt (tt_polar_conj p).
  Proof.
    intros p Hf.
    unfold tt_polar_conj.
    exact (proj1 (proj2 (cyl_not_preserves_finite_and_swaps_disk Wr Wt p HWr HWt Hf))).
  Qed.

End P07C_TTMetalTiles.
