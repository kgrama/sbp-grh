(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Z_SimCylinders.v — Simulation Cylinders on the SBP Two-Reading & Polar Lines.
 *
 *  Directly composes:
 *    - [P00_NumberLine]           ([omul_raw], [sbp_neg])
 *    - [P00A_WordStructure]       ([W.msb I L], [W.one I L])
 *    - [P00E_NumberLineOps]       ([line_add], [line_sub], [line_reflect])
 *    - [P00F_TwoReadings]         ([sadd], [ssub], [madd], [msub], [vadd],
 *                                  [the_two_adds_differ_by_the_mirror_gap])
 *    - [P00H_SignMirrorPlane]     ([pt])
 *    - [P00J_PolarMirrorCylinder] ([N02_RadialLogLine] x [N03_PhaseCircleLine]:
 *                                  [is_cyl_code], [Ft Wt], [Qt Wt], [cyl_rot90 Wt],
 *                                  [cyl_not_conj], [cyl_not_neg], [cyl_not_rad],
 *                                  [cyl_rot90_quarter_turn_laws])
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

Section SimCylindersTwoReadings.

  Variables I L : Z.        (* SBP word structure: idx=I, lin=L (e.g. 4,12 for SBP16) *)
  Variables Wr Wt : Z.      (* Polar cylinder widths: L_rho (Wr) x S^1_theta (Wt) *)
  Hypothesis HI : 2 <= I.
  Hypothesis HL : 0 <= L.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  (** Two readings on the SAME SBP word:
      - Linear/offset reading around sign mirror [mp = W.msb I L]: [sadd] / [ssub]
      - Geometric/log reading around unit mirror [W.one I L]:      [madd] / [msub] *)
  Definition sbp_lin_add (a b : Z) : Z := sadd (W.msb I L) a b.
  Definition sbp_lin_sub (a b : Z) : Z := ssub (W.msb I L) a b.
  Definition sbp_lin_neg (a : Z) : Z   := line_reflect (W.msb I L) a.
  Definition sbp_geo_mul (a b : Z) : Z := madd I L a b.
  Definition sbp_geo_div (a b : Z) : Z := msub I L a b.
  Definition sbp_geo_rec (a : Z) : Z   := line_reflect (W.one I L) a.

  (** The exact P00F theorem: linear add and geometric mul on the same word
      differ by the mirror gap [W.one I L - W.msb I L]. *)
  Theorem two_readings_gap : forall a b,
    sbp_lin_add a b - sbp_geo_mul a b = W.one I L - W.msb I L.
  Proof.
    intros a b.
    unfold sbp_lin_add, sbp_geo_mul.
    rewrite (the_two_adds_differ_by_the_mirror_gap I L a b). lia.
  Qed.

  (** Linear reflection is exact negation on the sign mirror. *)
  Theorem sbp_lin_neg_involutive : forall a,
    sbp_lin_neg (sbp_lin_neg a) = a.
  Proof.
    intros a. unfold sbp_lin_neg. apply line_reflect_involutive.
  Qed.

  (** Geometric reflection is exact reciprocal on the unit mirror. *)
  Theorem sbp_geo_rec_involutive : forall a,
    sbp_geo_rec (sbp_geo_rec a) = a.
  Proof.
    intros a. unfold sbp_geo_rec. apply line_reflect_involutive.
  Qed.

  (** Virtual sign-mirror add wrapper (P00F [vadd]). *)
  Definition sbp_vadd (a b_eff cin : Z) : Z := vadd I L a b_eff cin.

  (** Polar cylinder phase rotation on [S^1_theta] (modulus [Ft Wt] = 2^Wt). *)
  Definition polar_turn (dtheta : Z) (p : pt) : pt :=
    (fst p, (snd p + dtheta) mod Ft Wt).

  (** Polar cylinder discrete symmetries from [P00J_PolarMirrorCylinder]. *)
  Definition polar_conj (p : pt) : pt := cyl_not_conj Wt p.
  Definition polar_neg  (p : pt) : pt := cyl_not_neg Wt p.
  Definition polar_rad  (p : pt) : pt := cyl_not_rad Wr p.

  Theorem polar_turn_preserves_rho : forall dtheta p,
    fst (polar_turn dtheta p) = fst p.
  Proof. intros. reflexivity. Qed.

  Theorem polar_turn_preserves_cyl_code : forall dtheta p,
    is_cyl_code Wr Wt p ->
    is_cyl_code Wr Wt (polar_turn dtheta p).
  Proof.
    intros dtheta [r t] [Hr _].
    unfold is_cyl_code, polar_turn. cbn.
    split; [exact Hr |].
    unfold is_phase_code.
    apply Z.mod_pos_bound.
    unfold Ft. apply Z.pow_pos_nonneg; lia.
  Qed.

  Theorem polar_turn_qt_is_cyl_rot90 : forall p,
    polar_turn (Qt Wt) p = cyl_rot90 Wt p.
  Proof. intros p. reflexivity. Qed.

  Theorem polar_turn_4qt_identity : forall p,
    0 <= snd p < Ft Wt ->
    polar_turn (Qt Wt) (polar_turn (Qt Wt) (polar_turn (Qt Wt) (polar_turn (Qt Wt) p))) = p.
  Proof.
    intros p Ht.
    rewrite !polar_turn_qt_is_cyl_rot90.
    exact (proj1 (proj2 (cyl_rot90_quarter_turn_laws Wt p HWt Ht))).
  Qed.

  Theorem polar_sym_preserves_finite : forall p,
    is_cyl_finite Wr Wt p ->
    is_cyl_finite Wr Wt (polar_conj p) /\
    is_cyl_finite Wr Wt (polar_neg p) /\
    is_cyl_finite Wr Wt (polar_rad p).
  Proof.
    intros p Hf.
    unfold polar_conj, polar_neg, polar_rad.
    pose proof (cyl_not_preserves_finite_and_swaps_disk Wr Wt p HWr HWt Hf) as H.
    tauto.
  Qed.

  (** ======================================================================= *)
  (** 1. Protostar MHD Cylinder (SBP linear/geo x Polar B/v)                  *)
  (** ======================================================================= *)
  Record ProtostarCyl : Type := mk_proto_cyl {
    pm_rho  : Z;
    pm_temp : Z;
    pm_b    : pt;
    pm_v    : pt;
    pm_beta : Z
  }.

  Definition pm_cyl_step (drho dtemp db_th dv_th : Z) (c : ProtostarCyl) : ProtostarCyl :=
    mk_proto_cyl (sbp_lin_add (pm_rho c) drho)
                 (sbp_lin_add (pm_temp c) dtemp)
                 (polar_turn db_th (pm_b c))
                 (polar_turn dv_th (pm_v c))
                 (pm_beta c).

  Theorem pm_cyl_preserves_b_rho : forall dr dt db dv c,
    fst (pm_b (pm_cyl_step dr dt db dv c)) = fst (pm_b c).
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 2. Fusion Field-Line Cylinder (SBP r/z x Polar B & iota)                *)
  (** ======================================================================= *)
  Record FusionCyl : Type := mk_fusion_cyl {
    fl_r    : Z;
    fl_z    : Z;
    fl_b    : pt;
    fl_iota : pt;
    fl_beta : Z
  }.

  Definition fl_cyl_step (dr dz dtheta : Z) (c : FusionCyl) : FusionCyl :=
    mk_fusion_cyl (sbp_lin_add (fl_r c) dr)
                  (sbp_lin_add (fl_z c) dz)
                  (polar_turn dtheta (fl_b c))
                  (polar_turn dtheta (fl_iota c))
                  (fl_beta c).

  Theorem fl_cyl_preserves_b_rho : forall dr dz dt c,
    fst (fl_b (fl_cyl_step dr dz dt c)) = fst (fl_b c).
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 3. Stiff Kinetics Cylinder (SBP linear mass conservation A + B + C)     *)
  (** ======================================================================= *)
  Record KineticsCyl : Type := mk_kin_cyl {
    kn_a    : Z;
    kn_b    : Z;
    kn_c    : Z;
    kn_beta : Z
  }.

  Definition kn_cyl_step (r1 r2 r3 : Z) (c : KineticsCyl) : KineticsCyl :=
    mk_kin_cyl (sbp_lin_add (kn_a c) (sbp_lin_sub r3 r1))
               (sbp_lin_add (kn_b c) (sbp_lin_sub (sbp_lin_sub r1 r2) r3))
               (sbp_lin_add (kn_c c) r2)
               (kn_beta c).

  Theorem kn_cyl_conserves_mass : forall r1 r2 r3 c,
    (kn_a (kn_cyl_step r1 r2 r3 c) - W.msb I L) +
    (kn_b (kn_cyl_step r1 r2 r3 c) - W.msb I L) +
    (kn_c (kn_cyl_step r1 r2 r3 c) - W.msb I L) =
    (kn_a c - W.msb I L) + (kn_b c - W.msb I L) + (kn_c c - W.msb I L).
  Proof.
    intros. unfold kn_cyl_step, sbp_lin_add, sbp_lin_sub, sadd, ssub, line_add, line_sub, P00_NumberLine.omul_raw.
    cbn. lia.
  Qed.

  (** ======================================================================= *)
  (** 4. Gray-Scott Cylinder (SBP two-reading reaction-diffusion U, V)        *)
  (** ======================================================================= *)
  Record GrayScottCyl : Type := mk_gs_cyl {
    gs_u    : Z;
    gs_v    : Z;
    gs_beta : Z
  }.

  Definition gs_cyl_step (du dv : Z) (c : GrayScottCyl) : GrayScottCyl :=
    mk_gs_cyl (sbp_lin_add (gs_u c) du) (sbp_lin_add (gs_v c) dv) (gs_beta c).

  (** Reaction term u * v * v computed directly on the geometric reading. *)
  Definition gs_cyl_react_uvv (c : GrayScottCyl) : Z :=
    sbp_geo_mul (gs_u c) (sbp_geo_mul (gs_v c) (gs_v c)).

  (** ======================================================================= *)
  (** 5. Quantum Wave Cylinder (Unitary Polar psi x SBP potential)            *)
  (** ======================================================================= *)
  Record QuantumCyl : Type := mk_qm_cyl {
    qm_psi : pt;
    qm_pot : Z
  }.

  Definition qm_cyl_phase_step (dphase : Z) (c : QuantumCyl) : QuantumCyl :=
    mk_qm_cyl (polar_turn dphase (qm_psi c)) (qm_pot c).

  Theorem qm_cyl_unitary : forall dphase c,
    fst (qm_psi (qm_cyl_phase_step dphase c)) = fst (qm_psi c).
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 6. Molecular Dynamics Atom Cylinder (SBP x/y/z/vz/pe x Polar vxy)       *)
  (** ======================================================================= *)
  Record MDAtomCyl : Type := mk_md_cyl {
    md_x    : Z;
    md_y    : Z;
    md_z    : Z;
    md_vxy  : pt;
    md_vz   : Z;
    md_pe   : Z;
    md_beta : Z
  }.

  Definition md_cyl_step (dx dy dz dtheta dvz dpe : Z) (c : MDAtomCyl) : MDAtomCyl :=
    mk_md_cyl (sbp_lin_add (md_x c) dx)
              (sbp_lin_add (md_y c) dy)
              (sbp_lin_add (md_z c) dz)
              (polar_turn dtheta (md_vxy c))
              (sbp_lin_add (md_vz c) dvz)
              (sbp_lin_add (md_pe c) dpe)
              (md_beta c).

  Theorem md_cyl_preserves_vxy_rho : forall dx dy dz dt dvz dpe c,
    fst (md_vxy (md_cyl_step dx dy dz dt dvz dpe c)) = fst (md_vxy c).
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 7. Acid & Enzymes Equilibrium Cylinder (BOTH readings: sadd + madd/msub)*)
  (** ======================================================================= *)
  Record EqCyl : Type := mk_eq_cyl {
    eq_ph   : Z;
    eq_ka   : Z;
    eq_v    : Z;
    eq_beta : Z
  }.

  (** Michaelis-Menten directly combining BOTH readings on the same word:
      - denominator [Km + S] on the linear reading [sbp_lin_add]
      - quotient [(Vmax * S) / (Km + S)] on the geometric reading [sbp_geo_mul]/[sbp_geo_div]. *)
  Definition eq_cyl_mm_step (vmax s km : Z) (c : EqCyl) : EqCyl :=
    let den := sbp_lin_add km s in
    let num := sbp_geo_mul vmax s in
    mk_eq_cyl (eq_ph c) (eq_ka c) (sbp_geo_div num den) (eq_beta c).

  (** ======================================================================= *)
  (** 8. AlphaFold Cylinder (SBP dist x 3 Polar torsion lines)                *)
  (** ======================================================================= *)
  Record AlphaFoldCyl2 : Type := mk_af_cyl2 {
    af2_dist  : Z;
    af2_beta  : Z;
    af2_phi   : pt;
    af2_psi   : pt;
    af2_omega : pt
  }.

  Definition af2_cyl_rotate (dphi dpsi dom : Z) (c : AlphaFoldCyl2) : AlphaFoldCyl2 :=
    mk_af_cyl2 (af2_dist c) (af2_beta c)
               (polar_turn dphi (af2_phi c))
               (polar_turn dpsi (af2_psi c))
               (polar_turn dom  (af2_omega c)).

  Theorem af2_cyl_preserves_dist_and_rho : forall dphi dpsi dom c,
    af2_dist (af2_cyl_rotate dphi dpsi dom c) = af2_dist c /\
    fst (af2_phi (af2_cyl_rotate dphi dpsi dom c)) = fst (af2_phi c).
  Proof. intros. split; reflexivity. Qed.

  (** ======================================================================= *)
  (** 9. Fluid Flow Cylinder (Polar velocity x SBP pressure/dye)              *)
  (** ======================================================================= *)
  Record FluidCyl : Type := mk_fluid_cyl {
    ff_vel  : pt;
    ff_p    : Z;
    ff_d    : Z;
    ff_beta : Z
  }.

  Definition ff_cyl_step (swirl dp dd : Z) (c : FluidCyl) : FluidCyl :=
    mk_fluid_cyl (polar_turn swirl (ff_vel c))
                 (sbp_lin_add (ff_p c) dp)
                 (sbp_lin_add (ff_d c) dd)
                 (ff_beta c).

  Theorem ff_cyl_preserves_speed : forall swirl dp dd c,
    fst (ff_vel (ff_cyl_step swirl dp dd c)) = fst (ff_vel c).
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 10. Kerr Black Hole Cylinder (SBP r/z x Polar orbit & spin)             *)
  (** ======================================================================= *)
  Record KerrCyl : Type := mk_kerr_cyl {
    kb_r    : Z;
    kb_z    : Z;
    kb_orb  : pt;
    kb_spin : pt;
    kb_beta : Z
  }.

  Definition kb_cyl_step (dr dz dtheta frame_drag : Z) (c : KerrCyl) : KerrCyl :=
    mk_kerr_cyl (sbp_lin_add (kb_r c) dr)
                (sbp_lin_add (kb_z c) dz)
                (polar_turn (dtheta + frame_drag) (kb_orb c))
                (kb_spin c)
                (kb_beta c).

  Theorem kb_cyl_preserves_orb_rho : forall dr dz dt fd c,
    fst (kb_orb (kb_cyl_step dr dz dt fd c)) = fst (kb_orb c).
  Proof. intros. reflexivity. Qed.

End SimCylindersTwoReadings.
