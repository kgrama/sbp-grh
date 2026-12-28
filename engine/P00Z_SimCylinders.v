(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00Z_SimCylinders.v — Verified SBP Number-Line Cylinders for Labs 1–7, 9–10.
 *
 *  Built DIRECTLY on the core parameterized SBP number line:
 *    - [P00_NumberLine]      (omul_raw / base mirror)
 *    - [P00E_NumberLineOps]  (line_add, line_sub, line_reflect, line_add_mod)
 *    - [P00F_TwoReadings]    (same word, linear vs geometric mirror reading)
 *    - [P00G_ReadingDomains] (int, lin, log, ang_mod reading domains)
 *
 *  Every cylinder is parameterized over arbitrary reference mirror [M : Z]
 *  and angular modulus [N : Z] with [0 < N]. Zero hardcoded bit-widths,
 *  zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import P00_NumberLine P00E_NumberLineOps
                        P00F_TwoReadings P00G_ReadingDomains.

Open Scope Z_scope.

Section SimCylinders.

  Variable M : Z.    (* reference mirror: msb for linear, one for geometric *)
  Variable N : Z.    (* angular ring modulus *)
  Hypothesis HN : 0 < N.

  (** Helper: angular rotation on the modular ring [Z mod N] via [line_add_mod 0 N]. *)
  Definition ang_turn (dtheta theta : Z) : Z :=
    line_add_mod 0 N theta dtheta.

  Theorem ang_turn_disp : forall dtheta theta,
    ang_turn dtheta theta = (theta + dtheta) mod N.
  Proof.
    intros dtheta theta. unfold ang_turn.
    apply line_add_mod_zero.
  Qed.

  Theorem ang_turn_cancel : forall dtheta theta,
    0 <= theta < N ->
    ang_turn (- dtheta) (ang_turn dtheta theta) = theta.
  Proof.
    intros dtheta theta Hth.
    rewrite !ang_turn_disp.
    rewrite Zplus_mod_idemp_l.
    replace (theta + dtheta + - dtheta) with theta by lia.
    apply Z.mod_small. exact Hth.
  Qed.

  (** Rebase on the number line shifts a word and its exponent offset inversely,
      leaving the physical position [p + beta] invariant. *)
  Definition nl_rebase_word (b p beta : Z) : Z * Z :=
    (line_add M p (M + b), beta - b).

  Theorem nl_rebase_preserves_reading : forall b p beta,
    fst (nl_rebase_word b p beta) + snd (nl_rebase_word b p beta) = p + beta.
  Proof.
    intros b p beta. unfold nl_rebase_word, line_add, P00_NumberLine.omul_raw. cbn. lia.
  Qed.

  (** ======================================================================= *)
  (** 1. Protostar MHD Cylinder (Baby Star Collapse)                          *)
  (** ======================================================================= *)
  Record ProtostarCyl : Type := mk_proto_cyl {
    pm_rho   : Z;
    pm_temp  : Z;
    pm_b_rho : Z;
    pm_b_th  : Z;
    pm_v_th  : Z;
    pm_beta  : Z
  }.

  Definition pm_cyl_step (drho dtemp db_th dv_th : Z) (c : ProtostarCyl) : ProtostarCyl :=
    mk_proto_cyl (line_add M (pm_rho c) drho)
                 (line_add M (pm_temp c) dtemp)
                 (pm_b_rho c)
                 (ang_turn db_th (pm_b_th c))
                 (ang_turn dv_th (pm_v_th c))
                 (pm_beta c).

  Theorem pm_cyl_step_preserves_b_rho : forall dr dt db dv c,
    pm_b_rho (pm_cyl_step dr dt db dv c) = pm_b_rho c.
  Proof. intros. reflexivity. Qed.

  Theorem pm_cyl_step_rho_disp : forall dr dt db dv c,
    pm_rho (pm_cyl_step dr dt db dv c) - M = (pm_rho c - M) + (dr - M).
  Proof. intros. unfold pm_cyl_step. cbn. apply line_add_disp. Qed.

  (** ======================================================================= *)
  (** 2. Fusion Field-Line Cylinder (Tokamak / W7-X)                          *)
  (** ======================================================================= *)
  Record FusionCyl : Type := mk_fusion_cyl {
    fl_r     : Z;
    fl_z     : Z;
    fl_b_rho : Z;
    fl_b_th  : Z;
    fl_iota  : Z;
    fl_beta  : Z
  }.

  Definition fl_cyl_step (dr dz dtheta : Z) (c : FusionCyl) : FusionCyl :=
    mk_fusion_cyl (line_add M (fl_r c) dr)
                  (line_add M (fl_z c) dz)
                  (fl_b_rho c)
                  (ang_turn dtheta (fl_b_th c))
                  (ang_turn dtheta (fl_iota c))
                  (fl_beta c).

  Theorem fl_cyl_step_preserves_b_rho : forall dr dz dt c,
    fl_b_rho (fl_cyl_step dr dz dt c) = fl_b_rho c.
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 3. Stiff Kinetics Cylinder (Chain Reaction A -> B -> C)                 *)
  (** ======================================================================= *)
  Record KineticsCyl : Type := mk_kin_cyl {
    kn_a    : Z;
    kn_b    : Z;
    kn_c    : Z;
    kn_beta : Z
  }.

  Definition kn_cyl_step (r1 r2 r3 : Z) (c : KineticsCyl) : KineticsCyl :=
    mk_kin_cyl (line_add M (kn_a c) (line_sub M r3 r1))
               (line_add M (kn_b c) (line_sub M (line_sub M r1 r2) r3))
               (line_add M (kn_c c) r2)
               (kn_beta c).

  (** Mass conservation on the SBP number line: (A+B+C) displacement is invariant. *)
  Theorem kn_cyl_conserves_mass : forall r1 r2 r3 c,
    (kn_a (kn_cyl_step r1 r2 r3 c) - M) +
    (kn_b (kn_cyl_step r1 r2 r3 c) - M) +
    (kn_c (kn_cyl_step r1 r2 r3 c) - M) =
    (kn_a c - M) + (kn_b c - M) + (kn_c c - M).
  Proof.
    intros r1 r2 r3 c.
    unfold kn_cyl_step, line_add, line_sub, P00_NumberLine.omul_raw. cbn. lia.
  Qed.

  (** ======================================================================= *)
  (** 4. Gray-Scott Cylinder (Pattern Dish)                                   *)
  (** ======================================================================= *)
  Record GrayScottCyl : Type := mk_gs_cyl {
    gs_u    : Z;
    gs_v    : Z;
    gs_beta : Z
  }.

  Definition gs_cyl_step (du dv : Z) (c : GrayScottCyl) : GrayScottCyl :=
    mk_gs_cyl (line_add M (gs_u c) du) (line_add M (gs_v c) dv) (gs_beta c).

  Theorem gs_cyl_step_disp_u : forall du dv c,
    gs_u (gs_cyl_step du dv c) - M = (gs_u c - M) + (du - M).
  Proof. intros. unfold gs_cyl_step. cbn. apply line_add_disp. Qed.

  (** ======================================================================= *)
  (** 5. Quantum Wave Cylinder (2D Schrodinger Unitary Phase)                 *)
  (** ======================================================================= *)
  Record QuantumCyl : Type := mk_qm_cyl {
    qm_rho : Z;
    qm_th  : Z;
    qm_pot : Z
  }.

  Definition qm_cyl_phase_step (dphase : Z) (c : QuantumCyl) : QuantumCyl :=
    mk_qm_cyl (qm_rho c) (ang_turn dphase (qm_th c)) (qm_pot c).

  Theorem qm_cyl_unitary : forall dphase c,
    qm_rho (qm_cyl_phase_step dphase c) = qm_rho c.
  Proof. intros. reflexivity. Qed.

  Theorem qm_cyl_phase_reversible : forall dphase c,
    0 <= qm_th c < N ->
    qm_th (qm_cyl_phase_step (- dphase) (qm_cyl_phase_step dphase c)) = qm_th c.
  Proof.
    intros dphase c H. unfold qm_cyl_phase_step. cbn.
    apply ang_turn_cancel. exact H.
  Qed.

  (** ======================================================================= *)
  (** 6. Molecular Dynamics Atom Cylinder (Bouncing Atoms)                    *)
  (** ======================================================================= *)
  Record MDAtomCyl : Type := mk_md_cyl {
    md_x    : Z;
    md_y    : Z;
    md_z    : Z;
    md_vr   : Z;
    md_vth  : Z;
    md_vz   : Z;
    md_pe   : Z;
    md_beta : Z
  }.

  Definition md_cyl_step (dx dy dz dtheta dvz dpe : Z) (c : MDAtomCyl) : MDAtomCyl :=
    mk_md_cyl (line_add M (md_x c) dx)
              (line_add M (md_y c) dy)
              (line_add M (md_z c) dz)
              (md_vr c)
              (ang_turn dtheta (md_vth c))
              (line_add M (md_vz c) dvz)
              (line_add M (md_pe c) dpe)
              (md_beta c).

  Theorem md_cyl_step_preserves_vr : forall dx dy dz dt dvz dpe c,
    md_vr (md_cyl_step dx dy dz dt dvz dpe c) = md_vr c.
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 7. Acid & Enzymes Equilibrium Cylinder                                  *)
  (** ======================================================================= *)
  Record EqCyl : Type := mk_eq_cyl {
    eq_ph   : Z;
    eq_ka   : Z;
    eq_v    : Z;
    eq_beta : Z
  }.

  (** Michaelis-Menten on the geometric (log) reading of the SBP number line:
      v = (Vmax * S) / (Km + S)  <=>  line_sub M (line_add M vmax s) den. *)
  Definition eq_cyl_mm_step (vmax s den : Z) (c : EqCyl) : EqCyl :=
    mk_eq_cyl (eq_ph c) (eq_ka c) (line_sub M (line_add M vmax s) den) (eq_beta c).

  Theorem eq_cyl_mm_disp : forall vmax s den c,
    eq_v (eq_cyl_mm_step vmax s den c) - M = (vmax - M) + (s - M) - (den - M).
  Proof.
    intros vmax s den c.
    unfold eq_cyl_mm_step, line_sub, line_add, P00_NumberLine.omul_raw. cbn. lia.
  Qed.

  (** ======================================================================= *)
  (** 9. Fluid Flow Cylinder (Wind Tunnel Cell)                               *)
  (** ======================================================================= *)
  Record FluidCyl : Type := mk_fluid_cyl {
    ff_vr   : Z;
    ff_vth  : Z;
    ff_p    : Z;
    ff_d    : Z;
    ff_beta : Z
  }.

  Definition ff_cyl_step (swirl dp dd : Z) (c : FluidCyl) : FluidCyl :=
    mk_fluid_cyl (ff_vr c)
                 (ang_turn swirl (ff_vth c))
                 (line_add M (ff_p c) dp)
                 (line_add M (ff_d c) dd)
                 (ff_beta c).

  Theorem ff_cyl_step_preserves_speed : forall swirl dp dd c,
    ff_vr (ff_cyl_step swirl dp dd c) = ff_vr c.
  Proof. intros. reflexivity. Qed.

  (** ======================================================================= *)
  (** 10. Kerr Black Hole Cylinder (Frame-Dragging Orbit)                     *)
  (** ======================================================================= *)
  Record KerrCyl : Type := mk_kerr_cyl {
    kb_r      : Z;
    kb_z      : Z;
    kb_orb_r  : Z;
    kb_orb_th : Z;
    kb_spin   : Z;
    kb_beta   : Z
  }.

  Definition kb_cyl_step (dr dz dtheta frame_drag : Z) (c : KerrCyl) : KerrCyl :=
    mk_kerr_cyl (line_add M (kb_r c) dr)
                (line_add M (kb_z c) dz)
                (kb_orb_r c)
                (ang_turn (dtheta + frame_drag) (kb_orb_th c))
                (kb_spin c)
                (kb_beta c).

  Theorem kb_cyl_step_preserves_orb_r : forall dr dz dt fd c,
    kb_orb_r (kb_cyl_step dr dz dt fd c) = kb_orb_r c.
  Proof. intros. reflexivity. Qed.

  Theorem kb_cyl_frame_drag_reversible : forall dr dz dt fd c,
    0 <= kb_orb_th c < N ->
    kb_orb_th (kb_cyl_step 0 0 (- dt) (- fd) (kb_cyl_step dr dz dt fd c)) = kb_orb_th c.
  Proof.
    intros dr dz dt fd c H. unfold kb_cyl_step. cbn.
    replace (- dt + - fd) with (- (dt + fd)) by lia.
    apply ang_turn_cancel. exact H.
  Qed.

End SimCylinders.
