(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P124_SbpCarrierBoundClosures.v — Zero-Admit SBP Carrier Bound Closures
 *   for Class Groups, Finite-Scheme Faltings Cosets, Selmer Torsion,
 *   Absolute-Shtuka Vojta / Bombieri-Lang / Zilber-Pink, and Local Euler
 *   Conformal L-Metric Connections.
 *
 *  Re-export facade for:
 *    - [P124_SbpCarrierBoundClosuresArithmeticAndShtuka]: quadratic
 *      discriminant class groups (#09), finite residue scheme Faltings
 *      cosets (#12), Selmer cylinder torsion (#35), and Absolute-Shtuka
 *      Vojta / Bombieri-Lang / Zilber-Pink closures (#06-#08, #36, #39, #40).
 *    - [P124_SbpCarrierBoundClosuresCurvesAndEuler]: local Euler factor
 *      conformal L-metric connection bound (#72 / [P121]), Weierstrass family
 *      Lang-Silverman (#24-#25), finite-scheme plane curves & uniform Mordell
 *      (#26, #37, #38), mod-p GL_2 / Borel Serre uniformity (#28), and
 *      bounded-valuation Weierstrass Shafarevich varieties (#29).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower.
Import ListNotations.
From SBP Require Import N20_AffineCocycleLine N30_EllipticLine N33_TensorGeometryLine
                        P00R_CylinderEquivalence P00U_KuttakaNumberField
                        P00V_SelmerCylinder
                        P114_AbsoluteShtuka P119b_AbsoluteShtukaFrontier
                        P115a_ArithmeticPinpoints P115b_HigherAGPinpoints
                        P115c_VariantPinpoints
                        P120_UniversalSolverWitness
                        P120d_UniversalWitness_AlpogeRemaining
                        P120f_ConcreteCylinderCarriers
                        P121_TensorGeometryGrh
                        P202b_PlaneCurveGenus
                        P203_ExplicitCardClosures.
From SBP Require Export P124_SbpCarrierBoundClosuresArithmeticAndShtuka
                        P124_SbpCarrierBoundClosuresCurvesAndEuler.

Open Scope R_scope.

(* Preserve canonical declarations for card-referenced anchors. *)

(** 1. Card #09: Class Groups *)

Corollary cyl_canonical_quad_discr_class_groups_pinpoint :
  class_groups_pinpoint
    (fun X => INR (length (seq 1 X)))
    (fun X => Rmax 1 (INR X * INR X)).
Proof.
  exact P124_SbpCarrierBoundClosuresArithmeticAndShtuka.cyl_canonical_quad_discr_class_groups_pinpoint.
Qed.

(** 2. Card #12: Effective Faltings Cosets *)

Theorem cyl_finite_scheme_closes_effective_faltings_cosets :
  forall (m : nat) (x_b gamma_b : nat -> nat -> bool),
    let on_X := fun X P : nat => (P < m)%nat /\ x_b X P = true in
    let in_X_cap_Gamma := fun X P : nat => on_X X P /\ gamma_b X P = true in
    contained_cosets_pinpoint on_X in_X_cap_Gamma (fun c P => P = c) (fun _ => m) /\
    effective_faltings_cosets_pinpoint in_X_cap_Gamma (fun c P => P = c) (fun _ => m).
Proof.
  exact P124_SbpCarrierBoundClosuresArithmeticAndShtuka.cyl_finite_scheme_closes_effective_faltings_cosets.
Qed.

(** 3. Card #35: Torsion Conjecture *)

Corollary cyl_galois_quad_selmer_torsion_pinpoint :
  let c0 := fun _ : bool => 0%Z in
  let c1 := coboundary quad_gal_sign 1%Z in
  let cs_pair := [c0; c1] in
  Forall (in_selmer_cylinder 4%Z xorb quad_gal_sign []) cs_pair /\
  NoDup (map (cocycle_vec 4%Z [true]) cs_pair) /\
  torsion_conjecture_pinpoint (fun d _ => length (if Nat.leb 1 d then cs_pair else [])).
Proof.
  exact P124_SbpCarrierBoundClosuresArithmeticAndShtuka.cyl_galois_quad_selmer_torsion_pinpoint.
Qed.

(** 4. Cards #06, #07, #08, #36, #39, #40: Absolute Shtuka AG Closures *)

Corollary cyl_kuttaka_shtuka_closes_vojta_bl_and_zp :
  forall M_max : nat,
    let fam := fun X : nat => kuttaka_absolute_shtuka (Z.of_nat X) in
    let h_pt := shtuka_loss_pt 1 fam in
    let N_cost := shtuka_cost_ceil 1 fam in
    let on_X_full := fun (X : nat) (pt : nat * nat) => fst pt = X in
    let on_X_cut := fun (X : nat) (pt : nat * nat) => fst pt = X /\ (snd pt <= M_max)%nat in
    let on_H_cut := fun (H : SmoothHypersurface) (pt : nat * nat) =>
      fst pt = (hs_deg H - hs_dim H)%nat /\ (snd pt <= M_max)%nat in
    let is_proper_H := fun (H : SmoothHypersurface) (Zsub : (nat * nat) -> Prop) =>
      shtuka_proper_locus (hs_deg H - hs_dim H)%nat Zsub in
    (forall X : nat,
       vojta_pinpoint (fun _ : nat => True) (fun P : nat => P = 0%nat)
         (fun P : nat => h_pt (X, P)) (fun _ : nat => N_cost X)) /\
    bombieri_lang_heights_pinpoint (fun _ => True) on_X_full shtuka_proper_locus h_pt /\
    uniform_bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    bombieri_lang_pinpoint (fun X => (3 <= X)%nat) on_X_cut shtuka_proper_locus /\
    bombieri_lang_hypersurface_pinpoint on_H_cut is_proper_H /\
    zilber_pink_pinpoint on_X_cut shtuka_singleton_special.
Proof.
  exact P124_SbpCarrierBoundClosuresArithmeticAndShtuka.cyl_kuttaka_shtuka_closes_vojta_bl_and_zp.
Qed.

(** 5. Card #72 / [P121]: Local Euler Factor Connection Bound *)

Theorem euler_local_factor_connection_bounded :
  forall (p : nat) (alpha a sigma t : R)
         (phi Vi Vr_s Vi_s : R -> R -> R),
    (2 <= p)%nat ->
    0 < a ->
    a <= sigma ->
    let pa := Rpower (INR p) a in
    0 < 1 - Rpower (INR p) (- a) /\
    (1 - Rpower (INR p) (- a)) * (1 - Rpower (INR p) (- a)) <= euler_factor_norm2 p alpha sigma t /\
    christoffel2
      (cf_metric_field (l_conf_field phi (euler_factor_Vr p alpha) Vi Vr_s Vi_s))
      sigma t i0 i0 i0 <= ln (INR p) / (pa - 1).
Proof.
  exact P124_SbpCarrierBoundClosuresCurvesAndEuler.euler_local_factor_connection_bounded.
Qed.

(** 6. Cards #24 & #25: Lang-Silverman *)

Theorem cyl_weierstrass_closes_lang_silverman :
  forall (P_of : nat -> nat -> ECPoint),
    let E_of := ec_weierstrass_family in
    let adm_nt := fun (E P : nat) =>
      ec_has_nonneg_x (P_of E P) /\ ec_on_curve (E_of E) (P_of E P) in
    (forall k : nat,
       ec_has_nonneg_x (ECAff 0 (INR (S k))) /\
       ec_on_curve (E_of k) (ECAff 0 (INR (S k)))) /\
    DomainAffineWitness
      (lang_silverman_usb
         (fun E P => ec_point_height (P_of E P))
         (fun E => Rabs (ec_disc (E_of E)))
         (1 / 2) (- ln 496 / 2))
      (fun '(E, P) => adm_nt E P) /\
    lang_silverman_pinpoint
      adm_nt
      (fun E P => ec_point_height (P_of E P))
      (fun E => Rabs (ec_disc (E_of E))).
Proof.
  exact P124_SbpCarrierBoundClosuresCurvesAndEuler.cyl_weierstrass_closes_lang_silverman.
Qed.

(** 7. Cards #38, #37, #26: Uniform Mordell Plane Curves *)

Theorem cyl_mod_plane_curve_closes_uniform_mordell_chain :
  forall (m : nat) (C_of : nat -> PlaneCurve) (rk : nat -> nat)
         (on_curve_mod : nat -> (nat * nat) -> bool),
    let deg := fun C => pc_deg (C_of C) in
    let genus := fun C => smooth_plane_genus (deg C) in
    let pt_count := fun C => length (filter (on_curve_mod C) (mod_plane_grid m)) in
    let small_pts := fun C =>
      length (filter (fun xy => Nat.ltb (fst xy + snd xy) m && on_curve_mod C xy)
                     (mod_plane_grid m)) in
    let large_pts := fun C =>
      length (filter (fun xy => negb (Nat.ltb (fst xy + snd xy) m) && on_curve_mod C xy)
                     (mod_plane_grid m)) in
    (forall C : nat, (pt_count C <= small_pts C + large_pts C)%nat) /\
    uniform_mordell_count_sharp_pinpoint genus rk pt_count /\
    uniform_mordell_count_pinpoint genus rk pt_count /\
    mordell_plane_curves_pinpoint deg rk pt_count.
Proof.
  exact P124_SbpCarrierBoundClosuresCurvesAndEuler.cyl_mod_plane_curve_closes_uniform_mordell_chain.
Qed.

(** 8. Card #28: Serre Uniformity *)

Corollary cyl_serre_37_concrete_gl2_pinpoint :
  let bad_37 := fun E : nat => filter (fun q => Nat.eqb ((S E) mod q) 0) (seq 2 36) in
  serre_uniformity_pinpoint (fun _ => True) (rho_is_GL2_surj (mod_galois_im bad_37)).
Proof.
  exact P124_SbpCarrierBoundClosuresCurvesAndEuler.cyl_serre_37_concrete_gl2_pinpoint.
Qed.

(** 9. Card #29: Shafarevich Varieties *)

Theorem cyl_bounded_exp_weierstrass_closes_shafarevich :
  forall e_max : nat,
    shafarevich_varieties_pinpoint (weierstrass_bounded_exp_good_outside e_max).
Proof.
  exact P124_SbpCarrierBoundClosuresCurvesAndEuler.cyl_bounded_exp_weierstrass_closes_shafarevich.
Qed.
