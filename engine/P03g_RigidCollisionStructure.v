(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P03g_RigidCollisionStructure.v — Unified Rigid-Collision Interface Across
 *   Analytic Detectors, Twisted Lattices, Arakelov Divisors & P03e Polyhedra
 *
 *  Abstracts the shared 4-part mechanism behind Siegel-Petersson collisions,
 *  finite-comparison contradictions, detector positivity barriers, and product-formula
 *  lattice bounds into a single [Prop]-level record [RigidCollisionStructure]:
 *    1. [rigid_collision_gap]: [rc_rigid_lower <= rc_coupled_upper] at every
 *       admissible [(s, d)].
 *    2. [rigid_collision_cancellation]: when [bulk - err_lo <= rc_rigid_lower]
 *       and [rc_coupled_upper <= bulk - m * target + err_hi], [bulk] cancels to
 *       give [m * target <= err_lo + err_hi] and [target <= (err_lo + err_hi) / m].
 *    3. [rigid_collision_contradiction] & [rigid_collision_neg_upper_contradiction]:
 *       unbounded lower witnesses vs. global upper cap (or [0 <= lower] vs. [upper < 0])
 *       derive [False].
 *    4. [rigid_collision_to_grh_polyhedron]: projects any bulk-cancelling
 *       [RigidCollisionStructure] directly into a feasible 4D half-space polytope
 *       [P03e.grh_polyhedron_4] equipped with [P03e1.polyhedron_relax_and_fejer_universal].
 *    5. Concrete instantiations:
 *       - [p03_siegel_petersson_is_rigid_collision] ([P03a] + [P03b])
 *       - [p03_arakelov_lattice_floor_is_rigid_collision] ([P00T] + [P00P1])
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N13_SignedCFLine
                        N17a_LatticeCovolumeLine N27_RebaseIntegralLine P00P_SbpLogHeights
                        P00P1_TwistedLatticeHeights P00T_ArakelovDivisor
                        P00W_HeterodyneSeesaw P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder P03e_HalfSpacePolyhedron
                        P03e1_PolyhedronFejerRelax.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNIFIED 4-PART RIGID COLLISION STRUCTURE                               *)
(** ========================================================================= *)

Record RigidCollisionStructure (Scale Data : Type) : Type :=
  mk_rigid_collision {
    rc_obs           : Scale -> Data -> R;
    rc_rigid_lower   : Scale -> Data -> R;
    rc_coupled_upper : Scale -> Data -> R;
    rc_adm           : Scale -> Data -> Prop;
    rc_rigid_bound   : forall s d, rc_adm s d -> rc_rigid_lower s d <= rc_obs s d;
    rc_coupled_bound : forall s d, rc_adm s d -> rc_obs s d <= rc_coupled_upper s d
  }.

Arguments rc_obs {Scale Data} _ _ _.
Arguments rc_rigid_lower {Scale Data} _ _ _.
Arguments rc_coupled_upper {Scale Data} _ _ _.
Arguments rc_adm {Scale Data} _ _ _.
Arguments rc_rigid_bound {Scale Data} _ _ _ _.
Arguments rc_coupled_bound {Scale Data} _ _ _ _.

Theorem rigid_collision_gap :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data) s d,
    rc_adm RC s d ->
    rc_rigid_lower RC s d <= rc_coupled_upper RC s d.
Proof.
  intros Scale Data RC s d Hadm.
  exact (Rle_trans _ _ _ (rc_rigid_bound RC s d Hadm) (rc_coupled_bound RC s d Hadm)).
Qed.

Theorem rigid_collision_cancellation :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data)
         s d (bulk m target err_lo err_hi : R),
    rc_adm RC s d ->
    0 < m ->
    bulk - err_lo <= rc_rigid_lower RC s d ->
    rc_coupled_upper RC s d <= bulk - m * target + err_hi ->
    m * target <= err_lo + err_hi /\
    target <= (err_lo + err_hi) / m.
Proof.
  intros Scale Data RC s d bulk m target err_lo err_hi Hadm Hm Hlo Hhi.
  pose proof (rigid_collision_gap RC s d Hadm) as Hgap.
  assert (Hmul : m * target <= err_lo + err_hi) by lra.
  split; [exact Hmul |].
  apply (Rmult_le_reg_l m); [exact Hm |].
  unfold Rdiv.
  replace (m * ((err_lo + err_hi) * / m)) with (err_lo + err_hi) by (field; lra).
  exact Hmul.
Qed.

Theorem rigid_collision_contradiction :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data),
    (forall R_val : R, exists s d, rc_adm RC s d /\ R_val <= rc_rigid_lower RC s d) ->
    (exists B : R, forall s d, rc_adm RC s d -> rc_coupled_upper RC s d <= B) ->
    False.
Proof.
  intros Scale Data RC Hunb [B Hcap].
  destruct (Hunb (B + 1)) as [s [d [Hadm Hlo]]].
  pose proof (rigid_collision_gap RC s d Hadm) as Hgap.
  pose proof (Hcap s d Hadm) as Hup.
  lra.
Qed.

Theorem rigid_collision_neg_upper_contradiction :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data) s d,
    rc_adm RC s d ->
    0 <= rc_rigid_lower RC s d ->
    rc_coupled_upper RC s d < 0 ->
    False.
Proof.
  intros Scale Data RC s d Hadm Hlo Hup.
  pose proof (rigid_collision_gap RC s d Hadm) as Hgap.
  lra.
Qed.

(** ========================================================================= *)
(** 2. PROJECTION TO P03e HALF-SPACE POLYHEDRON & FEJER/RELAXATION DYNAMICS   *)
(** ========================================================================= *)

Theorem rigid_collision_to_grh_polyhedron :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data)
         s d (bulk m target err_lo err_hi diag B : R),
    rc_adm RC s d ->
    0 < m ->
    0 < diag ->
    bulk - err_lo <= rc_rigid_lower RC s d ->
    rc_coupled_upper RC s d <= bulk - m * target + err_hi ->
    err_lo + err_hi + diag <= B ->
    exists x_star : list R,
      length x_star = 4%nat /\
      in_polyhedron (grh_polyhedron_4 B m diag target) x_star /\
      (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
         Forall (fun hs => forall k : nat,
           hs_defect hs (poly_relax_iter c x_star pt0 k) <=
           pow (1 - c) k * hs_defect hs pt0) (grh_polyhedron_4 B m diag target) /\
         (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))) /\
      (forall hs x, In hs (grh_polyhedron_4 B m diag target) ->
         length (hs_normal hs) = 4%nat -> length x = 4%nat ->
         0 < rdot (hs_normal hs) (hs_normal hs) ->
         in_halfspace hs (proj_halfspace hs x) /\
         rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
           rvec_norm2 (rvec_sub x x_star) -
           (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros Scale Data RC s d bulk m target err_lo err_hi diag B
         Hadm Hm Hdiag Hlo Hhi Hbud.
  destruct (rigid_collision_cancellation RC s d bulk m target err_lo err_hi
              Hadm Hm Hlo Hhi) as [Hmt _].
  assert (Hfeas : m * target + diag <= B) by lra.
  destruct (proj2 (grh_polyhedron_4_feasible_iff B m diag target) Hfeas)
    as [h_main [V_norm [e_lo [e_hi Hp]]]].
  exists [h_main; V_norm; e_lo; e_hi].
  split; [reflexivity |].
  split; [exact Hp |].
  destruct (polyhedron_relax_and_fejer_universal _ _ Hp) as [Hdyn Hfej].
  split; [exact Hdyn |].
  intros hs x Hin Hla Hlx Haa.
  apply Hfej; [exact Hin | cbn [length] in *; lia | exact Hlx | exact Haa].
Qed.

Theorem rigid_collision_to_grh_force_polyhedron_2sided :
  forall {Scale Data : Type} (RC : RigidCollisionStructure Scale Data)
         s d (bulk m target err_lo err_hi diag off_diag B : R),
    rc_adm RC s d ->
    0 < m ->
    0 < diag ->
    Rabs off_diag <= diag / 2 ->
    bulk - err_lo <= rc_rigid_lower RC s d ->
    rc_coupled_upper RC s d <= bulk - m * Rabs target + err_hi ->
    err_lo + err_hi + diag <= B ->
    exists x_star : list R,
      length x_star = 4%nat /\
      in_polyhedron (grh_force_polyhedron_2sided B m diag target) x_star /\
      (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
         Forall (fun hs => forall k : nat,
           hs_defect hs (poly_relax_iter c x_star pt0 k) <=
           pow (1 - c) k * hs_defect hs pt0) (grh_force_polyhedron_2sided B m diag target) /\
         (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))) /\
      (let f_s := fun _ : R => sqrt diag in
       inner_sum [0] (het_lift [0] (gauss_het_kernel 1) f_s)
                     (het_lift [0] (gauss_het_kernel 1) f_s) = diag /\
       (exists h_main V_norm e_lo e_hi,
          x_star = [h_main; V_norm; e_lo; e_hi] /\
          SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                         h_main V_norm 0 1 e_lo /\
          PeterssonUpperCyl h_main V_norm 0 1 m (Rabs target) e_hi diag off_diag) /\
       Rabs target <= (B - diag) / m).
Proof.
  intros Scale Data RC s d bulk m target err_lo err_hi diag off_diag B
         Hadm Hm Hdiag Hoff Hlo Hhi Hbud.
  destruct (rigid_collision_cancellation RC s d bulk m (Rabs target) err_lo err_hi
              Hadm Hm Hlo Hhi) as [Hmt _].
  assert (Hfeas : m * Rabs target + diag <= B) by lra.
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B m diag target Hm) Hfeas)
    as [h_main [V_norm [e_lo [e_hi Hp]]]].
  exists [h_main; V_norm; e_lo; e_hi].
  split; [reflexivity |].
  split; [exact Hp |].
  destruct (polyhedron_relax_and_fejer_universal _ _ Hp) as [Hdyn _].
  split; [exact Hdyn |].
  destruct (grh_force_polyhedron_2sided_to_seesaw_cylinders
              B m diag off_diag target h_main V_norm e_lo e_hi Hm Hdiag Hoff Hp)
    as [Hen [HS [HP Hrem]]].
  split; [exact Hen |].
  split; [exists h_main, V_norm, e_lo, e_hi; split; [reflexivity | split; assumption] | exact Hrem].
Qed.

(** ========================================================================= *)
(** 3. CONCRETE INSTANTIATIONS: SIEGEL-PETERSSON & ARAKELOV-LATTICE FLOOR     *)
(** ========================================================================= *)

Theorem p03_siegel_petersson_is_rigid_collision :
  forall Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi diag off_diag,
    SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
    PeterssonUpperCyl h_main V delta rowDim m remainder err_hi diag off_diag ->
    exists RC : RigidCollisionStructure unit unit,
      rc_adm RC tt tt /\
      rc_obs RC tt tt = (V + 2 * delta) / rowDim /\
      rc_rigid_lower RC tt tt = h_main - err_lo /\
      rc_coupled_upper RC tt tt = h_main - m * remainder + err_hi /\
      remainder <= (err_lo + err_hi) / m.
Proof.
  intros Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi diag off_diag S P.
  pose proof (siegel_cyl_lower_shell _ _ _ _ _ _ _ _ _ S) as Hlo.
  pose proof (puc_m_pos _ _ _ _ _ _ _ _ _ P) as Hm.
  pose proof (puc_upper_shell _ _ _ _ _ _ _ _ _ P) as Hhi.
  set (RC := mk_rigid_collision unit unit
               (fun _ _ => (V + 2 * delta) / rowDim)
               (fun _ _ => h_main - err_lo)
               (fun _ _ => h_main - m * remainder + err_hi)
               (fun _ _ => True)
               (fun _ _ _ => ltac:(lra))
               (fun _ _ _ => Hhi)).
  exists RC.
  split; [exact I |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  exact (petersson_siegel_collision Place pbase arch_norm pnorm
           h_main V delta rowDim m remainder err_lo err_hi diag off_diag S P).
Qed.

Theorem p03_arakelov_lattice_floor_is_rigid_collision :
  forall (Qb lnBb Mb b : R) (A : mat2) (facs : list (nat * nat)),
    0 < Qb ->
    (0 < lat_covol A)%Z ->
    Forall (fun pe => (1 <= fst pe)%nat) facs ->
    exists RC : RigidCollisionStructure unit unit,
      rc_adm RC tt tt /\
      rc_obs RC tt tt = ln (twisted_lat_covol Qb lnBb Mb b A) /\
      rc_rigid_lower RC tt tt =
        lnBb * (b - Mb) / Qb + ad_deg 1 (ad_principal_list 1 facs) /\
      rc_coupled_upper RC tt tt =
        lnBb * (b - Mb) / Qb + lat_log_covol A /\
      lnBb * (b - Mb) / Qb <= ln (twisted_lat_covol Qb lnBb Mb b A).
Proof.
  intros Qb lnBb Mb b A facs HQ HA Hfacs.
  pose proof (twisted_lat_log_covol_formula Qb lnBb Mb b A HQ HA) as Hlog.
  pose proof (arakelov_product_formula 1 facs ltac:(lra) Hfacs) as Har.
  pose proof (lat_log_covol_nonneg A HA) as Hcov_nn.
  set (RC := mk_rigid_collision unit unit
               (fun _ _ => ln (twisted_lat_covol Qb lnBb Mb b A))
               (fun _ _ => lnBb * (b - Mb) / Qb + ad_deg 1 (ad_principal_list 1 facs))
               (fun _ _ => lnBb * (b - Mb) / Qb + lat_log_covol A)
               (fun _ _ => True)
               (fun _ _ _ => ltac:(lra))
               (fun _ _ _ => ltac:(lra))).
  exists RC.
  split; [exact I |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  rewrite Hlog. lra.
Qed.
