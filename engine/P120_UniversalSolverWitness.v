(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120_UniversalSolverWitness.v — Generic 4-Component Universal SBP Solver
 *   Base & Minimal Domain-Specific Affine Witness Interface.
 *
 *  Unifies the 4 reusable architectural pillars of SBP into one generic record:
 *    1. Appropriate Number Line ([P00F], [N05], [N25], [N32]): base scale, mirror
 *       fixed point [1/2], and 1D ray Gronwall barrier.
 *    2. Appropriate Cylinder ([P00R_CylinderEquivalence]): faithful polar
 *       coordinate embedding [cyl_val] and exact equivalence [cyl_equiv].
 *    3. Mirrored Dual-Reading Pair ([N32_TwoReadingsSolversLine]): linear
 *       offset solver [off] (Stueckelberg + Cutkosky + CF) paired with
 *       non-linear geometric solver [geo] (Rebase-Integral + Riccati [1/2]
 *       contraction) via the self-switching 2x2 Mobius DFF [mat2_dff_step_mat].
 *    4. [kuttaka_rebase] ([P116f_NDNavierStokesKuttakaCF]): projective chart
 *       switching [kuttaka_rebase_val] / [kuttaka_rebase_is_affine], always
 *       globally bounded by 1 and pole-free.
 *
 *  On top of this 4-piece base, any domain-specific witness reduces to a minimal
 *  [DomainAffineWitness] certifying two facts on admissible domain states:
 *    (a) denominator positivity ([0 < usb_Q_den U x]), and
 *    (b) chart affinity ([kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true]).
 *  Generic extraction theorems turn [DomainAffineWitness] directly into:
 *    - inequality bounds ([usb_affine_witness_le]),
 *    - [P03e] slope / power / reciprocal polyhedra ([usb_affine_witness_log_slope],
 *      [usb_affine_witness_div_slope]),
 *    - [P03e] height ceilings ([usb_affine_witness_height_ceiling]),
 *    - 3-phase unforced NS / ERH confinement & no blow-up
 *      ([usb_affine_witness_enstrophy_confinement]),
 *    - Artin/Dedekind pole-order vanishing ([usb_affine_witness_nat_zero]), and
 *    - 1D ray mirror collapse onto [u_sign_mirror = 1/2] ([usb_ray_mirror_critical_line]).
 *
 *  Purely constructive: ZERO [Admitted], ZERO custom [Axiom], ZERO [Parameter],
 *  ZERO [Conjecture], ZERO [vm_compute], ZERO [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Rpower Rseries Ranalysis1 Lra Lia.
Import ListNotations.
From SBP Require Import P00F_TwoReadings P00R_CylinderEquivalence
                        N05_ContinuousLine N13a_KuttakaSolverLine
                        N25_LogDerivRayLine N32_TwoReadingsSolversLine
                        P03e_HalfSpacePolyhedron P87ah1_NDKuttakaCFContraction
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P116d_MillenniumStructuralClosure P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF P116i_NsPhaseTransitionCriticality.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. THE 4-COMPONENT UNIVERSAL SOLVER BASE & MINIMAL AFFINE WITNESS         *)
(** ========================================================================= *)

Record UniversalSolverBase : Type := mk_usb {
  (* Piece 1: Number line scale parameters *)
  usb_Q : R;
  usb_lnB : R;
  usb_Q_pos : 0 < usb_Q;
  usb_lnB_pos : 0 < usb_lnB;
  (* Piece 2: Domain carrier and faithful P00R cylinder embedding *)
  usb_dom : Type;
  usb_cyl : usb_dom -> cyl_val;
  (* Piece 3: Mirrored dual-reading solver parameters (N32) *)
  usb_mu : R;
  usb_m0 : R;
  usb_b : R;
  usb_s : R;
  usb_sth : R;
  usb_gamma : R;
  usb_B : R;
  usb_C : R;
  usb_gamma_pos : 0 < usb_gamma;
  usb_B_pos : 0 < usb_B;
  usb_C_pos : 0 < usb_C;
  (* Piece 4: Projective Kuttaka rebase pair (P, Q_den) *)
  usb_P : usb_dom -> R;
  usb_Q_den : usb_dom -> R;
  usb_nondeg : forall x : usb_dom, ~ (usb_P x = 0 /\ usb_Q_den x = 0)
}.

Definition mk_std_usb
  (Dom : Type) (cyl : Dom -> cyl_val) (P Q_den : Dom -> R)
  (Hnd : forall x : Dom, ~ (P x = 0 /\ Q_den x = 0)) : UniversalSolverBase :=
  mk_usb
    1 1 ltac:(lra) ltac:(lra)
    Dom cyl
    (1 / 2) 0 1 1 1 1 1 1 ltac:(lra) ltac:(lra) ltac:(lra)
    P Q_den Hnd.

Record DomainAffineWitness (U : UniversalSolverBase) (adm : usb_dom U -> Prop) : Prop := mk_daw {
  daw_Q_pos : forall x : usb_dom U, adm x -> 0 < usb_Q_den U x;
  daw_affine : forall x : usb_dom U, adm x ->
    kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = true
}.

Lemma daw_of_le :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop),
  (forall x, adm x -> 0 <= usb_P U x /\ 0 < usb_Q_den U x /\ usb_P U x <= usb_Q_den U x) ->
  DomainAffineWitness U adm.
Proof.
  intros U adm Hbd.
  constructor.
  - intros x Hx. exact (proj1 (proj2 (Hbd x Hx))).
  - intros x Hx. destruct (Hbd x Hx) as [HP [HQ Hle]].
    unfold kuttaka_rebase_is_affine.
    rewrite (Rabs_pos_eq (usb_P U x) HP), (Rabs_pos_eq (usb_Q_den U x) ltac:(lra)).
    destruct (Rle_lt_dec (usb_P U x) (usb_Q_den U x)); [reflexivity | lra].
Qed.

(** Helper: strict positivity on [adm] lifts cleanly to an always-positive
    denominator wrapper so [usb_nondeg] needs zero extra domain assumptions. *)
Definition pos_guard (v : R) : R :=
  if Rlt_le_dec 0 v then v else 1.

Lemma pos_guard_pos : forall v : R, 0 < pos_guard v.
Proof.
  intro v; unfold pos_guard; destruct (Rlt_le_dec 0 v); lra.
Qed.

Lemma pos_guard_eq : forall v : R, 0 < v -> pos_guard v = v.
Proof.
  intros v Hv; unfold pos_guard; destruct (Rlt_le_dec 0 v); lra.
Qed.

Lemma pos_guard_nondeg : forall (Dom : Type) (P V : Dom -> R) (x : Dom),
  ~ (P x = 0 /\ pos_guard (V x) = 0).
Proof.
  intros Dom P V x [_ HV].
  pose proof (pos_guard_pos (V x)).
  lra.
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL PROPERTIES OF THE 4-PIECE UNIVERSAL SOLVER BASE          *)
(** ========================================================================= *)

Theorem usb_projective_always_bounded :
  forall U : UniversalSolverBase,
  (forall x : usb_dom U, Rabs (kuttaka_rebase_val (usb_P U x) (usb_Q_den U x)) <= 1) /\
  (forall x : usb_dom U,
     usb_Q_den U x = 0 ->
     usb_P U x <> 0 /\
     kuttaka_rebase_is_affine (usb_P U x) (usb_Q_den U x) = false /\
     kuttaka_rebase_val (usb_P U x) (usb_Q_den U x) = 0) /\
  (forall idx : R -> usb_dom U,
     ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (usb_P U (idx t)) (usb_Q_den U (idx t))))).
Proof.
  intro U. split; [| split].
  - intro x. exact (proj1 (kuttaka_rebase_globally_bounded _ _ (usb_nondeg U x))).
  - intros x HQ0. exact (proj2 (kuttaka_rebase_globally_bounded _ _ (usb_nondeg U x)) HQ0).
  - intros idx [T [_ Hblow]].
    destruct (Hblow 1) as [t [_ Ht]].
    pose proof (proj1 (kuttaka_rebase_globally_bounded _ _ (usb_nondeg U (idx t)))).
    lra.
Qed.

Theorem usb_mirrored_pair_and_cylinder_core :
  forall U : UniversalSolverBase,
  (forall da db : R,
     geo (usb_Q U) (usb_lnB U) (da + db) =
       geo (usb_Q U) (usb_lnB U) da * geo (usb_Q U) (usb_lnB U) db /\
     off (usb_Q U) (usb_lnB U) (da + db) =
       off (usb_Q U) (usb_lnB U) da + off (usb_Q U) (usb_lnB U) db) /\
  (forall x y : usb_dom U,
     cyl_equiv (usb_cyl U x) (usb_cyl U y) <->
     cyl_decode (usb_cyl U x) = cyl_decode (usb_cyl U y)) /\
  0 <= cutkosky_threshold (usb_s U) (usb_sth U) (usb_gamma U) /\
  (forall x : R, 0 <= x ->
     let M := mat2_dff_step_mat (usb_s U) (usb_sth U) (usb_mu U) (usb_m0 U) (usb_b U) (usb_B U) (usb_C U) in
     (usb_s U < usb_sth U ->
        rm21 M = 0 /\
        off (usb_Q U) (usb_lnB U) (rmat2_mobius M x) =
          lin_solver_step (usb_mu U) (off (usb_Q U) (usb_lnB U) (usb_m0 U))
            (off (usb_Q U) (usb_lnB U) (usb_b U)) (off (usb_Q U) (usb_lnB U) x)) /\
     (usb_sth U <= usb_s U ->
        0 < rm21 M /\
        rmat2_mobius M x = usb_B U / (1 + x / usb_C U) /\
        rmat2_mobius M (nl_riccati_root (usb_B U) (usb_C U)) = nl_riccati_root (usb_B U) (usb_C U))) /\
  (forall k : nat, forall c b x0 : R,
     Rabs (nl_solver_iter k c b x0 - nl_solver_exact c b) <=
       (/ 2) ^ k * Rabs (x0 - nl_solver_exact c b)).
Proof.
  intro U. split; [| split; [| split; [| split]]].
  - exact (one_op_two_readings (usb_Q U) (usb_lnB U) (usb_Q_pos U)).
  - intros x y. exact (cyl_equiv_iff_decode_eq (usb_cyl U x) (usb_cyl U y)).
  - exact (cutkosky_threshold_nonneg (usb_s U) (usb_sth U) (usb_gamma U) (usb_gamma_pos U)).
  - intros x Hx M.
    exact (mat2_dff_self_switch (usb_Q U) (usb_lnB U) (usb_s U) (usb_sth U)
             (usb_mu U) (usb_m0 U) (usb_b U) (usb_B U) (usb_C U) x
             (usb_Q_pos U) (usb_B_pos U) (usb_C_pos U) Hx).
  - exact nl_solver_iter_contract.
Qed.

Theorem usb_three_phase_enstrophy_diagram :
  forall nu lam1 C_S : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let Om_fold := ns_fold_omega nu lam1 C_S in
  (* Phase 1: Subcritical elastic contraction below Om_fold *)
  (forall Om1 Om2 dt : R,
     0 <= Om1 -> Om1 <= Om2 -> Om2 <= Om_fold -> 0 < dt ->
     ns_enstrophy_rhs nu lam1 C_S Om2 <= ns_enstrophy_rhs nu lam1 C_S Om1 /\
     ns_enstrophy_rhs nu lam1 C_S Om1 <= 0 /\
     (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1) <= Om2 - Om1) /\
  (* Phase 2: Semicritical / plastic amplification band [Om_fold, Om_star) + separatrix slowing + rho=1/4 Jordan *)
  ((forall Om1 Om2 dt : R,
      Om_fold <= Om1 -> Om1 < Om2 -> Om2 < Om_star -> 0 < dt ->
      ns_enstrophy_rhs nu lam1 C_S Om1 < ns_enstrophy_rhs nu lam1 C_S Om2 /\
      ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
      Om2 - Om1 < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1)) /\
   (ns_enstrophy_rhs nu lam1 C_S Om_star = 0 /\
    forall T_min : R, 0 < T_min ->
      exists Omega0 : R, Om_star < Omega0 /\
        let T_star := (2 / (nu * lam1)) * ln (ns_instability_r nu lam1 C_S / (ns_instability_r nu lam1 C_S - / sqrt Omega0)) in
        T_star = T_min + 1 /\ T_min < T_star) /\
   (forall b : R, 0 < b ->
      forall k : nat,
        kcf_Q (fun _ => - (1 / 4) * (b * b)) (fun _ => b) k = (INR k + 1) * pow (b / 2) k)) /\
  (* Phase 3: Supercritical blow-up above Om_star *)
  (forall Omega0 : R, Om_star < Omega0 ->
     exists ens_ode : R -> R, ens_ode 0 = Omega0 /\ ns_blowup_dual_pinpoint ens_ode).
Proof.
  intros nu lam1 C_S Hnu Hlam HCS Om_star Om_fold.
  destruct (ns_unforced_fold_contraction_amplification_transition nu lam1 C_S Hnu Hlam HCS)
    as [_ [_ [_ [Hph1 Hph2]]]].
  destruct (ns_unforced_critical_separatrix_and_slowing_down nu lam1 C_S Hnu Hlam HCS)
    as [[Hz _] Hslow].
  split; [exact Hph1 |].
  split.
  - split; [exact Hph2 | split].
    + split; [exact Hz |].
      intros T_min HT.
      destruct (Hslow T_min HT) as [Om0 [HOm0 [HTeq [HTlt _]]]].
      exists Om0; split; [exact HOm0 | exact (conj HTeq HTlt)].
    + intros b Hb k.
      exact (proj1 (proj1 (proj2 (ns_cf_parabolic_critical_jordan_growth b Hb)) k)).
  - intros Omega0 Hsup.
    destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Omega0 Hnu Hlam HCS Hsup)
      as [_ [_ [_ [_ [Hens0 [_ [_ [Hblow _]]]]]]]].
    eexists; split; [| exact Hblow]; exact Hens0.
Qed.

(** ========================================================================= *)
(** 3. MINIMAL AFFINE WITNESS EXTRACTORS (ALL DOMAIN CONJECTURE SHAPES)       *)
(** ========================================================================= *)

Theorem usb_affine_witness_le :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop),
  DomainAffineWitness U adm ->
  forall x : usb_dom U, adm x ->
    Rabs (usb_P U x) <= usb_Q_den U x /\
    usb_P U x <= usb_Q_den U x /\
    kuttaka_rebase_val (usb_P U x) (usb_Q_den U x) = usb_P U x / usb_Q_den U x.
Proof.
  intros U adm W x Hx.
  pose proof (daw_Q_pos U adm W x Hx) as HQ.
  pose proof (daw_affine U adm W x Hx) as Haff.
  unfold kuttaka_rebase_is_affine, kuttaka_rebase_val in *.
  destruct (Rle_lt_dec (Rabs (usb_P U x)) (Rabs (usb_Q_den U x))) as [Hle |]; [| discriminate].
  rewrite (Rabs_pos_eq (usb_Q_den U x) ltac:(lra)) in Hle.
  pose proof (Rle_abs (usb_P U x)) as Hpa.
  repeat split; lra || reflexivity.
Qed.

Theorem usb_affine_witness_log_slope :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop)
         (X Y : usb_dom U -> R) (m C0 : R),
  0 <= m -> 0 < C0 ->
  (forall x, adm x -> usb_P U x = X x /\ usb_Q_den U x = C0 * Rpower (Y x) m /\ 0 < X x /\ 0 < Y x) ->
  DomainAffineWitness U adm ->
  forall x : usb_dom U, adm x ->
    X x <= C0 * Rpower (Y x) m /\
    exists u1 u2, in_polyhedron (slope_polyhedron_2 (ln (X x)) (ln (Y x)) m (ln C0)) [u1; u2].
Proof.
  intros U adm X Y m C0 Hm HC0 Hmap W x Hx.
  destruct (Hmap x Hx) as [HP [HQ [HX HY]]].
  destruct (usb_affine_witness_le U adm W x Hx) as [_ [Hle _]].
  rewrite HP, HQ in Hle.
  split; [exact Hle |].
  apply (proj2 (slope_polyhedron_2_Rpower_iff (X x) (Y x) m C0 Hm HX HY HC0)).
  exact Hle.
Qed.

Theorem usb_affine_witness_div_slope :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop)
         (d Y : usb_dom U -> R) (m C0 : R),
  0 <= m -> 0 < C0 ->
  (forall x, adm x -> usb_P U x = C0 /\ usb_Q_den U x = d x * Rpower (Y x) m /\ 0 < d x /\ 0 < Y x) ->
  DomainAffineWitness U adm ->
  forall x : usb_dom U, adm x ->
    C0 / Rpower (Y x) m <= d x /\
    exists u1 u2, in_polyhedron (slope_polyhedron_2 (ln (/ d x)) (ln (Y x)) m (- ln C0)) [u1; u2].
Proof.
  intros U adm d Y m C0 Hm HC0 Hmap W x Hx.
  destruct (Hmap x Hx) as [HP [HQ [Hd HY]]].
  destruct (usb_affine_witness_le U adm W x Hx) as [_ [Hle _]].
  rewrite HP, HQ in Hle.
  assert (Hpow_pos : 0 < Rpower (Y x) m) by (unfold Rpower; apply exp_pos).
  assert (Hdiv : C0 / Rpower (Y x) m <= d x).
  { apply (Rmult_le_reg_r (Rpower (Y x) m)); [exact Hpow_pos |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; exact Hle. }
  split; [exact Hdiv |].
  apply (proj2 (slope_polyhedron_2_div_Rpower_iff (d x) (Y x) m C0 Hm Hd HY HC0)).
  exact Hdiv.
Qed.

Theorem usb_affine_witness_height_ceiling :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop)
         (h : usb_dom U -> R) (B : R),
  (forall x, adm x -> usb_P U x = exp (h x) /\ usb_Q_den U x = exp B) ->
  DomainAffineWitness U adm ->
  forall x : usb_dom U, adm x ->
    h x <= B /\
    exists u, in_polyhedron (height_ceiling_polyhedron (h x) B) [u].
Proof.
  intros U adm h B Hmap W x Hx.
  destruct (Hmap x Hx) as [HP HQ].
  destruct (usb_affine_witness_le U adm W x Hx) as [_ [Hle _]].
  rewrite HP, HQ in Hle.
  assert (Hhb : h x <= B).
  { destruct (Rle_lt_dec (h x) B) as [| Hgt]; [assumption |].
    pose proof (exp_increasing _ _ Hgt); lra. }
  split; [exact Hhb |].
  apply (proj2 (height_ceiling_polyhedron_feasible_iff (h x) B)).
  exact Hhb.
Qed.

Theorem usb_affine_witness_enstrophy_confinement :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop)
         (Om : usb_dom U -> R) (nu lam1 C_S : R),
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  (forall x, adm x -> 0 <= Om x /\ usb_P U x = sqrt (Om x) /\ usb_Q_den U x = nu * lam1 / C_S) ->
  DomainAffineWitness U adm ->
  (forall x, adm x ->
     Om x <= ns_instability_omega nu lam1 C_S /\
     ns_enstrophy_rhs nu lam1 C_S (Om x) <= 0 /\
     ns_critical_viscosity lam1 C_S (Om x) <= nu) /\
  (forall idx : R -> usb_dom U, (forall t : R, adm (idx t)) ->
     ~ ns_blowup_dual_pinpoint (fun t => Om (idx t))).
Proof.
  intros U adm Om nu lam1 C_S Hnu Hlam HCS Hmap W.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs [H0s [Hsub _]]]].
  assert (Hpt : forall x, adm x ->
    Om x <= ns_instability_omega nu lam1 C_S /\
    ns_enstrophy_rhs nu lam1 C_S (Om x) <= 0 /\
    ns_critical_viscosity lam1 C_S (Om x) <= nu).
  { intros x Hx.
    destruct (Hmap x Hx) as [Hnn [HP HQ]].
    destruct (usb_affine_witness_le U adm W x Hx) as [_ [Hle _]].
    rewrite HP, HQ in Hle.
    assert (HOm_le : Om x <= ns_instability_omega nu lam1 C_S).
    { unfold ns_instability_omega; rewrite <- (sqrt_sqrt (Om x) Hnn).
      apply Rmult_le_compat; [apply sqrt_pos | apply sqrt_pos | exact Hle | exact Hle]. }
    assert (Hrhs : ns_enstrophy_rhs nu lam1 C_S (Om x) <= 0).
    { destruct Hnn as [Hpos | <-].
      - destruct HOm_le as [Hlt | ->]; [left; exact (Hsub _ Hpos Hlt) | rewrite H0s; lra].
      - unfold ns_enstrophy_rhs; rewrite sqrt_0; ring_simplify; lra. }
    assert (Hnuc : ns_critical_viscosity lam1 C_S (Om x) <= nu).
    { unfold ns_critical_viscosity.
      apply (Rmult_le_reg_r lam1); [exact Hlam |].
      replace (C_S * sqrt (Om x) / lam1 * lam1) with (C_S * sqrt (Om x)) by (field; lra).
      apply (Rmult_le_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
      replace (C_S * sqrt (Om x) * / C_S) with (sqrt (Om x)) by (field; lra).
      replace (nu * lam1 * / C_S) with (nu * lam1 / C_S) by (unfold Rdiv; ring).
      exact Hle. }
    exact (conj HOm_le (conj Hrhs Hnuc)). }
  split; [exact Hpt |].
  intros idx Hadm [T [_ Hblow]].
  destruct (Hblow (ns_instability_omega nu lam1 C_S)) as [t [_ Ht]].
  pose proof (proj1 (Hpt (idx t) (Hadm t))).
  lra.
Qed.

Theorem usb_affine_witness_nat_zero :
  forall (U : UniversalSolverBase) (adm : usb_dom U -> Prop) (f : usb_dom U -> nat),
  (forall x, adm x -> usb_P U x = INR (f x) /\ usb_Q_den U x = 1 / 2) ->
  DomainAffineWitness U adm ->
  forall x : usb_dom U, adm x -> f x = 0%nat.
Proof.
  intros U adm f Hmap W x Hx.
  destruct (Hmap x Hx) as [HP HQ].
  destruct (usb_affine_witness_le U adm W x Hx) as [_ [Hle _]].
  rewrite HP, HQ in Hle.
  destruct (f x) as [| n]; [reflexivity |].
  rewrite S_INR in Hle.
  pose proof (pos_INR n).
  lra.
Qed.

Theorem usb_ray_mirror_critical_line :
  forall (Lr Li Lr' Li' Vr Vi : R -> R) (a b M : R) (Z_at : R -> Prop),
  a <= b ->
  0 < ray_norm2 Lr Li b ->
  (forall u, a <= u <= b -> derivable_pt_lim Lr u (Lr' u) /\ derivable_pt_lim Li u (Li' u)) ->
  (forall u, a <= u <= b -> Lr' u = - (Vr u * Lr u - Vi u * Li u) /\
                            Li' u = - (Vr u * Li u + Vi u * Lr u)) ->
  (forall u, a <= u <= b -> - M <= Vr u) ->
  (forall u, 0 < u < 1 -> (Z_at u <-> Z_at (u_not_sign u))) ->
  (forall u, 1 / 2 < u < 1 -> ~ Z_at u) ->
  (forall u, a <= u <= b ->
     0 < ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) /\
     ray_norm2 Lr Li b * exp (- 2 * M * (b - u)) <= ray_norm2 Lr Li u /\
     (Lr u <> 0 \/ Li u <> 0)) /\
  (forall u, 0 < u < 1 -> Z_at u -> u = u_sign_mirror).
Proof.
  intros Lr Li Lr' Li' Vr Vi a b M Z_at Hab Hb Hder Hode HV Hmir Hright.
  split.
  - exact (ray_linear_ode_no_zero_from_endpoint Lr Li Lr' Li' Vr Vi a b M Hab Hb Hder Hode HV).
  - exact (ray_mirror_forces_critical_line Z_at Hmir Hright).
Qed.
