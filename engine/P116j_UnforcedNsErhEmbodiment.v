(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116j_UnforcedNsErhEmbodiment.v — The Unforced NS Phase Diagram Embodies ERH
 *  1. Unforced subcritical prime confinement <-> no finite-time blow-up <-> nu_crit < nu.
 *  2. Forward ERH/GRH/Dedekind/HP closure from unforced prime trapping + Converse:
 *     ~ critical_line_eta crosses Om_fold, Om_star, and nu_crit for every (nu, lam1, C_S),
 *     launching unforced reciprocal ODE blow-up and refuting every Leray telescope.
 *  3. Rest-invariance contrast with forced blow-up + semicritical Littlewood band +
 *     parabolic rho = 1/4 CF & Hermitian Kuttaka Re(s) = 1/2 lock.
 *  4. CNN-guided refactor onto [N25_LogDerivRayLine]: 1D reciprocal ODE Gronwall
 *     no-blow-up barrier, [reciprocal_ns_no_blowup_iff_ray_bound] compact-interval
 *     compactness <-> Gronwall equivalence, [compact_cutoff_transition_dichotomy]
 *     finite-cutoff uniformity transition, [eta_ray_ode_forces_riemann_hypothesis]
 *     bridge, and [ray_mirror_forces_critical_line] + [von_mangoldt_abel_ray_unconditional].
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute, zero Classical. (Rocq 9.1.1) *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Rseries Ranalysis1 Rtopology Lra.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N15_VonMangoldtLine
                        N25_LogDerivRayLine N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87ad1_GraySpectralPinpoint P87ah2_LargeData3DLerayContraction P87o_QuadraticDirichletCylinder
                        P108a_RiemannStripEta P108e2_GrhLayerClosures P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108j_OpenAiAnalyticPort
                        P108n_HilbertPolyaCircleClosure P108s_FiniteConductorIdealChar
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality P118b_ErhDiscretizationDependence.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNFORCED PRIME ENSTROPHY OBSERVABLE & CONFINEMENT EQUIVALENCES         *)
(** ========================================================================= *)

Definition prime_unforced_omega (q : Z) (c_q eps : R) (X : nat) : R :=
  prime_erh_gain_eps q c_q eps X * prime_erh_gain_eps q c_q eps X.

Lemma prime_erh_gain_eps_nonneg : forall (q : Z) (c_q eps : R) (X : nat),
  0 <= prime_erh_gain_eps q c_q eps X.
Proof.
  intros q c_q eps X; unfold prime_erh_gain_eps.
  apply Rmult_le_pos; [apply Rabs_pos | left; apply exp_pos].
Qed.

Lemma prime_unforced_omega_nonneg : forall (q : Z) (c_q eps : R) (X : nat),
  0 <= prime_unforced_omega q c_q eps X.
Proof.
  intros q c_q eps X; unfold prime_unforced_omega.
  pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hg; nra.
Qed.

Lemma prime_unforced_sqrt : forall (q : Z) (c_q eps : R) (X : nat),
  sqrt (prime_unforced_omega q c_q eps X) = prime_erh_gain_eps q c_q eps X.
Proof.
  intros q c_q eps X; unfold prime_unforced_omega.
  apply sqrt_square; exact (prime_erh_gain_eps_nonneg q c_q eps X).
Qed.

Theorem unforced_subcritical_prime_confinement_iff_no_blowup :
  forall (q : Z) (c_q eps : R),
    (~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps) <->
     exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
       forall X : nat, (1 <= X)%nat ->
         prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) /\
    ((exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
       forall X : nat, (1 <= X)%nat ->
         prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) <->
     exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
       forall X : nat, (1 <= X)%nat ->
         ns_enstrophy_rhs nu lam1 C_S (prime_unforced_omega q c_q eps X) <= 0) /\
    ((exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
       forall X : nat, (1 <= X)%nat ->
         prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) <->
     exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
       forall X : nat, (1 <= X)%nat ->
         ns_critical_viscosity lam1 C_S (prime_unforced_omega q c_q eps X) <= nu).
Proof.
  intros q c_q eps; split; [| split].
  - split.
    + intro Hnb.
      destruct (prime_gain_eps_bounded_of_not_ns_blowup q c_q eps Hnb) as [B [HB0 HBle]].
      exists (B + 1), 1, 1; repeat split; try lra.
      intros X HX; unfold prime_unforced_omega, ns_instability_omega.
      pose proof (HBle X HX) as Hle; pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hnn.
      replace ((B + 1) * 1 / 1) with (B + 1) by field; apply Rmult_le_compat; lra.
    + intros [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]] Hblow.
      destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
      destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow (nu * lam1 / C_S))
        as [X [HX Hgt]].
      pose proof (Hbd X HX) as Hle.
      assert (Hsq_le : sqrt (prime_unforced_omega q c_q eps X) <= sqrt (ns_instability_omega nu lam1 C_S))
        by (apply sqrt_le_1_alt; exact Hle).
      rewrite prime_unforced_sqrt, Hsqs in Hsq_le; lra.
  - split; intros [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]]; exists nu, lam1, C_S; repeat split; try assumption; intros X HX.
    + pose proof (Hbd X HX) as Hle; pose proof (prime_unforced_omega_nonneg q c_q eps X) as Hnn.
      destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [_ [H0 [Hsub _]]]].
      destruct Hnn as [Hpos | Heq0];
        [destruct Hle as [Hlt | Heq]; [left; exact (Hsub _ Hpos Hlt) | rewrite Heq, H0; lra]
        | rewrite <- Heq0; unfold ns_enstrophy_rhs; rewrite sqrt_0; ring_simplify; lra].
    + pose proof (Hbd X HX) as Hle.
      destruct (Rle_lt_dec (prime_unforced_omega q c_q eps X) (ns_instability_omega nu lam1 C_S)) as [| Hgt]; [assumption |].
      destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [_ [_ [_ Hsup]]]].
      pose proof (Hsup _ Hgt); lra.
  - split; intros [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]]; exists nu, lam1, C_S; repeat split; try assumption; intros X HX.
    + pose proof (Hbd X HX) as Hle; destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
      assert (Hsq_le : sqrt (prime_unforced_omega q c_q eps X) <= nu * lam1 / C_S)
        by (rewrite <- Hsqs; apply sqrt_le_1_alt; exact Hle).
      rewrite prime_unforced_sqrt in Hsq_le.
      unfold ns_critical_viscosity; rewrite prime_unforced_sqrt.
      apply (Rmult_le_reg_r lam1); [exact Hlam |].
      replace (C_S * prime_erh_gain_eps q c_q eps X / lam1 * lam1) with (C_S * prime_erh_gain_eps q c_q eps X) by (field; lra).
      apply (Rmult_le_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
      replace (C_S * prime_erh_gain_eps q c_q eps X * / C_S) with (prime_erh_gain_eps q c_q eps X) by (field; lra).
      replace (nu * lam1 * / C_S) with (nu * lam1 / C_S) by (unfold Rdiv; ring); exact Hsq_le.
    + pose proof (Hbd X HX) as Hle; unfold ns_critical_viscosity in Hle; rewrite prime_unforced_sqrt in Hle.
      assert (Hsq_le : prime_erh_gain_eps q c_q eps X <= nu * lam1 / C_S).
      { apply (Rmult_le_reg_r C_S); [exact HCS |].
        replace (nu * lam1 / C_S * C_S) with (nu * lam1) by (field; lra).
        replace (prime_erh_gain_eps q c_q eps X * C_S) with (C_S * prime_erh_gain_eps q c_q eps X / lam1 * lam1) by (field; lra); nra. }
      pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hnn.
      unfold prime_unforced_omega, ns_instability_omega; apply Rmult_le_compat; exact Hnn || exact Hsq_le.
Qed.

Lemma finite_cutoff_max_gain :
  forall (q : Z) (c_q eps : R) (X_max : nat),
    exists B : R, 0 <= B /\
      forall X : nat, (1 <= X <= X_max)%nat ->
        prime_erh_gain_eps q c_q eps X <= B.
Proof.
  intros q c_q eps X_max; induction X_max as [| n [B [HB Hle]]].
  - exists 0; split; [lra | intros X HX; lia].
  - exists (Rmax B (prime_erh_gain_eps q c_q eps (S n))); split.
    + eapply Rle_trans; [exact HB | apply Rmax_l].
    + intros X [H1 HleSn].
      destruct (Nat.eq_dec X (S n)) as [-> | Hneq].
      * apply Rmax_r.
      * eapply Rle_trans; [apply Hle; lia | apply Rmax_l].
Qed.

Theorem finite_cutoff_unforced_confinement_unconditional :
  forall (q : Z) (c_q eps : R) (X_max : nat),
    exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
      forall X : nat, (1 <= X <= X_max)%nat ->
        prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S /\
        ns_enstrophy_rhs nu lam1 C_S (prime_unforced_omega q c_q eps X) <= 0 /\
        ns_critical_viscosity lam1 C_S (prime_unforced_omega q c_q eps X) <= nu.
Proof.
  intros q c_q eps X_max.
  destruct (finite_cutoff_max_gain q c_q eps X_max) as [B [HB Hle]].
  exists (B + 1), 1, 1.
  split; [lra | split; [lra | split; [lra |]]].
  intros X HX.
  pose proof (Hle X HX) as Hg.
  pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hgnn.
  pose proof (prime_unforced_omega_nonneg q c_q eps X) as Honn.
  assert (HOm_le : prime_unforced_omega q c_q eps X <= ns_instability_omega (B + 1) 1 1).
  { unfold prime_unforced_omega, ns_instability_omega.
    replace ((B + 1) * 1 / 1) with (B + 1) by field.
    apply Rmult_le_compat; lra. }
  split; [exact HOm_le | split].
  - destruct (ns_unforced_instability_trichotomy (B + 1) 1 1 ltac:(lra) ltac:(lra) ltac:(lra))
      as [_ [_ [H0 [Hsub _]]]].
    destruct Honn as [Hpos | Heq0].
    + destruct HOm_le as [Hlt | Heq];
        [left; exact (Hsub _ Hpos Hlt) | rewrite Heq, H0; lra].
    + rewrite <- Heq0; unfold ns_enstrophy_rhs; rewrite sqrt_0; ring_simplify; lra.
  - unfold ns_critical_viscosity; rewrite prime_unforced_sqrt; lra.
Qed.

Theorem compact_cutoff_transition_dichotomy :
  forall (q : Z) (c_q eps : R),
    (forall X_max : nat,
       exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
         forall X : nat, (1 <= X <= X_max)%nat ->
           prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) /\
    ((exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
        forall X_max X : nat, (1 <= X <= X_max)%nat ->
          prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) <->
     (~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps))).
Proof.
  intros q c_q eps; split.
  - intro X_max.
    destruct (finite_cutoff_unforced_confinement_unconditional q c_q eps X_max)
      as [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]].
    exists nu, lam1, C_S.
    split; [exact Hnu | split; [exact Hlam | split; [exact HCS |]]].
    intros X HX; exact (proj1 (Hbd X HX)).
  - split.
    + intros [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]].
      apply (proj2 (proj1 (unforced_subcritical_prime_confinement_iff_no_blowup q c_q eps))).
      exists nu, lam1, C_S.
      split; [exact Hnu | split; [exact Hlam | split; [exact HCS |]]].
      intros X HX; exact (Hbd X X (conj HX (Nat.le_refl X))).
    + intro Hnb.
      destruct (proj1 (proj1 (unforced_subcritical_prime_confinement_iff_no_blowup q c_q eps)) Hnb)
        as [nu [lam1 [C_S [Hnu [Hlam [HCS Hbd]]]]]].
      exists nu, lam1, C_S.
      split; [exact Hnu | split; [exact Hlam | split; [exact HCS |]]].
      intros X_max X [HX _]; exact (Hbd X HX).
Qed.

(** ========================================================================= *)
(** 2. UNFORCED PHASE TRANSITION EMBODIES ERH (FORWARD CLOSURE & CONVERSE)    *)
(** ========================================================================= *)

Theorem unforced_ns_erh_equivalence_and_converse :
  (* Forward: unforced subcritical confinement on all primitive moduli closes full ERH *)
  ((forall (W_op : Z) (gs : list Z) (alpha : R),
      (1 <= W_op)%Z -> gs <> [] ->
      (forall q : Z, (1 < q)%Z -> exists c_q : R, forall eps : R, 0 < eps ->
         exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
           forall X : nat, (1 <= X)%nat ->
             prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) ->
      critical_line_eta /\
      riemann_hypothesis /\
      (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
         (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
            forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
         (forall s L, in_critical_strip s ->
            c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
      (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
      (forall (p : Z), Z.prime p -> (2 < p)%Z ->
         forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
      (forall (p0 : Z) (ps : list Z),
         Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
         forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2)) /\
   (* Primitive unforced confinement also closes the 4-way Hilbert-Polya circle *)
   (forall (q : Z) (phi : Z -> R) (c_q : R) (W_op : Z) (gs : list Z) (alpha : R),
      (1 < q)%Z -> is_primitive_phase_char q phi -> (1 <= W_op)%Z -> gs <> [] ->
      (forall eps : R, 0 < eps ->
         exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
           forall X : nat, (1 <= X)%nat ->
             prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S) ->
      forall s : C, in_critical_strip s -> eta_zero s ->
        u_closed_to_S1 (fst s) = (-1, 0) /\
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
        exists (V_op : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
          (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
          snd lam = 0 /\ s = (u_sign_mirror, fst lam))) /\
  (* Converse: ~ critical_line_eta forces primes past Om_fold, Om_star & nu_crit for every (nu,lam1,C_S) *)
  (forall (q : Z) (phi : Z -> R) (c_q : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> (~ critical_line_eta) ->
     exists eps : R, 0 < eps /\
       forall (nu lam1 C_S : R), 0 < nu -> 0 < lam1 -> 0 < C_S ->
         exists X : nat, (1 <= X)%nat /\
           let Omega0 := prime_unforced_omega q c_q eps X in
           ns_fold_omega nu lam1 C_S < Omega0 /\
           ns_instability_omega nu lam1 C_S < Omega0 /\
           0 < ns_enstrophy_rhs nu lam1 C_S Omega0 /\
           nu < ns_critical_viscosity lam1 C_S Omega0 /\
           exists ens_ode : R -> R,
             ens_ode 0 = Omega0 /\
             ns_blowup_dual_pinpoint ens_ode /\
             (forall nu' E_0 E D, ~ ns_regularity_pinpoint nu' E_0 E D ens_ode)).
Proof.
  split; [split |].
  - intros W_op gs alpha HW Hgs Htrap.
    apply (prime_blowup_filter_all_primitive_closes_full_erh W_op gs alpha HW Hgs).
    intros q Hq; destruct (Htrap q Hq) as [c_q Hbd]; exists c_q; intros eps Heps.
    exact (proj2 (proj1 (unforced_subcritical_prime_confinement_iff_no_blowup q c_q eps)) (Hbd eps Heps)).
  - intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Htrap s Hs Heta.
    assert (Hnb : forall eps : R, 0 < eps -> ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps))
      by (intros eps Heps; exact (proj2 (proj1 (unforced_subcritical_prime_confinement_iff_no_blowup q c_q eps)) (Htrap eps Heps))).
    destruct (prime_eps_blowup_filter_closes_rh_and_grh q phi c_q W_op gs alpha Hq Hprim HW Hgs Hnb)
      as [_ [_ [_ [_ [_ [_ [_ [_ [_ Hhp]]]]]]]]]; exact (Hhp s Hs Heta).
  - intros q phi c_q Hq Hprim Hncl.
    destruct (not_rh_forces_eps_prime_blowup_dual q phi c_q Hq Hprim Hncl) as [_ [eps [Heps [Hblow _]]]].
    exists eps; split; [exact Heps | intros nu lam1 C_S Hnu Hlam HCS].
    destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs [_ [_ Hsup]]]].
    destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow (nu * lam1 / C_S)) as [X [HX Hgt]].
    exists X; split; [exact HX |]; set (Omega0 := prime_unforced_omega q c_q eps X).
    assert (Hpos_r : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
    assert (HOm0_gt : ns_instability_omega nu lam1 C_S < Omega0)
      by (unfold Omega0, prime_unforced_omega, ns_instability_omega; nra).
    assert (HFold_lt : ns_fold_omega nu lam1 C_S < Omega0) by (unfold ns_fold_omega; lra).
    assert (Hrhs_pos : 0 < ns_enstrophy_rhs nu lam1 C_S Omega0) by exact (Hsup Omega0 HOm0_gt).
    assert (Hnu_lt : nu < ns_critical_viscosity lam1 C_S Omega0).
    { unfold ns_critical_viscosity, Omega0; rewrite prime_unforced_sqrt.
      apply (Rmult_lt_reg_r lam1); [exact Hlam |].
      replace (C_S * prime_erh_gain_eps q c_q eps X / lam1 * lam1) with (C_S * prime_erh_gain_eps q c_q eps X) by (field; lra).
      apply (Rmult_lt_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
      replace (nu * lam1 * / C_S) with (nu * lam1 / C_S) by (unfold Rdiv; ring).
      replace (C_S * prime_erh_gain_eps q c_q eps X * / C_S) with (prime_erh_gain_eps q c_q eps X) by (field; lra); exact Hgt. }
    destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Omega0 Hnu Hlam HCS HOm0_gt)
      as [_ [_ [_ [_ [Hens0 [_ [_ [Hbl Hnoreg]]]]]]]].
    repeat split; try assumption; eexists; split; [| split; [exact Hbl | exact Hnoreg]]; exact Hens0.
Qed.

(** ========================================================================= *)
(** 3. UNIFIED UNFORCED EMBODIMENT BUNDLE: REST TRAP, BAND, SEPARATRIX & CF   *)
(** ========================================================================= *)

Theorem unforced_semicritical_and_parabolic_embodiment_bundle :
  (* 1. Rest invariance (F = 0 traps Omega 0 = 0 at 0 <= Om_fold, vs F > F_crit blow-up) *)
  (forall (Omega : nat -> R) (nu lam1 C_S dt : R) (step_idx : R -> nat),
     0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt -> dt * nu * lam1 <= 1 ->
     Omega 0%nat = 0 ->
     (forall n : nat, 0 <= Omega n /\ Omega (S n) <= Omega n + dt * ns_enstrophy_rhs nu lam1 C_S (Omega n)) ->
     (forall n : nat, Omega n <= ns_fold_omega nu lam1 C_S) /\
     ~ ns_blowup_dual_pinpoint (fun t => Omega (step_idx t))) /\
  (* 2. Semicritical band (Om_fold <= Om1 < Om2 < Om_star): ERH decay rhs < 0 WITH gap amplification *)
  (forall nu lam1 C_S Om1 Om2 dt : R,
     0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
     ns_fold_omega nu lam1 C_S <= Om1 -> Om1 < Om2 -> Om2 < ns_instability_omega nu lam1 C_S ->
     ns_enstrophy_rhs nu lam1 C_S Om1 < ns_enstrophy_rhs nu lam1 C_S Om2 /\
     ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
     Om2 - Om1 < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1)) /\
  (* 3. Critical separatrix Om_star (slowing down T_star -> +infty) & CF rho = 1/4 parabolic Jordan state *)
  ((forall nu lam1 C_S T_min : R,
      0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < T_min ->
      ns_enstrophy_rhs nu lam1 C_S (ns_instability_omega nu lam1 C_S) = 0 /\
      exists Omega0 : R, ns_instability_omega nu lam1 C_S < Omega0 /\
        let T_star := (2 / (nu * lam1)) * ln (ns_instability_r nu lam1 C_S / (ns_instability_r nu lam1 C_S - / sqrt Omega0)) in
        T_star = T_min + 1 /\ T_min < T_star) /\
   (forall b : R, 0 < b ->
      ns_cf_discriminant (1 / 4) = 0 /\
      (forall k : nat,
         kcf_Q (fun _ => - (1 / 4) * (b * b)) (fun _ => b) k = (INR k + 1) * pow (b / 2) k /\
         Rabs (kcf_P (fun _ => - (1 / 4) * (b * b)) (fun _ => b) (S k) /
               kcf_Q (fun _ => - (1 / 4) * (b * b)) (fun _ => b) (S k) - (- (b / 2))) =
         (b / 2) / (INR k + 2))) /\
   (* 4. Hermitian Gray-mirror Kuttaka spectral discretization locks eigenvalues to Re(s) = 1/2 *)
   (forall (W_op : Z) (gs : list Z) (alpha : R) (V : Z -> R) (f : Z -> C) (lam : C),
      (1 <= W_op)%Z -> gs <> [] ->
      (forall g : Z, cf_kuttaka_op W_op alpha V f g = c_mul lam (f g)) ->
      0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) ->
      fst (u_sign_mirror, fst lam) = 1 / 2 /\ snd lam = 0)).
Proof.
  split; [| split; [| split; [| split]]].
  - intros Omega nu lam1 C_S dt step_idx Hnu Hlam HCS Hdt Hcfl H0 Hstep.
    destruct (ns_forced_three_phase_transition nu lam1 C_S 0 Hnu Hlam HCS) as [Hbar _].
    destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms _].
    assert (HFc_pos : 0 < ns_critical_forcing nu lam1 C_S)
      by (unfold ns_critical_forcing; apply Rmult_lt_0_compat; [nra | exact HOms]).
    assert (HFold_nn : 0 <= ns_fold_omega nu lam1 C_S) by (unfold ns_fold_omega; lra).
    assert (Hstep0 : forall n : nat, 0 <= Omega n /\ Omega (S n) <= Omega n + dt * ns_forced_enstrophy_rhs nu lam1 C_S 0 (Omega n)).
    { intro n; destruct (Hstep n) as [Hnn Hle]; split; [exact Hnn | unfold ns_forced_enstrophy_rhs; lra]. }
    exact (proj2 (proj2 (Hbar (Rle_refl 0) HFc_pos)) Omega dt step_idx Hdt Hcfl ltac:(lra) ltac:(lra) Hstep0).
  - intros nu lam1 C_S Om1 Om2 dt Hnu Hlam HCS Hdt Hf1 H12 H2s.
    destruct (ns_unforced_fold_contraction_amplification_transition nu lam1 C_S Hnu Hlam HCS) as [_ [_ [_ [_ Hamp]]]].
    exact (Hamp Om1 Om2 dt Hf1 H12 H2s Hdt).
  - intros nu lam1 C_S T_min Hnu Hlam HCS HT.
    destruct (ns_unforced_critical_separatrix_and_slowing_down nu lam1 C_S Hnu Hlam HCS) as [[Hz _] Hslow].
    destruct (Hslow T_min HT) as [Omega0 [HOm0 [HTeq [HTlt _]]]].
    split; [exact Hz | exists Omega0; split; [exact HOm0 | exact (conj HTeq HTlt)]].
  - intros b Hb; destruct (ns_cf_parabolic_critical_jordan_growth b Hb) as [Hd [HQ [HP _]]].
    split; [exact Hd | intro k; split; [exact (proj1 (HQ k)) | exact (proj2 (HP k))]].
  - intros W_op gs alpha V f lam HW Hgs Heig Hnorm.
    destruct (hermitian_gray_kuttaka_discretization_locks_critical_line W_op gs alpha V f lam HW Hgs Heig Hnorm)
      as [_ [Him [Hre _]]]; exact (conj Hre Him).
Qed.

(** ========================================================================= *)
(** 4. REFACTOR ONTO N25_LogDerivRayLine: GRONWALL RAY ODE & MIRROR COLLAPSE  *)
(** ========================================================================= *)

Theorem n25_ray_ode_reciprocal_ns_no_blowup :
  forall (r r' Vr : R -> R) (T M : R),
    0 <= T -> r T <> 0 ->
    (forall u, 0 <= u <= T -> derivable_pt_lim r u (r' u)) ->
    (forall u, 0 <= u <= T -> r' u = - (Vr u * r u)) ->
    (forall u, 0 <= u <= T -> - M <= Vr u) ->
    (forall u, 0 <= u <= T ->
       0 < (r T * r T) * exp (- 2 * M * (T - u)) /\
       (r T * r T) * exp (- 2 * M * (T - u)) <= r u * r u /\
       r u <> 0 /\
       / (r u * r u) <= / (r T * r T) * exp (2 * M * (T - u))) /\
    ~ (exists B : R, B = / (r T * r T) * exp (2 * Rmax M 0 * T) /\
         exists t, 0 <= t <= T /\ B < / (r t * r t)).
Proof.
  intros r r' Vr T M HT HrT Hder Hode HV.
  assert (Hnorm2T : 0 < ray_norm2 r (fun _ => 0) T) by (unfold ray_norm2; nra).
  assert (Hder2 : forall u, 0 <= u <= T -> derivable_pt_lim r u (r' u) /\ derivable_pt_lim (fun _ => 0) u 0)
    by (intros u Hu; split; [exact (Hder u Hu) | apply derivable_pt_lim_const]).
  assert (Hode2 : forall u, 0 <= u <= T ->
    r' u = - (Vr u * r u - 0 * 0) /\ 0 = - (Vr u * 0 + 0 * r u))
    by (intros u Hu; split; [rewrite (Hode u Hu); ring | ring]).
  assert (Hray : forall u, 0 <= u <= T ->
    0 < (r T * r T) * exp (- 2 * M * (T - u)) /\
    (r T * r T) * exp (- 2 * M * (T - u)) <= r u * r u /\
    r u <> 0 /\
    / (r u * r u) <= / (r T * r T) * exp (2 * M * (T - u))).
  { intros u Hu.
    destruct (ray_linear_ode_no_zero_from_endpoint r (fun _ => 0) r' (fun _ => 0) Vr (fun _ => 0)
                0 T M HT Hnorm2T Hder2 Hode2 HV u Hu) as [Hpos [Hlb Hnz]].
    unfold ray_norm2 in Hpos, Hlb; replace (r T * r T + 0 * 0) with (r T * r T) in Hpos, Hlb by ring.
    replace (r u * r u + 0 * 0) with (r u * r u) in Hlb by ring.
    assert (Hrunz : r u <> 0) by (destruct Hnz; [assumption | contradiction]).
    assert (Hinv : / (r u * r u) <= / ((r T * r T) * exp (- 2 * M * (T - u))))
      by (apply Rinv_le_contravar; [exact Hpos | exact Hlb]).
    assert (Hex_pos : 0 < exp (- 2 * M * (T - u))) by apply exp_pos.
    assert (Heq_inv : / ((r T * r T) * exp (- 2 * M * (T - u))) = / (r T * r T) * exp (2 * M * (T - u)))
      by (rewrite Rinv_mult, <- exp_Ropp; replace (- (- 2 * M * (T - u))) with (2 * M * (T - u)) by ring; reflexivity).
    rewrite Heq_inv in Hinv; repeat split; assumption. }
  split; [exact Hray |].
  intros [B [HB [t [Ht Hgt]]]]; destruct (Hray t Ht) as [_ [_ [_ Hle]]].
  assert (Hexp_le : exp (2 * M * (T - t)) <= exp (2 * Rmax M 0 * T)).
  { assert (H2le : 2 * M * (T - t) <= 2 * Rmax M 0 * T).
    { pose proof (Rmax_l M 0); pose proof (Rmax_r M 0); nra. }
    destruct H2le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (HrT_inv : 0 < / (r T * r T)) by (apply Rinv_0_lt_compat; nra).
  assert (/ (r t * r t) <= B) by (rewrite HB; apply Rle_trans with (/ (r T * r T) * exp (2 * M * (T - t))); [exact Hle | nra]); lra.
Qed.

Theorem reciprocal_ns_no_blowup_iff_ray_bound :
  forall (r r' : R -> R) (T : R),
    0 <= T -> r T <> 0 ->
    (forall u, 0 <= u <= T -> derivable_pt_lim r u (r' u)) ->
    (forall u, 0 <= u <= T -> continuity_pt r u /\ continuity_pt r' u) ->
    ((forall u, 0 <= u <= T -> r u <> 0) <->
     (exists (Vr : R -> R) (M : R),
        (forall u, 0 <= u <= T -> r' u = - (Vr u * r u)) /\
        (forall u, 0 <= u <= T -> - M <= Vr u) /\
        (forall u, 0 <= u <= T ->
           / (r u * r u) <= / (r T * r T) * exp (2 * M * (T - u))))).
Proof.
  intros r r' T HT HrT Hder Hcont; split.
  - intro Hnz.
    assert (Hcr2 : forall x, 0 <= x <= T -> continuity_pt (fun u => r u * r u) x)
      by (intros x Hx; destruct (Hcont x Hx) as [Hr _]; apply continuity_pt_mult; exact Hr).
    destruct (continuity_ab_min (fun u => r u * r u) 0 T HT Hcr2) as [umin [Hmin Humin]].
    set (m := r umin * r umin).
    assert (Hm_pos : 0 < m) by (unfold m; pose proof (Hnz umin Humin); nra).
    set (num := fun u => r u * r' u).
    assert (Hcnum : forall x, 0 <= x <= T -> continuity_pt (fun u => Rabs (num u)) x).
    { intros x Hx; destruct (Hcont x Hx) as [Hr Hr'].
      apply continuity_pt_comp with (f1 := num) (f2 := Rabs);
        [unfold num; apply continuity_pt_mult; assumption
        | intros eps Heps; exists eps; split; [exact Heps |];
          intros y [_ Hy]; unfold R_dist in *;
          eapply Rle_lt_trans; [apply Rabs_triang_inv2 | exact Hy]]. }
    destruct (continuity_ab_maj (fun u => Rabs (num u)) 0 T HT Hcnum) as [umax [Hmax Humax]].
    set (C := Rabs (num umax)).
    set (Vr := fun u => - num u / (r u * r u)).
    assert (Hode : forall u, 0 <= u <= T -> r' u = - (Vr u * r u)).
    { intros u Hu; unfold Vr, num; pose proof (Hnz u Hu); field; assumption. }
    assert (HV : forall u, 0 <= u <= T -> - (C / m) <= Vr u).
    { intros u Hu.
      assert (Hru2_pos : 0 < r u * r u) by (pose proof (Hnz u Hu); nra).
      assert (Hm_le : m <= r u * r u) by exact (Hmin u Hu).
      assert (Hnum_le : num u <= C) by (eapply Rle_trans; [apply Rle_abs | exact (Hmax u Hu)]).
      assert (HC_nn : 0 <= C) by (unfold C; apply Rabs_pos).
      assert (Hbound : num u / (r u * r u) <= C / m).
      { apply Rle_trans with (C / (r u * r u)).
        - unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hru2_pos | exact Hnum_le].
        - unfold Rdiv; apply Rmult_le_compat_l; [exact HC_nn | apply Rinv_le_contravar; [exact Hm_pos | exact Hm_le]]. }
      unfold Vr; replace (- num u / (r u * r u)) with (- (num u / (r u * r u))) by (unfold Rdiv; ring); lra. }
    exists Vr, (C / m); split; [exact Hode | split; [exact HV |]].
    intros u Hu; exact (proj2 (proj2 (proj2 (proj1 (n25_ray_ode_reciprocal_ns_no_blowup r r' Vr T (C / m) HT HrT Hder Hode HV) u Hu)))).
  - intros [Vr [M [Hode [HV _]]]] u Hu.
    exact (proj1 (proj2 (proj2 (proj1 (n25_ray_ode_reciprocal_ns_no_blowup r r' Vr T M HT HrT Hder Hode HV) u Hu)))).
Qed.

Theorem n25_ray_mirror_and_eta_ode_embodiment :
  (* 1. Horizontal N25 ray ODE on eta closes RH & blocks unforced off-line blow-up *)
  (forall (E D V : R -> R -> C),
     (forall sg t, 0 < sg -> c_lim (eta_partial (sg, t)) (E sg t)) ->
     (forall sg t, 0 < sg -> c_lim (eta_deriv_partial (sg, t)) (D sg t)) ->
     (forall sg t, 1 / 2 < sg <= 2 -> D sg t = c_sub c_zero (c_mul (V sg t) (E sg t))) ->
     (forall a t, 1 / 2 < a < 1 -> exists M, forall u, a <= u <= 2 -> - M <= fst (V u t)) ->
     riemann_hypothesis /\ critical_line_eta) /\
  (* 2. Contrapositive: ~ critical_line_eta (unforced prime blow-up) refutes N25's uniform eta ray bound *)
  (forall (E D V : R -> R -> C),
     (forall sg t, 0 < sg -> c_lim (eta_partial (sg, t)) (E sg t)) ->
     (forall sg t, 0 < sg -> c_lim (eta_deriv_partial (sg, t)) (D sg t)) ->
     (forall sg t, 1 / 2 < sg <= 2 -> D sg t = c_sub c_zero (c_mul (V sg t) (E sg t))) ->
     (~ critical_line_eta) ->
     ~ (forall a t, 1 / 2 < a < 1 -> exists M, forall u, a <= u <= 2 -> - M <= fst (V u t))) /\
  (* 3. N25 unconditional 1D mirror collapse (u_sign_mirror = 1/2), Re(s) > 1 ray, and qleg ray *)
  ((forall (Z_at : R -> Prop),
      (forall u, 0 < u < 1 -> (Z_at u <-> Z_at (u_not_sign u))) ->
      (forall u, 1 / 2 < u < 1 -> ~ Z_at u) ->
      forall u, 0 < u < 1 -> Z_at u -> u = u_sign_mirror) /\
   (forall sg : R, 1 < sg ->
      exists L S_p : R,
        Un_cv (Rsum_nat (fun k => von_mangoldt (S k) * radial_decay sg k)) L /\
        Un_cv (Rsum_nat (radial_decay sg)) S_p /\
        Rabs L <= (2 * ln 2) * sg * S_p) /\
   (forall (p : Z) (L L' V : R -> R -> C),
      Z.prime p -> (2 < p)%Z ->
      (forall sg t, 0 < sg -> c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) (L sg t)) ->
      (forall sg t, 1 / 2 < sg <= 2 ->
         derivable_pt_lim (fun x => fst (L x t)) sg (fst (L' sg t)) /\
         derivable_pt_lim (fun x => snd (L x t)) sg (snd (L' sg t))) ->
      (forall sg t, 1 / 2 < sg <= 2 -> L' sg t = c_sub c_zero (c_mul (V sg t) (L sg t))) ->
      (forall a t, 1 / 2 < a <= 2 -> exists M, forall u, a <= u <= 2 -> - M <= fst (V u t)) ->
      forall s L0, 1 / 2 < fst s ->
        c_lim (dirichlet_L_partial (qleg_cyl p) s) L0 -> ~ c_is_zero L0)).
Proof.
  split; [| split].
  - intros E D V HE HD Hode HM.
    pose proof (eta_ray_ode_forces_riemann_hypothesis E D V HE HD Hode HM) as Hrh.
    exact (conj Hrh Hrh).
  - intros E D V HE HD Hode Hncl HM.
    apply Hncl; exact (eta_ray_ode_forces_riemann_hypothesis E D V HE HD Hode HM).
  - split; [exact ray_mirror_forces_critical_line |].
    split; [exact von_mangoldt_abel_ray_unconditional | exact qleg_ray_ode_zero_free_right_half].
Qed.
