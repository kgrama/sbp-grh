(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115_ConjecturePinpointsGrh.v — GRH Pinpoint, Kuttaka CF, Idele-Spectral
 *   Collapse, Curvature Oscillation, and 2-Sided Force Ledgers
 *
 *  Part of the P115 minimal unproven-surface pinpoint ledger:
 *    - GRH pinpoint ([grh_pinpoint := grh_poincare_gray_pinpoint]):
 *      1 Hermitian operator on an [N04_GrayLine] mirror-paired grid
 *      -> [grh_polyhedron_eps_conjecture] for all [0 <= eps].
 *    - Euler-Ramanujan-Kuttaka & Three-CF Hydrogen Kuttaka collar ledgers.
 *    - Idele-spectral collapse, curvature oscillation, and moving damped
 *      convex-relaxation / blind Fejer projection ledgers.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Rseries Rpower Lra Lia.
From SBP Require Import N05_ContinuousLine
                        N23_IdeleNormLine
                        N24_ExplicitSpectralLine
                        P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85e_EulerSieve
                        P85f_ComplexDirichlet
                        P85n_PrimeRemainderAbel
                        P87c_PsiEtaModular
                        P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka
                        P87aj_LocalForceLinkage
                        P87ak_PolyhedronCurvatureOscillation
                        P87am_DirichletRamanujanKuttaka
                        P108_Riemann.
From SBP Require N13_SignedCFLine P02b_PrimePositionCylinder
                 P87t_RamanujanCFError P87w_EulerLogDeriv
                 P87j_BoundaryNonVanishing P87k_DirichletCylinderL
                 P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion
                 P87ab_PrimeRemainderLogDeriv.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GRH PINPOINT (N04 GRAY-LINE HERMITIAN OPERATOR)                        *)
(** ========================================================================= *)

Definition grh_pinpoint (d : Z) (q : nat) (phi_q c_q : R) : Prop :=
  grh_poincare_gray_pinpoint d q phi_q c_q.

Theorem grh_pinpoint_implies_all_eps :
  forall d q phi_q c_q,
  grh_pinpoint d q phi_q c_q ->
  forall eps, 0 <= eps ->
    grh_polyhedron_eps_conjecture d q phi_q c_q eps.
Proof.
  intros d q phi_q c_q Hpin eps Heps.
  exact (grh_polyhedron_eps_of_poincare_pinpoint d q phi_q c_q eps Heps Hpin).
Qed.

Theorem grh_hermitian_pinpoint_implies_poincare :
  forall d q phi_q c_q,
  grh_gray_spectral_pinpoint d q phi_q c_q ->
  grh_pinpoint d q phi_q c_q.
Proof.
  exact gray_hermitian_implies_poincare_pinpoint.
Qed.

(** Wires [P87ae_EulerRamanujanKuttaka] into the P115 GRH pinpoint ledger:
    combines the critical-strip [grh_pinpoint] (discharging all [0 <= eps])
    with the unconditional [Re(s) > 1] Ramanujan-CF & Kuttaka Euler product. *)
Theorem grh_pinpoint_with_euler_ramanujan_kuttaka :
  forall d q phi_q c_q sg,
  grh_pinpoint d q phi_q c_q ->
  1 < sg ->
  (forall eps, 0 <= eps -> grh_polyhedron_eps_conjecture d q phi_q c_q eps) /\
  (exists Z : C,
     c_lim (zeta_partial (sg, 0)) Z /\
     ~ c_is_zero Z /\
     Un_cv (fun P => exp (log_euler_partial (primes_up_to P) sg)) (fst Z)).
Proof.
  intros d q phi_q c_q sg Hpin Hsg.
  split.
  - intros eps Heps. exact (grh_pinpoint_implies_all_eps d q phi_q c_q Hpin eps Heps).
  - destruct (riemann_euler_ramanujan_kuttaka_bridge sg Hsg) as [Z [HZ [Hnz [Hcv _]]]].
    exists Z. split; [exact HZ | split; [exact Hnz | exact Hcv]].
Qed.

(** Critical-strip GRH pinpoint paired with the unconditional [0 < Re(s) < 1]
    Ramanujan-CF / Kuttaka analytic continuation of [zeta(s)]. *)
Theorem grh_pinpoint_with_strip_ramanujan_kuttaka :
  forall d q phi_q c_q sg t,
  grh_pinpoint d q phi_q c_q ->
  in_critical_strip (sg, t) ->
  (forall eps, 0 <= eps -> grh_polyhedron_eps_conjecture d q phi_q c_q eps) /\
  (exists E Z : C,
     c_lim (eta_partial (sg, t)) E /\
     c_mul (eta_factor (sg, t)) Z = E /\
     (c_is_zero Z <-> eta_zero (sg, t)) /\
     let sg' := u_not_sign sg in
     let u2 := het_diff_u (euler_phase 2 sg') in
     c_abs Z <= c_abs E * exp (- euler_phase 2 sg') * ((1 + u2) / (1 - u2))).
Proof.
  intros d q phi_q c_q sg t Hpin Hs.
  split.
  - intros eps Heps. exact (grh_pinpoint_implies_all_eps d q phi_q c_q Hpin eps Heps).
  - destruct (riemann_strip_euler_ramanujan_kuttaka sg t Hs)
      as [E [Z [HE [Hmul [Hziff [Hbd _]]]]]].
    exists E, Z. split; [exact HE | split; [exact Hmul | split; [exact Hziff | exact Hbd]]].
Qed.

(** Unified P115 GRH ledger: applies all three unconditional partial bounds
    (Bounds 1 + 2 + 3 from [P108d.riemann_grh_unified_partial_bounds]) as one,
    and isolates the exact remaining [1/2] exponent drop to [grh_pinpoint]. *)
Theorem grh_unified_partial_bounds_ledger :
  forall d q phi_q c_q eps sg t,
  0 < phi_q -> 0 < eps ->
  in_critical_strip (sg, t) ->
  (* Unconditional Bounds 1 + 2 + 3 *)
  (forall P, (2 <= P)%nat ->
    let ps := primes_up_to P in
    let L_lo := log_euler_lower ps sg in
    let L_hi := log_euler_partial ps sg in
    exp (- L_lo) <= c_abs (euler_partial ps (sg, t)) /\
    c_abs (euler_partial ps (sg, t)) <= exp L_hi /\
    1 <= pow (exp L_hi) 3 *
         pow (c_abs (euler_partial ps (sg, t))) 4 *
         c_abs (euler_partial ps (sg, 2 * t))) /\
  (let sg' := u_not_sign sg in
   let u2 := het_diff_u (euler_phase 2 sg') in
   exists E Z : C,
     c_lim (eta_partial (sg, t)) E /\
     c_mul (eta_factor (sg, t)) Z = E /\
     (c_is_zero Z <-> eta_zero (sg, t)) /\
     c_abs Z <= c_abs E * exp (- euler_phase 2 sg') * ((1 + u2) / (1 - u2))) /\
  (exists C0, 0 <= C0 /\
    forall X, (1 <= X)%nat ->
      exists h_main V_norm err_lo err_hi,
        in_polyhedron
          (grh_polyhedron_4 (C0 * exp ((1 / 2 + eps) * ln (INR X)))
                            (exp (ln (INR X) / 2)) 1
                            (prime_remainder d q X phi_q c_q))
          [h_main; V_norm; err_lo; err_hi]) /\
  (* Remaining open gap: dropping 1/2 + eps -> eps via grh_pinpoint *)
  (grh_pinpoint d q phi_q c_q ->
    grh_polyhedron_eps_conjecture d q phi_q c_q eps).
Proof.
  intros d q phi_q c_q eps sg t Hphi Heps Hs.
  destruct (riemann_grh_unified_partial_bounds d q phi_q c_q eps sg t Hphi Heps Hs)
    as [HB1 [[HB2 _] HB3]].
  split; [| split; [| split]].
  - intros P HP ps L_lo L_hi.
    destruct (HB1 P 0%nat HP) as [_ [_ [Hlo [Hhi [H341 _]]]]].
    repeat split; assumption.
  - exact HB2.
  - exact HB3.
  - intros Hpin. exact (grh_pinpoint_implies_all_eps d q phi_q c_q Hpin eps ltac:(lra)).
Qed.

(** Unconditional Three-CF Hydrogen Kuttaka collar ledger (CF 1 Chebyshev
    real-pole CF + CF 2 polylog zero-free collar + CF 3 quadratic Dirichlet
    Heterodyne-Kuttaka CF and all-t zero-free collar), paired with
    [grh_pinpoint_implies_all_eps] isolating the sole remaining open GRH gap. *)
Corollary grh_pinpoint_three_cf_kuttaka_ledger :
  (* CF 1: real-pole Euler-Wallis / Kuttaka bound for von_mangoldt_partial *)
  ((forall C0 sg, 1 < sg ->
      rm22 (ew_chain P87ab_PrimeRemainderLogDeriv.pole_cf_a
                     (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1) = sg - 1 /\
      0 < sg - 1 /\
      rmat2_det (ew_chain P87ab_PrimeRemainderLogDeriv.pole_cf_a
                          (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1) = - 1 /\
      P87t_RamanujanCFError.gcf_p P87ab_PrimeRemainderLogDeriv.pole_cf_a
                                  (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1 /
        P87t_RamanujanCFError.gcf_q P87ab_PrimeRemainderLogDeriv.pole_cf_a
                                    (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1 =
        C0 + 1 / (sg - 1) /\
      rm12 (ew_chain P87ab_PrimeRemainderLogDeriv.pole_cf_a
                     (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1) /
        rm22 (ew_chain P87ab_PrimeRemainderLogDeriv.pole_cf_a
                       (P87ab_PrimeRemainderLogDeriv.pole_cf_b C0 sg) 1) =
        C0 + 1 / (sg - 1)) /\
   (forall q : Z,
      ew_step_mat (P87ab_PrimeRemainderLogDeriv.pole_cf_a 1%nat) (- IZR q) =
        kuttaka_mat_to_R (N13_SignedCFLine.kuttaka_mat q)) /\
   (forall sg V0, 1 < sg <= 2 ->
      c_lim (P87w_EulerLogDeriv.von_mangoldt_partial (sg, 0)) V0 ->
      0 <= fst V0 /\
      fst V0 <= P87t_RamanujanCFError.gcf_p P87ab_PrimeRemainderLogDeriv.pole_cf_a
                  (P87ab_PrimeRemainderLogDeriv.pole_cf_b (10 * ln 2) sg) 1 /
                P87t_RamanujanCFError.gcf_q P87ab_PrimeRemainderLogDeriv.pole_cf_a
                  (P87ab_PrimeRemainderLogDeriv.pole_cf_b (10 * ln 2) sg) 1)) /\
  (* CF 2: unconditional t <> 0 polylog zero-free collar CF for zeta_em / eta *)
  (exists B0 B_zfr : R,
     8 <= B0 /\ 0 < B_zfr /\
     forall t : R, t <> 0 ->
       let D_t := B0 + B_zfr * pow (ln ((1 + height_cf_u t) / (1 - height_cf_u t))) 9 in
       let C_zfr := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_t) 1 in
       let delta_cf := rm12 C_zfr / rm22 C_zfr in
       0 < rm22 C_zfr /\
       rmat2_det C_zfr = - 1 /\
       0 < delta_cf /\
       delta_cf <= 1 / 8 /\
       (/ (B0 + B_zfr)) / pow (ln (Rabs t + 3)) 9 <= delta_cf /\
       (forall sg, 1 - delta_cf < sg <= 1 ->
          ~ (exists Z_em, c_lim (P87j_BoundaryNonVanishing.zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
       (forall sg, 1 - delta_cf < sg < 1 ->
          ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E))) /\
  (* CF 3: quadratic Dirichlet Heterodyne-Kuttaka CF + all-t zero-free collar *)
  ((forall psi, 0 < psi ->
      het_sum_u psi = 1 / (2 + 1 / het_diff_u psi) /\
      het_sum_u psi =
        P87s_KuttakaModularInversion.mat2_mobius
          (N13_SignedCFLine.mat2_mul (N13_SignedCFLine.kuttaka_mat (- 2)%Z)
                                     (N13_SignedCFLine.kuttaka_mat 0%Z)) (het_diff_u psi) /\
      N13_SignedCFLine.mat2_det
        (N13_SignedCFLine.mat2_mul (N13_SignedCFLine.kuttaka_mat (- 2)%Z)
                                   (N13_SignedCFLine.kuttaka_mat 0%Z)) = 1%Z) /\
   (forall p (P : nat) sg, 0 < sg -> (2 <= P)%nat ->
      let ps_desc := P85e_EulerSieve.primes_up_to P in
      let ps_asc  := P02b_PrimePositionCylinder.primes_up_to P in
      let L_chi   := qleg_log_euler_partial p ps_desc sg in
      fst (qleg_euler_partial p ps_desc (sg, 0)) = exp L_chi /\
      0 < fst (qleg_euler_partial p ps_desc (sg, 0)) /\
      Un_cv (P87t_RamanujanCFError.ram_exp_mobius L_chi)
            (fst (qleg_euler_partial p ps_desc (sg, 0))) /\
      (forall q, (2 <= q)%nat ->
         (exists L1, 0 <= L1 /\
            Un_cv (fun k => P87t_RamanujanCFError.gcf_p (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k /
                            P87t_RamanujanCFError.gcf_q (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k) L1) /\
         (exists L2, 0 <= L2 /\
            Un_cv (fun k => P87t_RamanujanCFError.gcf_p (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k /
                            P87t_RamanujanCFError.gcf_q (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k) L2)) /\
      N13_SignedCFLine.mat2_det (dirichlet_kuttaka_prod p ps_asc) =
        ((- 1) ^ Z.of_nat (length ps_asc))%Z) /\
   (forall p : Z, Z.prime p -> (2 < p)%Z ->
      exists B0_p B1_p : R,
        8 <= B0_p /\ 0 < B1_p /\
        forall t : R,
          let u := dirichlet_height_cf_u p t in
          let D_chi := B0_p + B1_p * pow (ln ((1 + u) / (1 - u))) 9 in
          let C_chi := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_chi) 1 in
          let delta_chi := rm12 C_chi / rm22 C_chi in
          (0 < rm22 C_chi /\ rmat2_det C_chi = - 1) /\
          (0 < delta_chi /\ delta_chi <= 1 / 8 /\
           (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs t + 3))) 9 <= delta_chi) /\
          (forall sg, 1 - delta_chi < sg <= 1 ->
             ~ (exists L,
                  c_lim (P87k_DirichletCylinderL.dirichlet_L_partial
                           (P87o_QuadraticDirichletCylinder.qleg_cyl p) (sg, t)) L /\
                  c_is_zero L)))) /\
  (* Remaining open gap: dropping 1/2 + eps -> eps via grh_pinpoint *)
  (forall d q phi_q c_q eps, 0 <= eps ->
     grh_pinpoint d q phi_q c_q ->
     grh_polyhedron_eps_conjecture d q phi_q c_q eps).
Proof.
  destruct riemann_dirichlet_three_cf_kuttaka_collar as [Hcf1 [Hcf2 Hcf3]].
  split; [exact Hcf1 | split; [exact Hcf2 | split; [exact Hcf3 |]]].
  intros d q phi_q c_q eps Heps Hpin.
  exact (grh_pinpoint_implies_all_eps d q phi_q c_q Hpin eps Heps).
Qed.

(** ========================================================================= *)
(** 2. IDELE-SPECTRAL COLLAPSE, CURVATURE OSCILLATION & 2-SIDED FORCE DYNAMICS*)
(** ========================================================================= *)

(** Pairs [grh_pinpoint] with [P108d.riemann_idele_spectral_consolidated] and
    [P03f.idele_and_spectral_collapse_consolidation], isolating the exact 1D
    spectral collapse gap on [N24.spec_on_real_line] alongside the unconditional
    [N23] principal idele collapse and [P00I] coupled idele-spectral joint
    intercept bounds. *)
Theorem grh_pinpoint_idele_spectral_collapse_ledger :
  forall d q phi_q c_q,
  (* 1. Conditional GRH pinpoint -> all 0 <= eps GRH polyhedron conjectures *)
  (grh_pinpoint d q phi_q c_q ->
   forall eps, 0 <= eps -> grh_polyhedron_eps_conjecture d q phi_q c_q eps) /\
  (* 2. Exact 1D spectral collapse gap on N24.spec_on_real_line (from P108d) *)
  (riemann_hypothesis <->
     (forall rho theta, - (1 / 2) < rho < 1 / 2 ->
        P87e_CylinderEta.cyl_eta_has_val rho theta P00R_CylinderEquivalence.cyl_zero ->
        spec_on_real_line
          (spec_coord (fst (P87e_CylinderEta.cyl_to_strip rho theta))
                      (snd (P87e_CylinderEta.cyl_to_strip rho theta))))) /\
  (* 3. Unconditional N23 principal idele collapse & quotient invariance (from P03f) *)
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1) /\
  (forall (a : finite_idele) (xs : list (nat * Z)),
     idele_quot_eq (idele_mul a (idele_principal xs)) a) /\
  (* 4. Unconditional N24 real spectral line & Weil prime-power sum symmetry *)
  (forall (sg t : R) (z : R * R),
     (spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror) /\
     (spec_mirror z = z <-> spec_on_real_line z)) /\
  (forall (f : R -> R) (X : nat),
     weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X) /\
  (* 5. Unconditional P00I coupled idele-spectral joint intercept & two-axis bounds (from P03f) *)
  (forall p : finite_idele * (R * R),
     idele_log_norm (fst (P00I_MirrorIntersections.is_idele_mirror p)) = idele_log_norm (fst p) /\
     snd (P00I_MirrorIntersections.is_spec_mirror p) = snd p <->
     idele_log_norm (fst p) = 0 /\ spec_on_real_line (snd p)) /\
  (forall (a : finite_idele) (sg t : R),
     in_unit_closed sg ->
     (- idele_total_norm a <= idele_log_norm a <= idele_total_norm a) /\
     (0 <= Rabs (snd (spec_coord sg t)) <= 1 / 2)).
Proof.
  intros d q phi_q c_q.
  destruct riemann_idele_spectral_consolidated as [Hrh_spec _].
  destruct idele_and_spectral_collapse_consolidation
    as [Hprin [Hquot [_ [Hspec [Hweil [_ [_ [Hjoint Hbounds]]]]]]]].
  split; [exact (grh_pinpoint_implies_all_eps d q phi_q c_q) |].
  split; [exact Hrh_spec |].
  split; [exact Hprin |].
  split; [exact Hquot |].
  split; [exact Hspec |].
  split; [exact Hweil |].
  split; [exact Hjoint | exact Hbounds].
Qed.

(** Pinpoint ledger corollary exposing the 3 convex/concave curvature
    oscillation mechanisms ([P87ak]) alongside Chebyshev's [O(X)] force
    polyhedron & blind Fejer projection ([P108d.chebyshev_grh_force_O_X]). *)
Theorem pinpoint_curvature_oscillation_ledger :
  forall (L F_plus F_minus B t : R) (m p : nat),
  L <> 0 -> (2 <= p)%nat -> F_plus - F_minus <= B ->
  (discrete_second_diff (ram_exp_budget L) (2 * m) < 0 /\
   0 < discrete_second_diff (ram_exp_budget L) (2 * m + 1)) /\
  prime_phase_env_d2 p (t + PI / ln (INR p)) = - prime_phase_env_d2 p t /\
  (exists x y : list R,
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) x /\
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) y /\
     in_polyhedron (local_force_polyhedron F_plus F_minus B)
       (rvec_add (rvec_scale (1 / 2) x) (rvec_scale (1 / 2) y))) /\
  (forall d q X, (1 <= q)%nat -> (1 <= X)%nat ->
     Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X).
Proof.
  intros L F_plus F_minus B t m p HL Hp Hfeas.
  destruct (riemann_polyhedron_curvature_oscillation_bridge L F_plus F_minus B t m p HL Hp Hfeas)
    as [[Hev [Hod _]] [[_ [_ Hfl]] [Hext Hch]]].
  split; [split; assumption |].
  split; [exact Hfl |].
  split; [exact Hext | exact Hch].
Qed.

Theorem grh_2sided_force_pinpoint_dynamics :
  forall B m diag off_diag rem,
  0 < m -> 0 < diag -> Rabs off_diag <= diag / 2 ->
  m * Rabs rem + diag <= B ->
  let H := grh_force_polyhedron_2sided B m diag rem in
  exists x_star : list R,
    length x_star = 4%nat /\
    in_polyhedron H x_star /\
    (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
       Forall (fun hs => forall k : nat,
         hs_defect hs (poly_relax_iter c x_star pt0 k) <=
         pow (1 - c) k * hs_defect hs pt0) H /\
       (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                        (nth i x_star 0))) /\
    (forall hs x, In hs H -> length x = 4%nat ->
       in_halfspace hs (proj_halfspace hs x) /\
       rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
         rvec_norm2 (rvec_sub x x_star) -
         (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)) /\
    Rabs rem <= (B - diag) / m.
Proof.
  intros B m diag off_diag rem Hm Hdiag Hoff Hfeas H.
  destruct (hilbert_polya_2sided_force_relax_bridge B m diag off_diag rem Hm Hdiag Hoff Hfeas)
    as [x_star [Hlen [Hp [Hcyl [Hrel Hfej]]]]].
  exists x_star.
  split; [exact Hlen | split; [exact Hp | split; [exact Hrel | split; [exact Hfej |]]]].
  destruct x_star as [| h0 [| V0 [| lo0 [| hi0 [| ?]]]]]; try discriminate Hlen.
  exact (proj2 (proj2 (Hcyl h0 V0 lo0 hi0 eq_refl))).
Qed.
