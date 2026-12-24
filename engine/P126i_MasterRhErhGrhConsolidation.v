(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126i_MasterRhErhGrhConsolidation.v — Master Consolidation of ALL RH, ERH,
 *   and GRH Proofs Across the SBP Repository.
 *
 *  Unifies every RH, ERH, and GRH result in the engine into three cleanly
 *  separated, mathematically honest pillars (zero duplication, zero [Admitted],
 *  zero custom [Axiom], zero [Parameter], zero [Conjecture], zero [vm_compute],
 *  zero [Classical] imports in this file):
 *
 *    1. Pillar 1 — Unconditional RH / ERH / GRH Stack
 *       ([master_unconditional_rh_erh_grh_pillars]):
 *         - Prime-cylinder <-> Spectral Abel-Mellin bridge, energy <= Parseval,
 *           holomorphic continuation across sigma = 1 to Re(s) > 0, two-sided
 *           critical-strip zero trapping (|t| > 3, delta(t) <= sigma <= 1-delta(t)),
 *           primitive L(s,chi) Mellin-theta mirror ([P87ao]), and odd-prime
 *           quadratic collar CF ([P87am4]) — from [P125o].
 *         - Euler product, radix-4/13 Rader prime-power spiking, and 3-4-1
 *           log-derivative positivity — from [P125n3].
 *         - Unconditional beta = 1 prime-cylinder wedge & multi-prime clash
 *           boundaries ([P125d8], [P125d12]) and Shor prime rigidity ([P126h]).
 *         - Spectral Cayley S^1 critical-line characterization ([P125g2]) and
 *           discretization / Selberg counterexample obstructions ([P123]).
 *
 *    2. Pillar 2 — 8-Way Mutual [<->] Equivalence Ring of Conditional Frontiers
 *       ([master_rh_erh_grh_frontier_equivalence_ring]):
 *         Proves that EVERY conditional RH / ERH / GRH frontier in the repo
 *         for 1/2 <= beta < 1 is strictly [<->] equivalent to the SAME single
 *         open prime-remainder cancellation statement [P87ar.pp_sum_beta_cancel]:
 *           [pp_sum_beta_cancel] (P87ar)
 *             <-> [Hdec_beta_prop] (P87ap4c)
 *             <-> [pp_wedge_hyp] (P125d8)
 *             <-> [pp_gray_discrepancy_bound] (P125d9)
 *             <-> [PrimeStackShtukaGrayClash] (P125d12)
 *             <-> [OppositeExcessPolyhedronEmpty] (P125f)
 *             <-> [ForcedBetaBoundary] (P125d10)
 *             <-> [shor_prime_ineq_erh_hyp] (P126h).
 *
 *    3. Pillar 3 — Unified Conditional Discharge of ALL Routes & Anti-Cheat
 *       Converse ([master_rh_erh_grh_all_routes_discharge_and_converse]):
 *         - Prime-cylinder sqrt cancellation -> ~ns_blowup_dual_pinpoint
 *           ([pp_sum_half_cancel_implies_no_prime_blowup]) -> full RH +
 *           coprime Dirichlet GRH + Eisenstein / quadratic / multiquadratic
 *           Abelian Dedekind ERH ([P108w], [P123a]).
 *         - Universal Witness / Anthropic NS <-> ERH chained route ([P120e]).
 *         - OpenAI tensor-geometry conformal L-metric route ([P121], [P122a]).
 *         - Ramanujan CF step-error decay route ([P108q2]).
 *         - Anti-cheat non-vacuity converse: [~ riemann_hypothesis] refutes
 *           [pp_sum_beta_cancel] at [beta = 1/2] and hence refutes every node
 *           of the 8-way equivalence ring.
 *
 *  Honest scope note: There is NO unconditional proof of classical RH, ERH,
 *  or GRH anywhere in the repository. Closing [beta = 1 -> beta = 1/2]
 *  (equivalently, [delta(t) <= Re(s) <= 1 - delta(t)] -> [Re(s) = 1/2])
 *  remains open.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Rseries SeqProp.
From SBP Require Import N01_SignMirrorLine
                        N05_ContinuousLine
                        N07_ComplexLine
                        N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine
                        N15_VonMangoldtLine
                        N19_ResidueModLine
                        N26_ComplexPrimitiveLine
                        N33_TensorGeometryLine
                        P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03e_HalfSpacePolyhedron
                        P85e_EulerSieve
                        P85f_ComplexDirichlet
                        P85n1_PrimeAbelCancel
                        P87c_PsiEtaModular
                        P87d_EtaZeroMirror
                        P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder
                        P87ae2_StripWeilCollarCF
                        P87am3_DirichletPolylogBoundsCore
                        P87am4_DirichletAllTCollar
                        P87an1_ComplexPrimitiveCylCore
                        P87ao_ComplexPrimitiveFunctionalEq
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3a_DirichletLogDerivHol
                        P87ap3_ZetaRegAndDirichletHol
                        P87ap4c_BetaAbelCont
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108e1_GrhLayerCore
                        P108g_ErhComparisonBridge
                        P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation
                        P108q1_RamanujanCfStepCore
                        P108q2_CfGrhRhResolution
                        P108s_FiniteConductorIdealChar
                        P108t1_CoprimeEulerSieveL
                        P108t_PrimitiveConductorGrhDescent
                        P108u1_EisensteinChi3Core
                        P108u_EisensteinDedekindZetaErh
                        P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116a_MillenniumFrameworks
                        P116d_MillenniumStructuralClosure
                        P120_UniversalSolverWitness
                        P120b_UniversalWitness_OpenAiAnalyticErhNs
                        P120e_UniversalWitness_ChainedClosures
                        P121_TensorGeometryGrh
                        P122_SelbergClassCounterexamples
                        P122a_OpenAiErhDedekindTensor
                        P123_RhDiscretizationGeneralCase
                        P123a_AnthropicRhGrh
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d9_GraySpiralPrimeCF
                        P125d10_PrimeStackErh
                        P125d12_PrimeStackShtukaGrayClash
                        P125f_OppositePrimeFreePolyhedron
                        P125g2_SpectralShtukaPositivityLift
                        P125l1_UnboundedDirichletCore
                        P125l4_UnboundedGaussFourierZeta
                        P125n1_LogDerivPrimeCylinderCore
                        P125n2_LogDerivUnboundedFftAndBohr
                        P125n3_LogDerivGaussMellinEulerBridge
                        P125o_PrimeCylinderSpectralBridge
                        P126_GlvEllipticCurve
                        P126h_ShorPrimeInequalityErh.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. PILLAR 1: COMPLETE UNCONDITIONAL RH / ERH / GRH FOUNDATION             *)
(** ========================================================================= *)

Theorem master_unconditional_rh_erh_grh_pillars :
  (* (1) Prime-cylinder <-> spectral Abel-Mellin, energy, continuation,
         two-sided strip zero trapping, Mellin-theta mirror, quadratic collar CF *)
  ((forall (lnB sg : R) (Hsg : 1 < sg),
      lnB <> 0 ->
      (forall t : R,
        c_lim (fun N => c_sum (fun k => c_mul (psi_char chi_triv (S k)) (abel_step_weight k (sg, t))) N)
              (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t) /\
        c_lim (fun N => c_sum (fun k => c_scale (chebyshev_psi (S k) - INR (S k)) (abel_step_weight k (sg, t))) N)
              (c_sub (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t)
                     (dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t))) /\
      (forall X : nat,
        Rsum_l (map (fun p => (bvcyl_inv_rho (pp_cyl lnB p) * bvcyl_inv_rho (pp_cyl lnB p)) *
                              exp (- 2 * sg * ln (INR p)))
                    (P02b_PrimePositionCylinder.primes_up_to X)) <=
        dirichlet_vm_parseval_energy 1 chi_triv chi_triv_is_dirichlet sg Hsg) /\
      (forall X : nat, (1 <= X)%nat ->
        Rabs (pp_mertens_cesaro_cyl X - ln (INR X)) <= 1 + 2 * ln 2)) /\
   (is_hol_halfplane 0 Z_star Z_star' /\
    is_hol_halfplane 0 eta_val eta_val' /\
    (forall s : C, 0 < fst s -> c_mul (eta_factor s) (Z_star s) = c_mul (c_sub s c_one) (eta_val s)) /\
    (forall q psi, is_hol_halfplane 0 (L_val q psi) (L_deriv_val q psi))) /\
   ((exists B0 B_zfr : R,
       8 <= B0 /\ 0 < B_zfr /\
       forall sg t : R,
         0 < sg < 1 ->
         (exists E : C, c_lim (eta_partial (sg, t)) E /\ c_is_zero E) ->
         3 < Rabs t /\
         let delta := / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9) in
         delta <= sg /\ sg <= 1 - delta) /\
    (forall (q : Z) (phi : Z -> R) (Hq : (1 < q)%Z) (Hprim : is_primitive_phase_char q phi),
       let chi := phase_char_cyl q phi in
       let Hchi := phase_char_cyl_is_dirichlet q phi (proj1 Hprim) in
       (forall sg (Hsg : 1 < sg) t,
         c_lim (fun N => c_sum (fun k => c_mul (psi_char chi (S k)) (abel_step_weight k (sg, t))) N)
               (dirichlet_vm_val (Z.to_nat q) chi Hchi sg Hsg t)) /\
       (forall (s L L' : C),
         in_critical_strip s ->
         c_lim (dirichlet_L_partial chi s) L ->
         c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) (1 - fst s, - snd s)) L' ->
         (c_is_zero L <-> c_is_zero L'))) /\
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
              ~ (exists L, c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L /\ c_is_zero L))))) /\
  (* (2) Euler product, radix-4 & radix-13 Rader prime-power spiking, 3-4-1 positivity *)
  (forall (sg : R) (Hsg : 1 < sg) (lnB : R),
    lnB <> 0 ->
    (forall t : R,
      let Z := dirichlet_L_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      let V := dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      let D := dirichlet_L_deriv_val 1 chi_triv chi_triv_is_dirichlet sg Hsg t in
      V = c_mul (c_sub c_zero D) (c_inv Z) /\
      ~ c_is_zero Z /\
      c_lim (fun P => euler_partial (N09a_PrimeSieveLine.primes_up_to P) (sg, t)) Z) /\
    (forall (p k : nat),
      is_prime_nat p -> (1 <= k)%nat ->
      c_lim (radix4_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
            (c_mul (c_scale (bvcyl_inv_rho (pp_cyl lnB p)) c_one) (c_exp_cyl (- sg * INR k * ln (INR p)) 0)) /\
      c_lim (radix13_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg (bvcyl_inv_rho (pp_cyl lnB (Nat.pow p k))))
            (c_mul (c_scale (bvcyl_inv_rho (pp_cyl lnB p)) c_one) (c_exp_cyl (- sg * INR k * ln (INR p)) 0))) /\
    (forall w : R,
      (forall p k : nat, is_prime_nat p -> (1 <= k)%nat -> w <> INR k * ln (INR p)) ->
      c_lim (radix4_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg w) c_zero /\
      c_lim (radix13_vm_fft_mod_bin0 1 chi_triv chi_triv_is_dirichlet sg Hsg w) c_zero) /\
    (forall theta : R,
      0 <= 3 * fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg 0) +
           4 * fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg theta) +
               fst (dirichlet_vm_val 1 chi_triv chi_triv_is_dirichlet sg Hsg (2 * theta)))) /\
  (* (3) Unconditional beta = 1 prime-cylinder boundaries & Shor prime rigidity *)
  ((forall (q_n : nat) (phi_q c_q : R),
      0 < phi_q ->
      pp_wedge_hyp q_n phi_q c_q 1 /\ PrimeStackShtukaGrayClash q_n phi_q c_q 1) /\
   (forall (p a m : Z),
      Z.prime p -> (0 < m)%Z -> res_eq p (a ^ (2 * m)) 1%Z ->
      res_eq p (a ^ m) 1%Z \/ res_eq p (a ^ m) (- 1)%Z)) /\
  (* (4) Spectral Cayley S^1 critical-line characterization & discretization obstructions *)
  ((forall (W : Z) (gs : list Z) (alpha : R) (s : C),
      (1 <= W)%Z -> gs <> [] -> in_critical_strip s ->
      let gamma := u_sign_mirror - fst s in
      let r2    := c_norm2 (cayley_S1 (hp_strip_lam s)) in
      let r2m   := c_norm2 (cayley_S1 (hp_strip_lam (1 - fst s, snd s))) in
      r2m * r2 = 1 /\
      (fst s = 1 / 2 <-> r2 = 1 /\ gamma = 0) /\
      (1 / 2 < fst s <-> 1 < r2 /\ gamma < 0) /\
      (fst s < 1 / 2 <-> r2 < 1 /\ 0 < gamma) /\
      Rabs gamma < 1 / 2) /\
   ((exists sg_star : R,
       1 / 2 < sg_star < 1 /\
       dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat = (0, 0) /\
       ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0))) /\
    ((forall d j p s, (2 <= p)%nat -> 0 < fst s -> ~ c_is_zero (selberg_local_factor d j p s)) /\
     (forall d p, (5 <= d)%nat -> (2 <= p)%nat ->
        0 < prime_sum_inner (selberg_coeff_a d) (selberg_coeff_b d) [p])) /\
    (let d := 7 / 2 in
       3 < d /\ (forall n : nat, INR n <> d) /\
       selberg_zero_density_exp d (1 - 1 / d) = 1) /\
    (forall phi Vr Vi Vr_s Vi_s s t,
       cf_gauss_K (l_conf_field phi Vr Vi Vr_s Vi_s) s t = 0 /\
       christoffel2 (cf_metric_field (l_conf_field phi Vr Vi Vr_s Vi_s)) s t i0 i0 i0 = - Vr s t))).
Proof.
  split; [exact prime_cylinder_spectral_unconditional_bridge |].
  split; [exact zeta_log_deriv_euler_prime_cylinder_bridge |].
  split.
  - split.
    + intros q_n phi_q c_q Hphi.
      exact (conj (pp_wedge_hyp_unconditional_at_beta_1 q_n phi_q c_q Hphi)
                  (psgc_multi_prime_clash_unconditional_at_beta_1 q_n phi_q c_q Hphi)).
    + exact shor_prime_no_nontrivial_split.
  - split; [exact spectral_offline_defect_characterization |
            exact rh_is_a_discretization_problem_over_inputs_and_function].
Qed.

(** ========================================================================= *)
(** 2. PILLAR 2: 8-WAY [<->] EQUIVALENCE RING OF CONDITIONAL FRONTIERS        *)
(** ========================================================================= *)

Lemma pp_sum_half_cancel_implies_no_prime_blowup :
  forall (q : Z) (c_q : R),
    pp_sum_beta_cancel (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2) ->
    forall eps : R, 0 < eps ->
      ~ ns_blowup_dual_pinpoint (prime_compact_field_eps q c_q eps).
Proof.
  intros q c_q Hcancel eps Heps Hblow.
  destruct (Hcancel eps Heps) as [C0 [HC0 Hbd]].
  destruct (proj2 (prime_gain_eps_blowup_iff_ns_blowup_dual q c_q eps) Hblow C0)
    as [X [HX Hgt]].
  pose proof (Hbd X HX) as Hrem.
  unfold prime_erh_gain_eps, prime_rem_q in Hgt.
  unfold pp_prime_rem_cyl in Hrem.
  assert (Hmul :
    Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) *
      exp ((1 / 2 - eps) * ln (INR X)) <=
    C0 * exp ((1 / 2 - 1 + eps) * ln (INR X)) * exp ((1 / 2 - eps) * ln (INR X)))
    by (apply Rmult_le_compat_r; [left; apply exp_pos | exact Hrem]).
  rewrite Rmult_assoc, <- exp_plus in Hmul.
  replace ((1 / 2 - 1 + eps) * ln (INR X) + (1 / 2 - eps) * ln (INR X)) with 0 in Hmul by field.
  rewrite exp_0, Rmult_1_r in Hmul.
  lra.
Qed.

Theorem master_rh_erh_grh_frontier_equivalence_ring :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R) (d : nat -> Z),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    (forall X : nat, (1 <= X)%nat -> (Z.of_nat X | d X)%Z /\ d X <> 0%Z) ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    let F := pp_sum_beta_cancel q_n phi_q c_q beta in
    (F <-> Hdec_beta_prop q_n phi_q c_q beta) /\
    (F <-> pp_wedge_hyp q_n phi_q c_q beta) /\
    (F <-> pp_gray_discrepancy_bound q_n phi_q c_q beta G) /\
    (F <-> PrimeStackShtukaGrayClash q_n phi_q c_q beta) /\
    (F <-> OppositeExcessPolyhedronEmpty q_n phi_q c_q beta) /\
    (F <-> ForcedBetaBoundary q phi c_q beta) /\
    (F <-> shor_prime_ineq_erh_hyp q_n phi_q c_q beta d).
Proof.
  intros q phi c_q beta C_G G d Hq Hprim Hbeta HCG HG Hd q_n phi_q F.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  pose proof (pp_sum_beta_cancel_rebase_and_Hdec q_n phi_q c_q beta Hphi_pos ltac:(lra)) as H1.
  pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel q_n phi_q c_q beta) as H2.
  pose proof (proj1 (gray_spiral_discrepancy_iff_pp_wedge q_n phi_q c_q beta C_G G HCG HG)) as H3.
  pose proof (proj1 (psgc_multi_prime_clash_iff_wedge q_n phi_q c_q beta)) as H4.
  pose proof (proj1 (proj2 (opposite_excess_empty_iff_clash_and_erh q phi c_q beta C_G G Hq Hprim Hbeta HCG HG))) as H5.
  destruct (shor_prime_ineq_erh_closure q phi c_q beta d Hq Hprim Hbeta Hd) as [_ [_ [Hsh_w [Hsh_f _]]]].
  split; [exact H1 |].
  split; [tauto |].
  split; [tauto |].
  split; [tauto |].
  split; [tauto |].
  split; [tauto | tauto].
Qed.

(** ========================================================================= *)
(** 3. PILLAR 3: UNIFIED CONDITIONAL DISCHARGE OF ALL ROUTES & ANTI-CHEAT     *)
(** ========================================================================= *)

Theorem master_rh_erh_grh_all_routes_discharge_and_converse :
  (* (1) Prime-cylinder sqrt cancellation -> RH + coprime Dirichlet GRH +
         Eisenstein / quadratic / multiquadratic Abelian Dedekind ERH *)
  ((forall q : Z, (1 < q)%Z ->
      exists c_q : R,
        pp_sum_beta_cancel (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2)) ->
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
  (* (2) Universal Witness / Anthropic NS <-> ERH chained route (P120e / P123a) *)
  (forall (W_op : Z) (gs : list Z) (alpha : R),
     (1 <= W_op)%Z -> gs <> [] ->
     (forall q : Z, (1 < q)%Z -> exists c_q : R, forall eps : R, 0 < eps ->
        exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
          DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)) ->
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
  (* (3) OpenAI tensor-geometry conformal L-metric route (P121 / P122a) *)
  (forall (E D V : R -> R -> C) (phi Vr_s Vi_s : R -> R -> R),
     (forall sg t, 0 < sg -> c_lim (eta_partial (sg, t)) (E sg t)) ->
     (forall sg t, 0 < sg -> c_lim (eta_deriv_partial (sg, t)) (D sg t)) ->
     (forall sg t, 1 / 2 < sg <= 2 -> D sg t = c_sub c_zero (c_mul (V sg t) (E sg t))) ->
     eta_connection_bounded_on_rays phi V Vr_s Vi_s ->
     riemann_hypothesis /\ critical_line_eta /\
     (forall s t, cf_gauss_K (eta_conf_field phi V Vr_s Vi_s) s t = 0) /\
     (forall zeta_full : C -> C,
        (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
        (forall s, ~ in_critical_strip s ->
           (~ exists n : nat, s = (- 2 * INR (S n), 0)) -> s <> (1, 0) ->
           ~ c_is_zero (zeta_full s)) ->
        riemann_hypothesis_mathlib_form zeta_full) /\
     (forall s : C, eis_dedekind_strip_zero s ->
        fst s = 1 / 2 \/
        exists L3 : C,
          c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s) L3 /\ c_is_zero L3)) /\
  (* (4) Ramanujan CF step-error decay route (P108q2) *)
  (forall (q : Z) (phi : Z -> R) (c_q beta : R),
     (1 < q)%Z ->
     is_primitive_phase_char q phi ->
     1 / 2 <= beta < 1 ->
     (forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists W : CfPrimeStepWitness q c_q X,
              cf_scale q c_q X W *
              cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
              C0 * exp ((beta - 1 + eps) * ln (INR X))) ->
     (forall s L, beta < fst s ->
        c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
     (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
     (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta)) /\
  (* (5) Anti-cheat non-vacuity converse: ~RH refutes pp_sum_beta_cancel at beta = 1/2 *)
  (forall (q : Z) (phi : Z -> R) (c_q : R),
     (1 < q)%Z ->
     is_primitive_phase_char q phi ->
     ~ riemann_hypothesis ->
     ~ pp_sum_beta_cancel (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2)).
Proof.
  split.
  - intro Hcancel.
    apply (prime_blowup_filter_all_primitive_closes_full_erh 1%Z [1%Z] 1 ltac:(lia) ltac:(discriminate)).
    intros q Hq; destruct (Hcancel q Hq) as [c_q Hc].
    exists c_q; exact (pp_sum_half_cancel_implies_no_prime_blowup q c_q Hc).
  - split; [exact (proj1 usb_analytic_erh_ns_artin_chained_closure) |].
    split; [exact openai_erh_dedekind_tensor_sbp |].
    split; [exact any_cf_step_error_decay_closes_beta_zero_free |].
    intros q phi c_q Hq Hprim Hnot_rh Hcancel.
    destruct (psgc_clash_erh_closure_and_anti_cheat q phi c_q (1 / 2) 0 (fun _ => 0)
                Hq Hprim ltac:(lra) ltac:(lra)
                (fun X _ => ltac:(cbn beta; rewrite Rabs_R0, Rmult_0_l; lra)))
      as [_ [_ [Hcw [_ Hanti]]]].
    apply (Hanti eq_refl Hnot_rh).
    apply (proj2 Hcw).
    exact (proj2 (pp_wedge_hyp_iff_pp_sum_beta_cancel
                    (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2))
                 Hcancel).
Qed.
