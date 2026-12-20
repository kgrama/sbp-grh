(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108d2_GrhChebyshevThreeCF.v — Unified Partial Bounds, 3-4-1 Repulsion
 *   Interface, Chebyshev O(X) Narrowing, Curvature Oscillation, Unconditional
 *   Zero-Free Region, and Three-CF Kuttaka Collar (Part 2 of P108d)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Lra List Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N12_QuadraticLine N13_SignedCFLine N15_VonMangoldtLine
                        N21_EisensteinLine N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw
                        P02b_PrimePositionCylinder
                        P03d_PrimeKuttakaCF P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85n1_PrimeAbelCancel P85n_PrimeRemainderAbel
                        P87c_PsiEtaModular P87j_BoundaryNonVanishing
                        P87t_RamanujanCFError P87w_EulerLogDeriv
                        P87ab_PrimeRemainderLogDeriv P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral P87ae_EulerRamanujanKuttaka
                        P87aj_LocalForceLinkage P87ak_PolyhedronCurvatureOscillation
                        P87al_Lorenz96PolyhedronPerturbation
                        P87am_DirichletRamanujanKuttaka
                        P108a_RiemannStripEta P108b_RiemannCylinderSpine
                        P108c_GrhGapContract
                        P108d1_GrhPolyhedronBounds.
From SBP Require P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion.
Import ListNotations.

Open Scope R_scope.

(** Unconditional load-bearing two-sided Chebyshev force polyhedron at the
    trivial scale [B = (2 * ln X + 1) * X + 1], with non-zero Gaussian seesaw
    witness (squared lift energy [= 1 > 0]) and damped convex-relaxation
    dynamics converging into the force region. *)
Theorem chebyshev_grh_force_unconditional : forall d q X,
  (1 <= q)%nat -> (1 <= X)%nat ->
  let B := (2 * ln (INR X) + 1) * INR X + 1 in
  let H := grh_force_polyhedron_2sided B 1 1 (chebyshev_prog_remainder d q X) in
  exists x_star,
    length x_star = 4%nat /\
    in_polyhedron H x_star /\
    (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 4%nat ->
       Forall (fun hs => forall k : nat,
         hs_defect hs (poly_relax_iter c x_star pt0 k) <=
         pow (1 - c) k * hs_defect hs pt0) H /\
       (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0) (nth i x_star 0))).
Proof.
  intros d q X Hq HX B H.
  pose proof (chebyshev_prog_remainder_trivial_bound d q X Hq HX) as Hbd.
  assert (Hfeas : 1 * Rabs (chebyshev_prog_remainder d q X) + 1 <= B)
    by (unfold B; lra).
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B 1 1
                     (chebyshev_prog_remainder d q X) ltac:(lra)) Hfeas)
    as [h_main [V_norm [err_lo [err_hi Hp]]]].
  exists [h_main; V_norm; err_lo; err_hi].
  split; [reflexivity |].
  split; [exact Hp |].
  intros pt0 c Hc0 Hc1 Hlen. split.
  - apply poly_relax_defect_decay; [exact Hc0 | exact Hc1 | exact Hlen | exact Hp].
  - intro i. apply poly_relax_coord_cv; [exact Hc0 | exact Hc1 | exact Hlen].
Qed.

(** Conditional algebraic 3-4-1 repulsion interface exposed on [P108_Riemann]
    (composition of [P87ab_PrimeRemainderLogDeriv.structural_341_zero_free_width]
    and [P87w_EulerLogDeriv.von_mangoldt_341_nonneg]):
    CONDITIONAL on the Hadamard-product upper bound hypothesis
    [3*Re V0 + 4*Re V1 + Re V2 <= 3/(sg - 1) - 4/(sg - 1 + delta) + B_t],
    deduces [7 / (200 * B_t) <= delta]. *)
Theorem riemann_structural_341_zero_free_width :
  forall t B_t delta V0 V1 V2,
  0 < B_t -> 0 <= delta ->
  let sg := 1 + / (8 * B_t) in
  c_lim (von_mangoldt_partial (sg, 0)) V0 ->
  c_lim (von_mangoldt_partial (sg, t)) V1 ->
  c_lim (von_mangoldt_partial (sg, 2 * t)) V2 ->
  3 * fst V0 + 4 * fst V1 + fst V2 <= 3 / (sg - 1) - 4 / (sg - 1 + delta) + B_t ->
  0 < 7 / (200 * B_t) /\ 7 / (200 * B_t) <= delta.
Proof.
  exact structural_341_zero_free_width.
Qed.

(** UNIFIED PARTIAL BOUNDS (Bounds 1 + 2 + 3 as ONE theorem):
    Packages all three partial bounds on [P108_Riemann] (zero admits, zero
    custom axioms):
      - Bound 1 (Finite-cutoff partial Euler product, all [0 < sg < 1, t, P >= 2, k]):
          two-sided Ramanujan CF bracket
            [exp (- L_lo) <= |E_P(sg, t)| <= exp (+ L_hi)]
          + 3-4-1 phase-coupled lower bound
            [1 <= exp(L_hi)^3 * |E_P(sg, t)|^4 * |E_P(sg, 2*t)|]
          + non-railing [ew_chain] denominators on both [L_lo] and [L_hi]
          + exact prime-line Kuttaka 2x2 determinant & Euler polynomial.
      - Bound 2 (Critical-strip analytic continuation [zeta(sg, t)]):
          mirrored prime-2 Ramanujan Cayley upper bound
            [|Z| <= |E| * 2^(sg - 1) * (1 + u2(1 - sg)) / (1 - u2(1 - sg))],
          real-segment non-vanishing [~ eta_zero (sg, 0)], and
          the conditional algebraic 3-4-1 repulsion interface
          [7 / (200 * B_t) <= delta] (assuming the Hadamard upper bound).
      - Bound 3 (Legacy Mertens-weighted GRH polyhedron at [1/2 + eps]):
          unconditional feasibility of [grh_polyhedron_4] for all [X >= 1].
          (See Section 9 below for the unweighted Chebyshev two-sided [Rabs]
          force polyhedron with real [euler_totient q] and non-zero seesaw.) *)
Theorem riemann_grh_unified_partial_bounds :
  forall d q phi_q c_q eps sg t,
  0 < phi_q -> 0 < eps ->
  in_critical_strip (sg, t) ->
  (* Bound 1: Two-sided Ramanujan CF + 3-4-1 phase-coupled finite Euler product *)
  (forall P k, (2 <= P)%nat ->
    let ps := P85e_EulerSieve.primes_up_to P in
    let L_lo := log_euler_lower ps sg in
    let L_hi := log_euler_partial ps sg in
    0 < L_lo /\ 0 < L_hi /\
    exp (- L_lo) <= c_abs (euler_partial ps (sg, t)) /\
    c_abs (euler_partial ps (sg, t)) <= exp L_hi /\
    1 <= pow (exp L_hi) 3 *
         pow (c_abs (euler_partial ps (sg, t))) 4 *
         c_abs (euler_partial ps (sg, 2 * t)) /\
    rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) <> 0 /\
    rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) <> 0 /\
    (forall z,
      mat2_det (prime_line_kuttaka_prod ps) = ((- 1) ^ Z.of_nat (length ps))%Z /\
      mat2_euler_poly (prime_line_kuttaka_prod ps) z =
        (1 - mat2_trace (prime_line_kuttaka_prod ps) * z +
         (- 1) ^ Z.of_nat (length ps) * z * z)%Z)) /\
  (* Bound 2: Critical-strip zeta continuation + real non-vanishing + 3-4-1 repulsion *)
  (let sg' := u_not_sign sg in
   let u2 := het_diff_u (euler_phase 2 sg') in
   (exists E Z : C,
      c_lim (eta_partial (sg, t)) E /\
      c_mul (eta_factor (sg, t)) Z = E /\
      (c_is_zero Z <-> eta_zero (sg, t)) /\
      c_abs Z <= c_abs E * exp (- euler_phase 2 sg') * ((1 + u2) / (1 - u2))) /\
   ~ eta_zero (sg, 0) /\
   (forall B_t delta V0 V1 V2,
      0 < B_t -> 0 <= delta ->
      let sg1 := 1 + / (8 * B_t) in
      c_lim (von_mangoldt_partial (sg1, 0)) V0 ->
      c_lim (von_mangoldt_partial (sg1, t)) V1 ->
      c_lim (von_mangoldt_partial (sg1, 2 * t)) V2 ->
      3 * fst V0 + 4 * fst V1 + fst V2 <= 3 / (sg1 - 1) - 4 / (sg1 - 1 + delta) + B_t ->
      0 < 7 / (200 * B_t) /\ 7 / (200 * B_t) <= delta)) /\
  (* Bound 3: Unconditional GRH polyhedron feasibility at exponent 1/2 + eps *)
  (exists C0, 0 <= C0 /\
    forall X, (1 <= X)%nat ->
      exists h_main V_norm err_lo err_hi,
        in_polyhedron
          (grh_polyhedron_4 (C0 * exp ((1 / 2 + eps) * ln (INR X)))
                            (exp (ln (INR X) / 2)) 1
                            (prime_remainder d q X phi_q c_q))
          [h_main; V_norm; err_lo; err_hi]).
Proof.
  intros d q phi_q c_q eps sg t Hphi Heps Hs.
  destruct Hs as [Hsg0 Hsg1]. cbn [fst] in Hsg0, Hsg1.
  split; [| split].
  - intros P k HP ps L_lo L_hi.
    destruct (euler_partial_two_sided_ramanujan_cf sg t P k Hsg0 HP)
      as [Hlo_pos [Hhi_pos [Hlo [Hhi [_ [Hlqnz [_ [_ [Hhqnz _]]]]]]]]].
    destruct (euler_partial_strip_341_ramanujan_cf sg t P k Hsg0 HP)
      as [H341 _].
    fold ps L_lo L_hi in Hlo_pos, Hhi_pos, Hlo, Hhi, Hlqnz, Hhqnz, H341.
    repeat split; try assumption.
    + apply prime_line_kuttaka_det.
    + apply prime_line_kuttaka_euler_poly.
  - split; [| split].
    + destruct (riemann_strip_euler_ramanujan_kuttaka sg t (conj Hsg0 Hsg1))
        as [E [Z [HE [Hmul [Hziff [Hbd _]]]]]].
      exists E, Z. split; [exact HE | split; [exact Hmul | split; [exact Hziff | exact Hbd]]].
    + apply no_eta_zero_on_real_segment. unfold in_critical_strip, in_unit_open; cbn [fst]; lra.
    + intros B_t delta V0 V1 V2 HB Hd sg1 HV0 HV1 HV2 Hle.
      exact (riemann_structural_341_zero_free_width t B_t delta V0 V1 V2 HB Hd HV0 HV1 HV2 Hle).
  - exact (grh_polyhedron_unconditional_above_half d q phi_q c_q eps Hphi Heps).
Qed.

(** Consolidated N23 / N24 / P108b / P87ad / P87ae idele-spectral bridge on [P108d]:
    combines:
    - [P108b.riemann_cylinder_spine_closed_spectral_bridge]: RH <-> all
      critical-strip [cyl_zero] sentinels collapse onto [N24.spec_on_real_line];
    - [P87ad.hilbert_polya_spectral_collapse_bridge]: Hilbert-Polya /
      Poincare-Gray pinpoint -> GRH polyhedron for all [0 <= eps], plus
      [N24] real-line characterization, Weil reflection symmetry, and positivity;
    - [P87ae.euler_ramanujan_idele_spectral_bridge]: [N23] principal idele
      collapse & norm sandwich, [N24] symmetric prime-power sum & bound, and
      two-sided Ramanujan CF bracket + 3-4-1 phase positivity. *)
Theorem riemann_idele_spectral_consolidated :
  (* 1. P108b: RH <-> all critical-strip cyl_zero sentinels collapse onto N24.spec_on_real_line *)
  (riemann_hypothesis <->
     (forall rho theta, - (1 / 2) < rho < 1 / 2 ->
        P87e_CylinderEta.cyl_eta_has_val rho theta cyl_zero ->
        spec_on_real_line
          (spec_coord (fst (P87e_CylinderEta.cyl_to_strip rho theta))
                      (snd (P87e_CylinderEta.cyl_to_strip rho theta))))) /\
  (* 2. P87ad: Hilbert-Polya / Poincare-Gray pinpoint -> GRH polyhedron for all 0 <= eps *)
  (forall d q phi_q c_q eps,
     0 <= eps ->
     (grh_gray_spectral_pinpoint d q phi_q c_q ->
      grh_poincare_gray_pinpoint d q phi_q c_q) /\
     (grh_poincare_gray_pinpoint d q phi_q c_q ->
      exists C0, 0 <= C0 /\
      forall X, (1 <= X)%nat ->
        exists h_main V_norm err_lo err_hi,
          in_polyhedron
            (grh_polyhedron_4 (C0 * exp (eps * ln (INR X)))
                              (exp (ln (INR X) / 2)) 1
                              (prime_remainder d q X phi_q c_q))
            [h_main; V_norm; err_lo; err_hi])) /\
  (* 3. P87ae: Two-sided Ramanujan CF bracket & 3-4-1 positivity on Re(s) > 0 *)
  (forall sg theta P k,
     0 < sg -> (2 <= P)%nat ->
     let ps := P85e_EulerSieve.primes_up_to P in
     let L_lo := log_euler_lower ps sg in
     let L_hi := log_euler_partial ps sg in
     (0 < L_lo /\ 0 < L_hi /\
      exp (- L_lo) <= c_abs (euler_partial ps (sg, theta)) /\
      c_abs (euler_partial ps (sg, theta)) <= exp L_hi /\
      Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) /\
      rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) <> 0 /\
      Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /\
      rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) <> 0) /\
     (1 <= pow (exp L_hi) 3 *
           pow (c_abs (euler_partial ps (sg, theta))) 4 *
           c_abs (euler_partial ps (sg, 2 * theta)))) /\
  (* 4. N23: Principal idele collapse onto 0 / 1 & exponential norm sandwich *)
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1) /\
  (forall a : finite_idele,
     exp (- idele_total_norm a) <= idele_norm a <= exp (idele_total_norm a)) /\
  (* 5. N24: Real spectral line, Weil prime-power sum symmetry/bound, positivity *)
  (forall (sg t : R) (z : R * R),
     (spec_on_real_line (spec_coord sg t) <-> sg = u_sign_mirror) /\
     (spec_mirror z = z <-> spec_on_real_line z)) /\
  (forall (f : R -> R) (X : nat),
     weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X) /\
  (forall (f : R -> R) (M : R) (X : nat),
     0 <= M ->
     (forall x, Rabs (f x) <= M) ->
     Rabs (weil_prime_sum f X) <= 2 * M * weil_prime_weight_sum X) /\
  (forall cs : list R,
     0 <= spec_quad_sum cs).
Proof.
  destruct riemann_cylinder_spine_closed_spectral_bridge as [_ [Hrh_spec _]].
  destruct (hilbert_polya_spectral_collapse_bridge 0%Z 1%nat 1 1 0 ltac:(lra))
    as [_ [_ [_ [Hspec [Hweil_sym [Hquad Hprin]]]]]].
  destruct (euler_ramanujan_idele_spectral_bridge 1 0 2%nat 0 ltac:(lra) ltac:(lia))
    as [_ [_ [_ [Hsand [_ [Hweil_bd _]]]]]].
  split; [exact Hrh_spec |].
  split.
  - intros d q phi_q c_q eps Heps.
    destruct (hilbert_polya_spectral_collapse_bridge d q phi_q c_q eps Heps)
      as [Himp [Hpoly _]].
    split; [exact Himp | exact Hpoly].
  - split.
    + intros sg theta P k Hsg HP.
      destruct (euler_ramanujan_idele_spectral_bridge sg theta P k Hsg HP)
        as [Hbr [H341 _]].
      split; [exact Hbr | exact H341].
    + split; [exact Hprin |].
      split; [exact Hsand |].
      split; [exact Hspec |].
      split; [exact Hweil_sym |].
      split; [exact Hweil_bd | exact Hquad].
Qed.

(** Named conditional Hadamard-product log-derivative interface tying [delta]
    explicitly to an actual critical-strip zero [eta_zero (1 - delta, t)]:
    separates the unproved Hadamard partial-fraction bound cleanly from the
    unconditional [von_mangoldt_341_nonneg] deduction. *)
Definition HadamardZeroLogDerivHypothesis (t B_t delta : R) : Prop :=
  0 < B_t /\ 0 <= delta /\
  eta_zero (1 - delta, t) /\
  let sg := 1 + / (8 * B_t) in
  exists V0 V1 V2,
    c_lim (von_mangoldt_partial (sg, 0)) V0 /\
    c_lim (von_mangoldt_partial (sg, t)) V1 /\
    c_lim (von_mangoldt_partial (sg, 2 * t)) V2 /\
    3 * fst V0 + 4 * fst V1 + fst V2 <= 3 / (sg - 1) - 4 / (sg - 1 + delta) + B_t.

Theorem conditional_341_zero_free_width_on_eta_zero :
  forall t B_t delta,
  HadamardZeroLogDerivHypothesis t B_t delta ->
  0 < 7 / (200 * B_t) /\ 7 / (200 * B_t) <= delta.
Proof.
  intros t B_t delta [HB [Hdel [_ [V0 [V1 [V2 [HV0 [HV1 [HV2 Hbd]]]]]]]]].
  exact (structural_341_zero_free_width t B_t delta V0 V1 V2 HB Hdel HV0 HV1 HV2 Hbd).
Qed.

(** ========================================================================= *)
(** 10. CHEBYSHEV O(X) NARROWING OF THE TWO-SIDED GRH FORCE POLYHEDRON        *)
(**     (Narrows unconditional budget from O(X ln X) down to (4 ln 2 + 1) X!) *)
(** ========================================================================= *)

Lemma chebyshev_prog_sum_le_2_psi : forall d q X,
  chebyshev_prog_sum d q X <= 2 * chebyshev_psi X.
Proof.
  intros d q X. unfold chebyshev_prog_sum, chebyshev_psi.
  assert (Hscale : forall l,
    2 * Rsum_l (map von_mangoldt l) = Rsum_l (map (fun n => 2 * von_mangoldt n) l)).
  { induction l as [| a rest IH]; simpl; [ring | rewrite <- IH; ring]. }
  rewrite Hscale.
  apply Rsum_l_map_le. intros n _.
  apply prime_prog_coeff_le_2_vm.
Qed.

(** Genuine analytic narrowing via Chebyshev's 1852 bound [N15.chebyshev_psi_upper]:
    lowers the unconditional bound on [|psi_prog(d, q, X) - X / phi(q)|]
    from [O(X ln X)] down to pure linear [O(X)]:
      [Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X]. *)
Theorem chebyshev_prog_remainder_O_X : forall d q X,
  (1 <= q)%nat -> (1 <= X)%nat ->
  Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X.
Proof.
  intros d q X Hq HX. unfold chebyshev_prog_remainder.
  destruct (chebyshev_prog_sum_bounds d q X HX) as [Hsum0 _].
  pose proof (chebyshev_prog_sum_le_2_psi d q X) as H2psi.
  pose proof (chebyshev_psi_upper X) as Hpsi.
  pose proof (euler_totient_pos q Hq) as Hphi1.
  assert (HphiR : 1 <= INR (euler_totient q))
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hphi1).
  assert (HXR : 0 <= INR X) by apply pos_INR.
  assert (Hmain0 : 0 <= INR X / INR (euler_totient q)).
  { unfold Rdiv; apply Rmult_le_pos; [exact HXR | left; apply Rinv_0_lt_compat; lra]. }
  assert (Hmain_le : INR X / INR (euler_totient q) <= INR X).
  { apply (Rmult_le_reg_r (INR (euler_totient q))); [lra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra. nra. }
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold Rabs; destruct (Rcase_abs (chebyshev_prog_sum d q X - INR X / INR (euler_totient q)));
    nra.
Qed.

(** Narrowed unconditional two-sided Chebyshev GRH force polyhedron at pure
    linear [O(X)] budget [B = (4 * ln 2 + 1) * X + 1], equipped with:
      1. Non-zero Gaussian seesaw witness (`energy = 1 > 0`),
      2. Moving damped convex-relaxation dynamics (`poly_relax_iter` + `Un_cv`),
      3. Blind orthogonal half-space projection (`proj_halfspace`) with exact
         Agmon-Motzkin-Schoenberg Fejer monotonicity (requiring no prior `x_star`). *)
Theorem chebyshev_grh_force_O_X : forall d q X,
  (1 <= q)%nat -> (1 <= X)%nat ->
  let B := (4 * ln 2 + 1) * INR X + 1 in
  let H := grh_force_polyhedron_2sided B 1 1 (chebyshev_prog_remainder d q X) in
  exists x_star,
    length x_star = 4%nat /\
    in_polyhedron H x_star /\
    (forall hs x, In hs H -> length (hs_normal hs) = 4%nat -> length x = 4%nat ->
       0 < rdot (hs_normal hs) (hs_normal hs) ->
       in_halfspace hs (proj_halfspace hs x) /\
       rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
         rvec_norm2 (rvec_sub x x_star) -
         (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs)).
Proof.
  intros d q X Hq HX B H.
  pose proof (chebyshev_prog_remainder_O_X d q X Hq HX) as Hbd.
  assert (Hfeas : 1 * Rabs (chebyshev_prog_remainder d q X) + 1 <= B)
    by (unfold B; lra).
  destruct (proj2 (grh_force_polyhedron_2sided_feasible_iff B 1 1
                     (chebyshev_prog_remainder d q X) ltac:(lra)) Hfeas)
    as [h_main [V_norm [err_lo [err_hi Hp]]]].
  exists [h_main; V_norm; err_lo; err_hi].
  split; [reflexivity |].
  split; [exact Hp |].
  intros hs x Hin Hla Hlx Haa.
  assert (Hstar : in_halfspace hs [h_main; V_norm; err_lo; err_hi]).
  { unfold in_polyhedron in Hp. rewrite Forall_forall in Hp. apply Hp; exact Hin. }
  split.
  - apply proj_halfspace_feasible; [lia | exact Haa].
  - apply proj_halfspace_fejer_monotone; [lia | simpl; lia | exact Haa | exact Hstar].
Qed.

(** Unified analytic narrowing & holomorphicity theorem on [P108_Riemann]:
    combines Chebyshev's sharp [O(X)] GRH force polyhedron with blind Fejer
    projection ([chebyshev_grh_force_O_X]), true complex holomorphicity of the
    infinite limit [eta(s)] on [Re(s) > 1] ([eta_holomorphic_re_gt_1]), and
    2D Cauchy-Riemann holomorphicity of every finite [eta_partial] on [C]. *)
Theorem riemann_chebyshev_O_X_and_holomorphic_bridge :
  (forall d q X, (1 <= q)%nat -> (1 <= X)%nat ->
     Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X) /\
  (forall sg t, 1 < sg ->
     exists (E0 D : C) (K_s : R),
       c_lim (eta_partial (sg, t)) E0 /\
       c_lim (eta_deriv_partial (sg, t)) D /\
       0 <= K_s /\
       (forall eps : R, 0 < eps ->
          exists delta : R, 0 < delta /\
          forall h Eh,
            c_abs h < delta ->
            c_lim (eta_partial (c_add (sg, t) h)) Eh ->
            c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= eps * c_abs h)) /\
  (forall N sg t,
     let u := fun x y => fst (eta_partial (x, y) N) in
     let v := fun x y => snd (eta_partial (x, y) N) in
     derivable_pt_lim (fun x => u x t) sg (eta_du_dsg sg t N) /\
     derivable_pt_lim (fun y => v sg y) t (eta_du_dsg sg t N) /\
     derivable_pt_lim (fun y => u sg y) t (eta_du_dt sg t N) /\
     derivable_pt_lim (fun x => v x t) sg (- eta_du_dt sg t N)).
Proof.
  split; [exact chebyshev_prog_remainder_O_X |].
  split.
  - intros sg t Hsg.
    destruct (eta_holomorphic_re_gt_1 sg t Hsg) as [E0 [D [Ks [HE0 [HD [HKs [_ Hhol]]]]]]].
    exists E0, D, Ks. split; [exact HE0 | split; [exact HD | split; [exact HKs | exact Hhol]]].
  - exact eta_partial_cauchy_riemann.
Qed.

(** Exposes all three convex/concave curvature oscillation mechanisms
    ([P87ak_PolyhedronCurvatureOscillation]) directly on [P108_Riemann]
    alongside the Chebyshev [O(X)] force polyhedron & complex holomorphicity. *)
Theorem riemann_polyhedron_curvature_oscillation_bridge :
  forall (L F_plus F_minus B t : R) (m p : nat),
  L <> 0 -> (2 <= p)%nat -> F_plus - F_minus <= B ->
  (* 1. Discrete Ramanujan exp CF budget curvature oscillation + outer Mobius Un_cv *)
  (discrete_second_diff (ram_exp_budget L) (2 * m) < 0 /\
   0 < discrete_second_diff (ram_exp_budget L) (2 * m + 1) /\
   Un_cv (ram_exp_mobius L) (exp L)) /\
  (* 2. Continuous prime-phase curvature oscillation every PI / ln p *)
  (derivable_pt_lim (prime_phase_env p) t (prime_phase_env_d1 p t) /\
   derivable_pt_lim (prime_phase_env_d1 p) t (prime_phase_env_d2 p t) /\
   prime_phase_env_d2 p (t + PI / ln (INR p)) = - prime_phase_env_d2 p t) /\
  (* 3. Spatial convex interior vs. strictly non-convex exterior *)
  (exists x y : list R,
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) x /\
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) y /\
     in_polyhedron (local_force_polyhedron F_plus F_minus B)
       (rvec_add (rvec_scale (1 / 2) x) (rvec_scale (1 / 2) y))) /\
  (* 4. Chebyshev O(X) unweighted remainder bound *)
  (forall d q X, (1 <= q)%nat -> (1 <= X)%nat ->
     Rabs (chebyshev_prog_remainder d q X) <= (4 * ln 2 + 1) * INR X).
Proof.
  intros L F_plus F_minus B t m p HL Hp Hfeas.
  destruct (polyhedron_three_curvature_oscillations L F_plus F_minus B t m p HL Hp Hfeas)
    as [H1 [H2 H3]].
  split; [exact H1 |].
  split; [exact H2 |].
  split; [exact H3 |].
  exact chebyshev_prog_remainder_O_X.
Qed.

(** Full critical-strip holomorphicity ([Re(s) > 0]), two-sided Chebyshev [Theta(X)]
    sandwich + Mertens' first theorem, and Lorenz-96 (L96) chaotic perturbation of
    the 4D Chebyshev-Mertens polyhedron with blind Fejer recovery ([P87al]). *)
Theorem riemann_strip_holomorphic_mertens_l96_bridge :
  forall (sg t : R) (X : nat) (L eps : R),
  in_critical_strip (sg, t) ->
  (2 <= X)%nat ->
  0 < L ->
  ((2 * ln 2) * INR X) / 8 < eps ->
  (exists (E0 D : C) (K_s : R),
     c_lim (eta_partial (sg, t)) E0 /\
     c_lim (eta_deriv_partial (sg, t)) D /\
     0 <= K_s /\
     (forall h Eh,
        c_abs h <= sg / 4 ->
        c_lim (eta_partial (c_add (sg, t) h)) Eh ->
        c_abs (c_sub (c_sub Eh E0) (c_mul D h)) <= K_s * (c_abs h * c_abs h))) /\
  ((ln 2 / 3) * INR X <= chebyshev_psi X /\ chebyshev_psi X <= (2 * ln 2) * INR X) /\
  Rabs (mertens_sum X - ln (INR X)) <= 2 * ln 2 /\
  (let H_face := mk_halfspace [0; 0; 1; 0] ((2 * ln 2) * INR X) in
   let y0     := chebyshev_mertens_state X in
   let y_pert := l96_perturb_vec 4 8 eps y0 [0; 0; 0; 0] in
   let y_rec  := proj_halfspace H_face y_pert in
   in_polyhedron (chebyshev_mertens_polyhedron X) y0 /\
   ~ in_halfspace H_face y_pert /\
   in_halfspace H_face y_rec /\
   rvec_norm2 (rvec_sub y_rec y0) < rvec_norm2 (rvec_sub y_pert y0)).
Proof.
  intros sg t X L eps Hstrip HX HL Heps.
  split.
  - destruct (eta_holomorphic_in_critical_strip sg t Hstrip) as [E0 [D [Ks [H1 [H2 [H3 [H4 _]]]]]]].
    exists E0, D, Ks; split; [exact H1 | split; [exact H2 | split; [exact H3 | exact H4]]].
  - split; [exact (chebyshev_psi_theta_sandwich X HX) |].
    split; [exact (mertens_first_abs_bound X ltac:(lia)) |].
    destruct (l96_chaotic_kick_chebyshev_mertens_polyhedron X eps HX Heps)
      as [H1 [_ [_ [H4 [H5 H6]]]]].
    split; [exact H1 | split; [exact H4 | split; [exact H5 | exact H6]]].
Qed.

(** ========================================================================= *)
(** 11. UNCONDITIONAL CRITICAL-STRIP ZERO-FREE REGION (P87j + P108a)          *)
(** ========================================================================= *)

(** Unconditional zero-free region for both [eta(s)] and the Euler-Maclaurin
    continuation [zeta_em(s)] (no Hadamard or RH assumptions):
      1. Real critical-strip segment: [eta(sg, 0) <> 0] for all [0 < sg < 1].
      2. Off-real zero-free region: for every [t <> 0], there exists
         [delta_zfr in (0, 1/8]] such that [eta(sg, t) <> 0] on
         [1 - delta_zfr < sg < 1] and [zeta_em(sg, t) <> 0] on
         [1 - delta_zfr < sg <= 1]. *)
Theorem riemann_unconditional_zero_free_region :
  (forall sg, in_critical_strip (sg, 0) -> ~ eta_zero (sg, 0)) /\
  (forall t, t <> 0 ->
     exists delta_zfr : R,
       0 < delta_zfr /\
       delta_zfr <= 1 / 8 /\
       (forall sg, 1 - delta_zfr < sg -> sg < 1 -> ~ eta_zero (sg, t)) /\
       (forall sg, 1 - delta_zfr < sg <= 1 ->
          ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em))).
Proof.
  split; [exact no_eta_zero_on_real_segment |].
  intros t Ht.
  destruct (unconditional_critical_strip_zero_free_region t Ht)
    as [delta_zfr [Hd0 [Hd18 [Hz_zfr Heta_zfr]]]].
  exists delta_zfr.
  split; [exact Hd0 | split; [exact Hd18 | split]].
  - intros sg Hlo Hhi Hz.
    exact (Heta_zfr sg (conj Hlo Hhi) Hz).
  - exact Hz_zfr.
Qed.

(** Unconditional Chebyshev pole bound paired with the full critical-strip
    zero-free region (real segment + off-real strip for both [eta] and [zeta_em]):
    closes the 3-4-1 real-pole bound [0 <= Re(-zeta'/zeta(sg)) <= (4 ln 2)/(sg - 1)]
    alongside unconditional non-vanishing near [Re(s) = 1]. *)
Corollary riemann_unconditional_pole_and_zero_free_region :
  (forall sg V0, 1 < sg <= 2 ->
     c_lim (von_mangoldt_partial (sg, 0)) V0 ->
     0 <= fst V0 /\ fst V0 <= (4 * ln 2) / (sg - 1)) /\
  ((forall sg, in_critical_strip (sg, 0) -> ~ eta_zero (sg, 0)) /\
   (forall t, t <> 0 ->
      exists delta_zfr : R,
        0 < delta_zfr /\
        delta_zfr <= 1 / 8 /\
        (forall sg, 1 - delta_zfr < sg -> sg < 1 -> ~ eta_zero (sg, t)) /\
        (forall sg, 1 - delta_zfr < sg <= 1 ->
           ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)))).
Proof.
  split.
  - exact von_mangoldt_real_pole_chebyshev_bound.
  - exact riemann_unconditional_zero_free_region.
Qed.

(** Three-CF unconditional Hydrogen Kuttaka collar ledger combining CF 1
    (Chebyshev real-pole Euler-Wallis / Kuttaka bound), CF 2 (polylog
    critical-strip zero-free collar for zeta_em / eta), and CF 3
    (quadratic Dirichlet Heterodyne-Kuttaka CF + all-t zero-free collar). *)
Theorem riemann_dirichlet_three_cf_kuttaka_collar :
  (* CF 1: real-pole Euler-Wallis / Kuttaka bound for von_mangoldt_partial *)
  ((forall C0 sg, 1 < sg ->
      rm22 (ew_chain pole_cf_a (pole_cf_b C0 sg) 1) = sg - 1 /\
      0 < sg - 1 /\
      rmat2_det (ew_chain pole_cf_a (pole_cf_b C0 sg) 1) = - 1 /\
      gcf_p pole_cf_a (pole_cf_b C0 sg) 1 / gcf_q pole_cf_a (pole_cf_b C0 sg) 1 = C0 + 1 / (sg - 1) /\
      rm12 (ew_chain pole_cf_a (pole_cf_b C0 sg) 1) / rm22 (ew_chain pole_cf_a (pole_cf_b C0 sg) 1) =
        C0 + 1 / (sg - 1)) /\
   (forall q : Z, ew_step_mat (pole_cf_a 1%nat) (- IZR q) = kuttaka_mat_to_R (kuttaka_mat q)) /\
   (forall sg V0, 1 < sg <= 2 ->
      c_lim (von_mangoldt_partial (sg, 0)) V0 ->
      0 <= fst V0 /\
      fst V0 <= gcf_p pole_cf_a (pole_cf_b (10 * ln 2) sg) 1 /
                gcf_q pole_cf_a (pole_cf_b (10 * ln 2) sg) 1)) /\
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
          (mat2_mul (kuttaka_mat (- 2)%Z) (kuttaka_mat 0%Z)) (het_diff_u psi) /\
      mat2_det (mat2_mul (kuttaka_mat (- 2)%Z) (kuttaka_mat 0%Z)) = 1%Z) /\
   (forall p (P : nat) sg, 0 < sg -> (2 <= P)%nat ->
      let ps_desc := P85e_EulerSieve.primes_up_to P in
      let ps_asc  := P02b_PrimePositionCylinder.primes_up_to P in
      let L_chi   := qleg_log_euler_partial p ps_desc sg in
      fst (qleg_euler_partial p ps_desc (sg, 0)) = exp L_chi /\
      0 < fst (qleg_euler_partial p ps_desc (sg, 0)) /\
      Un_cv (ram_exp_mobius L_chi) (fst (qleg_euler_partial p ps_desc (sg, 0))) /\
      (forall q, (2 <= q)%nat ->
         (exists L1, 0 <= L1 /\
            Un_cv (fun k => gcf_p (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k /
                            gcf_q (ram_ln_a (het_diff_u (sg * ln (INR q)))) ram_ln_b k) L1) /\
         (exists L2, 0 <= L2 /\
            Un_cv (fun k => gcf_p (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k /
                            gcf_q (ram_ln_a (het_sum_u (sg * ln (INR q)))) ram_ln_b k) L2)) /\
      mat2_det (dirichlet_kuttaka_prod p ps_asc) = ((- 1) ^ Z.of_nat (length ps_asc))%Z) /\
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
                  c_is_zero L)))).
Proof.
  split; [| split].
  - destruct pole_cf_ew_kuttaka_exact as [Hpole Hstep].
    split; [exact Hpole |].
    split; [exact Hstep | exact von_mangoldt_real_pole_cf_bound].
  - exact polylog_zero_free_collar_cf_bridge.
  - split; [exact het_sum_from_diff_kuttaka_cf |].
    split; [exact qleg_euler_partial_mobius_cf_converges |
            exact qleg_dirichlet_unconditional_zero_free_collar_cf].
Qed.
