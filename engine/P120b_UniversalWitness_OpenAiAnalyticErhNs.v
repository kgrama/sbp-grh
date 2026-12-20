(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120b_UniversalWitness_OpenAiAnalyticErhNs.v — Universal 4-Piece SBP Solver
 *   Instantiations for OpenAI Top Frontiers & Alpoge #20:
 *     1. Quasi-RH 7/8 & Uniform Siegel Zero Exclusion (OpenAI #1-#2)
 *     2. Extended Riemann Hypothesis & 3D Unforced NS Bridge (OpenAI #3 / Alpoge #20)
 *        + Unconditional Re(s) > 1 Abel-Ray & chi_5 Sieve Affine Witnesses
 *     3. 3D Navier-Stokes Complete 3-Phase Witness: Affine Contraction,
 *        Semicritical/Plastic Band, and Supercritical Blow-Up vs Projective Rebase
 *     4. Yang-Mills Mass Gap Witness via Gray-Mirror Kuttaka + Stueckelberg + Cutkosky
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Rseries Ranalysis1 Lra Lia.
Import ListNotations.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N05_ContinuousLine N09_RadialDecayLine
                        N15_VonMangoldtLine N25_LogDerivRayLine N26_ComplexPrimitiveLine
                        N32_TwoReadingsSolversLine P00R_CylinderEquivalence
                        P85e_EulerSieve P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87o_QuadraticDirichletCylinder P87ad1_GraySpectralPinpoint
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108q_RamanujanCfPrimeRemainder
                        P108r_SevenEighthsSaturationProbe
                        P108s_FiniteConductorIdealChar P108t_PrimitiveConductorGrhDescent
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality P116j_UnforcedNsErhEmbodiment
                        P118b_ErhDiscretizationDependence P119a_DualReadingMemMat2Frontier
                        P120_UniversalSolverWitness.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. OPENAI #1-#2: QUASI-RH 7/8 SYMMETRIC CONFINEMENT & SIEGEL ZERO GAP     *)
(** ========================================================================= *)

Definition siegel_gap_usb (c : R) : UniversalSolverBase :=
  mk_std_usb
    (Z * R)
    (fun '(p, beta) => cyl_finite beta (ln (IZR p)))
    (fun _ => c)
    (fun t => pos_guard (let '(p, beta) := t in (1 - beta) * ln (IZR p)))
    (pos_guard_nondeg (Z * R) (fun _ => c) (fun '(p, beta) => (1 - beta) * ln (IZR p))).

Theorem usb_7_8_quasi_rh_and_siegel_closure :
  (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) ->
  (forall (p : Z), Z.prime p -> (3 <= p)%Z ->
     forall (beta : R) (L : C),
       7 / 8 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L -> ~ c_is_zero L) ->
  (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
  (exists c : R, 0 < c /\
     DomainAffineWitness (siegel_gap_usb c)
       (fun '(p, beta) =>
          Z.prime p /\ (3 <= p)%Z /\ 0 < beta /\ beta < 1 /\
          exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L /\ c_is_zero L) /\
     forall (p : Z) (beta : R) (L : C),
       Z.prime p -> (3 <= p)%Z -> 0 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L -> c_is_zero L ->
       c <= (1 - beta) * ln (IZR p)).
Proof.
  intros Heta78 Hdir78.
  split; [exact (quasi_rh_7_8_implies_symmetric_strip_confinement Heta78) |].
  destruct (uniform_7_8_zero_free_implies_siegel_gap Hdir78) as [c [Hc_pos Hgap]].
  exists c; split; [exact Hc_pos | split].
  - apply daw_of_le.
    intros [p beta] [Hp [Hp3 [Hb0 [Hb1 [L [Hlim Hz]]]]]].
    pose proof (Hgap p Hp Hp3 beta L Hb0 Hb1 Hlim Hz) as Hbd.
    assert (Hp3R : 3 <= IZR p) by (replace 3 with (IZR 3) by (cbn [IZR]; ring); apply IZR_le; exact Hp3).
    assert (Hlnp : 0 < ln (IZR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hden_pos : 0 < (1 - beta) * ln (IZR p)) by nra.
    cbn [usb_P usb_Q_den siegel_gap_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    repeat split; [lra | exact Hden_pos | exact Hbd].
  - intros p beta L Hp Hp3 Hb0 Hb1 Hlim Hz.
    exact (Hgap p Hp Hp3 beta L Hb0 Hb1 Hlim Hz).
Qed.

(** ========================================================================= *)
(** 2. OPENAI #3 & ALPOGE #20: ERH VIA UNFORCED 3D NS & N25 RAY WITNESS       *)
(** ========================================================================= *)

Definition erh_prime_usb (q : Z) (c_q eps nu lam1 C_S : R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun X => cyl_finite (ln (Rmax 1 (prime_erh_gain_eps q c_q eps X))) 0)
    (prime_erh_gain_eps q c_q eps)
    (fun _ => pos_guard (nu * lam1 / C_S))
    (pos_guard_nondeg nat (prime_erh_gain_eps q c_q eps) (fun _ => nu * lam1 / C_S)).

Lemma erh_prime_usb_witness_iff_omega :
  forall (q : Z) (c_q eps nu lam1 C_S : R),
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  (DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat) <->
   forall X : nat, (1 <= X)%nat ->
     prime_unforced_omega q c_q eps X <= ns_instability_omega nu lam1 C_S).
Proof.
  intros q c_q eps nu lam1 C_S Hnu Hlam HCS.
  assert (Hthr_pos : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
  split.
  - intros W X HX.
    destruct (usb_affine_witness_enstrophy_confinement
                (erh_prime_usb q c_q eps nu lam1 C_S)
                (fun n => (1 <= n)%nat)
                (prime_unforced_omega q c_q eps) nu lam1 C_S Hnu Hlam HCS
                ltac:(intros n _; split; [| split];
                      [exact (prime_unforced_omega_nonneg q c_q eps n)
                      | cbn [usb_P erh_prime_usb mk_std_usb]; symmetry; exact (prime_unforced_sqrt q c_q eps n)
                      | cbn [usb_Q_den erh_prime_usb mk_std_usb]; exact (pos_guard_eq _ Hthr_pos)])
                W) as [Hpt _].
    exact (proj1 (Hpt X HX)).
  - intro Hbd.
    apply daw_of_le.
    intros X HX.
    cbn [usb_P usb_Q_den erh_prime_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hthr_pos.
    pose proof (prime_erh_gain_eps_nonneg q c_q eps X) as Hnn.
    pose proof (Hbd X HX) as Hle.
    destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
    assert (Hsq : prime_erh_gain_eps q c_q eps X <= nu * lam1 / C_S).
    { rewrite <- Hsqs, <- (prime_unforced_sqrt q c_q eps X).
      apply sqrt_le_1_alt; exact Hle. }
    repeat split; assumption.
Qed.

Theorem usb_erh_witness_iff_unforced_ns_and_closes_full_erh :
  (* Forward: DomainAffineWitness on erh_prime_usb across all primitive moduli closes full ERH & HP *)
  ((forall (W_op : Z) (gs : list Z) (alpha : R),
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
   (forall (q : Z) (phi : Z -> R) (c_q : R) (W_op : Z) (gs : list Z) (alpha : R),
      (1 < q)%Z -> is_primitive_phase_char q phi -> (1 <= W_op)%Z -> gs <> [] ->
      (forall eps : R, 0 < eps ->
         exists nu lam1 C_S : R, 0 < nu /\ 0 < lam1 /\ 0 < C_S /\
           DomainAffineWitness (erh_prime_usb q c_q eps nu lam1 C_S) (fun X => (1 <= X)%nat)) ->
      forall s : C, in_critical_strip s -> eta_zero s ->
        u_closed_to_S1 (fst s) = (-1, 0) /\
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
        exists (V_op : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
          (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
          snd lam = 0 /\ s = (u_sign_mirror, fst lam))) /\
  (* Converse: ~ critical_line_eta flips kuttaka_rebase off the affine chart and launches ODE blow-up *)
  (forall (q : Z) (phi : Z -> R) (c_q : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> (~ critical_line_eta) ->
     exists eps : R, 0 < eps /\
       forall (nu lam1 C_S : R), 0 < nu -> 0 < lam1 -> 0 < C_S ->
         exists X : nat, (1 <= X)%nat /\
           let Omega0 := prime_unforced_omega q c_q eps X in
           kuttaka_rebase_is_affine (usb_P (erh_prime_usb q c_q eps nu lam1 C_S) X)
                                    (usb_Q_den (erh_prime_usb q c_q eps nu lam1 C_S) X) = false /\
           ns_fold_omega nu lam1 C_S < Omega0 /\
           ns_instability_omega nu lam1 C_S < Omega0 /\
           exists ens_ode : R -> R,
             ens_ode 0 = Omega0 /\ ns_blowup_dual_pinpoint ens_ode).
Proof.
  destruct unforced_ns_erh_equivalence_and_converse as [[Hfwd Hhp] Hconv].
  split; [split |].
  - intros W_op gs alpha HW Hgs Hwit.
    apply (Hfwd W_op gs alpha HW Hgs).
    intros q Hq; destruct (Hwit q Hq) as [c_q Hc]; exists c_q; intros eps Heps.
    destruct (Hc eps Heps) as [nu [lam1 [C_S [Hnu [Hlam [HCS W]]]]]].
    exists nu, lam1, C_S; repeat split; try assumption.
    exact (proj1 (erh_prime_usb_witness_iff_omega q c_q eps nu lam1 C_S Hnu Hlam HCS) W).
  - intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hwit.
    apply (Hhp q phi c_q W_op gs alpha Hq Hprim HW Hgs).
    intros eps Heps; destruct (Hwit eps Heps) as [nu [lam1 [C_S [Hnu [Hlam [HCS W]]]]]].
    exists nu, lam1, C_S; repeat split; try assumption.
    exact (proj1 (erh_prime_usb_witness_iff_omega q c_q eps nu lam1 C_S Hnu Hlam HCS) W).
  - intros q phi c_q Hq Hprim Hncl.
    destruct (Hconv q phi c_q Hq Hprim Hncl) as [eps [Heps Hbr]].
    exists eps; split; [exact Heps | intros nu lam1 C_S Hnu Hlam HCS].
    destruct (Hbr nu lam1 C_S Hnu Hlam HCS)
      as [X [HX [Hfold [Hstar [_ [_ [ens_ode [Hens0 [Hblow _]]]]]]]]].
    exists X; split; [exact HX |].
    assert (Hthr_pos : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
    assert (Hflip : kuttaka_rebase_is_affine (usb_P (erh_prime_usb q c_q eps nu lam1 C_S) X)
                                             (usb_Q_den (erh_prime_usb q c_q eps nu lam1 C_S) X) = false).
    { cbn [usb_P usb_Q_den erh_prime_usb mk_std_usb].
      rewrite pos_guard_eq by exact Hthr_pos.
      destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
      assert (Hgt : nu * lam1 / C_S < prime_erh_gain_eps q c_q eps X).
      { rewrite <- Hsqs, <- (prime_unforced_sqrt q c_q eps X).
        apply sqrt_lt_1_alt; split; [unfold ns_instability_omega; nra | exact Hstar]. }
      unfold kuttaka_rebase_is_affine.
      rewrite (Rabs_pos_eq (prime_erh_gain_eps q c_q eps X) (prime_erh_gain_eps_nonneg q c_q eps X)).
      rewrite (Rabs_pos_eq (nu * lam1 / C_S) ltac:(lra)).
      destruct (Rle_lt_dec (prime_erh_gain_eps q c_q eps X) (nu * lam1 / C_S)); [lra | reflexivity]. }
    repeat split; try assumption.
    exists ens_ode; exact (conj Hens0 Hblow).
Qed.

(** Unconditional [Re(s) > 1] Abel-ray witness & [chi_5] Euler sieve non-vanishing. *)
Definition abel_ray_usb (L_val S_p : R) : UniversalSolverBase :=
  mk_std_usb
    R
    (fun sg => cyl_finite (ln sg) 0)
    (fun _ => Rabs L_val)
    (fun sg => pos_guard ((2 * ln 2) * sg * S_p))
    (pos_guard_nondeg R (fun _ => Rabs L_val) (fun sg => (2 * ln 2) * sg * S_p)).

Theorem usb_unconditional_abel_ray_and_chi5_sieve :
  (forall sg : R, 1 < sg ->
     exists L S_p : R,
       Un_cv (Rsum_nat (fun k => von_mangoldt (S k) * radial_decay sg k)) L /\
       Un_cv (Rsum_nat (radial_decay sg)) S_p /\
       0 < S_p /\
       DomainAffineWitness (abel_ray_usb L S_p) (fun u => u = sg)) /\
  (exists sg_star : R,
     1 / 2 < sg_star < 1 /\
     c_is_zero (dirichlet_L_partial (qleg_cyl 5%Z) (sg_star, 0) 3%nat) /\
     ~ c_is_zero (euler_sieve_denom [3%nat; 2%nat] (qleg_cyl 5%Z) (sg_star, 0))).
Proof.
  split.
  - intros sg Hsg.
    destruct (von_mangoldt_abel_ray_unconditional sg Hsg) as [L [S_p [HL [HSp Hbd]]]].
    assert (HS_pos : 0 < S_p).
    { assert (H1 : 0 < radial_decay sg 0%nat) by (unfold radial_decay; apply exp_pos).
      assert (Hnn : forall k : nat, 0 <= radial_decay sg k) by (intro k; apply radial_decay_nonneg).
      assert (Hge : forall N : nat, radial_decay sg 0%nat <= Rsum_nat (radial_decay sg) (S N)).
      { intro N; replace (radial_decay sg 0%nat) with (Rsum_nat (radial_decay sg) 1%nat) by (cbn [Rsum_nat]; ring);
          apply Rsum_nat_mono; [exact Hnn | lia]. }
      destruct (Rlt_le_dec 0 S_p) as [| Hle]; [assumption | exfalso].
      destruct (HSp (radial_decay sg 0%nat / 2) ltac:(lra)) as [N HN].
      pose proof (HN (S N) ltac:(lia)) as Hd; pose proof (Hge N) as Hg.
      unfold R_dist in Hd; rewrite Rabs_pos_eq in Hd by lra; lra. }
    assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hden_pos : 0 < (2 * ln 2) * sg * S_p)
      by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [lra | lra] | exact HS_pos]).
    exists L, S_p; split; [exact HL | split; [exact HSp | split; [exact HS_pos |]]].
    apply daw_of_le; intros u ->.
    cbn [usb_P usb_Q_den abel_ray_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hden_pos.
    repeat split; [apply Rabs_pos | exact Hden_pos | exact Hbd].
  - destruct (erh_solution_depends_on_how_discretized 0 1%Z [1%Z] 1 0 1 ltac:(lia) ltac:(discriminate) ltac:(lra))
      as [_ [[sg_star [H12 [_ [_ [Hz Hnz]]]]] _]].
    exists sg_star; exact (conj H12 (conj Hz Hnz)).
Qed.

(** ========================================================================= *)
(** 3. OPENAI #4: 3D NAVIER-STOKES COMPLETE 3-PHASE WITNESS                   *)
(** ========================================================================= *)

Definition ns_riccati_usb (nu B C x0 M0 : R) : UniversalSolverBase :=
  mk_std_usb
    R
    (fun t => cyl_finite (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) 0)
    (fun t => Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0))
    (fun _ => pos_guard (M0 + 1))
    (pos_guard_nondeg R
       (fun t => Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0))
       (fun _ => M0 + 1)).

Definition ns_enstrophy_usb (nu lam1 C_S : R) : UniversalSolverBase :=
  mk_std_usb
    R
    (fun Om => cyl_finite (ln (Rmax 1 Om)) 0)
    sqrt
    (fun _ => pos_guard (nu * lam1 / C_S))
    (pos_guard_nondeg R sqrt (fun _ => nu * lam1 / C_S)).

Theorem usb_ns_three_phase_complete_witness :
  (* Phase 1 (No Blow-Up / Riccati Affine Witness): smooth NS regularity & global contraction *)
  (forall (nu B C x0 : R), 0 < nu -> 0 < B -> 0 < C ->
     let M0 := Rabs (nl_solver_exact (ln C) (ln B)) + Rabs (x0 - nl_solver_exact (ln C) (ln B)) in
     let E0 := nl_riccati_root B C in
     let E_ric := fun t : R => E0 * exp (- 2 * nu * t) in
     let D_ric := fun t : R => (E0 - E0 * exp (- 2 * nu * t)) / (2 * nu) in
     let ens := fun t : R => Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) in
     DomainAffineWitness (ns_riccati_usb nu B C x0 M0) (fun _ => True) /\
     ns_regularity_pinpoint nu E0 E_ric D_ric ens /\
     ~ ns_blowup_dual_pinpoint ens) /\
  (* Phase 2 & 3 on 3D enstrophy: semicritical/plastic affine band vs supercritical chart-flip blow-up *)
  (forall (nu lam1 C_S : R), 0 < nu -> 0 < lam1 -> 0 < C_S ->
     let U := ns_enstrophy_usb nu lam1 C_S in
     let Om_star := ns_instability_omega nu lam1 C_S in
     let Om_fold := ns_fold_omega nu lam1 C_S in
     (* (2a) Entire dissipative + semicritical/plastic band [0, Om_star] stays on affine chart *)
     DomainAffineWitness U (fun Om => 0 <= Om <= Om_star) /\
     (* (2b) Plastic/semicritical amplification inside [Om_fold, Om_star): rhs < 0 YET gaps grow *)
     (forall Om1 Om2 dt : R,
        Om_fold <= Om1 -> Om1 < Om2 -> Om2 < Om_star -> 0 < dt ->
        ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
        Om2 - Om1 < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1)) /\
     (* (3) Supercritical Omega0 > Om_star flips off affine chart and blows up in finite time,
            while projective kuttaka_rebase stays globally bounded by 1 *)
     (forall Omega0 : R, Om_star < Omega0 ->
        kuttaka_rebase_is_affine (usb_P U Omega0) (usb_Q_den U Omega0) = false /\
        (exists ens_ode : R -> R,
           ens_ode 0 = Omega0 /\
           ns_blowup_dual_pinpoint ens_ode /\
           forall nu' E_0 E D, ~ ns_regularity_pinpoint nu' E_0 E D ens_ode)) /\
     (forall idx : R -> R,
        ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (usb_P U (idx t)) (usb_Q_den U (idx t)))))).
Proof.
  split.
  - intros nu B C x0 Hnu HB HC M0 E0 E_ric D_ric ens.
    destruct (dual_reading_riccati_ns_regularity nu B C x0 Hnu HB HC) as [Hreg [Hnb _]].
    assert (HM0_nn : 0 <= M0) by (unfold M0; pose proof (Rabs_pos (nl_solver_exact (ln C) (ln B)));
                                  pose proof (Rabs_pos (x0 - nl_solver_exact (ln C) (ln B))); lra).
    split; [| exact (conj Hreg Hnb)].
    apply daw_of_le; intros t _.
    cbn [usb_P usb_Q_den ns_riccati_usb mk_std_usb].
    rewrite pos_guard_eq by lra.
    assert (Hbd : Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) <= M0).
    { pose proof (nl_solver_iter_contract (Z.to_nat (up t)) (ln C) (ln B) x0) as Hc.
      pose proof (pow_half_le_1 (Z.to_nat (up t))) as Hp1.
      pose proof (Rabs_pos (x0 - nl_solver_exact (ln C) (ln B))) as Hax.
      assert (Hdiff : Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B))
                      <= Rabs (x0 - nl_solver_exact (ln C) (ln B))) by nra.
      pose proof (Rabs_triang (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B))
                              (nl_solver_exact (ln C) (ln B))) as Htri.
      replace (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B) +
               nl_solver_exact (ln C) (ln B))
        with (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) in Htri by ring.
      unfold M0; lra. }
    repeat split; [apply Rabs_pos | lra | lra].
  - intros nu lam1 C_S Hnu Hlam HCS U Om_star Om_fold.
    assert (Hthr_pos : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
    destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [_ [Hsqs _]].
    split; [| split; [| split]].
    + apply daw_of_le; intros Om [HOm0 HOmle].
      unfold U; cbn [usb_P usb_Q_den ns_enstrophy_usb mk_std_usb].
      rewrite pos_guard_eq by exact Hthr_pos.
      assert (Hsq : sqrt Om <= nu * lam1 / C_S)
        by (rewrite <- Hsqs; apply sqrt_le_1_alt; exact HOmle).
      repeat split; [apply sqrt_pos | exact Hthr_pos | exact Hsq].
    + intros Om1 Om2 dt Hf1 H12 H2s Hdt.
      destruct (ns_unforced_fold_contraction_amplification_transition nu lam1 C_S Hnu Hlam HCS)
        as [_ [_ [_ [_ Hamp]]]].
      destruct (Hamp Om1 Om2 dt Hf1 H12 H2s Hdt) as [_ [Hneg Hgrow]].
      exact (conj Hneg Hgrow).
    + intros Omega0 Hsup.
      assert (Hflip : kuttaka_rebase_is_affine (usb_P U Omega0) (usb_Q_den U Omega0) = false).
      { unfold U; cbn [usb_P usb_Q_den ns_enstrophy_usb mk_std_usb].
        rewrite pos_guard_eq by exact Hthr_pos.
        assert (Hgt : nu * lam1 / C_S < sqrt Omega0)
          by (rewrite <- Hsqs; apply sqrt_lt_1_alt; split; [unfold Om_star, ns_instability_omega; nra | exact Hsup]).
        unfold kuttaka_rebase_is_affine.
        rewrite (Rabs_pos_eq (sqrt Omega0) (sqrt_pos Omega0)), (Rabs_pos_eq (nu * lam1 / C_S) ltac:(lra)).
        destruct (Rle_lt_dec (sqrt Omega0) (nu * lam1 / C_S)); [lra | reflexivity]. }
      split; [exact Hflip |].
      destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Omega0 Hnu Hlam HCS Hsup)
        as [_ [_ [_ [_ [Hens0 [_ [_ [Hblow Hnoreg]]]]]]]].
      eexists; split; [| split; [exact Hblow | exact Hnoreg]]; exact Hens0.
    + exact (proj2 (proj2 (usb_projective_always_bounded U))).
Qed.

(** ========================================================================= *)
(** 4. OPENAI #5: YANG-MILLS MASS GAP AFFINE WITNESS                          *)
(** ========================================================================= *)

Definition ym_usb (v0 alpha : R) : UniversalSolverBase :=
  mk_std_usb
    R
    (fun E1 => cyl_finite E1 0)
    (fun _ => Rmax 0 (v0 + alpha))
    (fun E1 => pos_guard E1)
    (pos_guard_nondeg R (fun _ => Rmax 0 (v0 + alpha)) (fun E1 => E1)).

Theorem usb_ym_mass_gap_witness :
  forall (W : Z) (gs : list Z) (v0 alpha s xi gamma : R),
  (1 <= W)%Z -> gs <> [] -> 0 < v0 + alpha -> 0 < alpha -> 0 < gamma ->
  s - (v0 - alpha) <> 0 -> s - xi * (v0 - alpha) <> 0 ->
  let H := cf_kuttaka_op W alpha (fun _ => v0) in
  let f_minus : Z -> C := fun g => (if Z.ltb g (not_msb W g) then 1 else -1, 0) in
  let E0 : C := (v0 - alpha, 0) in
  DomainAffineWitness (ym_usb v0 alpha) (fun E1 => v0 + alpha <= E1) /\
  ym_mass_gap_pinpoint (gray_mirror_grid W gs) H f_minus E0 (fun _ E1 => v0 + alpha <= fst E1) /\
  stueckelberg_resolvent s (fst E0) xi = (1 - xi) * (fst E0) / ((s - fst E0) * (s - xi * fst E0)) /\
  0 < cutkosky_disc s (fst E0 + 2 * alpha) gamma.
Proof.
  intros W gs v0 alpha s xi gamma HW Hgs Hva Ha Hg Hs1 Hs2 H f_minus E0.
  split.
  - apply daw_of_le; intros E1 HE1.
    cbn [usb_P usb_Q_den ym_usb mk_std_usb].
    rewrite pos_guard_eq by lra.
    assert (Hmx : Rmax 0 (v0 + alpha) = v0 + alpha) by (apply Rmax_right; lra).
    rewrite Hmx.
    repeat split; lra.
  - exact (stueckelberg_cutkosky_ym_mass_gap_witness W gs v0 alpha s xi gamma HW Hgs Ha Hg Hs1 Hs2).
Qed.
