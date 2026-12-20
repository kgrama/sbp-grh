(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P115_ConjecturePinpoints.v — Minimal Unproven-Surface Pinpoint Ledger
 *   for P108 (GRH), P109 (ABC), P110 (Roth), P111 (Mordell/Shafarevich/FLT),
 *   and P112 (Shimura Modularity)
 *
 *  Collapses the entire open-conjecture surface of the P108-P112 stack down
 *  to ONE atomic SBP predicate per independent conjecture, proving every
 *  downstream polyhedron, cylinder, and Diophantine theorem unconditionally:
 *    1. GRH ([grh_pinpoint := grh_gray_spectral_pinpoint]):
 *         1 Hermitian operator on an [N04_GrayLine] mirror-paired grid
 *         -> [grh_polyhedron_eps_conjecture] for all [0 <= eps].
 *    2. ABC ([abc_polyhedron_pinpoint]):
 *         1 [P03e] 3-half-space polyhedron feasibility point
 *         <-> [abc_conjecture], AND unconditionally discharges Szpiro,
 *         Shafarevich (genus 1), asymptotic FLT, and Roth for n-th roots.
 *    3. Roth ([roth_polyhedron_pinpoint]):
 *         1 [P03e] 2-half-space polyhedron feasibility point
 *         <-> [roth_statement alpha].
 *    4. Shimura / Ribet ([shimura_level2_pinpoint]):
 *         1 level-2 cusp-form descent point -> prime-exponent FLT ([p >= 5]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Rseries Rpower Lra Lia.
From SBP Require Import N05_ContinuousLine
                        N16_RadicalLine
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
                        P108_Riemann
                        P109_ABC
                        P110_Roth
                        P111_MordellShafarevich
                        P112_ShimuraModularity
                        P113_DiophantineCorollaries.
From SBP Require Export P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints
                        P115c_VariantPinpoints.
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
(** 2. ABC PINPOINT (P03e 3-HALF-SPACE POLYHEDRON)                            *)
(** ========================================================================= *)

Definition abc_polyhedron_pinpoint : Prop :=
  forall eps : R, 0 < eps ->
    exists K : R, 0 < K /\
      forall a b c : nat,
        abc_triple a b c ->
        exists u_a u_b, in_polyhedron (abc_polyhedron_3 K eps a b c) [u_a; u_b].

Theorem abc_pinpoint_iff_abc_conjecture :
  abc_polyhedron_pinpoint <-> abc_conjecture.
Proof.
  split.
  - intros Hpin eps Heps.
    destruct (Hpin eps Heps) as [K [HK Hpoly]].
    exists K. split; [exact HK |].
    intros a b c Htr.
    pose proof (proj1 (abc_polyhedron_3_feasible_iff K eps a b c) (Hpoly a b c Htr)) as Hln.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    rewrite <- (exp_ln (INR c) Hc_pos).
    replace (K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))
      with (exp ((1 + eps) * ln (INR (rad (a * b * c)%nat)) + ln K)).
    + destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity].
    + rewrite exp_plus, exp_ln by exact HK. unfold Rpower. ring.
  - intros Habc eps Heps.
    destruct (Habc eps Heps) as [K [HK Hbnd]].
    exists K. split; [exact HK |].
    intros a b c Htr.
    apply (proj2 (abc_polyhedron_3_feasible_iff K eps a b c)).
    pose proof (Hbnd a b c Htr) as Hle.
    destruct Htr as [Ha [Hb [Hsum _]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    assert (Hln : ln (INR c) <= ln (K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))).
    { destruct Hle as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    rewrite ln_mult in Hln by (try exact HK; unfold Rpower; apply exp_pos).
    unfold Rpower in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** ========================================================================= *)
(** 3. ROTH PINPOINT (P03e 2-HALF-SPACE POLYHEDRON)                           *)
(** ========================================================================= *)

Definition roth_polyhedron_pinpoint (alpha : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall (p : Z) (q : nat),
        (1 <= q)%nat -> alpha <> IZR p / INR q ->
        exists u_err u_q, in_polyhedron (roth_polyhedron_2 alpha p q C0 eps) [u_err; u_q].

Theorem roth_pinpoint_iff_roth_statement : forall alpha : R,
  roth_polyhedron_pinpoint alpha <-> roth_statement alpha.
Proof.
  intros alpha. split.
  - intros Hpin eps Heps.
    destruct (Hpin eps Heps) as [C0 [HC Hpoly]].
    exists C0. split; [exact HC |].
    intros p q Hq Hne.
    pose proof (proj1 (roth_polyhedron_2_feasible_iff alpha p q C0 eps ltac:(lra))
                      (Hpoly p q Hq Hne)) as Hln.
    set (d := Rabs (alpha - IZR p / INR q)) in *.
    assert (Hd_pos : 0 < d) by (unfold d; apply Rabs_pos_lt; intros H0; apply Hne; lra).
    set (E := exp ((2 + eps) * ln (INR q))).
    assert (HE : 0 < E) by (unfold E; apply exp_pos).
    assert (Hexp : exp (ln (/ d) - (2 + eps) * ln (INR q)) <= exp (- ln C0)).
    { destruct Hln as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; right; reflexivity]. }
    unfold Rminus in Hexp.
    rewrite exp_plus, exp_Ropp, exp_Ropp, exp_ln in Hexp by (apply Rinv_0_lt_compat; exact Hd_pos).
    rewrite exp_ln in Hexp by exact HC.
    fold E in Hexp. unfold Rpower. fold E.
    pose proof (Rmult_le_compat_l (C0 * d) (/ d * / E) (/ C0) ltac:(nra) Hexp) as Hm.
    replace (C0 * d * (/ d * / E)) with (C0 / E) in Hm by (field; lra).
    replace (C0 * d * / C0) with d in Hm by (field; lra).
    exact Hm.
  - intros Hroth eps Heps.
    destruct (Hroth eps Heps) as [C0 [HC Hbnd]].
    exists C0. split; [exact HC |].
    intros p q Hq Hne.
    apply (proj2 (roth_polyhedron_2_feasible_iff alpha p q C0 eps ltac:(lra))).
    pose proof (Hbnd p q Hq Hne) as Hle.
    set (d := Rabs (alpha - IZR p / INR q)) in *.
    assert (Hd_pos : 0 < d) by (unfold d; apply Rabs_pos_lt; intros H0; apply Hne; lra).
    set (E := exp ((2 + eps) * ln (INR q))).
    assert (HE : 0 < E) by (unfold E; apply exp_pos).
    unfold Rpower in Hle; fold E in Hle.
    assert (Hinv : / d * / E <= / C0).
    { pose proof (Rmult_le_compat_r (/ (C0 * d)) (C0 / E) d
                    ltac:(left; apply Rinv_0_lt_compat; nra) Hle) as Hm.
      replace (C0 / E * / (C0 * d)) with (/ d * / E) in Hm by (field; lra).
      replace (d * / (C0 * d)) with (/ C0) in Hm by (field; lra).
      exact Hm. }
    assert (Hln : ln (/ d * / E) <= ln (/ C0)).
    { assert (Hl_pos : 0 < / d * / E) by (apply Rmult_lt_0_compat; apply Rinv_0_lt_compat; assumption).
      destruct Hinv as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
    rewrite ln_mult in Hln by (apply Rinv_0_lt_compat; assumption).
    rewrite (ln_Rinv E HE), (ln_Rinv C0 HC) in Hln.
    unfold E in Hln. rewrite ln_exp in Hln. lra.
Qed.

(** ========================================================================= *)
(** 4. MORDELL / SHAFAREVICH / ASYMPTOTIC FLT / ROTH n-TH ROOTS:              *)
(**    ZERO EXTRA POINTS BEYOND [abc_polyhedron_pinpoint]                     *)
(** ========================================================================= *)

Theorem abc_pinpoint_discharges_diophantine_stack :
  abc_polyhedron_pinpoint ->
  (* (a) Roth for every irrational n-th root *)
  (forall m n : nat, (2 <= m)%nat -> (2 <= n)%nat ->
     let alpha := Rpower (INR m) (/ INR n) in
     (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
     roth_polyhedron_pinpoint alpha) /\
  (* (b) Effective Shafarevich (genus 1) *)
  (forall R0 : nat, (1 <= R0)%nat ->
     exists M : R, 0 < M /\
       forall A B : nat,
         (1 <= A)%nat -> (1 <= B)%nat ->
         Nat.gcd (4 * A ^ 3) (27 * B ^ 2) = 1%nat ->
         (rad A * rad B * rad (weierstrass_disc_core A B) <= R0)%nat ->
         INR A <= M /\ INR B <= M) /\
  (* (c) Asymptotic FLT & Fermat P03e polyhedron infeasibility *)
  (exists K N0, 0 < K /\
     forall x y z n : nat,
       (N0 <= n)%nat -> fermat_solution x y z n ->
       ~ (exists u, in_polyhedron (fermat_abc_polyhedron K z n) [u])).
Proof.
  intros Hpin.
  pose proof (proj1 abc_pinpoint_iff_abc_conjecture Hpin) as Habc.
  split; [| split].
  - intros m n Hm Hn alpha Hirr.
    apply (proj2 (roth_pinpoint_iff_roth_statement alpha)).
    exact (abc_implies_roth_nth_root m n Habc Hm Hn Hirr).
  - exact (abc_implies_shafarevich_g1_bounded Habc).
  - exact (mordell_fermat_polyhedron_infeasible Habc).
Qed.

(** ========================================================================= *)
(** 5. SHIMURA / RIBET PINPOINT (LEVEL-2 CUSP-FORM DESCENT)                   *)
(** ========================================================================= *)

Definition shimura_level2_pinpoint : Prop :=
  (forall a b c p : nat,
     Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
     inhabited (Weight2CuspForm 2)) /\
  (Weight2CuspForm 2 -> False).

Theorem shimura_pinpoint_implies_flt_prime :
  shimura_level2_pinpoint ->
  forall a b c p : nat,
    Z.prime (Z.of_nat p) -> (5 <= p)%nat -> ~ fermat_solution a b c p.
Proof.
  intros [Hdesc Hdim2] a b c p Hp Hp5 Hsol.
  destruct (Hdesc a b c p Hp Hp5 Hsol) as [f].
  exact (Hdim2 f).
Qed.

(** ========================================================================= *)
(** 6. UNIVERSAL POINCARE RICCI-FLOW EQUIVALENCE FOR EVERY P03e PINPOINT      *)
(** ========================================================================= *)

(** Every [P03e] polyhedron pinpoint across [P108]-[P116b] is unconditionally
    equivalent to the existence of a Poincare discrete Ricci-flow contraction
    pinching its half-space violation defects to 0. *)
Theorem universal_poincare_polyhedron_pinch :
  forall H pt,
  in_polyhedron H pt <->
  exists c R0, polyhedron_ricci_contracted c R0 H pt.
Proof.
  exact in_polyhedron_iff_exists_ricci_contraction.
Qed.

(** Universal Pinpoint Substitution / Transport:
    if every half-space defect of [H2] at [pt2] is dominated by [M] times some
    half-space defect of [H1] at [pt1] (with [0 <= M]), then ANY Poincare
    Ricci-flow contraction solving [H1] substitutes directly for [H2] with
    rescaled initial radius [M * R0], discharging [in_polyhedron H2 pt2]. *)
Theorem ricci_pinpoint_substitute :
  forall (c R0 M : R) (H1 H2 : list HalfSpace) (pt1 pt2 : list R),
  0 <= M ->
  polyhedron_ricci_contracted c R0 H1 pt1 ->
  Forall (fun hs2 => exists hs1, In hs1 H1 /\ hs_defect hs2 pt2 <= M * hs_defect hs1 pt1) H2 ->
  polyhedron_ricci_contracted c (M * R0) H2 pt2 /\ in_polyhedron H2 pt2.
Proof.
  intros c R0 M H1 H2 pt1 pt2 HM [Hc0 [Hc1 [HR0 Hall1]]] Hdom.
  assert (Hrc2 : polyhedron_ricci_contracted c (M * R0) H2 pt2).
  { repeat split; try assumption; [nra |].
    induction Hdom as [| hs2 rest [hs1 [Hin Hle]] Hrest IH]; constructor; [| exact IH].
    intro k.
    rewrite Forall_forall in Hall1.
    pose proof (Hall1 hs1 Hin k) as Hk.
    unfold ricci_flow_iter in *.
    apply Rle_trans with (M * hs_defect hs1 pt1); [exact Hle |].
    replace (pow (1 - c) k * (M * R0)) with (M * (pow (1 - c) k * R0)) by ring.
    apply Rmult_le_compat_l; [exact HM | exact Hk]. }
  split; [exact Hrc2 | exact (ricci_flow_pinches_polyhedron c (M * R0) H2 pt2 Hrc2)].
Qed.

(** ========================================================================= *)
(** 7. P113 DIOPHANTINE & FULL-EXPONENT FLT SUBSTITUTION BRIDGES              *)
(** ========================================================================= *)

(** Substituting [abc_polyhedron_pinpoint] also discharges Effective Thue,
    Hall / Mordell curve height bounds, and Fermat-Catalan finiteness
    (via [P113_DiophantineCorollaries]). *)
Theorem abc_pinpoint_discharges_thue_hall_fc :
  abc_polyhedron_pinpoint ->
  (* (a) Effective Thue *)
  (forall (m n : nat) (k : R),
     (2 <= m)%nat -> (3 <= n)%nat -> 0 < k ->
     let alpha := Rpower (INR m) (/ INR n) in
     (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
     exists Qmax : R, 0 < Qmax /\
       forall (p q : nat), (1 <= q)%nat ->
         Rabs (INR p ^ n - INR m * INR q ^ n) <= k ->
         INR q <= Qmax) /\
  (* (b) Hall / Mordell curve y^2 = x^3 + k *)
  (exists K : R, 0 < K /\
     forall x y : nat,
       (1 <= x)%nat -> (1 <= y)%nat ->
       Nat.gcd x y = 1%nat -> (x ^ 3 <> y ^ 2)%nat ->
       let M := Nat.max (x ^ 3) (y ^ 2) in
       let k := if Nat.ltb (x ^ 3) (y ^ 2) then (y ^ 2 - x ^ 3)%nat else (x ^ 3 - y ^ 2)%nat in
       Rpower (INR M) (7 / 72) <= K * Rpower (INR k) (13 / 12)) /\
  (* (c) Fermat-Catalan *)
  (forall p q r : nat,
     (2 <= p)%nat -> (2 <= q)%nat -> (2 <= r)%nat ->
     / INR p + / INR q + / INR r < 1 ->
     exists K : R, 0 < K /\
       let delta := 1 - (/ INR p + / INR q + / INR r) in
       forall x y z : nat,
         (1 <= x)%nat -> (1 <= y)%nat -> (1 <= z)%nat ->
         Nat.gcd x y = 1%nat -> (x ^ p + y ^ q = z ^ r)%nat ->
         Rpower (INR (z ^ r)) (delta / 2) <= K).
Proof.
  intros Hpin.
  pose proof (proj1 abc_pinpoint_iff_abc_conjecture Hpin) as Habc.
  split; [| split].
  - intros m n k Hm Hn Hk alpha Hirr.
    exact (abc_implies_effective_thue m n k Habc Hm Hn Hk Hirr).
  - exact (abc_implies_mordell_hall_bound Habc).
  - exact (abc_implies_fermat_catalan_bounded Habc).
Qed.

(** Full-exponent FLT substitution: [shimura_level2_pinpoint] together with
    [n = 3] and [n = 4] discharges FLT for ALL exponents [n >= 3]. *)
Theorem shimura_pinpoint_and_34_implies_flt_all :
  (forall x y z, ~ fermat_solution x y z 3) ->
  (forall x y z, ~ fermat_solution x y z 4) ->
  shimura_level2_pinpoint ->
  forall x y z n, (3 <= n)%nat -> ~ fermat_solution x y z n.
Proof.
  intros H3 H4 Hshim.
  apply flt_3_4_and_primes_ge_5_implies_all_ge_3; [exact H3 | exact H4 |].
  exact (shimura_pinpoint_implies_flt_prime Hshim).
Qed.

(** ========================================================================= *)
(** 8. CLOSING THE POINCARE CONTRACTION HALF ACROSS ALL P115 / a / b / c      *)
(** ========================================================================= *)

Theorem abc_poincare_sub_discharges_abc :
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       forall a b c : nat, abc_triple a b c ->
         exists c_r R0 u_a u_b,
           polyhedron_ricci_contracted c_r R0 (abc_polyhedron_3 K eps a b c) [u_a; u_b]) ->
  abc_conjecture.
Proof.
  intros Hrc. apply (proj1 abc_pinpoint_iff_abc_conjecture).
  intros eps Heps. destruct (Hrc eps Heps) as [K [HK Htr]].
  exists K. split; [exact HK |].
  intros a b c Habc. destruct (Htr a b c Habc) as [c_r [R0 [u_a [u_b Hp]]]].
  exists u_a, u_b. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_a; u_b] Hp).
Qed.

Theorem roth_poincare_sub_discharges_roth :
  forall alpha : R,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q ->
         exists c_r R0 u_err u_q,
           polyhedron_ricci_contracted c_r R0 (roth_polyhedron_2 alpha p q C0 eps) [u_err; u_q]) ->
  roth_statement alpha.
Proof.
  intros alpha Hrc. apply (proj1 (roth_pinpoint_iff_roth_statement alpha)).
  intros eps Heps. destruct (Hrc eps Heps) as [C0 [HC Hpq]].
  exists C0. split; [exact HC |].
  intros p q Hq Hne. destruct (Hpq p q Hq Hne) as [c_r [R0 [u_err [u_q Hp]]]].
  exists u_err, u_q. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_err; u_q] Hp).
Qed.

Theorem class_groups_poincare_sub_discharges_bound :
  forall hR_of D_of,
  (forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
         exists c_r R0 u_hR u_D,
           polyhedron_ricci_contracted c_r R0
             (brauer_siegel_polyhedron (hR_of k) (D_of k) C0 eps) [u_hR; u_D]) ->
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 < C0 /\
      forall k : nat, 0 < hR_of k -> 1 <= D_of k ->
        hR_of k <= C0 * Rpower (D_of k) (1 / 2 + eps).
Proof.
  intros hR_of D_of Hrc.
  apply (proj1 (class_groups_pinpoint_iff_bound hR_of D_of)).
  intros eps Heps. destruct (Hrc eps Heps) as [C0 [HC Hk]].
  exists C0. split; [exact HC |].
  intros k H1 H2. destruct (Hk k H1 H2) as [c_r [R0 [u_hR [u_D Hp]]]].
  exists u_hR, u_D. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_hR; u_D] Hp).
Qed.

Theorem lang_silverman_poincare_sub_discharges_lower :
  forall (is_non_tors : nat -> nat -> Prop) h_hat Delta,
  (exists c c2 : R, 0 < c /\
     forall E P : nat, is_non_tors E P ->
       exists c_r R0 u_h u_D,
         polyhedron_ricci_contracted c_r R0
           (lang_silverman_polyhedron (h_hat E P) (Delta E) c c2) [u_h; u_D]) ->
  exists c c2 : R, 0 < c /\
    forall E P : nat, is_non_tors E P -> c * ln (Delta E) + c2 <= h_hat E P.
Proof.
  intros is_non_tors h_hat Delta Hrc.
  apply (proj1 (lang_silverman_pinpoint_iff_height_lower is_non_tors h_hat Delta)).
  destruct Hrc as [c [c2 [Hc HP]]].
  exists c, c2. split; [exact Hc |].
  intros E P Hnt. destruct (HP E P Hnt) as [c_r [R0 [u_h [u_D Hp]]]].
  exists u_h, u_D. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_h; u_D] Hp).
Qed.

Theorem bmy_poincare_sub_discharges_chern_ineq :
  forall (is_gt : nat -> Prop) c1_sq c2,
  (forall S : nat, is_gt S ->
     exists c_r R0 u_1 u_2,
       polyhedron_ricci_contracted c_r R0 (bmy_chern_polyhedron (c1_sq S) (c2 S)) [u_1; u_2]) ->
  forall S : nat, is_gt S -> c1_sq S <= 3 * c2 S.
Proof.
  intros is_gt c1_sq c2 Hrc.
  apply (proj1 (bmy_pinpoint_iff_inequality is_gt c1_sq c2)).
  intros S HS. destruct (Hrc S HS) as [c_r [R0 [u_1 [u_2 Hp]]]].
  exists u_1, u_2. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_1; u_2] Hp).
Qed.

(** Covers Bombieri-Lang Heights, Effective Faltings, and Zilber-Pink Heights. *)
Theorem height_ceiling_poincare_sub_discharges_bound :
  forall hP B c_r R0 u : R,
  polyhedron_ricci_contracted c_r R0 (height_ceiling_polyhedron hP B) [u] ->
  hP <= B.
Proof.
  intros hP B c_r R0 u Hrc.
  apply (proj1 (height_ceiling_polyhedron_feasible_iff hP B)).
  exists u. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u] Hrc).
Qed.

(** Covers all 12 P115c variants (Vojta, ABC Fields/Relative, Ridout, Subspace,
    Erdos-Szemeredi, Szpiro Sharp, Uniform/Sharp/Plane-Curve Mordell). *)
Theorem slope_polyhedron_2_poincare_sub_discharges_bound :
  forall y x m b c_r R0 u_y u_x : R,
  0 <= m ->
  polyhedron_ricci_contracted c_r R0 (slope_polyhedron_2 y x m b) [u_y; u_x] ->
  y <= m * x + b.
Proof.
  intros y x m b c_r R0 u_y u_x Hm Hrc.
  apply (proj1 (slope_polyhedron_2_feasible_iff y x m b Hm)).
  exists u_y, u_x. exact (ricci_flow_pinches_polyhedron c_r R0 _ [u_y; u_x] Hrc).
Qed.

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

(** ========================================================================= *)
(** 7. MOVING DAMPED CONVEX-RELAXATION & BLIND FEJER PROJECTION FOR P115      *)
(** ========================================================================= *)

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
