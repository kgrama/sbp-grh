(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* ============================================================================
 * P108q_RamanujanCfPrimeRemainder.v — Ramanujan CF Convergence, Direct
 *   CF-Step-Error to Prime-Remainder Linkage, and GRH / RH Resolution Facade
 *
 * ZERO admits. ZERO custom axioms (only Stdlib.Logic.Classical).
 * ZERO Parameters. ZERO vm_compute.
 *
 * Re-exports [P108q1_RamanujanCfStepCore], [P108q2_CfGrhRhResolution], and
 * [P108q3_CfHeterodyneWitnesses], and proves Sections 6–8:
 *   Section 6: Beta = 7/8 quasi-RH strip & Siegel real-zero gap via CF decay.
 *   Section 7: Unified [P108d2] Three-CF collar, two-sided heterodyne CF & [P03g].
 *   Section 8: Quantitative scale-X CF target vs unconditional polylog collar gap.
 * ============================================================================ *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import
  N01_SignMirrorLine N05_ContinuousLine N13a_KuttakaSolverLine
  N13b_RamanujanCFLine N13c_RamanujanExpPadeLine N13e_DTupleKuttakaLine
  N15_VonMangoldtLine N26_ComplexPrimitiveLine N28b_AtanhCFLimit N29_CurveLine
  P00R_CylinderEquivalence P03e_HalfSpacePolyhedron P03g_RigidCollisionStructure
  P85d_HeterodyneDifference P85f_ComplexDirichlet P85f1_ComplexSeriesCore
  P85n_PrimeRemainderAbel P87ac_VonMangoldtHetCF P87ad1_GraySpectralPinpoint
  P87ae2_StripWeilCollarCF P87am3_DirichletPolylogBounds
  P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
  P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder P87t_RamanujanCFError
  P108a1_EtaStripRealMirror P108a_RiemannStripEta P108d1_GrhPolyhedronBounds
  P108d2_GrhChebyshevThreeCF P108e_GrhLayerContracts P108g_ErhComparisonBridge
  P108h_CfKuttakaSpectralOp P108j_OpenAiAnalyticPort P108n_HilbertPolyaCircleClosure
  P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier.
From SBP Require Export P108q1_RamanujanCfStepCore
                        P108q2_CfGrhRhResolution
                        P108q3_CfHeterodyneWitnesses.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 6: Beta = 7/8 Quasi-RH Strip & Siegel Real-Zero Gap via CF Decay
 * ============================================================================ *)

Theorem cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness q c_q X,
             cf_scale q c_q X W *
             cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
             C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ->
    (forall s L, 7 / 8 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
    (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
    ((3 <= q)%Z ->
     forall (beta : R) (L : C),
       0 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) (beta, 0)) L ->
       c_is_zero L ->
       (1 / 8) * ln 3 <= (1 - beta) * ln (IZR q)).
Proof.
  intros q phi c_q Hq Hprim Hcf.
  assert (Hrem : forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        Rabs (prime_rem_q q c_q X) <= C0 * exp ((- (1 / 8) + eps) * ln (INR X))).
  { intros eps Heps; destruct (Hcf eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 | intros X HX].
    destruct (Hbd X HX) as [W HW].
    eapply Rle_trans; [exact (cf_links_prime_rem q c_q X W) | exact HW]. }
  destruct (prime_remainder_7_8_decay_closes_quasi_rh_strip q phi c_q Hq Hprim Hrem)
    as [Hdir [Heta Hconf]].
  split; [exact Hdir | split; [exact Heta | split; [exact Hconf |]]].
  intros Hq3 beta L Hb0 Hb1 Hlim Hz.
  assert (Hble : beta <= 7 / 8).
  { destruct (Rle_lt_dec beta (7 / 8)) as [Hle | Hgt]; [exact Hle |].
    exfalso; exact (Hdir (beta, 0) L ltac:(cbn [fst]; exact Hgt) Hlim Hz). }
  assert (Hln3 : 0 < ln 3) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hln_le : ln 3 <= ln (IZR q)).
  { apply ln_le_compat; [lra | replace 3 with (IZR 3) by (cbn [IZR]; lra); apply IZR_le; exact Hq3]. }
  nra.
Qed.

Theorem uniform_7_8_zero_free_implies_siegel_gap :
  (forall (p : Z), Z.prime p -> (3 <= p)%Z ->
     forall (beta : R) (L : C),
       7 / 8 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L -> ~ c_is_zero L) ->
  exists c : R, 0 < c /\
    forall (p : Z), Z.prime p -> (3 <= p)%Z ->
      forall (beta : R) (L : C),
        0 < beta -> beta < 1 ->
        c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L ->
        c_is_zero L ->
        c <= (1 - beta) * ln (IZR p).
Proof.
  intro H78.
  exists ((1 / 8) * ln 3).
  assert (Hln3 : 0 < ln 3) by (rewrite <- ln_1; apply ln_increasing; lra).
  split; [nra |].
  intros p Hp Hp3 beta L Hb0 Hb1 Hlim Hz.
  assert (Hble : beta <= 7 / 8).
  { destruct (Rle_lt_dec beta (7 / 8)) as [Hle | Hgt]; [exact Hle |].
    exfalso; exact (H78 p Hp Hp3 beta L Hgt Hb1 Hlim Hz). }
  assert (Hln_le : ln 3 <= ln (IZR p)).
  { apply ln_le_compat; [lra | replace 3 with (IZR 3) by (cbn [IZR]; lra); apply IZR_le; exact Hp3]. }
  nra.
Qed.

(* ============================================================================
 * Section 7: Unified P108d2 Three-CF Collar, Two-Sided Heterodyne CF & P03g
 * ============================================================================ *)

Theorem qleg_dirichlet_real_zero_collar_step_link :
  forall p : Z,
    Z.prime p ->
    (2 < p)%Z ->
    exists B0_p B1_p delta0 : R,
      8 <= B0_p /\
      0 < B1_p /\
      0 < delta0 /\
      delta0 <= 1 / 8 /\
      (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= delta0 /\
      (forall beta : R, 0 < beta -> beta < 1 ->
         (exists L : C,
            c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L /\
            c_is_zero L) ->
         (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= 1 - beta).
Proof.
  intros p Hp Hp2.
  destruct riemann_dirichlet_three_cf_kuttaka_collar as [_ [_ [_ [_ Hqleg]]]].
  destruct (Hqleg p Hp Hp2) as [B0_p [B1_p [HB0 [HB1 Hfor]]]].
  pose proof (Hfor 0) as Ht0.
  cbv zeta in Ht0.
  set (u0 := dirichlet_height_cf_u p 0) in *.
  set (D0 := B0_p + B1_p * pow (ln ((1 + u0) / (1 - u0))) 9) in *.
  set (C0 := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D0) 1) in *.
  set (delta0 := rm12 C0 / rm22 C0) in *.
  destruct Ht0 as [_ [[Hd_pos [Hd_18 Hd_pow]] Hexcl]].
  replace (Rabs 0 + 3) with 3 in Hd_pow by (rewrite Rabs_R0; lra).
  exists B0_p, B1_p, delta0.
  repeat split; [exact HB0 | exact HB1 | exact Hd_pos | exact Hd_18 | exact Hd_pow |].
  intros beta Hb0 Hb1 [L [Hlim Hz]].
  destruct (Rle_lt_dec beta (1 - delta0)) as [Hle | Hgt].
  - eapply Rle_trans; [exact Hd_pow | lra].
  - exfalso.
    apply (Hexcl beta ltac:(lra)).
    exists L; split; [exact Hlim | exact Hz].
Qed.

Theorem two_sided_heterodyne_three_cf_collar_unified :
  (* 1. P108d2 unconditional two-sided Chebyshev force polyhedron *)
  (forall (d : Z) (q X : nat),
     (1 <= q)%nat -> (1 <= X)%nat ->
     let B := (2 * ln (INR X) + 1) * INR X + 1 in
     exists x_star,
       length x_star = 4%nat /\
       in_polyhedron (grh_force_polyhedron_2sided B 1 1 (chebyshev_prog_remainder d q X)) x_star) /\
  (* 2. Two-sided Ramanujan Mobius CF Un_cv for prime_remainder (all signs) *)
  (forall (d : Z) (q X : nat) (phi_q c_q : R),
     let x := prime_prog_sum d q X in
     let y := ln (INR X) / phi_q + c_q in
     0 < x -> 0 < y ->
     let psi := ln x - ln y in
     let psi_abs := Rabs psi in
     Rmin x y * (exp psi_abs - 1) = Rabs (prime_remainder d q X phi_q c_q) /\
     Un_cv (fun k : nat => y * (ram_exp_mobius psi k - 1))
           (prime_remainder d q X phi_q c_q) /\
     Un_cv (fun k : nat => Rmin x y * (ram_exp_mobius psi_abs k - 1))
           (Rabs (prime_remainder d q X phi_q c_q))) /\
  (* 3. Unconditional Three-CF Kuttaka collar + P03g rigid collision against off-line zeros *)
  ((forall p : Z, Z.prime p -> (2 < p)%Z ->
      exists B0_p B1_p delta0 : R,
        8 <= B0_p /\ 0 < B1_p /\ 0 < delta0 /\ delta0 <= 1 / 8 /\
        (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= delta0 /\
        (forall beta : R, 0 < beta -> beta < 1 ->
           (exists L : C, c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L /\ c_is_zero L) ->
           (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= 1 - beta)) /\
   (forall (q : Z) (phi : Z -> R) (c_q : R)
           (W_fam : forall X : nat, (1 <= X)%nat -> CfPrimeStepWitness q c_q X),
      (1 < q)%Z -> is_primitive_phase_char q phi ->
      forall (theta : R), 1 / 2 <= theta < 1 ->
      ((exists s L, theta < fst s /\
                    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L /\
                    c_is_zero L) \/
       (exists s, in_critical_strip s /\ eta_zero s /\ (theta < fst s \/ fst s < 1 - theta))) ->
      let RC_prime := prime_oscillation_rigid_collision q c_q theta in
      ~ (exists B : R, forall s X, rc_adm RC_prime s X -> rc_coupled_upper RC_prime s X <= B) /\
      forall R_bnd : R, exists (X : nat) (HX : (1 <= X)%nat),
        R_bnd * exp ((theta - 1) * ln (INR X)) <
        cf_scale q c_q X (W_fam X HX) *
        cf_step_err (cf_a q c_q X (W_fam X HX))
                    (cf_b q c_q X (W_fam X HX))
                    (cf_K q c_q X (W_fam X HX)))).
Proof.
  split; [| split].
  - intros d q X Hq HX.
    destruct (chebyshev_grh_force_unconditional d q X Hq HX) as [x_star [Hlen [Hin _]]].
    exists x_star; exact (conj Hlen Hin).
  - intros d q X phi_q c_q x y Hx Hy psi psi_abs.
    destruct (prime_remainder_heterodyne_ram_exp_cf_cv_two_sided d q X phi_q c_q Hx Hy)
      as [_ [_ [Habs [Hcv_s [_ [Hcv_m _]]]]]].
    exact (conj Habs (conj Hcv_s Hcv_m)).
  - split; [exact qleg_dirichlet_real_zero_collar_step_link |].
    intros q phi c_q W_fam Hq Hprim theta Hth Hzero.
    split.
    + exact (proj2 (zero_oscillation_yields_unbounded_rigid_collision
                      q phi c_q theta Hq Hprim Hth Hzero)).
    + intro R_bnd.
      set (C0 := Rmax 0 R_bnd).
      assert (HC0 : 0 <= C0) by (unfold C0; apply Rmax_l).
      destruct Hzero as [Hzd | Hze].
      * destruct (dirichlet_zero_forces_prime_oscillation
                    q phi c_q theta Hq Hprim Hth Hzd C0 HC0 1%nat) as [X [HX Hgt]].
        exists X, HX.
        assert (Hrb : R_bnd <= C0) by (unfold C0; apply Rmax_r).
        assert (Hexp_pos : 0 < exp ((theta - 1) * ln (INR X))) by apply exp_pos.
        eapply Rle_lt_trans.
        -- apply Rmult_le_compat_r; [lra | exact Hrb].
        -- eapply Rlt_le_trans; [exact Hgt | exact (cf_links_prime_rem q c_q X (W_fam X HX))].
      * destruct (eta_off_strip_zero_forces_prime_oscillation
                    q phi c_q theta Hq Hprim Hth Hze C0 HC0 1%nat) as [X [HX Hgt]].
        exists X, HX.
        assert (Hrb : R_bnd <= C0) by (unfold C0; apply Rmax_r).
        assert (Hexp_pos : 0 < exp ((theta - 1) * ln (INR X))) by apply exp_pos.
        eapply Rle_lt_trans.
        -- apply Rmult_le_compat_r; [lra | exact Hrb].
        -- eapply Rlt_le_trans; [exact Hgt | exact (cf_links_prime_rem q c_q X (W_fam X HX))].
Qed.

(* ============================================================================
 * Section 8: Quantitative Scale-X CF Target vs Unconditional Polylog Collar Gap
 * ============================================================================ *)

Theorem ram_exp_cf_step_beats_scale_X_target :
  forall (s C0 beta : R) (X : nat),
    0 < s ->
    0 < C0 ->
    (1 <= X)%nat ->
    exists K_X : nat,
      Rabs (ram_exp_C s (S K_X) - ram_exp_C s K_X) < C0 * exp ((beta - 1) * ln (INR X)) /\
      Rabs (ram_exp_mobius s (S K_X) - ram_exp_mobius s K_X) < C0 * exp ((beta - 1) * ln (INR X)).
Proof.
  intros s C0 beta X Hs HC0 _.
  set (target := C0 * exp ((beta - 1) * ln (INR X))).
  assert (Htgt : 0 < target) by (unfold target; apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
  destruct (proj1 ramanujan_cfs_step_errors_converge_to_zero s Hs) as [_ [Hlat [_ Hmob]]].
  destruct (Hlat target Htgt) as [N1 HN1].
  destruct (Hmob target Htgt) as [N2 HN2].
  exists (Nat.max N1 N2).
  pose proof (HN1 (Nat.max N1 N2) (Nat.le_max_l N1 N2)) as H1.
  pose proof (HN2 (Nat.max N1 N2) (Nat.le_max_r N1 N2)) as H2.
  unfold R_dist in H1, H2; rewrite Rminus_0_r, Rabs_Rabsolu in H1, H2.
  exact (conj H1 H2).
Qed.

Lemma pow_ge_base_of_ge_1 :
  forall (x : R) (k : nat), (1 <= k)%nat -> 1 <= x -> x <= pow x k.
Proof.
  intros x k Hk Hx; destruct k as [| k']; [lia |].
  cbn [pow]; pose proof (pow_ge_1_R x k' Hx) as Hpow.
  replace x with (x * 1) at 1 by ring; apply Rmult_le_compat_l; lra.
Qed.

Theorem polylog_collar_vs_power_saving_gap :
  forall (c_col beta : R),
    0 < c_col ->
    beta < 1 ->
    exists T0 : R,
      0 < T0 /\
      forall t : R,
        T0 <= Rabs t ->
        c_col / pow (ln (Rabs t + 3)) 9 < 1 - beta.
Proof.
  intros c_col beta Hc Hbeta.
  assert (Hgap : 0 < 1 - beta) by lra.
  assert (Hrat : 0 < c_col / (1 - beta)) by (apply Rdiv_lt_0_compat; lra).
  set (M := Rmax 1 (c_col / (1 - beta)) + 1).
  assert (HM1 : 1 < M) by (unfold M; pose proof (Rmax_l 1 (c_col / (1 - beta))); lra).
  assert (HM_rat : c_col / (1 - beta) < M)
    by (unfold M; pose proof (Rmax_r 1 (c_col / (1 - beta))); lra).
  exists (exp M); split; [apply exp_pos |].
  intros t Ht.
  assert (Hln_gt : M < ln (Rabs t + 3)).
  { rewrite <- (ln_exp M); apply ln_increasing; [apply exp_pos | lra]. }
  assert (Hpow_gt : M < pow (ln (Rabs t + 3)) 9).
  { eapply Rlt_le_trans; [exact Hln_gt |].
    apply pow_ge_base_of_ge_1; [lia | lra]. }
  assert (Hpow_pos : 0 < pow (ln (Rabs t + 3)) 9) by lra.
  apply (Rmult_lt_reg_r (pow (ln (Rabs t + 3)) 9) _ _ Hpow_pos).
  replace (c_col / pow (ln (Rabs t + 3)) 9 * pow (ln (Rabs t + 3)) 9) with c_col by (field; lra).
  apply (Rmult_lt_reg_l (/ (1 - beta))); [apply Rinv_0_lt_compat; exact Hgap |].
  replace (/ (1 - beta) * c_col) with (c_col / (1 - beta)) by (field; lra).
  replace (/ (1 - beta) * ((1 - beta) * pow (ln (Rabs t + 3)) 9))
    with (pow (ln (Rabs t + 3)) 9) by (field; lra).
  lra.
Qed.
