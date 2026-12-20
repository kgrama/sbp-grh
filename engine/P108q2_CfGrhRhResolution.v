(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* ============================================================================
 * P108q2_CfGrhRhResolution.v — Resolving GRH, RH, OAI Comparison &
 *   Hilbert-Polya Circle via Continued Fraction Step Error
 *
 * ZERO admits. ZERO custom axioms (only Stdlib.Logic.Classical).
 * ZERO Parameters. ZERO vm_compute.
 *
 * Factored out of [P108q_RamanujanCfPrimeRemainder]; re-exports
 * [P108q1_RamanujanCfStepCore] and proves Section 3:
 *   CF step-error resolution of [Layer4], 2-sided force polyhedra ([P03e]),
 *   beta zero-free half-planes, Dirichlet GRH, RH ([critical_line_eta],
 *   [riemann_hypothesis], [riemann_hypothesis_mathlib_form]), OpenAI ERH,
 *   4-way Hilbert-Polya circle ([P108n]), IFF with [ErhPrimeGainUpperFrontier],
 *   and the zero-to-CF step-error blowup converse.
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
From SBP Require Export P108q1_RamanujanCfStepCore.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 3: Resolving GRH, RH, OAI Comparison & Hilbert-Polya via CF Step Error
 * ============================================================================ *)

Theorem any_cf_step_error_decay_closes_beta_zero_free :
  forall (q : Z) (phi : Z -> R) (c_q beta : R),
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
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros q phi c_q beta Hq Hprim Hbeta Hcf.
  apply (prime_remainder_beta_decay_closes_beta_zero_free q phi c_q beta Hq Hprim Hbeta).
  intros eps Heps.
  destruct (Hcf eps Heps) as [C0 [HC0 Hbd]].
  exists C0; split; [exact HC0 |].
  intros X HX.
  destruct (Hbd X HX) as [W HW].
  eapply Rle_trans; [exact (cf_links_prime_rem q c_q X W) | exact HW].
Qed.

Theorem any_cf_step_error_resolves_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness q c_q X,
             exp (ln (INR X) / 2) *
             (cf_scale q c_q X W *
              cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
             C0 * exp (eps * ln (INR X))) ->
    (forall eps C0 : R, 0 < eps -> 0 <= C0 ->
       (forall X : nat, (1 <= X)%nat ->
          exists W : CfPrimeStepWitness q c_q X,
            exp (ln (INR X) / 2) *
            (cf_scale q c_q X W *
             cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
            C0 * exp (eps * ln (INR X))) ->
       Layer4_TwistDeterminantContract
         unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
         1%Z (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q eps (C0 + 1) /\
       (forall X : nat, (1 <= X)%nat ->
          exists h_main V_norm err_lo err_hi,
            in_polyhedron
              (grh_force_polyhedron_2sided
                 (C0 * exp (eps * ln (INR X)) + 1)
                 (exp ((1 / 2) * ln (INR X)))
                 1
                 (prime_rem_q q c_q X))
              [h_main; V_norm; err_lo; err_hi])) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hcf.
  assert (Hdecay :
    forall eps : R, 0 < eps ->
      exists C0 : R, 0 <= C0 /\
        forall X : nat, (1 <= X)%nat ->
          Rabs (prime_rem_q q c_q X) <= C0 * exp ((eps - 1 / 2) * ln (INR X))).
  { intros eps Heps.
    destruct (Hcf eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hbd X HX) as [W HW_bd].
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hmul : exp (ln (INR X) / 2) * Rabs (prime_rem_q q c_q X) <=
                   C0 * exp (eps * ln (INR X))).
    { eapply Rle_trans; [| exact HW_bd].
      apply Rmult_le_compat_l; [lra | exact (cf_links_prime_rem q c_q X W)]. }
    apply (Rmult_le_reg_l (exp (ln (INR X) / 2)) _ _ Hm_pos).
    eapply Rle_trans; [exact Hmul |].
    replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
      with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) by ring.
    rewrite <- exp_plus.
    replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) by field.
    lra. }
  destruct (two_sided_decay_closes_grh_and_rh q phi c_q Hq Hprim Hdecay)
    as [Hgrh [Hrh Hml]].
  assert (Hcl : critical_line_eta).
  { intros s Hs Hz; exact (Hrh s Hs Hz). }
  assert (Hfront : ErhPrimeGainUpperFrontier q c_q).
  { intro Hncl; exfalso; exact (Hncl Hcl). }
  destruct (erh_prime_gain_frontier_closes_oai_full_comparison_rh_and_hp
              q phi c_q W_op gs alpha Hq Hprim HW Hgs Hfront)
    as [Hcmp [Hoai [_ [_ [_ Hhp]]]]].
  split.
  - intros eps C0 Heps HC0 Hcf_eps.
    split.
    + apply layer4_of_half_mul_bound; [lra | exact HC0 |].
      intros X HX.
      destruct (Hcf_eps X HX) as [W HW_bd].
      pose proof (cf_links_prime_rem q c_q X W) as Hrem.
      pose proof (exp_pos (ln (INR X) / 2)) as Hm_pos.
      assert (Habs_le : prime_rem_q q c_q X <= Rabs (prime_rem_q q c_q X)) by apply Rle_abs.
      eapply Rle_trans; [| exact HW_bd].
      apply Rmult_le_compat_l; [lra | eapply Rle_trans; [exact Habs_le | exact Hrem]].
    + intros X HX.
      destruct (Hcf_eps X HX) as [W HW_bd].
      pose proof (exp_pos ((1 / 2) * ln (INR X))) as Hm_pos.
      apply (proj2 (grh_force_polyhedron_2sided_feasible_iff
                      (C0 * exp (eps * ln (INR X)) + 1)
                      (exp ((1 / 2) * ln (INR X)))
                      1
                      (prime_rem_q q c_q X) Hm_pos)).
      assert (Heq_m : exp ((1 / 2) * ln (INR X)) = exp (ln (INR X) / 2))
        by (f_equal; field).
      rewrite Heq_m.
      assert (Hmul_rem : exp (ln (INR X) / 2) * Rabs (prime_rem_q q c_q X) <=
                         C0 * exp (eps * ln (INR X))).
      { eapply Rle_trans; [| exact HW_bd].
        apply Rmult_le_compat_l; [lra | exact (cf_links_prime_rem q c_q X W)]. }
      try lra; rewrite (Rmult_comm (Rabs (prime_rem_q q c_q X))); lra.
  - split; [exact Hgrh |].
    split; [exact Hfront |].
    split; [exact Hcmp |].
    split; [exact Hoai |].
    split; [exact Hcl |].
    split; [exact Hrh |].
    split; [exact Hml | exact Hhp].
Qed.

Theorem ramanujan_exp_cf_step_resolves_grh_rh_and_hp :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (s_X : R) (K_X : nat) (S_X : R),
             0 < s_X /\ 0 <= S_X /\
             Rabs (prime_rem_q q c_q X) <= S_X * Rabs (ram_exp_C s_X (S K_X) - ram_exp_C s_X K_X) /\
             exp (ln (INR X) / 2) * S_X * pow (s_X * s_X) (S K_X) <=
             C0 * exp (eps * ln (INR X)) *
             (pow 4 (2 * K_X + 1) * INR (fact K_X) * INR (fact (S K_X)))) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hram.
  destruct (any_cf_step_error_resolves_grh_and_rh q phi c_q W_op gs alpha Hq Hprim HW Hgs)
    as [_ Hrest].
  - intros eps Heps.
    destruct (Hram eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hbd X HX) as (s_X & K_X & S_X & Hs & HS & Hlink & Hnum).
    exists (ram_exp_cf_step_links_prime_rem q c_q X s_X K_X S_X Hs HS Hlink).
    unfold ram_exp_cf_step_links_prime_rem; cbn [cf_scale cf_a cf_b cf_K].
    pose proof (ram_exp_cf_step_factorial_bound s_X K_X Hs) as Hfac.
    assert (Hfk : 0 < INR (fact K_X)) by (apply lt_0_INR, lt_O_fact).
    assert (HfSk : 0 < INR (fact (S K_X))) by (apply lt_0_INR, lt_O_fact).
    assert (H4 : 0 < pow 4 (2 * K_X + 1)) by (apply pow_lt; lra).
    set (D := pow 4 (2 * K_X + 1) * INR (fact K_X) * INR (fact (S K_X))).
    assert (HD : 0 < D)
      by (unfold D; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact H4 | exact Hfk] | exact HfSk]).
    assert (Hm : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    unfold cf_step_err, ram_exp_C in *.
    eapply Rle_trans.
    + apply Rmult_le_compat_l; [lra | apply Rmult_le_compat_l; [exact HS | exact Hfac]].
    + apply (Rmult_le_reg_r D _ _ HD).
      fold D.
      replace (exp (ln (INR X) / 2) * (S_X * (pow (s_X * s_X) (S K_X) / D)) * D)
        with (exp (ln (INR X) / 2) * S_X * pow (s_X * s_X) (S K_X))
        by (field; lra).
      unfold D; exact Hnum.
  - exact Hrest.
Qed.

Theorem ramanujan_ln_cf_step_resolves_grh_rh_and_hp :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists (u_X : R) (K_X : nat) (S_X : R),
             Rabs u_X <= 1 /\ 0 <= S_X /\
             Rabs (prime_rem_q q c_q X) <= S_X * cf_step_err (ram_ln_a u_X) ram_ln_b K_X /\
             exp (ln (INR X) / 2) * (S_X * cf_step_err (ram_ln_a u_X) ram_ln_b K_X) <=
             C0 * exp (eps * ln (INR X))) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hln.
  destruct (any_cf_step_error_resolves_grh_and_rh q phi c_q W_op gs alpha Hq Hprim HW Hgs)
    as [_ Hrest].
  - intros eps Heps.
    destruct (Hln eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hbd X HX) as (u_X & K_X & S_X & Hu & HS & Hlink & Hnum).
    exists (ram_ln_cf_step_links_prime_rem q c_q X u_X K_X S_X Hu HS Hlink).
    unfold ram_ln_cf_step_links_prime_rem; cbn [cf_scale cf_a cf_b cf_K].
    exact Hnum.
  - exact Hrest.
Qed.

Theorem cf_step_error_bounded_iff_prime_erh_gain_frontier :
  forall (q : Z) (c_q : R),
    ErhPrimeGainUpperFrontier q c_q <->
    ((~ critical_line_eta) ->
      exists B : R, forall X : nat, (1 <= X)%nat ->
        exists W : CfPrimeStepWitness q c_q X,
          exp ((1 / 2) * ln (INR X)) *
          (cf_scale q c_q X W *
           cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <= B).
Proof.
  intros q c_q; split.
  - intros Hfront Hncl.
    destruct (Hfront Hncl) as [B HB].
    exists B; intros X HX.
    destruct (prime_rem_to_exact_cf_step_witness q c_q X HX)
      as [W [Ha [Hb [HK [Hsc [_ Hgain]]]]]].
    exists W; rewrite Ha, Hb, HK, Hsc, Rmult_1_l.
    replace ((1 / 2) * ln (INR X)) with (ln (INR X) / 2) by field.
    rewrite Hgain; exact (HB X HX).
  - intros Hcf Hncl.
    destruct (Hcf Hncl) as [B HB].
    exists B; intros X HX.
    destruct (HB X HX) as [W HW].
    unfold prime_erh_gain.
    pose proof (exp_pos ((1 / 2) * ln (INR X))) as Hm.
    eapply Rle_trans; [| exact HW].
    rewrite Rmult_comm.
    apply Rmult_le_compat_l; [lra | exact (cf_links_prime_rem q c_q X W)].
Qed.

Theorem zero_off_line_forces_cf_step_error_blowup :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (W_fam : forall X : nat, (1 <= X)%nat -> CfPrimeStepWitness q c_q X),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall (theta : R), 1 / 2 <= theta < 1 ->
       (exists s L, theta < fst s /\
                    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L /\
                    c_is_zero L) ->
       forall (C0 : R), 0 <= C0 -> forall X0 : nat,
         exists (X : nat) (HX1 : (1 <= X)%nat),
           (X0 <= X)%nat /\
           C0 * exp ((theta - 1) * ln (INR X)) <
           cf_scale q c_q X (W_fam X HX1) *
           cf_step_err (cf_a q c_q X (W_fam X HX1))
                       (cf_b q c_q X (W_fam X HX1))
                       (cf_K q c_q X (W_fam X HX1))) /\
    ((~ riemann_hypothesis) ->
       exists theta : R, 1 / 2 < theta < 1 /\
         forall C0 : R, 0 <= C0 -> forall X0 : nat,
           exists (X : nat) (HX1 : (1 <= X)%nat),
             (X0 <= X)%nat /\
             C0 * exp ((theta - 1) * ln (INR X)) <
             cf_scale q c_q X (W_fam X HX1) *
             cf_step_err (cf_a q c_q X (W_fam X HX1))
                         (cf_b q c_q X (W_fam X HX1))
                         (cf_K q c_q X (W_fam X HX1))) /\
    ((~ critical_line_eta) ->
       forall R_bnd : R,
         exists (X : nat) (HX : (1 <= X)%nat),
           R_bnd <
           exp ((1 / 2) * ln (INR X)) *
           (cf_scale q c_q X (W_fam X HX) *
            cf_step_err (cf_a q c_q X (W_fam X HX))
                        (cf_b q c_q X (W_fam X HX))
                        (cf_K q c_q X (W_fam X HX)))).
Proof.
  intros q phi c_q W_fam Hq Hprim.
  split; [| split].
  - intros theta Hth Hzero C0 HC0 X0.
    destruct (dirichlet_zero_forces_prime_oscillation
                q phi c_q theta Hq Hprim Hth Hzero C0 HC0 (Nat.max X0 1)) as [X [HX Hgt]].
    assert (HX1 : (1 <= X)%nat) by lia.
    exists X, HX1; split; [lia |].
    eapply Rlt_le_trans; [exact Hgt |].
    exact (cf_links_prime_rem q c_q X (W_fam X HX1)).
  - intro Hnrh.
    destruct (not_rh_forces_universal_prime_oscillation Hnrh) as [theta [Hth Hosc]].
    exists theta; split; [exact Hth |].
    intros C0 HC0 X0.
    destruct (Hosc q phi c_q Hq Hprim C0 HC0 (Nat.max X0 1)) as [X [HX Hgt]].
    assert (HX1 : (1 <= X)%nat) by lia.
    exists X, HX1; split; [lia |].
    eapply Rlt_le_trans; [exact Hgt |].
    exact (cf_links_prime_rem q c_q X (W_fam X HX1)).
  - intros Hncl R_bnd.
    destruct (not_critical_line_forces_erh_s_lower q phi c_q Hq Hprim Hncl R_bnd)
      as [X [HX [_ Hgt]]].
    exists X, HX.
    eapply Rlt_le_trans; [exact Hgt |].
    unfold prime_erh_gain. rewrite Rmult_comm.
    apply Rmult_le_compat_l; [apply Rlt_le, exp_pos |].
    exact (cf_links_prime_rem q c_q X (W_fam X HX)).
Qed.
