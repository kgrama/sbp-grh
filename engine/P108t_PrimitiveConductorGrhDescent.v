(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108t_PrimitiveConductorGrhDescent.v — Primitive Conductor Descent via
 *   [P108s] & Functional-Equation Mirror Closure for Full Two-Sided [fst s = 1/2] GRH.
 *
 *  Re-exports [P108t1_CoprimeEulerSieveL] and [P108t2_PrincipalCylNonZero], and proves:
 *    1. Section 1: Functional-equation mirror closure for [0 < Re(s) < 1/2] via
 *       [P87ao_ComplexPrimitiveFunctionalEq.complex_primitive_L_functional_mirror]
 *       (linking [P87ao3_TwistedMellinLambda.lambda0_functional_eq] and
 *       [lambda1_functional_eq] to [dirichlet_L_partial] zeros), turning any
 *       right-half-plane zero-free frontier for primitive [L(s, chi)] and
 *       [L(s, conj chi)] into symmetric two-sided strip confinement and full
 *       two-sided critical-line GRH ([fst s = 1/2]).
 *    2. Section 2: Master Option-1 reduction theorems closing arbitrary
 *       [coprime_supported M chi] Dirichlet [L]-functions (two-sided [1/8 <= fst s <= 7/8]
 *       for [P108r]/[P108q] 7/8 decay, plus full two-sided [fst s = 1/2] GRH,
 *       [OaiErhFullComparison], [riemann_hypothesis], [riemann_hypothesis_mathlib_form],
 *       and the 4-way Hilbert-Polya circle from the single right-half-plane CF frontier).
 *
 *  Zero Admitted, zero custom Axiom (only Stdlib Classical), zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine
                        N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87ad1_GraySpectralPinpoint P87an1_ComplexPrimitiveCylCore
                        P87ao_ComplexPrimitiveFunctionalEq P87ap_LandauRightHalfZeroFree
                        P87ap3a1_DirichletLogDerivCore P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108i_OneSidedLandauPositivity P108j_OpenAiAnalyticPort
                        P108n_HilbertPolyaCircleClosure P108o_ZeroToPrimeOscillation
                        P108p_ErhUnifiedFrontier P108q_RamanujanCfPrimeRemainder
                        P108r_SevenEighthsSaturationProbe P108s_FiniteConductorIdealChar.
From SBP Require Export P108t1_CoprimeEulerSieveL P108t2_PrincipalCylNonZero.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Functional-Equation Mirror Closure ([0 < Re(s) < 1/2] -> [Re(s) = 1/2])
 *            via [P87ao] / [P87ao3.lambda0_functional_eq] & [lambda1_functional_eq]
 * ============================================================================ *)

Theorem primitive_L_right_half_implies_two_sided_strip :
  forall (q : Z) (phi : Z -> R) (theta_cut : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall s L, theta_cut < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) ->
    (forall s L, theta_cut < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) s) L -> ~ c_is_zero L) ->
    forall s L,
      in_critical_strip s ->
      c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
      c_is_zero L ->
      1 - theta_cut <= fst s <= theta_cut.
Proof.
  intros q phi theta_cut Hq Hprim Hnz Hnz_conj s L Hstrip HL Hz.
  unfold c_is_zero in Hz; subst L.
  assert (Hle : fst s <= theta_cut).
  { destruct (Rle_lt_dec (fst s) theta_cut) as [Hle | Hgt]; [exact Hle |].
    exfalso. exact (Hnz s c_zero Hgt HL eq_refl). }
  assert (Hge : 1 - theta_cut <= fst s).
  { destruct (Rle_lt_dec (1 - theta_cut) (fst s)) as [Hge | Hlt]; [exact Hge |].
    exfalso.
    pose proof (complex_primitive_L_functional_mirror q phi s Hq Hprim Hstrip HL) as Hmir.
    assert (Hmir_gt : theta_cut < fst (1 - fst s, - snd s)) by (cbn [fst]; lra).
    exact (Hnz_conj (1 - fst s, - snd s) c_zero Hmir_gt Hmir eq_refl). }
  exact (conj Hge Hle).
Qed.

Theorem primitive_L_right_half_implies_critical_line :
  forall (q : Z) (phi : Z -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q (fun n => - phi n)) s) L -> ~ c_is_zero L) ->
    forall s L,
      in_critical_strip s ->
      c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
      c_is_zero L ->
      fst s = 1 / 2.
Proof.
  intros q phi Hq Hprim Hnz Hnz_conj s L Hstrip HL Hz.
  pose proof (primitive_L_right_half_implies_two_sided_strip
                q phi (1 / 2) Hq Hprim Hnz Hnz_conj s L Hstrip HL Hz) as [Hge Hle].
  lra.
Qed.

Theorem primitive_cf_step_error_closes_two_sided_grh :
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
    (forall s L, 0 < fst s < 1 / 2 ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, in_critical_strip s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
       c_is_zero L -> fst s = 1 / 2).
Proof.
  intros q phi c_q W_op gs alpha Hq Hprim HW Hgs Hcf.
  destruct (any_cf_step_error_resolves_grh_and_rh q phi c_q W_op gs alpha Hq Hprim HW Hgs Hcf)
    as [_ [Hright _]].
  destruct (any_cf_step_error_resolves_grh_and_rh q (fun n => - phi n) c_q W_op gs alpha
              Hq (phase_char_conj_is_primitive q phi Hprim) HW Hgs Hcf)
    as [_ [Hright_conj _]].
  assert (Hcrit : forall s L,
    in_critical_strip s ->
    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
    c_is_zero L -> fst s = 1 / 2)
    by exact (primitive_L_right_half_implies_critical_line q phi Hq Hprim Hright Hright_conj).
  split.
  - intros s L [Hs0 Hs12] HL Hz.
    assert (Hstrip : in_critical_strip s) by (unfold in_critical_strip, in_unit_open; lra).
    pose proof (Hcrit s L Hstrip HL Hz) as Heq. lra.
  - exact (conj Hright Hcrit).
Qed.

(* ============================================================================
 * Section 2: Master Option-1 Descent Theorems ([P108s] -> [P108q]/[P108r]/[P87ao])
 * ============================================================================ *)

Lemma dirichlet_L_partial_cyl_decode_ext : forall chi1 chi2 s,
  (forall n : nat, cyl_decode (chi1 n) = cyl_decode (chi2 n)) ->
  forall N, dirichlet_L_partial chi1 s N = dirichlet_L_partial chi2 s N.
Proof.
  intros chi1 chi2 s Hext N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
  induction N as [| k IH]; cbn [c_sum]; [reflexivity | rewrite IH, Hext; reflexivity].
Qed.

Lemma principal_factor_zero_free : forall M chi phi,
  (1 <= M)%nat ->
  is_primitive_mod 1%nat phi ->
  (forall n : nat, cyl_equiv (chi n) (cyl_mul (principal_cyl M n) (phi n))) ->
  forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L.
Proof.
  intros M chi phi HM Hprim Hdel s L Hsg HL_chi Hz.
  destruct (is_primitive_mod_1_is_zeta phi Hprim) as [Hphi1 _].
  assert (Hchi_princ : forall n, cyl_decode (chi n) = cyl_decode (principal_cyl M n)).
  { intro n.
    rewrite (proj1 (cyl_equiv_iff_decode_eq _ _) (Hdel n)), cyl_mul_decode, (Hphi1 n).
    destruct (cyl_decode (principal_cyl M n)); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring. }
  assert (HL_princ : c_lim (dirichlet_L_partial (principal_cyl M) s) L).
  { eapply c_lim_ext; [| exact HL_chi].
    intro N. exact (dirichlet_L_partial_cyl_decode_ext chi (principal_cyl M) s Hchi_princ N). }
  exact (principal_cyl_ne_zero_re_gt_0 M s L HM Hsg HL_princ Hz).
Qed.

Theorem coprime_supported_7_8_zero_free_via_kuttaka_descent :
  forall M chi,
    coprime_supported M chi ->
    exists (f : nat) (phi : nat -> cyl_val),
      (1 <= f)%nat /\
      Nat.divide f M /\
      is_primitive_mod f phi /\
      (f = 1%nat ->
       forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
      ((1 < f)%nat ->
       let theta := cyl_to_phase f phi in
       is_primitive_phase_char (Z.of_nat f) theta /\
       forall c_f : R,
         ((forall eps : R, 0 < eps ->
             exists C0 : R, 0 <= C0 /\
               forall X : nat, (1 <= X)%nat ->
                 exp ((5 / 16) * ln (INR X)) *
                 Rabs (prime_remainder 1%Z f X (INR (phi_totient f)) c_f) <=
                 C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
          (forall s L, 7 / 8 < fst s ->
             c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
          (forall s L, in_critical_strip s ->
             c_lim (dirichlet_L_partial chi s) L -> c_is_zero L ->
             1 / 8 <= fst s <= 7 / 8) /\
          (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
          (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
          ((3 <= Z.of_nat f)%Z ->
           forall (beta : R) (L : C),
             0 < beta -> beta < 1 ->
             c_lim (dirichlet_L_partial chi (beta, 0)) L ->
             c_is_zero L ->
             (1 / 8) * ln 3 <= (1 - beta) * ln (IZR (Z.of_nat f)))) /\
         ((forall eps : R, 0 < eps ->
             exists C0 : R, 0 <= C0 /\
               forall X : nat, (1 <= X)%nat ->
                 exists W : CfPrimeStepWitness (Z.of_nat f) c_f X,
                   cf_scale (Z.of_nat f) c_f X W *
                   cf_step_err (cf_a (Z.of_nat f) c_f X W)
                               (cf_b (Z.of_nat f) c_f X W)
                               (cf_K (Z.of_nat f) c_f X W) <=
                   C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ->
          (forall s L, 7 / 8 < fst s ->
             c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
          (forall s L, in_critical_strip s ->
             c_lim (dirichlet_L_partial chi s) L -> c_is_zero L ->
             1 / 8 <= fst s <= 7 / 8) /\
          (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
          (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8))).
Proof.
  intros M chi Hchi.
  pose proof (dchi_mod_pos M chi (proj1 Hchi)) as HM.
  destruct (coprime_supported_L_eq_euler_mul_primitive_re_pos M chi Hchi)
    as [f [phi [Hf1 [HfM [Hprim [Hdel Heuler]]]]]].
  exists f, phi.
  split; [exact Hf1 | split; [exact HfM | split; [exact Hprim | split]]].
  - intros Hf_eq. subst f. exact (principal_factor_zero_free M chi phi HM Hprim Hdel).
  - intros Hf_gt theta.
    destruct (is_primitive_mod_implies_primitive_phase_char f phi Hf_gt Hprim)
      as [Hprim_ph [_ Hpart_ph]].
    fold theta in Hprim_ph, Hpart_ph.
    assert (Hchi_prim_zero :
      forall s L_chi, 0 < fst s ->
      c_lim (dirichlet_L_partial chi s) L_chi ->
      exists L_p,
        c_lim (dirichlet_L_partial (phase_char_cyl (Z.of_nat f) theta) s) L_p /\
        (c_is_zero L_chi <-> c_is_zero L_p)).
    { intros s L_chi Hs HL_chi.
      destruct (complex_primitive_L_converges_re_pos (Z.of_nat f) theta ltac:(lia) Hprim_ph) as [_ Hconv].
      destruct (Hconv s Hs) as [L_p HL_p].
      assert (HL_phi : c_lim (dirichlet_L_partial phi s) L_p).
      { eapply c_lim_ext; [| exact HL_p]. intro N; exact (Hpart_ph s N). }
      destruct (Heuler s L_p Hs HL_phi) as [_ [_ Himpl]].
      destruct (Himpl L_chi HL_chi) as [_ Hzero_iff].
      exists L_p. exact (conj HL_p Hzero_iff). }
    assert (Hchi_nonzero_of_prim :
      forall s : C, 0 < fst s ->
      (forall L_p, c_lim (dirichlet_L_partial (phase_char_cyl (Z.of_nat f) theta) s) L_p -> ~ c_is_zero L_p) ->
      forall L_chi, c_lim (dirichlet_L_partial chi s) L_chi -> ~ c_is_zero L_chi).
    { intros s Hs Hprim_nz L_chi HL_chi Hz.
      destruct (Hchi_prim_zero s L_chi Hs HL_chi) as [L_p [HL_p Hzero_iff]].
      exact (Hprim_nz L_p HL_p (proj1 Hzero_iff Hz)). }
    split; [exact Hprim_ph |].
    intro c_f. split.
    + intro Hprobe.
      assert (Hprobe' : forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exp ((5 / 16) * ln (INR X)) *
            Rabs (prime_remainder 1%Z (Z.to_nat (Z.of_nat f)) X (INR (phi_totient (Z.to_nat (Z.of_nat f)))) c_f) <=
            C0 * exp ((3 / 16 + eps) * ln (INR X))).
      { rewrite Nat2Z.id. exact Hprobe. }
      destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel
                  (Z.of_nat f) theta c_f ltac:(lia) Hprim_ph Hprobe')
        as [Hdir_p [Heta [Hconf Hsie]]].
      destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel
                  (Z.of_nat f) (fun n => - theta n) c_f ltac:(lia)
                  (phase_char_conj_is_primitive (Z.of_nat f) theta Hprim_ph) Hprobe')
        as [Hdir_pc _].
      split; [| split; [| split; [exact Heta | split; [exact Hconf |]]]].
      * intros s L Hs HL_chi.
        exact (Hchi_nonzero_of_prim s ltac:(lra) (fun L_p => Hdir_p s L_p Hs) L HL_chi).
      * intros s L Hstrip HL_chi Hz.
        assert (Hs0 : 0 < fst s) by (unfold in_critical_strip, in_unit_open in Hstrip; lra).
        destruct (Hchi_prim_zero s L Hs0 HL_chi) as [L_p [HL_p Hzero_iff]].
        pose proof (primitive_L_right_half_implies_two_sided_strip
                      (Z.of_nat f) theta (7 / 8) ltac:(lia) Hprim_ph
                      Hdir_p Hdir_pc s L_p Hstrip HL_p (proj1 Hzero_iff Hz)) as Hbd.
        lra.
      * intros Hf3 beta L Hb0 Hb1 HL_chi Hz.
        destruct (Hchi_prim_zero (beta, 0) L ltac:(cbn [fst]; exact Hb0) HL_chi) as [L_p [HL_p Hzero_iff]].
        exact (Hsie Hf3 beta L_p Hb0 Hb1 HL_p (proj1 Hzero_iff Hz)).
    + intro Hcf.
      destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound
                  (Z.of_nat f) theta c_f ltac:(lia) Hprim_ph Hcf)
        as [Hdir_p [Heta [Hconf _]]].
      destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound
                  (Z.of_nat f) (fun n => - theta n) c_f ltac:(lia)
                  (phase_char_conj_is_primitive (Z.of_nat f) theta Hprim_ph) Hcf)
        as [Hdir_pc _].
      split; [| split; [| split; [exact Heta | exact Hconf]]].
      * intros s L Hs HL_chi.
        exact (Hchi_nonzero_of_prim s ltac:(lra) (fun L_p => Hdir_p s L_p Hs) L HL_chi).
      * intros s L Hstrip HL_chi Hz.
        assert (Hs0 : 0 < fst s) by (unfold in_critical_strip, in_unit_open in Hstrip; lra).
        destruct (Hchi_prim_zero s L Hs0 HL_chi) as [L_p [HL_p Hzero_iff]].
        pose proof (primitive_L_right_half_implies_two_sided_strip
                      (Z.of_nat f) theta (7 / 8) ltac:(lia) Hprim_ph
                      Hdir_p Hdir_pc s L_p Hstrip HL_p (proj1 Hzero_iff Hz)) as Hbd.
        lra.
Qed.

Theorem coprime_supported_grh_and_rh_via_kuttaka_descent :
  forall (M : nat) (chi : nat -> cyl_val) (W_op : Z) (gs : list Z) (alpha : R),
    coprime_supported M chi ->
    (1 <= W_op)%Z ->
    gs <> [] ->
    exists (f : nat) (phi : nat -> cyl_val),
      (1 <= f)%nat /\
      Nat.divide f M /\
      is_primitive_mod f phi /\
      (f = 1%nat ->
       forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
      ((1 < f)%nat ->
       let theta := cyl_to_phase f phi in
       is_primitive_phase_char (Z.of_nat f) theta /\
       forall c_f : R,
         (forall eps : R, 0 < eps ->
            exists C0 : R, 0 <= C0 /\
              forall X : nat, (1 <= X)%nat ->
                exists W : CfPrimeStepWitness (Z.of_nat f) c_f X,
                  exp (ln (INR X) / 2) *
                  (cf_scale (Z.of_nat f) c_f X W *
                   cf_step_err (cf_a (Z.of_nat f) c_f X W)
                               (cf_b (Z.of_nat f) c_f X W)
                               (cf_K (Z.of_nat f) c_f X W)) <=
                  C0 * exp (eps * ln (INR X))) ->
         (forall s L, 0 < fst s < 1 / 2 ->
            c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
         (forall s L, 1 / 2 < fst s ->
            c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) /\
         (forall s L, in_critical_strip s ->
            c_lim (dirichlet_L_partial chi s) L ->
            c_is_zero L -> fst s = 1 / 2) /\
         ErhPrimeGainUpperFrontier (Z.of_nat f) c_f /\
         ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain (Z.of_nat f) c_f) /\
         inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
           nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain (Z.of_nat f) c_f)) /\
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
            exists (V_op : Z -> R) (fv : Z -> C) (lam : C),
              is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
              (forall g, cf_kuttaka_op W_op alpha V_op fv g = c_mul lam (fv g)) /\
              0 < fst (c_inner_sum (gray_mirror_grid W_op gs) fv fv) /\
              snd lam = 0 /\
              s = (u_sign_mirror, fst lam))).
Proof.
  intros M chi W_op gs alpha Hchi HW Hgs.
  pose proof (dchi_mod_pos M chi (proj1 Hchi)) as HM.
  destruct (coprime_supported_L_eq_euler_mul_primitive_re_pos M chi Hchi)
    as [f [phi [Hf1 [HfM [Hprim [Hdel Heuler]]]]]].
  exists f, phi.
  split; [exact Hf1 | split; [exact HfM | split; [exact Hprim | split]]].
  - intros Hf_eq. subst f. exact (principal_factor_zero_free M chi phi HM Hprim Hdel).
  - intros Hf_gt theta.
    destruct (is_primitive_mod_implies_primitive_phase_char f phi Hf_gt Hprim)
      as [Hprim_ph [_ Hpart_ph]].
    fold theta in Hprim_ph, Hpart_ph.
    split; [exact Hprim_ph |].
    intros c_f Hcf.
    destruct (any_cf_step_error_resolves_grh_and_rh
                (Z.of_nat f) theta c_f W_op gs alpha ltac:(lia) Hprim_ph HW Hgs Hcf)
      as [_ [_ [Hfront [Hcmp [Hoai [Hcl [Hrh [Hml Hhp]]]]]]]].
    destruct (primitive_cf_step_error_closes_two_sided_grh
                (Z.of_nat f) theta c_f W_op gs alpha ltac:(lia) Hprim_ph HW Hgs Hcf)
      as [Hleft [Hright Hcrit_p]].
    assert (Hchi_prim_zero :
      forall s L_chi, 0 < fst s ->
      c_lim (dirichlet_L_partial chi s) L_chi ->
      exists L_p,
        c_lim (dirichlet_L_partial (phase_char_cyl (Z.of_nat f) theta) s) L_p /\
        (c_is_zero L_chi <-> c_is_zero L_p)).
    { intros s L_chi Hs HL_chi.
      destruct (complex_primitive_L_converges_re_pos (Z.of_nat f) theta ltac:(lia) Hprim_ph) as [_ Hconv].
      destruct (Hconv s Hs) as [L_p HL_p].
      assert (HL_phi : c_lim (dirichlet_L_partial phi s) L_p).
      { eapply c_lim_ext; [| exact HL_p]. intro N; exact (Hpart_ph s N). }
      destruct (Heuler s L_p Hs HL_phi) as [_ [_ Himpl]].
      destruct (Himpl L_chi HL_chi) as [_ Hzero_iff].
      exists L_p. exact (conj HL_p Hzero_iff). }
    assert (Hcrit_chi :
      forall s L, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2).
    { intros s L Hstrip HL_chi Hz.
      assert (Hs0 : 0 < fst s) by (unfold in_critical_strip, in_unit_open in Hstrip; lra).
      destruct (Hchi_prim_zero s L Hs0 HL_chi) as [L_p [HL_p Hzero_iff]].
      exact (Hcrit_p s L_p Hstrip HL_p (proj1 Hzero_iff Hz)). }
    split.
    + intros s L [Hs0 Hs12] HL_chi Hz.
      assert (Hstrip : in_critical_strip s) by (unfold in_critical_strip, in_unit_open; lra).
      pose proof (Hcrit_chi s L Hstrip HL_chi Hz) as Heq. lra.
    + split.
      * intros s L Hs HL_chi Hz.
        destruct (Hchi_prim_zero s L ltac:(lra) HL_chi) as [L_p [HL_p Hzero_iff]].
        exact (Hright s L_p Hs HL_p (proj1 Hzero_iff Hz)).
      * exact (conj Hcrit_chi (conj Hfront (conj Hcmp (conj Hoai (conj Hcl (conj Hrh (conj Hml Hhp))))))).
Qed.

Theorem coprime_supported_full_two_sided_grh_corollary :
  forall (M : nat) (chi : nat -> cyl_val) (W_op : Z) (gs : list Z) (alpha : R),
    coprime_supported M chi ->
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall (q : Z) (phi_p : Z -> R),
       (1 < q)%Z ->
       is_primitive_phase_char q phi_p ->
       exists c_q : R,
         forall eps : R, 0 < eps ->
           exists C0 : R, 0 <= C0 /\
             forall X : nat, (1 <= X)%nat ->
               exists W : CfPrimeStepWitness q c_q X,
                 exp (ln (INR X) / 2) *
                 (cf_scale q c_q X W *
                  cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
                 C0 * exp (eps * ln (INR X))) ->
    forall s L,
      in_critical_strip s ->
      c_lim (dirichlet_L_partial chi s) L ->
      c_is_zero L ->
      fst s = 1 / 2.
Proof.
  intros M chi W_op gs alpha Hchi HW Hgs Hfront s L Hstrip HL Hz.
  destruct (coprime_supported_grh_and_rh_via_kuttaka_descent M chi W_op gs alpha Hchi HW Hgs)
    as [f [phi [Hf1 [_ [_ [Htriv Hgt]]]]]].
  destruct (Nat.eq_dec f 1%nat) as [Hf_eq | Hf_ne].
  - exfalso.
    apply (Htriv Hf_eq s L ltac:(unfold in_critical_strip, in_unit_open in Hstrip; lra) HL Hz).
  - assert (Hf_gt : (1 < f)%nat) by lia.
    destruct (Hgt Hf_gt) as [Hprim_ph Hall].
    destruct (Hfront (Z.of_nat f) (cyl_to_phase f phi) ltac:(lia) Hprim_ph) as [c_f Hcf].
    destruct (Hall c_f Hcf) as [_ [_ [Hcrit _]]].
    exact (Hcrit s L Hstrip HL Hz).
Qed.
