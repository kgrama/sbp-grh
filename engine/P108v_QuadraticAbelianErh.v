(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108v_QuadraticAbelianErh.v — General Odd-Prime Quadratic ERH,
 *   Finite Abelian Dedekind Zeta ERH & Direct Dirichlet/Dedekind Hilbert-Polya
 *  Verified with Rocq Prover 9.1.1. Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Lra Classical.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N12_QuadraticLine N13f_KuttakaCoprimeLiftLine
                        N19_ResidueModLine N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85n1_PrimeAbelCancel P87d_EtaZeroMirror P87j_BoundaryNonVanishing
                        P87ad1_GraySpectralPinpoint P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P87an1_ComplexPrimitiveCylCore P87ao_ComplexPrimitiveFunctionalEq
                        P87ap_LandauRightHalfZeroFree P87am4_DirichletAllTCollar P87v_QuadraticL1NonZero
                        P108a_RiemannStripEta P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108k_HilbertPolyaLandauOpenAi P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108q_RamanujanCfPrimeRemainder P108q2_CfGrhRhResolution
                        P108r_SevenEighthsSaturationProbe P108s_FiniteConductorIdealChar
                        P108t_PrimitiveConductorGrhDescent P108u_EisensteinDedekindZetaErh.
From SBP Require Export P108v1_QuadraticDedekindCore.
Import ListNotations.

Open Scope R_scope.

(* Section 1: Odd-Prime Quadratic Dedekind Zeta Mirror & Unconditional Collar *)

Definition quad_dedekind_strip_zero (p : Z) (s : C) : Prop :=
  in_critical_strip s /\
  (eta_zero s \/ exists Lp : C, c_lim (dirichlet_L_partial (qleg_cyl p) s) Lp /\ c_is_zero Lp).

Theorem quad_dedekind_strip_zero_iff_eta_mul_Lp : forall (pz : Z) (s E Lp : C),
  in_critical_strip s ->
  c_lim (eta_partial s) E ->
  c_lim (dirichlet_L_partial (qleg_cyl pz) s) Lp ->
  (quad_dedekind_strip_zero pz s <-> c_is_zero (c_mul E Lp)).
Proof.
  intros pz s E Lp Hstrip HE HLp; split.
  - intros [_ [Heta | [Lp' [HLp' Hzp']]]].
    + destruct Heta as [E' [HE' HzE']].
      rewrite (c_lim_unique _ _ _ HE HE'), HzE'.
      unfold c_is_zero, c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring.
    + rewrite (c_lim_unique _ _ _ HLp HLp'), Hzp'.
      unfold c_is_zero, c_mul, c_zero; apply injective_projections; cbn [fst snd]; ring.
  - intro Hmul; split; [exact Hstrip |].
    apply c_mul_zero_iff in Hmul as [HE0 | HL0];
      [left; exists E; exact (conj HE HE0) | right; exists Lp; exact (conj HLp HL0)].
Qed.

Theorem quad_dedekind_strip_zero_mirror : forall p : Z,
  Z.prime p -> (2 < p)%Z ->
  forall s : C, quad_dedekind_strip_zero p s <-> quad_dedekind_strip_zero p (1 - fst s, - snd s).
Proof.
  intros p Hp Hp2.
  assert (Hfwd : forall s : C, quad_dedekind_strip_zero p s -> quad_dedekind_strip_zero p (1 - fst s, - snd s)).
  { intros [sg t] [Hstrip Hzero]; cbn [fst snd] in *.
    assert (Hs' : in_critical_strip (1 - sg, - t))
      by (unfold in_critical_strip, in_unit_open in *; cbn [fst] in *; lra).
    split; [exact Hs' |].
    destruct Hzero as [Heta | [Lp [HLp Hzp]]];
      [left; exact (proj1 (eta_zero_s_mirror_iff (sg, t) Hstrip) Heta) | right].
    unfold c_is_zero in Hzp; subst Lp.
    destruct (qphase_is_primitive_and_eq p Hp Hp2) as [Hprim [_ Hpart]].
    destruct (qphase_conj_eq_qleg p Hp Hp2) as [_ Hconj].
    assert (HL_ph : c_lim (dirichlet_L_partial (phase_char_cyl p (qphase p)) (sg, t)) c_zero)
      by (eapply c_lim_ext; [intro N; symmetry; exact (Hpart (sg, t) N) | exact HLp]).
    pose proof (complex_primitive_L_functional_mirror p (qphase p) (sg, t) ltac:(lia) Hprim Hstrip HL_ph) as Hmir.
    exists c_zero; split; [| reflexivity].
    eapply c_lim_ext; [| exact Hmir]; intro N; exact (Hconj (1 - sg, - t) N). }
  intro s; split; [apply Hfwd |].
  intro Hm; pose proof (Hfwd (1 - fst s, - snd s) Hm) as Hs.
  destruct s as [sg t]; cbn [fst snd] in *;
    replace (1 - (1 - sg), - - t) with (sg, t) in Hs by (f_equal; ring); exact Hs.
Qed.

Theorem quad_dedekind_unconditional_two_sided_collar_and_siegel :
  forall p : Z, Z.prime p -> (2 < p)%Z ->
  exists B0 B_zfr B0_p B1_p : R,
    8 <= B0 /\ 0 < B_zfr /\ 8 <= B0_p /\ 0 < B1_p /\
    (forall s : C, quad_dedekind_strip_zero p s ->
       let delta_t := Rmin (/ (B0 + B_zfr * pow (ln (Rabs (snd s) + 3)) 9))
                           ((/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs (snd s) + 3))) 9) in
       0 < delta_t /\ delta_t <= 1 / 8 /\ delta_t <= fst s <= 1 - delta_t) /\
    (forall beta : R,
       quad_dedekind_strip_zero p (beta, 0) ->
       (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= beta /\
       (/ (B0_p + B1_p)) / pow (ln (IZR p * 3)) 9 <= 1 - beta).
Proof.
  intros p Hp Hp2.
  destruct polylog_critical_strip_zero_free_region as [B0 [B_zfr [HB0 [HBz Heta_reg]]]].
  destruct (qleg_dirichlet_unconditional_zero_free_collar_cf p Hp Hp2) as [B0_p [B1_p [HB0p [HB1p Hq_reg]]]].
  destruct (qleg_dirichlet_real_zero_collar_step_link p Hp Hp2) as [B0_r [B1_r [d0 [HB0r [HB1r [_ [_ [Hd0_lb Hreal_r]]]]]]]].
  set (B0M := Rmax B0_p B0_r); set (B1M := Rmax B1_p B1_r).
  assert (HB0M : 8 <= B0M) by (unfold B0M; pose proof (Rmax_l B0_p B0_r); lra).
  assert (HB1M : 0 < B1M) by (unfold B1M; pose proof (Rmax_l B1_p B1_r); lra).
  assert (HB0r_le : B0_r <= B0M) by (unfold B0M; apply Rmax_r).
  assert (HB1r_le : B1_r <= B1M) by (unfold B1M; apply Rmax_r).
  assert (HB0p_le : B0_p <= B0M) by (unfold B0M; apply Rmax_l).
  assert (HB1p_le : B1_p <= B1M) by (unfold B1M; apply Rmax_l).
  assert (Hp3 : 3 <= IZR p) by (apply IZR_le; lia).
  assert (Hpow_p_pos : forall tau, 0 < pow (ln (IZR p * (Rabs tau + 3))) 9).
  { intro tau; apply pow_lt; rewrite <- ln_1; apply ln_increasing; [lra | pose proof (Rabs_pos tau); nra]. }
  assert (Hinv_mono : forall a b c : R, 0 < a -> a <= b -> 0 < c -> (/ b) / c <= (/ a) / c).
  { intros a b c Ha Hab Hc; unfold Rdiv; apply Rmult_le_compat_r;
      [left; apply Rinv_0_lt_compat; exact Hc | apply Rinv_le_contravar; exact Ha || exact Hab]. }
  assert (Heta_side : forall tau sg0, in_critical_strip (sg0, tau) -> eta_zero (sg0, tau) ->
    / (B0 + B_zfr * pow (ln (Rabs tau + 3)) 9) <= sg0 /\
    sg0 <= 1 - / (B0 + B_zfr * pow (ln (Rabs tau + 3)) 9)).
  { assert (Hrt : forall tau sg0, in_critical_strip (sg0, tau) -> eta_zero (sg0, tau) ->
      sg0 <= 1 - / (B0 + B_zfr * pow (ln (Rabs tau + 3)) 9)).
    { intros tau sg0 Hst0 Hz0; destruct (Req_dec tau 0) as [-> | Hnz].
      - exfalso; exact (no_eta_zero_on_real_segment sg0 Hst0 Hz0).
      - destruct (Heta_reg tau Hnz) as [_ [_ [_ Hex]]].
        destruct (Rle_lt_dec sg0 (1 - / (B0 + B_zfr * pow (ln (Rabs tau + 3)) 9))) as [Hok | Hbad]; [exact Hok |].
        exfalso; apply (Hex sg0); [unfold in_critical_strip, in_unit_open in Hst0; cbn [fst] in Hst0; lra | exact Hz0]. }
    intros tau sg0 Hst0 Hz0; split; [| exact (Hrt tau sg0 Hst0 Hz0)].
    pose proof (proj1 (eta_zero_s_mirror_iff (sg0, tau) Hst0) Hz0) as Hzm.
    assert (Hstm : in_critical_strip (1 - sg0, - tau))
      by (unfold in_critical_strip, in_unit_open in *; cbn [fst] in *; lra).
    pose proof (Hrt (- tau) (1 - sg0) Hstm Hzm) as Hbd; rewrite Rabs_Ropp in Hbd; lra. }
  assert (Hq_right : forall tau sg0 L0, in_critical_strip (sg0, tau) ->
    c_lim (dirichlet_L_partial (qleg_cyl p) (sg0, tau)) L0 -> c_is_zero L0 ->
    (/ (B0M + B1M)) / pow (ln (IZR p * (Rabs tau + 3))) 9 <= 1 - sg0).
  { intros tau sg0 L0 Hst0 HL0 Hz0; destruct (Hq_reg tau) as [_ [[Hd_pos [_ Hd_pow]] Hexq]].
    pose proof (Hinv_mono (B0_p + B1_p) (B0M + B1M) (pow (ln (IZR p * (Rabs tau + 3))) 9)
                  ltac:(lra) ltac:(lra) (Hpow_p_pos tau)) as Hm.
    destruct (Rle_lt_dec sg0 (1 - (/ (B0_p + B1_p)) / pow (ln (IZR p * (Rabs tau + 3))) 9)) as [Hle | Hgt];
      [lra | exfalso; apply (Hexq sg0 ltac:(unfold in_critical_strip, in_unit_open in Hst0; cbn [fst] in Hst0; lra));
             exists L0; exact (conj HL0 Hz0)]. }
  exists B0, B_zfr, B0M, B1M; split; [exact HB0 | split; [exact HBz | split; [exact HB0M | split; [exact HB1M | split]]]].
  - intros [sg t] [Hstrip Hzero]; cbn [fst snd] in *;
      set (delta_t := Rmin (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9))
                            ((/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)).
    assert (H1 : 0 < pow (ln (Rabs t + 3)) 9)
      by (apply pow_lt; rewrite <- ln_1; apply ln_increasing; [lra | pose proof (Rabs_pos t); lra]).
    assert (Heta_pos : 0 < / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) by (apply Rinv_0_lt_compat; nra).
    assert (Hq_pos : 0 < (/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)
      by (apply Rdiv_lt_0_compat; [apply Rinv_0_lt_compat; lra | apply Hpow_p_pos]).
    assert (Heta_18 : / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9) <= 1 / 8).
    { replace (1 / 8) with (/ 8) by lra; apply Rinv_le_contravar; nra. }
    split; [unfold delta_t; apply Rmin_pos; assumption |].
    split; [eapply Rle_trans; [unfold delta_t; apply Rmin_l | exact Heta_18] |].
    destruct Hzero as [Heta | [Lp [HLp Hzp]]].
    + destruct (Heta_side t sg Hstrip Heta) as [Hlo Hhi].
      pose proof (Rmin_l (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) ((/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)) as Hml;
        unfold delta_t in *; lra.
    + pose proof (Hq_right t sg Lp Hstrip HLp Hzp) as Hhi.
      assert (Hmz : quad_dedekind_strip_zero p (1 - sg, - t))
        by (apply (proj1 (quad_dedekind_strip_zero_mirror p Hp Hp2 (sg, t))); exact (conj Hstrip (or_intror (ex_intro _ Lp (conj HLp Hzp))))).
      destruct Hmz as [Hstm [Hetam | [Lm [HLm Hzm]]]].
      * destruct (Heta_side (- t) (1 - sg) Hstm Hetam) as [_ Hhm]; rewrite Rabs_Ropp in Hhm.
        pose proof (Rmin_l (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) ((/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)) as Hml;
          pose proof (Rmin_r (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) ((/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)) as Hmr;
          unfold delta_t in *; lra.
      * pose proof (Hq_right (- t) (1 - sg) Lm Hstm HLm Hzm) as Hhm; rewrite Rabs_Ropp in Hhm.
        pose proof (Rmin_r (/ (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)) ((/ (B0M + B1M)) / pow (ln (IZR p * (Rabs t + 3))) 9)) as Hmr;
          unfold delta_t in *; lra.
  - intros beta Hz.
    assert (Hreal_pt : forall b0, quad_dedekind_strip_zero p (b0, 0) ->
      (/ (B0M + B1M)) / pow (ln (IZR p * 3)) 9 <= 1 - b0).
    { intros b0 [Hstb [Hetab | [Lb [HLb Hzb]]]].
      - exfalso; exact (no_eta_zero_on_real_segment b0 Hstb Hetab).
      - unfold in_critical_strip, in_unit_open in Hstb; cbn [fst] in Hstb.
        pose proof (Hreal_r b0 (proj1 Hstb) (proj2 Hstb) (ex_intro _ Lb (conj HLb Hzb))) as Hbd.
        pose proof (Hpow_p_pos 0) as Hpw0; rewrite Rabs_R0, Rplus_0_l in Hpw0.
        pose proof (Hinv_mono (B0_r + B1_r) (B0M + B1M) (pow (ln (IZR p * 3)) 9) ltac:(lra) ltac:(lra) Hpw0).
        lra. }
    split; [| exact (Hreal_pt beta Hz)].
    pose proof (proj1 (quad_dedekind_strip_zero_mirror p Hp Hp2 (beta, 0)) Hz) as Hzm; cbn [fst snd] in Hzm.
    replace (- 0) with 0 in Hzm by ring.
    pose proof (Hreal_pt (1 - beta) Hzm); lra.
Qed.

(* Section 2: General Odd-Prime Two-Sided 7/8 Quasi-ERH & Full Two-Sided ERH *)

Theorem quad_dedekind_7_8_probe_and_cf_closure :
  forall (p : Z) (c_p : R), Z.prime p -> (2 < p)%Z ->
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exp ((5 / 16) * ln (INR X)) *
            Rabs (prime_remainder 1%Z (Z.to_nat p) X (INR (phi_totient (Z.to_nat p))) c_p) <=
            C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
     (forall s, quad_dedekind_strip_zero p s -> 1 / 8 <= fst s <= 7 / 8) /\
     (forall (beta : R) (L : C),
        0 < beta -> beta < 1 ->
        c_lim (dirichlet_L_partial (qleg_cyl p) (beta, 0)) L ->
        c_is_zero L ->
        (1 / 8) * ln 3 <= (1 - beta) * ln (IZR p))) /\
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists W : CfPrimeStepWitness p c_p X,
              cf_scale p c_p X W *
              cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W) <=
              C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ->
     forall s, quad_dedekind_strip_zero p s -> 1 / 8 <= fst s <= 7 / 8).
Proof.
  intros p c_p Hp Hp2.
  destruct (qphase_is_primitive_and_eq p Hp Hp2) as [Hprim [_ Hpart]].
  assert (Hprim_c : is_primitive_phase_char p (fun n => - qphase p n))
    by (exact (phase_char_conj_is_primitive p (qphase p) Hprim)).
  split.
  - intro Hprobe.
    destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel p (qphase p) c_p ltac:(lia) Hprim Hprobe)
      as [Hdir [_ [Hconf Hsie]]].
    destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel p (fun n => - qphase p n) c_p ltac:(lia) Hprim_c Hprobe)
      as [Hdir_c _].
    split.
    + intros s [Hstrip [Heta | [Lp [HLp Hzp]]]]; [exact (Hconf s Hstrip Heta) |].
      assert (HLph : c_lim (dirichlet_L_partial (phase_char_cyl p (qphase p)) s) Lp)
        by (eapply c_lim_ext; [intro N; symmetry; exact (Hpart s N) | exact HLp]).
      pose proof (primitive_L_right_half_implies_two_sided_strip
                    p (qphase p) (7 / 8) ltac:(lia) Hprim Hdir Hdir_c s Lp Hstrip HLph Hzp); lra.
    + intros beta L Hb0 Hb1 HL Hz; apply (Hsie ltac:(lia) beta L Hb0 Hb1);
        [eapply c_lim_ext; [intro N; symmetry; exact (Hpart (beta, 0) N) | exact HL] | exact Hz].
  - intro Hcf.
    destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound p (qphase p) c_p ltac:(lia) Hprim Hcf)
      as [Hdir [_ [Hconf _]]].
    destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound p (fun n => - qphase p n) c_p ltac:(lia) Hprim_c Hcf)
      as [Hdir_c _].
    intros s [Hstrip [Heta | [Lp [HLp Hzp]]]]; [exact (Hconf s Hstrip Heta) |].
    assert (HLph : c_lim (dirichlet_L_partial (phase_char_cyl p (qphase p)) s) Lp)
      by (eapply c_lim_ext; [intro N; symmetry; exact (Hpart s N) | exact HLp]).
    pose proof (primitive_L_right_half_implies_two_sided_strip
                  p (qphase p) (7 / 8) ltac:(lia) Hprim Hdir Hdir_c s Lp Hstrip HLph Hzp); lra.
Qed.

Theorem quad_dedekind_erh_and_hp_closure_via_cf_frontier :
  forall (p : Z) (c_p : R) (W_op : Z) (gs : list Z) (alpha : R),
    Z.prime p -> (2 < p)%Z -> (1 <= W_op)%Z -> gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness p c_p X,
             exp (ln (INR X) / 2) *
             (cf_scale p c_p X W *
              cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W)) <=
             C0 * exp (eps * ln (INR X))) ->
    (forall s, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
    (forall s L, in_critical_strip s ->
       c_lim (dirichlet_L_partial (qleg_cyl p) s) L -> c_is_zero L -> fst s = 1 / 2) /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain p c_p) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall s L, in_critical_strip s ->
       c_lim (dirichlet_L_partial (qleg_cyl p) s) L -> c_is_zero L ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (fv : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op fv g = c_mul lam (fv g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) fv fv) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (fv : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op fv g = c_mul lam (fv g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) fv fv) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros p c_p W_op gs alpha Hp Hp2 HW Hgs Hcf.
  destruct (qphase_is_primitive_and_eq p Hp Hp2) as [Hprim [_ Hpart]].
  destruct (any_cf_step_error_resolves_grh_and_rh p (qphase p) c_p W_op gs alpha ltac:(lia) Hprim HW Hgs Hcf)
    as [_ [_ [_ [Hcmp [_ [Hcl [Hrh [_ Hhp_eta]]]]]]]].
  destruct (primitive_cf_step_error_closes_two_sided_grh p (qphase p) c_p W_op gs alpha ltac:(lia) Hprim HW Hgs Hcf)
    as [_ [_ Hcrit_p]].
  assert (Hcrit_q : forall s L, in_critical_strip s ->
    c_lim (dirichlet_L_partial (qleg_cyl p) s) L -> c_is_zero L -> fst s = 1 / 2).
  { intros s L Hs HL Hz; apply (Hcrit_p s L Hs); [| exact Hz].
    eapply c_lim_ext; [intro N; symmetry; exact (Hpart s N) | exact HL]. }
  assert (Hded : forall s, quad_dedekind_strip_zero p s -> fst s = 1 / 2)
    by (intros s [Hs [Heta | [L [HL Hz]]]]; [exact (Hcl s Hs Heta) | exact (Hcrit_q s L Hs HL Hz)]).
  destruct (hilbert_polya_circle_four_way_iff_dirichlet_grh (qleg_cyl p) W_op gs alpha HW Hgs) as [H1 [H2 H3]].
  assert (Hline_q : forall s : C, in_critical_strip s -> c_lim (dirichlet_L_partial (qleg_cyl p) s) c_zero -> on_critical_line s)
    by (intros s Hs HL; unfold on_critical_line; exact (Hcrit_q s c_zero Hs HL eq_refl)).
  assert (Hhp_q : forall s L, in_critical_strip s ->
    c_lim (dirichlet_L_partial (qleg_cyl p) s) L -> c_is_zero L ->
    u_closed_to_S1 (fst s) = (-1, 0) /\
    c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
    exists (V_op : Z -> R) (fv : Z -> C) (lam : C),
      is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
      (forall g, cf_kuttaka_op W_op alpha V_op fv g = c_mul lam (fv g)) /\
      0 < fst (c_inner_sum (gray_mirror_grid W_op gs) fv fv) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
  { intros s L Hs HL Hz; unfold c_is_zero in Hz; subst L.
    exact (conj (proj1 H1 Hline_q s Hs HL) (conj (proj1 H2 (proj1 H1 Hline_q) s Hs HL) (proj1 H3 (proj1 H2 (proj1 H1 Hline_q)) s Hs HL))). }
  exact (conj Hded (conj Hcrit_q (conj Hcmp (conj Hcl (conj Hrh (conj Hhp_q Hhp_eta)))))).
Qed.

(* Section 3: Finite Abelian / Multiquadratic Dedekind ERH & 4-Way Hilbert-Polya *)

Definition is_abelian_char_list (chis : list (nat * (nat -> cyl_val))) : Prop :=
  Forall (fun mc => coprime_supported (fst mc) (snd mc)) chis.

Definition abelian_dedekind_strip_zero (chis : list (nat * (nat -> cyl_val))) (s : C) : Prop :=
  in_critical_strip s /\
  (eta_zero s \/ exists (M : nat) (chi : nat -> cyl_val) (L : C),
     In (M, chi) chis /\ c_lim (dirichlet_L_partial chi s) L /\ c_is_zero L).

Definition quad_char_list (ps : list Z) : list (nat * (nat -> cyl_val)) :=
  map (fun p => (Z.to_nat p, qleg_cyl p)) ps.

Theorem quad_char_list_is_abelian : forall ps : list Z,
  Forall (fun p => Z.prime p /\ (2 < p)%Z) ps ->
  is_abelian_char_list (quad_char_list ps).
Proof.
  intros ps Hps; unfold is_abelian_char_list, quad_char_list; rewrite Forall_map.
  induction Hps as [| p ps' [Hp Hp2] _ IH]; constructor;
    [exact (qleg_cyl_coprime_supported p Hp Hp2) | exact IH].
Qed.

Theorem abelian_dedekind_two_sided_band_from_factors :
  forall (chis : list (nat * (nat -> cyl_val))) (lo hi : R),
    lo <= 1 / 2 <= hi ->
    (forall s, in_critical_strip s -> eta_zero s -> lo <= fst s <= hi) ->
    Forall (fun mc =>
      forall s L, in_critical_strip s ->
        c_lim (dirichlet_L_partial (snd mc) s) L -> c_is_zero L -> lo <= fst s <= hi) chis ->
    forall s, abelian_dedekind_strip_zero chis s -> lo <= fst s <= hi.
Proof.
  intros chis lo hi _ Heta Hchis s [Hs [Hzeta | [M [chi [L [Hin [HL Hz]]]]]]];
    [exact (Heta s Hs Hzeta) |].
  pose proof (proj1 (Forall_forall _ chis) Hchis (M, chi) Hin) as HF; exact (HF s L Hs HL Hz).
Qed.

Theorem multiquadratic_dedekind_7_8_closure :
  forall ps : list Z,
    Forall (fun p => Z.prime p /\ (2 < p)%Z) ps ->
    (forall s, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) ->
    Forall (fun p => exists c_p : R,
      (forall eps : R, 0 < eps ->
         exists C0 : R, 0 <= C0 /\
           forall X : nat, (1 <= X)%nat ->
             exists W : CfPrimeStepWitness p c_p X,
               cf_scale p c_p X W *
               cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W) <=
               C0 * exp ((- (1 / 8) + eps) * ln (INR X)))) ps ->
    forall s, abelian_dedekind_strip_zero (quad_char_list ps) s -> 1 / 8 <= fst s <= 7 / 8.
Proof.
  intros ps Hps Heta Hcf s Hz.
  apply (abelian_dedekind_two_sided_band_from_factors (quad_char_list ps) (1 / 8) (7 / 8) ltac:(lra) Heta);
    [| exact Hz].
  unfold quad_char_list; rewrite Forall_map.
  assert (Hboth : Forall (fun p => Z.prime p /\ (2 < p)%Z /\ exists c_p : R,
    forall eps : R, 0 < eps -> exists C0 : R, 0 <= C0 /\ forall X : nat, (1 <= X)%nat ->
      exists W : CfPrimeStepWitness p c_p X,
        cf_scale p c_p X W * cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W) <=
        C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ps)
    by (clear - Hps Hcf; induction ps as [| p ps' IH]; [constructor |]; inversion Hps; inversion Hcf; subst; constructor; tauto || (apply IH; assumption)).
  clear - Hboth; induction Hboth as [| p ps' [Hp [Hp2 [c_p Hcfp]]] _ IH]; constructor; [| exact IH].
  cbn [fst snd]; intros s0 L0 Hs0 HL0 Hz0.
  exact (proj2 (quad_dedekind_7_8_probe_and_cf_closure p c_p Hp Hp2) Hcfp s0
           (conj Hs0 (or_intror (ex_intro _ L0 (conj HL0 Hz0))))).
Qed.

Theorem multiquadratic_dedekind_erh_and_hp_closure :
  forall (p0 : Z) (ps : list Z) (W_op : Z) (gs : list Z) (alpha : R),
    Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
    (1 <= W_op)%Z -> gs <> [] ->
    Forall (fun p => exists c_p : R,
      forall eps : R, 0 < eps -> exists C0 : R, 0 <= C0 /\
        forall X : nat, (1 <= X)%nat ->
          exists W : CfPrimeStepWitness p c_p X,
            exp (ln (INR X) / 2) *
            (cf_scale p c_p X W * cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W)) <=
            C0 * exp (eps * ln (INR X))) (p0 :: ps) ->
    critical_line_eta /\
    riemann_hypothesis /\
    (forall s, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intros p0 ps W_op gs alpha Hps HW Hgs Hcf.
  inversion Hps as [| ? ? [Hp0 Hp0_2] Hps_tl]; inversion Hcf as [| ? ? [c0 Hcf0] Hcf_tl]; subst.
  destruct (quad_dedekind_erh_and_hp_closure_via_cf_frontier p0 c0 W_op gs alpha Hp0 Hp0_2 HW Hgs Hcf0)
    as [_ [_ [_ [Hcl [Hrh _]]]]].
  split; [exact Hcl | split; [exact Hrh |]].
  intros s Hs; pose proof (abelian_dedekind_two_sided_band_from_factors
    (quad_char_list (p0 :: ps)) (1 / 2) (1 / 2) ltac:(lra) (fun s0 Hs0 He => ltac:(pose proof (Hcl s0 Hs0 He); lra))) as Hband.
  assert (Hfacs : Forall (fun mc => forall s0 L0, in_critical_strip s0 ->
    c_lim (dirichlet_L_partial (snd mc) s0) L0 -> c_is_zero L0 -> 1 / 2 <= fst s0 <= 1 / 2)
    (quad_char_list (p0 :: ps))).
  { unfold quad_char_list; rewrite Forall_map; clear - Hps Hcf HW Hgs W_op alpha.
    assert (Hboth : Forall (fun p => Z.prime p /\ (2 < p)%Z /\ exists c_p : R,
      forall eps : R, 0 < eps -> exists C0 : R, 0 <= C0 /\ forall X : nat, (1 <= X)%nat ->
        exists W : CfPrimeStepWitness p c_p X,
          exp (ln (INR X) / 2) * (cf_scale p c_p X W * cf_step_err (cf_a p c_p X W) (cf_b p c_p X W) (cf_K p c_p X W)) <=
          C0 * exp (eps * ln (INR X))) (p0 :: ps)).
    { revert Hps Hcf; generalize (p0 :: ps) as xs; clear; induction xs as [| p xs' IH]; intros H1 H2;
        [constructor | inversion H1; inversion H2; subst; constructor; [tauto | apply IH; assumption]]. }
    clear Hps Hcf; induction Hboth as [| p ? [Hp [Hp2 [c_p Hcfp]]] _ IH]; constructor; [| exact IH].
    cbn [fst snd]; intros s0 L0 Hs0 HL0 Hz0.
    pose proof (proj1 (proj2 (quad_dedekind_erh_and_hp_closure_via_cf_frontier p c_p W_op gs alpha Hp Hp2 HW Hgs Hcfp))
                  s0 L0 Hs0 HL0 Hz0); lra. }
  pose proof (Hband Hfacs s Hs); lra.
Qed.

Theorem hilbert_polya_circle_four_way_iff_abelian_dedekind :
  forall (chis : list (nat * (nat -> cyl_val))) (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z -> gs <> [] ->
    let P_line := forall s : C, abelian_dedekind_strip_zero chis s -> on_critical_line s in
    let P_S1 := forall s : C, abelian_dedekind_strip_zero chis s -> u_closed_to_S1 (fst s) = (-1, 0) in
    let P_cayley := forall s : C, abelian_dedekind_strip_zero chis s ->
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
    let P_op := forall s : C, abelian_dedekind_strip_zero chis s ->
        exists (V : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
          (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
          snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
    (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op).
Proof.
  intros chis W gs alpha HW Hgs P_line P_S1 P_cayley P_op.
  assert (H1 : P_line <-> P_S1).
  { split; [intros Hl s [Hs Hz]; rewrite (Hl s (conj Hs Hz)); exact u_closed_to_S1_sign_mirror_antipode |].
    intros HS1 s [Hs Hz]; destruct (u_closed_to_S1_antipode_iff_mirror (fst s) Hs) as [Ha [Hb Hc]].
    unfold on_critical_line; apply (proj1 Hc), (proj1 Hb), (proj1 Ha); exact (HS1 s (conj Hs Hz)). }
  assert (H2 : P_line <-> P_cayley).
  { split; [intros Hl s [Hs Hz]; pose proof (cayley_S1_den_pos_strip s Hs) as Hd;
            apply (proj2 (cayley_S1_unit_circle_iff_real _ Hd)); cbn [snd];
            pose proof (Hl s (conj Hs Hz)) as He; unfold on_critical_line in He; lra |].
    intros Hc s [Hs Hz]; pose proof (cayley_S1_den_pos_strip s Hs) as Hd;
      pose proof (proj1 (cayley_S1_unit_circle_iff_real _ Hd) (Hc s (conj Hs Hz))) as He;
      cbn [snd] in He; unfold on_critical_line; lra. }
  assert (H3 : P_line <-> P_op).
  { split; [intros Hl s [Hs [Heta | [M [chi [L [Hin [HL Hz]]]]]]] |].
    - destruct (hilbert_polya_circle_four_way_iff_rh W gs alpha HW Hgs) as [Hra [Hrb Hrc]].
      assert (Hrh : riemann_hypothesis) by (intros s0 Hs0 He0; exact (Hl s0 (conj Hs0 (or_introl He0)))).
      exact (proj1 Hrc (proj1 Hrb (proj1 Hra Hrh)) s Hs Heta).
    - destruct (hilbert_polya_circle_four_way_iff_dirichlet_grh chi W gs alpha HW Hgs) as [Hda [Hdb Hdc]].
      assert (Hgl : forall s0, in_critical_strip s0 -> c_lim (dirichlet_L_partial chi s0) c_zero -> on_critical_line s0)
        by (intros s0 Hs0 HL0; exact (Hl s0 (conj Hs0 (or_intror (ex_intro _ M (ex_intro _ chi (ex_intro _ c_zero (conj Hin (conj HL0 eq_refl))))))))).
      unfold c_is_zero in Hz; subst L; exact (proj1 Hdc (proj1 Hdb (proj1 Hda Hgl)) s Hs HL).
    - intros Hop s Hs; destruct (Hop s Hs) as (_ & _ & lam & _ & _ & _ & _ & Heq);
        rewrite Heq; reflexivity. }
  split; [exact H1 | split; [tauto | tauto]].
Qed.

Lemma hp_four_way_iff_equiv :
  forall (Z1 Z2 : C -> Prop) (W : Z) (gs : list Z) (alpha : R),
    (forall s, Z1 s <-> Z2 s) ->
    ((forall s, Z1 s -> on_critical_line s) <-> (forall s, Z1 s -> u_closed_to_S1 (fst s) = (-1, 0))) /\
    ((forall s, Z1 s -> u_closed_to_S1 (fst s) = (-1, 0)) <-> (forall s, Z1 s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1)) /\
    ((forall s, Z1 s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1) <->
     (forall s, Z1 s -> exists (V : Z -> R) (f : Z -> C) (lam : C),
        is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
        (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
        0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam))) ->
    ((forall s, Z2 s -> on_critical_line s) <-> (forall s, Z2 s -> u_closed_to_S1 (fst s) = (-1, 0))) /\
    ((forall s, Z2 s -> u_closed_to_S1 (fst s) = (-1, 0)) <-> (forall s, Z2 s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1)) /\
    ((forall s, Z2 s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1) <->
     (forall s, Z2 s -> exists (V : Z -> R) (f : Z -> C) (lam : C),
        is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
        (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
        0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam))).
Proof.
  intros Z1 Z2 W gs alpha Heqv [H1 [H2 H3]].
  assert (Hiff : forall P : C -> Prop, (forall s, Z1 s -> P s) <-> (forall s, Z2 s -> P s))
    by (intro P; split; intros HP s Hs; apply HP; [exact (proj2 (Heqv s) Hs) | exact (proj1 (Heqv s) Hs)]).
  rewrite <- !(Hiff _) in *; tauto.
Qed.

Theorem hilbert_polya_circle_four_way_iff_eis_and_quad_dedekind :
  forall (p : Z) (W : Z) (gs : list Z) (alpha : R),
    (1 <= W)%Z -> gs <> [] ->
    ((let P_line := forall s : C, eis_dedekind_strip_zero s -> on_critical_line s in
      let P_S1 := forall s : C, eis_dedekind_strip_zero s -> u_closed_to_S1 (fst s) = (-1, 0) in
      let P_cayley := forall s : C, eis_dedekind_strip_zero s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
      let P_op := forall s : C, eis_dedekind_strip_zero s ->
          exists (V : Z -> R) (f : Z -> C) (lam : C),
            is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
            (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
            0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
      (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op)) /\
     (let P_line := forall s : C, quad_dedekind_strip_zero p s -> on_critical_line s in
      let P_S1 := forall s : C, quad_dedekind_strip_zero p s -> u_closed_to_S1 (fst s) = (-1, 0) in
      let P_cayley := forall s : C, quad_dedekind_strip_zero p s -> c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 in
      let P_op := forall s : C, quad_dedekind_strip_zero p s ->
          exists (V : Z -> R) (f : Z -> C) (lam : C),
            is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
            (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
            0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\ snd lam = 0 /\ s = (u_sign_mirror, fst lam) in
      (P_line <-> P_S1) /\ (P_S1 <-> P_cayley) /\ (P_cayley <-> P_op))).
Proof.
  intros p W gs alpha HW Hgs; split; eapply hp_four_way_iff_equiv;
    [| exact (hilbert_polya_circle_four_way_iff_abelian_dedekind [(3%nat, phase_char_cyl 3%Z chi3_phase)] W gs alpha HW Hgs)
     | | exact (hilbert_polya_circle_four_way_iff_abelian_dedekind [(Z.to_nat p, qleg_cyl p)] W gs alpha HW Hgs)];
    intro s; split; intros [Hs [Heta | Hex]]; split; try exact Hs; try (left; exact Heta); right;
    [destruct Hex as [M [chi [L [[Heq | []] [HL Hz]]]]]; inversion Heq; subst; exists L; split; assumption
    | destruct Hex as [L3 [HL3 Hz3]]; exists 3%nat, (phase_char_cyl 3%Z chi3_phase), L3; split; [left; reflexivity | exact (conj HL3 Hz3)]
    | destruct Hex as [M [chi [L [[Heq | []] [HL Hz]]]]]; inversion Heq; subst; exists L; split; assumption
    | destruct Hex as [Lp [HLp Hzp]]; exists (Z.to_nat p), (qleg_cyl p), Lp; split; [left; reflexivity | exact (conj HLp Hzp)]].
Qed.
