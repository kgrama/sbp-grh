(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108u_EisensteinDedekindZetaErh.v — Eisenstein Field Dedekind Zeta [Q(omega)]
 *   Factorization, Critical-Strip Mirror & Full Two-Sided ERH ([fst s = 1/2]) Closure.
 *
 *  Re-exports [P108u1_EisensteinChi3Core] and proves:
 *    1. Section 1: Exact Dedekind zeta factorization [zeta_{Q(omega)}(s) = zeta(s) * L(s, chi3)]
 *       for all [1 < fst s], unconditional [L(1, chi3) > 0], and critical-strip mirror
 *       symmetry [eis_dedekind_strip_zero s <-> eis_dedekind_strip_zero (1 - fst s, - snd s)].
 *    2. Section 2: Two-sided quasi-ERH ([1/8 <= fst s <= 7/8]) + [(1/8) * ln 3] Siegel gap
 *       from the [7/8] frontier, and full two-sided ERH ([fst s = 1/2]) + RH +
 *       [OaiErhFullComparison] + 4-way Hilbert-Polya circle from the single right-half-plane
 *       CF step-error decay frontier at [q = 3].
 *
 *  Zero Admitted, zero custom Axiom (only Stdlib Classical), zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine
                        N12_QuadraticLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P85f2_ComplexEulerSieve P85n1_PrimeAbelCancel P87d_EtaZeroMirror
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P87v_QuadraticL1NonZero P87ad1_GraySpectralPinpoint
                        P87am2_DirichletEuler341 P87an1_ComplexPrimitiveCylCore
                        P87ao2a_TwistedThetaCore P87ao_ComplexPrimitiveFunctionalEq
                        P87ap_LandauRightHalfZeroFree P87aq2_PrimeGapRatioCore
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108i_OneSidedLandauPositivity P108j_OpenAiAnalyticPort
                        P108n_HilbertPolyaCircleClosure P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier
                        P108q_RamanujanCfPrimeRemainder P108r_SevenEighthsSaturationProbe
                        P108s_FiniteConductorIdealChar P108t_PrimitiveConductorGrhDescent.
From SBP Require Export P108u1_EisensteinChi3Core.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Dedekind Zeta Factorization [zeta_{Q(omega)} = zeta * L(s, chi3)]
 *            on [1 < Re(s)] & Critical-Strip Functional Mirror
 * ============================================================================ *)

Theorem eis_dedekind_converges_and_factors_re_gt_1 : forall s : C,
  1 < fst s ->
  exists Z_val L3_val : C,
    c_lim (zeta_partial s) Z_val /\
    c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s) L3_val /\
    c_lim (eis_dedekind_partial s) (c_mul Z_val L3_val) /\
    ~ c_is_zero (c_mul Z_val L3_val).
Proof.
  intros s Hsg.
  destruct (zeta_converges_re_gt_1 s Hsg) as [Z_val HZ].
  destruct (complex_primitive_L_converges_re_pos 3%Z chi3_phase ltac:(lia) chi3_is_primitive_phase_char)
    as [_ Hconv3].
  destruct (Hconv3 s ltac:(lra)) as [L3_val HL3].
  exists Z_val, L3_val.
  split; [exact HZ | split; [exact HL3 | split]].
  - set (v := fun d => c_mul (IZR (qleg 3%Z (Z.of_nat d)), 0) (nat_cpow_neg d s)).
    set (w := fun N => c_sub (eis_dedekind_partial s N) (c_mul (c_sum_from1 v N) Z_val)).
    assert (Hw_eq : forall N : nat,
      w N = c_sum_from1 (fun d => c_mul (v d) (c_sub (zeta_partial s (N / d)%nat) Z_val)) N).
    { intro N. unfold w. rewrite eis_dedekind_partial_eq_hyperbola_sum. fold v.
      assert (Halg : forall g M,
        c_sub (c_sum_from1 (fun d => c_mul (v d) (g d)) M) (c_mul (c_sum_from1 v M) Z_val) =
        c_sum_from1 (fun d => c_mul (v d) (c_sub (g d) Z_val)) M).
      { intros g M. induction M as [| k IH]; unfold c_sum_from1 in *; cbn [c_sum].
        - destruct Z_val; unfold c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring.
        - rewrite <- IH.
          destruct (c_sum (fun k0 => c_mul (v (S k0)) (g (S k0))) k),
                   (c_sum (fun k0 => v (S k0)) k), (v (S k)), Z_val, (g (S k));
            unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
      exact (Halg (fun d => zeta_partial s (N / d)%nat) N). }
    assert (Hw_cv : c_lim w c_zero).
    { destruct (pseries_converges_gt_1 (fst s) Hsg) as [La HLa].
      assert (HLa_pos : 0 < La).
      { pose proof (Rsum_nat_le_limit_nonneg _ La 1%nat (radial_decay_nonneg (fst s)) HLa) as H1.
        cbn [Rsum_nat] in H1; unfold radial_decay in H1.
        pose proof (exp_pos (- fst s * ln (INR 1))). lra. }
      assert (Hzeta_bd : forall m : nat, c_abs (c_sub (zeta_partial s m) Z_val) <= La + c_abs Z_val).
      { intro m. eapply Rle_trans; [apply c_abs_sub_triang |].
        apply Rplus_le_compat_r. eapply Rle_trans; [apply c_sum_triangle |].
        eapply Rle_trans with (Rsum_nat (radial_decay (fst s)) m);
          [apply Rsum_nat_le_compat_i; intros k _; unfold radial_decay; rewrite nat_cpow_neg_abs; lra
          | apply Rsum_nat_le_limit_nonneg; [apply radial_decay_nonneg | exact HLa]]. }
      assert (Hv_bd : forall d : nat, c_abs (v d) <= exp (- fst s * ln (INR d))).
      { intro d; unfold v; rewrite c_abs_mul, nat_cpow_neg_abs.
        assert (Hq : c_abs (IZR (qleg 3%Z (Z.of_nat d)), 0) <= 1).
        { unfold c_abs, P00R_CylinderEquivalence.c_norm2; cbn [fst snd].
          destruct (qleg_range 3%Z (Z.of_nat d)) as [-> | [-> | ->]]; cbn [IZR];
            [replace (-1 * -1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra
            | replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra
            | replace (1 * 1 + 0 * 0) with 1 by ring; rewrite sqrt_1; lra]. }
        pose proof (exp_pos (- fst s * ln (INR d))); nra. }
      assert (Hw_abs : forall eps : R, 0 < eps ->
        exists N0 : nat, forall N : nat, (N0 <= N)%nat -> c_abs (w N) < eps).
      { intros eps Heps.
        set (B := La + c_abs Z_val + 1).
        assert (HB_pos : 0 < B) by (pose proof (c_abs_nonneg Z_val); unfold B; lra).
        destruct (HLa (eps / (4 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [D HD].
        set (del := eps / (4 * (La + 1))).
        assert (Hdel : 0 < del) by (unfold del; apply Rdiv_lt_0_compat; lra).
        destruct HZ as [HZr HZi].
        destruct (HZr del Hdel) as [Kr HKr]; destruct (HZi del Hdel) as [Ki HKi].
        set (K := Nat.max Kr Ki).
        exists (Nat.max D (D * K)%nat). intros N HN.
        rewrite Hw_eq. replace N with (D + (N - D))%nat by lia.
        unfold c_sum_from1. rewrite c_sum_add_split.
        eapply Rle_lt_trans; [apply c_abs_triang |].
        assert (Hhead : c_abs (c_sum (fun k => c_mul (v (S k)) (c_sub (zeta_partial s ((D + (N - D)) / S k)%nat) Z_val)) D)
                        <= eps / 2).
        { eapply Rle_trans; [apply c_sum_triangle |].
          apply Rle_trans with (Rsum_nat (fun k => radial_decay (fst s) k * (2 * del)) D).
          - apply Rsum_nat_le_compat_i; intros k Hk.
            rewrite c_abs_mul.
            assert (Hm_ge : (K <= (D + (N - D)) / S k)%nat).
            { replace (D + (N - D))%nat with N by lia.
              apply Nat.div_le_lower_bound; [lia |].
              apply Nat.le_trans with (D * K)%nat; [apply Nat.mul_le_mono_r; lia | lia]. }
            assert (Hdif : c_abs (c_sub (zeta_partial s ((D + (N - D)) / S k)%nat) Z_val) <= 2 * del).
            { set (dx := fst (zeta_partial s ((D + (N - D)) / S k)%nat) - fst Z_val).
              set (dy := snd (zeta_partial s ((D + (N - D)) / S k)%nat) - snd Z_val).
              pose proof (HKr ((D + (N - D)) / S k)%nat ltac:(unfold K in *; lia)) as Hr'.
              pose proof (HKi ((D + (N - D)) / S k)%nat ltac:(unfold K in *; lia)) as Hi'.
              unfold R_dist in Hr', Hi'; fold dx in Hr'; fold dy in Hi'.
              eapply Rle_trans with (Rabs dx + Rabs dy); [| lra].
              unfold c_abs, P00R_CylinderEquivalence.c_norm2, c_sub; cbn [fst snd]; fold dx dy.
              rewrite <- (sqrt_square (Rabs dx + Rabs dy)) by (pose proof (Rabs_pos dx); pose proof (Rabs_pos dy); lra).
              apply sqrt_le_1_alt; unfold Rsqr.
              replace (dx * dx) with (Rabs dx * Rabs dx) by (rewrite <- Rabs_mult, Rabs_pos_eq; [reflexivity | nra]).
              replace (dy * dy) with (Rabs dy * Rabs dy) by (rewrite <- Rabs_mult, Rabs_pos_eq; [reflexivity | nra]).
              pose proof (Rabs_pos dx); pose proof (Rabs_pos dy); nra. }
            apply Rmult_le_compat; [apply c_abs_nonneg | apply c_abs_nonneg | apply Hv_bd | exact Hdif].
          - clear - HLa HLa_pos Heps Hdel.
            assert (Hsc : forall M, Rsum_nat (fun k => radial_decay (fst s) k * (2 * del)) M =
                                    (2 * del) * Rsum_nat (radial_decay (fst s)) M)
              by (intro M; induction M as [| m IHm]; cbn [Rsum_nat]; [ring | rewrite IHm; ring]).
            rewrite Hsc.
            pose proof (Rsum_nat_le_limit_nonneg _ La D (radial_decay_nonneg (fst s)) HLa) as HleLa.
            apply Rle_trans with ((2 * del) * La); [nra |].
            unfold del; replace (2 * (eps / (4 * (La + 1))) * La) with (eps / 2 * (La / (La + 1))) by (field; lra).
            assert (La / (La + 1) <= 1)
              by (apply Rmult_le_reg_r with (La + 1); [lra | replace (La / (La + 1) * (La + 1)) with La by (field; lra); lra]).
            nra. }
        assert (Htail : c_abs (c_sum (fun k => c_mul (v (S (D + k)))
                                                     (c_sub (zeta_partial s ((D + (N - D)) / S (D + k))%nat) Z_val))
                                     (N - D)%nat)
                        < eps / 2).
        { eapply Rle_lt_trans; [apply c_sum_triangle |].
          apply Rle_lt_trans with (Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat * B) (N - D)%nat).
          - apply Rsum_nat_le_compat_i; intros k _.
            rewrite c_abs_mul. apply Rmult_le_compat; [apply c_abs_nonneg | apply c_abs_nonneg | apply Hv_bd |].
            eapply Rle_trans; [apply Hzeta_bd | unfold B; lra].
          - assert (Hsc : forall f0 c0 M, Rsum_nat (fun k => f0 k * c0) M = c0 * Rsum_nat f0 M)
              by (intros f0 c0 M; induction M as [| m IHm]; cbn [Rsum_nat]; [ring | rewrite IHm; ring]).
            rewrite Hsc.
            assert (Hdif_tail : Rsum_nat (fun k => radial_decay (fst s) (D + k)%nat) (N - D)%nat =
                                Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D)
              by (replace N with (D + (N - D))%nat at 2 by lia; rewrite Rsum_nat_add_split; ring).
            rewrite Hdif_tail.
            pose proof (HD N ltac:(lia)) as HND; pose proof (HD D (le_n D)) as HDD.
            unfold R_dist in HND, HDD.
            assert (Hdiff_le : Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D < eps / (2 * B)).
            { apply Rle_lt_trans with (Rabs (Rsum_nat (radial_decay (fst s)) N - La) +
                                       Rabs (Rsum_nat (radial_decay (fst s)) D - La)).
              - eapply Rle_trans; [apply Rle_abs |].
                replace (Rsum_nat (radial_decay (fst s)) N - Rsum_nat (radial_decay (fst s)) D)
                  with ((Rsum_nat (radial_decay (fst s)) N - La) - (Rsum_nat (radial_decay (fst s)) D - La)) by ring.
                eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra].
              - replace (eps / (2 * B)) with (eps / (4 * B) + eps / (4 * B)) by (field; lra). lra. }
            replace (eps / 2) with (B * (eps / (2 * B))) by (field; lra).
            apply Rmult_lt_compat_l; [exact HB_pos | exact Hdiff_le]. }
        lra. }
      split; intros eps Heps; destruct (Hw_abs eps Heps) as [N0 HN0]; exists N0; intros n Hn;
        unfold R_dist; rewrite Rminus_0_r; pose proof (c_abs_comp_le (w n)) as [Hc1 Hc2];
        pose proof (HN0 n Hn); lra. }
    assert (Hv_eq_L3 : forall N : nat, c_sum_from1 v N = dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s N).
    { intro N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH, (proj1 (phase_char_cyl_chi3_eq_qleg3 (S k))). reflexivity. }
    assert (Hprod_cv : c_lim (fun N => c_mul (c_sum_from1 v N) Z_val) (c_mul Z_val L3_val)).
    { eapply c_lim_ext; [| exact (c_lim_mul_l _ Z_val L3_val HL3)].
      intro N; rewrite Hv_eq_L3; destruct Z_val, (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s N);
        unfold c_mul; apply injective_projections; cbn [fst snd]; ring. }
    replace (c_mul Z_val L3_val) with (c_add c_zero (c_mul Z_val L3_val))
      by (destruct (c_mul Z_val L3_val); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring).
    eapply c_lim_ext; [| exact (c_lim_add _ _ _ _ Hw_cv Hprod_cv)].
    intro N; unfold w; destruct (eis_dedekind_partial s N), (c_mul (c_sum_from1 v N) Z_val);
      unfold c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring.
  - assert (HZ_nz : ~ c_is_zero Z_val) by exact (zeta_nonzero_re_gt_1 s Z_val Hsg HZ).
    assert (HL3_q : c_lim (dirichlet_L_partial (qleg_cyl 3%Z) s) L3_val).
    { eapply c_lim_ext; [| exact HL3].
      intro N. apply dirichlet_L_partial_cyl_decode_ext.
      intro n; exact (proj1 (proj2 (phase_char_cyl_chi3_eq_qleg3 n))). }
    assert (HL3_nz : ~ c_is_zero L3_val)
      by exact (qleg_L_nonzero_re_gt_1 3%Z s L3_val prime_3_Z ltac:(lia) Hsg HL3_q).
    intro Hz. apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff Z_val L3_val)) in Hz as [H0 | H0]; contradiction.
Qed.

Theorem eis_L1_chi3_pos : exists L1 : C,
  c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) (1, 0)) L1 /\
  0 < fst L1 /\ snd L1 = 0 /\ ~ c_is_zero L1.
Proof.
  destruct (qleg_L1_exists_pos 3%Z prime_3_Z ltac:(lia)) as [L1 [Hlim [Hpos Him]]].
  exists L1. split.
  - eapply c_lim_ext; [| exact Hlim].
    intro N; apply dirichlet_L_partial_cyl_decode_ext.
    intro n; symmetry; exact (proj1 (proj2 (phase_char_cyl_chi3_eq_qleg3 n))).
  - split; [exact Hpos | split; [exact Him |]].
    intro Hz; rewrite Hz in Hpos; unfold c_zero in Hpos; cbn [fst] in Hpos; lra.
Qed.

Definition eis_dedekind_strip_zero (s : C) : Prop :=
  in_critical_strip s /\
  (eta_zero s \/ exists L3 : C, c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s) L3 /\ c_is_zero L3).

Theorem eis_dedekind_strip_zero_iff_eta_mul_L3 : forall s E L3 : C,
  in_critical_strip s ->
  c_lim (eta_partial s) E ->
  c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s) L3 ->
  (eis_dedekind_strip_zero s <-> c_is_zero (c_mul E L3)).
Proof.
  intros s E L3 Hstrip HE HL3. split.
  - intros [_ [Heta | [L3' [HL3' Hz3']]]].
    + destruct Heta as [E' [HE' HzE']].
      rewrite (c_lim_unique _ _ _ HE HE'), HzE'.
      unfold c_is_zero, c_mul, c_zero; destruct L3; cbn [fst snd]; f_equal; ring.
    + rewrite (c_lim_unique _ _ _ HL3 HL3'), Hz3'.
      unfold c_is_zero, c_mul, c_zero; destruct E; cbn [fst snd]; f_equal; ring.
  - intro Hmul. split; [exact Hstrip |].
    apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff E L3)) in Hmul as [HE0 | HL0].
    + left. exists E; exact (conj HE HE0).
    + right. exists L3; exact (conj HL3 HL0).
Qed.

Theorem eis_dedekind_strip_zero_mirror : forall s : C,
  eis_dedekind_strip_zero s <-> eis_dedekind_strip_zero (1 - fst s, - snd s).
Proof.
  assert (Hfwd : forall s : C, eis_dedekind_strip_zero s -> eis_dedekind_strip_zero (1 - fst s, - snd s)).
  { intros [sg t] [Hstrip Hzero]; cbn [fst snd] in *.
    assert (Hs' : in_critical_strip (1 - sg, - t))
      by (unfold in_critical_strip, in_unit_open in *; cbn [fst] in *; lra).
    split; [exact Hs' |].
    destruct Hzero as [Heta | [L3 [HL3 Hz3]]].
    - left. apply (proj1 (eta_zero_s_mirror_iff (sg, t) Hstrip) Heta).
    - right. unfold c_is_zero in Hz3; subst L3.
      pose proof (complex_primitive_L_functional_mirror 3%Z chi3_phase (sg, t) ltac:(lia)
                    chi3_is_primitive_phase_char Hstrip HL3) as Hmir.
      exists c_zero; split; [| reflexivity].
      eapply c_lim_ext; [| exact Hmir].
      intro N; apply dirichlet_L_partial_cyl_decode_ext.
      intro n; exact (proj2 (proj2 (phase_char_cyl_chi3_eq_qleg3 n))). }
  intro s; split; [apply Hfwd |].
  intro Hm. pose proof (Hfwd (1 - fst s, - snd s) Hm) as Hs.
  destruct s as [sg t]; cbn [fst snd] in *.
  replace (1 - (1 - sg), - - t) with (sg, t) in Hs by (f_equal; ring).
  exact Hs.
Qed.

(* ============================================================================
 * Section 2: Two-Sided Quasi-ERH & Full Two-Sided ERH ([fst s = 1/2]) Closure
 * ============================================================================ *)

Theorem eis_dedekind_7_8_probe_and_cf_closure :
  forall c_3 : R,
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exp ((5 / 16) * ln (INR X)) *
            Rabs (prime_remainder 1%Z 3%nat X (INR (phi_totient 3%nat)) c_3) <=
            C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
     (forall s, eis_dedekind_strip_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
     (forall (beta : R) (L : C),
        0 < beta -> beta < 1 ->
        c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) (beta, 0)) L ->
        c_is_zero L ->
        (1 / 8) * ln 3 <= (1 - beta) * ln (IZR 3))) /\
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists W : CfPrimeStepWitness 3%Z c_3 X,
              cf_scale 3%Z c_3 X W *
              cf_step_err (cf_a 3%Z c_3 X W) (cf_b 3%Z c_3 X W) (cf_K 3%Z c_3 X W) <=
              C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ->
     (forall s, eis_dedekind_strip_zero s -> 1 / 8 <= fst s <= 7 / 8)).
Proof.
  intro c_3; split.
  - intro Hprobe.
    destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel
                3%Z chi3_phase c_3 ltac:(lia) chi3_is_primitive_phase_char Hprobe)
      as [Hdir3 [_ [Hconf3 Hsie3]]].
    destruct (oai_common_probe_budget_closes_quasi_rh_and_siegel
                3%Z (fun n => - chi3_phase n) c_3 ltac:(lia)
                (phase_char_conj_is_primitive 3%Z chi3_phase chi3_is_primitive_phase_char) Hprobe)
      as [Hdir3c _].
    split; [| exact (Hsie3 ltac:(lia))].
    intros s [Hstrip [Heta | [L3 [HL3 Hz3]]]]; [exact (Hconf3 s Hstrip Heta) |].
    pose proof (primitive_L_right_half_implies_two_sided_strip
                  3%Z chi3_phase (7 / 8) ltac:(lia) chi3_is_primitive_phase_char
                  Hdir3 Hdir3c s L3 Hstrip HL3 Hz3) as Hbd; lra.
  - intro Hcf.
    destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound
                3%Z chi3_phase c_3 ltac:(lia) chi3_is_primitive_phase_char Hcf)
      as [Hdir3 [_ [Hconf3 _]]].
    destruct (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound
                3%Z (fun n => - chi3_phase n) c_3 ltac:(lia)
                (phase_char_conj_is_primitive 3%Z chi3_phase chi3_is_primitive_phase_char) Hcf)
      as [Hdir3c _].
    intros s [Hstrip [Heta | [L3 [HL3 Hz3]]]]; [exact (Hconf3 s Hstrip Heta) |].
    pose proof (primitive_L_right_half_implies_two_sided_strip
                  3%Z chi3_phase (7 / 8) ltac:(lia) chi3_is_primitive_phase_char
                  Hdir3 Hdir3c s L3 Hstrip HL3 Hz3) as Hbd; lra.
Qed.

Theorem eis_dedekind_erh_and_hp_closure_via_cf_frontier :
  forall (c_3 : R) (W_op : Z) (gs : list Z) (alpha : R),
    (1 <= W_op)%Z ->
    gs <> [] ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness 3%Z c_3 X,
             exp (ln (INR X) / 2) *
             (cf_scale 3%Z c_3 X W *
              cf_step_err (cf_a 3%Z c_3 X W) (cf_b 3%Z c_3 X W) (cf_K 3%Z c_3 X W)) <=
             C0 * exp (eps * ln (INR X))) ->
    (forall s, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
    (forall s L, in_critical_strip s ->
       c_lim (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s) L ->
       c_is_zero L -> fst s = 1 / 2) /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain 3%Z c_3) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain 3%Z c_3)) /\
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
         s = (u_sign_mirror, fst lam)).
Proof.
  intros c_3 W_op gs alpha HW Hgs Hcf.
  destruct (any_cf_step_error_resolves_grh_and_rh
              3%Z chi3_phase c_3 W_op gs alpha ltac:(lia) chi3_is_primitive_phase_char HW Hgs Hcf)
    as [_ [_ [_ [Hcmp [Hoai [Hcl [Hrh [Hml Hhp]]]]]]]].
  destruct (primitive_cf_step_error_closes_two_sided_grh
              3%Z chi3_phase c_3 W_op gs alpha ltac:(lia) chi3_is_primitive_phase_char HW Hgs Hcf)
    as [_ [_ Hcrit3]].
  split.
  - intros s [Hstrip [Heta | [L3 [HL3 Hz3]]]]; [exact (Hcl s Hstrip Heta) | exact (Hcrit3 s L3 Hstrip HL3 Hz3)].
  - exact (conj Hcrit3 (conj Hcmp (conj Hoai (conj Hcl (conj Hrh (conj Hml Hhp)))))).
Qed.
