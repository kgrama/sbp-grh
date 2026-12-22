(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j5_PolylogZeroFreeZFR.v — Dynamic Cutoff Polylogarithmic Zero-Free
    Region O((ln(|t|+3))^(-9)) (Section 8 of P87j_BoundaryNonVanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing
                        P87j3_EulerMaclaurinCont P87j4_StripZeroFreeRegions
                        P87j5_PolylogZeroFreeCore P87j5_PolylogZeroFreeBounds.

Open Scope R_scope.

Theorem polylog_critical_strip_zero_free_region :
  exists B0 B_zfr : R,
    8 <= B0 /\ 0 < B_zfr /\
    forall t : R, t <> 0 ->
      let delta_pl := / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9) in
      0 < delta_pl /\
      delta_pl <= 1 / 8 /\
      (forall sg, 1 - delta_pl < sg <= 1 ->
         ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
      (forall sg, 1 - delta_pl < sg < 1 ->
         ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E)).
Proof.
  destruct zeta_em_pole_nbhd_nonzero as [r0 [Hr0_pos [Hr0_18 Hpole_nz]]].
  destruct (zeta_em_polylog_growth r0 Hr0_pos) as [C_grow [HCg_pos Hgrow]].
  destruct (zeta_em_polylog_horiz_lipschitz r0 Hr0_pos) as [C_lip [HCl_pos Hlip]].
  set (K_0 := 16 * pow (C_lip * (5 / 4)) 4 * C_grow).
  assert (HK0_pos : 0 < K_0).
  { unfold K_0. assert (Hp : 0 < pow (C_lip * (5 / 4)) 4) by (apply pow_lt; lra). nra. }
  set (B0 := Rmax 8 (/ r0 + 1)).
  set (B_zfr := Rmax 4 (4 * K_0)).
  assert (HB0_8 : 8 <= B0) by (unfold B0; apply Rmax_l).
  assert (HB0_r0 : / r0 + 1 <= B0) by (unfold B0; apply Rmax_r).
  assert (HBz_4 : 4 <= B_zfr) by (unfold B_zfr; apply Rmax_l).
  assert (HBz_4K : 4 * K_0 <= B_zfr) by (unfold B_zfr; apply Rmax_r).
  exists B0, B_zfr. split; [exact HB0_8 | split; [lra |]].
  intros t Ht delta_pl.
  pose proof (ln_abs_add_3_gt_1 t) as HL1.
  assert (Hpow_ge1 : forall k : nat, 1 <= pow (ln (Rabs t + 3)) k).
  { induction k as [| k IH]; cbn [pow]; [lra | nra]. }
  pose proof (Hpow_ge1 9%nat) as HL9_ge1.
  assert (Hden_gt8 : 8 < B0 + B_zfr * pow (ln (Rabs t + 3)) 9) by nra.
  assert (Hd_pos : 0 < delta_pl) by (unfold delta_pl; apply Rinv_0_lt_compat; lra).
  assert (Hd_18 : delta_pl <= 1 / 8).
  { unfold delta_pl. replace (1 / 8) with (/ 8) by field.
    apply Rinv_le_contravar; lra. }
  assert (Hzeta_zfr : forall sg, 1 - delta_pl < sg <= 1 ->
    ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)).
  { destruct (Rle_lt_dec (Rabs t) r0) as [Hsmall | Hlarge].
    - intros sg [Hsg_lo Hsg_hi].
      assert (Ht_pos : 0 < Rabs t) by (apply Rabs_pos_lt; exact Ht).
      assert (Hd_lt_r0 : delta_pl < r0).
      { unfold delta_pl.
        apply Rlt_le_trans with (/ (/ r0 + 1)).
        - apply Rinv_lt_contravar;
            [apply Rmult_lt_0_compat; [pose proof (Rinv_0_lt_compat r0 Hr0_pos); lra | lra] |].
          assert (Hp : 0 < B_zfr * pow (ln (Rabs t + 3)) 9) by nra. lra.
        - assert (Hinv_pos : 0 < / r0 + 1)
            by (pose proof (Rinv_0_lt_compat r0 Hr0_pos); lra).
          apply (Rmult_le_reg_l (/ r0 + 1)); [exact Hinv_pos |].
          rewrite Rinv_r by lra.
          replace ((/ r0 + 1) * r0) with (1 + r0) by (field; lra).
          lra. }
      apply (Hpole_nz sg t); lra.
    - set (L := ln (Rabs t + 3)) in *.
      fold L in HL9_ge1.
      pose proof (Hpow_ge1 8%nat) as HL8_ge1. fold L in HL8_ge1.
      assert (HL_le_L9 : L <= pow L 9).
      { change (pow L 9) with (L * pow L 8). nra. }
      assert (Hd_lt_4L : delta_pl < / (4 * L)).
      { unfold delta_pl. apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; lra |].
        assert (H4L : 4 * L <= B_zfr * pow L 9) by nra. lra. }
      set (K_t := K_0 * pow L 9).
      assert (HKt_pos : 0 < K_t) by (unfold K_t; nra).
      assert (Hzeta_contradict : forall sg d,
        polylog_sg_min t <= sg -> sg <= 1 ->
        0 < d -> 1 + d <= 2 ->
        1 + d - sg <= (5 / 4) * d ->
        K_t * d < 1 ->
        (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em) -> False).
      { intros sg d Hsg_min Hsg1 Hd0 Hd1 Hgap HKd [Z_em [HZem HZ0]].
        unfold c_is_zero in HZ0; subst Z_em.
        set (sg' := 1 + d).
        assert (Hsg' : 1 < sg' <= 2) by (unfold sg'; lra).
        destruct (zeta_converges_re_gt_1 (sg', 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
        destruct (zeta_converges_re_gt_1 (sg', t) ltac:(cbn [fst]; lra)) as [Z1 HZ1].
        destruct (zeta_converges_re_gt_1 (sg', 2 * t) ltac:(cbn [fst]; lra)) as [Z2 HZ2].
        pose proof (zeta_341_ge_1 sg' t Z0 Z1 Z2 (proj1 Hsg') HZ0 HZ1 HZ2) as H341.
        pose proof (zeta_real_pole_bound sg' Z0 Hsg' HZ0) as HB0.
        pose proof (zeta_em_agrees_re_gt_1 sg' t Z1 (proj1 Hsg') HZ1) as HZm1.
        pose proof (zeta_em_agrees_re_gt_1 sg' (2 * t) Z2 (proj1 Hsg') HZ2) as HZm2.
        pose proof (Hlip t sg sg' c_zero Z1 Hlarge Hsg_min ltac:(unfold sg'; lra) (proj2 Hsg')
                      HZem HZm1) as HB1_raw.
        replace (c_sub Z1 c_zero) with Z1 in HB1_raw
          by (destruct Z1; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
        fold L in HB1_raw.
        assert (HB1 : c_abs Z1 <= (C_lip * (5 / 4) * pow L 2) * d).
        { eapply Rle_trans; [exact HB1_raw |].
          replace ((C_lip * (5 / 4) * pow L 2) * d)
            with (C_lip * pow L 2 * ((5 / 4) * d)) by ring.
          apply Rmult_le_compat_l; [assert (Hp2 : 0 <= pow L 2) by (apply pow_le; lra); nra |].
          unfold sg' in Hgap; exact Hgap. }
        assert (H2t_r0 : r0 < Rabs (2 * t)).
        { rewrite Rabs_mult, Rabs_pos_eq with (x := 2) by lra. lra. }
        assert (H2t_sg_min : polylog_sg_min (2 * t) <= sg').
        { unfold polylog_sg_min. apply Rmax_lub; [lra |].
          pose proof (ln_abs_add_3_gt_1 (2 * t)) as Hln2t.
          assert (Hinv : 0 < / (4 * ln (Rabs (2 * t) + 3)))
            by (apply Rinv_0_lt_compat; lra).
          lra. }
        pose proof (Hgrow (2 * t) sg' Z2 H2t_r0 H2t_sg_min (proj2 Hsg') HZm2) as HB2_raw.
        pose proof (ln_double_add_3_le t) as Hln_dbl. fold L in Hln_dbl.
        assert (HB2 : c_abs Z2 <= 2 * C_grow * L) by nra.
        replace (sg' - 1) with d in HB0 by (unfold sg'; ring).
        assert (Hpow0 : pow (c_abs Z0) 3 <= 8 / pow d 3).
        { assert (Hle3 : pow (c_abs Z0) 3 <= pow (2 / d) 3).
          { simpl. pose proof (c_abs_nonneg Z0).
            assert (H2d : 0 < 2 / d) by (apply Rdiv_lt_0_compat; lra).
            assert (Hsq : c_abs Z0 * c_abs Z0 <= (2 / d) * (2 / d)) by nra. nra. }
          replace (pow (2 / d) 3) with (8 / pow d 3) in Hle3 by (simpl; field; lra).
          exact Hle3. }
        assert (Hpow1 : pow (c_abs Z1) 4 <= pow (C_lip * (5 / 4)) 4 * pow L 8 * pow d 4).
        { assert (Hle4 : pow (c_abs Z1) 4 <= pow ((C_lip * (5 / 4) * pow L 2) * d) 4).
          { simpl. pose proof (c_abs_nonneg Z1).
            assert (Hp2 : 0 <= pow L 2) by (apply pow_le; lra).
            assert (Hld : 0 <= (C_lip * (5 / 4) * pow L 2) * d) by nra.
            assert (Hsq : c_abs Z1 * c_abs Z1 <= ((C_lip * (5 / 4) * pow L 2) * d) * ((C_lip * (5 / 4) * pow L 2) * d))
              by nra.
            nra. }
          replace (pow ((C_lip * (5 / 4) * pow L 2) * d) 4)
            with (pow (C_lip * (5 / 4)) 4 * pow L 8 * pow d 4) in Hle4 by (simpl; ring).
          exact Hle4. }
        assert (Hupper : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2 <= K_t * d).
        { assert (Hnn0 : 0 <= pow (c_abs Z0) 3) by (apply pow_le, c_abs_nonneg).
          assert (Hnn1 : 0 <= pow (c_abs Z1) 4) by (apply pow_le, c_abs_nonneg).
          assert (Hnn2 : 0 <= c_abs Z2) by apply c_abs_nonneg.
          assert (Hp01 : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 <=
                         (8 / pow d 3) * (pow (C_lip * (5 / 4)) 4 * pow L 8 * pow d 4))
            by (apply Rmult_le_compat; assumption).
          assert (Hsimp : (8 / pow d 3) * (pow (C_lip * (5 / 4)) 4 * pow L 8 * pow d 4) =
                          8 * pow (C_lip * (5 / 4)) 4 * pow L 8 * d)
            by (simpl; field; lra).
          rewrite Hsimp in Hp01.
          assert (Hnn_p01 : 0 <= 8 * pow (C_lip * (5 / 4)) 4 * pow L 8 * d).
          { assert (Hp4 : 0 <= pow (C_lip * (5 / 4)) 4) by (apply pow_le; lra). nra. }
          apply Rle_trans with ((8 * pow (C_lip * (5 / 4)) 4 * pow L 8 * d) * (2 * C_grow * L));
            [apply Rmult_le_compat; [nra | exact Hnn2 | exact Hp01 | exact HB2] |].
          replace ((8 * pow (C_lip * (5 / 4)) 4 * pow L 8 * d) * (2 * C_grow * L))
            with ((16 * pow (C_lip * (5 / 4)) 4 * C_grow) * (L * pow L 8) * d) by field.
          change (L * pow L 8) with (pow L 9).
          unfold K_t, K_0; lra. }
        lra. }
      intros sg [Hsg_lo Hsg_hi] Hex.
      assert (Hsg_min : polylog_sg_min t <= sg).
      { unfold polylog_sg_min; fold L; apply Rmax_lub; lra. }
      destruct Hsg_hi as [Hlt | Heq].
      + set (d := 4 * (1 - sg)).
        assert (HKd : K_t * d < 1).
        { unfold d, K_t.
          assert (Hdel_lt : 1 - sg < delta_pl) by lra.
          apply Rlt_le_trans with (K_0 * pow L 9 * (4 * delta_pl));
            [apply Rmult_lt_compat_l; [nra | lra] |].
          unfold delta_pl.
          replace (K_0 * pow L 9 * (4 * / (B0 + B_zfr * pow L 9)))
            with ((4 * K_0 * pow L 9) / (B0 + B_zfr * pow L 9)) by (unfold Rdiv; ring).
          apply (Rmult_le_reg_r (B0 + B_zfr * pow L 9)); [lra |].
          unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
          assert (Hle_bz : 4 * K_0 * pow L 9 <= B_zfr * pow L 9)
            by (apply Rmult_le_compat_r; lra).
          lra. }
        exact (Hzeta_contradict sg d Hsg_min ltac:(lra) ltac:(unfold d; lra)
                 ltac:(unfold d; lra) ltac:(unfold d; lra) HKd Hex).
      + subst sg.
        set (d := Rmin (1 / 4) (/ (2 * K_t + 1))).
        assert (Hd0 : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
        assert (Hd14 : d <= 1 / 4) by (unfold d; apply Rmin_l).
        assert (HdK2 : d <= / (2 * K_t + 1)) by (unfold d; apply Rmin_r).
        assert (HKd : K_t * d < 1).
        { apply Rle_lt_trans with (K_t * / (2 * K_t + 1)); [nra |].
          apply (Rmult_lt_reg_r (2 * K_t + 1)); [lra |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
        exact (Hzeta_contradict 1 d Hsg_min ltac:(lra) Hd0 ltac:(lra) ltac:(lra) HKd Hex). }
  split; [exact Hd_pos | split; [exact Hd_18 | split; [exact Hzeta_zfr |]]].
  intros sg [Hsg_lo Hsg_hi] [E [HE HE0]].
  assert (Hnz : (sg, t) <> (1, 0)) by (intros Heq; inversion Heq; lra).
  destruct (zeta_em_converges sg t ltac:(lra) Hnz) as [Z_em HZm].
  pose proof (eta_eq_factor_mul_zeta_em sg t E Z_em ltac:(lra) Hnz HE HZm) as Hrel.
  unfold c_is_zero in HE0. rewrite HE0 in Hrel.
  symmetry in Hrel.
  destruct (proj1 (c_mul_zero_iff _ _) Hrel) as [Hf0 | HZ0].
  - exact (eta_factor_nonzero_strip (sg, t) ltac:(cbn [fst]; lra) Hf0).
  - exact (Hzeta_zfr sg ltac:(lra) (ex_intro _ Z_em (conj HZm HZ0))).
Qed.
