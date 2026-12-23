(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j4_StripZeroFreeRegionsZFR.v — Horizontal Lipschitz Continuity of
    `zeta_em` and Unconditional Critical-Strip Zero-Free Region.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity
                        P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing
                        P87j3_EulerMaclaurinCont
                        P87j4_StripZeroFreeRegionsCore
                        P87j4_StripZeroFreeRegionsBounds.

Open Scope R_scope.

Theorem zeta_em_horiz_lipschitz : forall t,
  t <> 0 ->
  exists L_em : R, 0 < L_em /\
    forall sg1 sg2 Z1 Z2,
      3 / 4 <= sg1 -> sg1 <= sg2 -> sg2 <= 2 ->
      c_lim (zeta_em_partial (sg1, t)) Z1 ->
      c_lim (zeta_em_partial (sg2, t)) Z2 ->
      c_abs (c_sub Z2 Z1) <= L_em * (sg2 - sg1).
Proof.
  intros t Ht.
  destruct pseries_3_2_ub as [S32 [HS32_ge1 HS32_le]].
  set (L_em := / (t * t) + 2 * (9 + 4 * Rabs t) * S32).
  assert (HL_pos : 0 < L_em).
  { unfold L_em.
    assert (Ht2 : 0 < / (t * t)) by (apply Rinv_0_lt_compat; nra).
    pose proof (Rabs_pos t); nra. }
  exists L_em. split; [exact HL_pos |].
  intros sg1 sg2 Z1 Z2 Hsg1 H12 Hsg2 HZ1 HZ2.
  destruct (Rle_lt_or_eq_dec sg1 sg2 H12) as [Hlt | ->].
  - assert (Hpole_bd :
      c_abs (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one))) <=
      / (t * t) * (sg2 - sg1)).
    { set (z1 := (sg1 - 1, t)). set (z2 := (sg2 - 1, t)).
      replace (c_sub (sg1, t) c_one) with z1 by (unfold z1, c_sub, c_one; cbn [fst snd]; f_equal; ring).
      replace (c_sub (sg2, t) c_one) with z2 by (unfold z2, c_sub, c_one; cbn [fst snd]; f_equal; ring).
      assert (Hpole_eq : c_sub (c_inv z2) (c_inv z1) = c_mul (c_sub z1 z2) (c_mul (c_inv z1) (c_inv z2))).
      { unfold z1, z2, c_sub, c_inv, c_mul, c_norm2; cbn [fst snd].
        assert (Ht2 : 0 < t * t) by (destruct (Rtotal_order t 0) as [H | [H | H]]; [nra | contradiction | nra]).
        pose proof (Rle_0_sqr (sg1 - 1)); pose proof (Rle_0_sqr (sg2 - 1)); unfold Rsqr in *.
        assert (Hd1p : 0 < (sg1 - 1) * (sg1 - 1) + t * t) by lra.
        assert (Hd2p : 0 < (sg2 - 1) * (sg2 - 1) + t * t) by lra.
        f_equal; field; split; lra. }
      rewrite Hpole_eq, !c_abs_mul.
      assert (Hz12 : c_abs (c_sub z1 z2) = sg2 - sg1).
      { unfold z1, z2, c_abs, c_norm2, c_sub; cbn [fst snd].
        replace ((sg1 - 1 - (sg2 - 1)) * (sg1 - 1 - (sg2 - 1)) + (t - t) * (t - t))
          with ((sg2 - sg1) * (sg2 - sg1)) by ring.
        apply sqrt_square; lra. }
      pose proof (c_abs_inv_t_le (sg1 - 1) t Ht) as Hi1.
      pose proof (c_abs_inv_t_le (sg2 - 1) t Ht) as Hi2.
      fold z1 in Hi1; fold z2 in Hi2.
      pose proof (c_abs_nonneg (c_inv z1)); pose proof (c_abs_nonneg (c_inv z2)).
      assert (Hinv_t2 : / Rabs t * / Rabs t = / (t * t)).
      { assert (Hat : Rabs t <> 0) by (apply Rabs_no_R0; exact Ht).
        rewrite <- Rinv_mult. f_equal.
        rewrite <- Rabs_mult, Rabs_pos_eq by nra; reflexivity. }
      rewrite Hz12.
      apply Rle_trans with ((sg2 - sg1) * (/ Rabs t * / Rabs t)); [| rewrite Hinv_t2; lra].
      apply Rmult_le_compat_l; [lra | apply Rmult_le_compat; assumption]. }
    assert (Hterm_bd : forall k,
      c_abs (c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)) <=
      2 * (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) k)
      by (intros k; exact (zeta_em_term_horiz_diff_bound sg1 sg2 t k Hsg1 Hlt Hsg2 Ht)).
    assert (Hpart_bd : forall N,
      c_abs (c_sub (zeta_em_partial (sg2, t) N) (zeta_em_partial (sg1, t) N)) <= L_em * (sg2 - sg1)).
    { intros N.
      set (d := fun k => c_sub (zeta_em_term (sg2, t) k) (zeta_em_term (sg1, t) k)).
      assert (Hsplit :
        c_sub (zeta_em_partial (sg2, t) N) (zeta_em_partial (sg1, t) N) =
        c_add (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one)))
              (c_sum d N)).
      { unfold zeta_em_partial.
        induction N as [| m IH].
        - cbn [c_sum]; destruct (c_inv (c_sub (sg2, t) c_one)), (c_inv (c_sub (sg1, t) c_one));
            unfold c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring.
        - cbn [c_sum].
          replace (c_sub (c_add (c_inv (c_sub (sg2, t) c_one)) (c_add (c_sum (zeta_em_term (sg2, t)) m) (zeta_em_term (sg2, t) m)))
                         (c_add (c_inv (c_sub (sg1, t) c_one)) (c_add (c_sum (zeta_em_term (sg1, t)) m) (zeta_em_term (sg1, t) m))))
            with (c_add (c_sub (c_add (c_inv (c_sub (sg2, t) c_one)) (c_sum (zeta_em_term (sg2, t)) m))
                               (c_add (c_inv (c_sub (sg1, t) c_one)) (c_sum (zeta_em_term (sg1, t)) m)))
                        (d m))
            by (unfold d; destruct (c_inv (c_sub (sg2, t) c_one)), (c_inv (c_sub (sg1, t) c_one)),
                        (c_sum (zeta_em_term (sg2, t)) m), (c_sum (zeta_em_term (sg1, t)) m),
                        (zeta_em_term (sg2, t) m), (zeta_em_term (sg1, t) m);
                unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
          rewrite IH.
          destruct (c_sub (c_inv (c_sub (sg2, t) c_one)) (c_inv (c_sub (sg1, t) c_one))),
                   (c_sum d m), (d m); unfold c_add; cbn [fst snd]; f_equal; ring. }
      rewrite Hsplit.
      eapply Rle_trans; [apply c_abs_triang |].
      assert (Hsum_bd : c_abs (c_sum d N) <= 2 * (9 + 4 * Rabs t) * S32 * (sg2 - sg1)).
      { eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs1 : Rsum_nat (fun k => c_abs (d k)) N <=
                      2 * (9 + 4 * Rabs t) * (sg2 - sg1) * Rsum_nat (radial_decay (3 / 2)) N).
        { clear Hsplit. induction N as [| m IH]; cbn [Rsum_nat]; [lra |].
          pose proof (Hterm_bd m) as Hm; fold (d m) in Hm.
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH | exact Hm]. }
        eapply Rle_trans; [exact Hs1 |].
        replace (2 * (9 + 4 * Rabs t) * S32 * (sg2 - sg1))
          with (2 * (9 + 4 * Rabs t) * (sg2 - sg1) * S32) by ring.
        apply Rmult_le_compat_l; [pose proof (Rabs_pos t); nra | exact (HS32_le N)]. }
      unfold L_em; lra. }
    pose proof (c_lim_abs _ _ (c_lim_sub _ _ _ _ HZ2 HZ1)) as Ha_cv.
    destruct (Rle_lt_dec (c_abs (c_sub Z2 Z1)) (L_em * (sg2 - sg1))) as [Hle | Hgt]; [exact Hle | exfalso].
    destruct (Ha_cv ((c_abs (c_sub Z2 Z1) - L_em * (sg2 - sg1)) / 2) ltac:(lra)) as [N HN].
    specialize (HN N ltac:(lia)); pose proof (Hpart_bd N).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
  - rewrite (c_lim_unique _ _ _ HZ1 HZ2).
    replace (c_sub Z2 Z2) with c_zero by (destruct Z2; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    unfold c_abs, c_norm2, c_zero; cbn [fst snd].
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0. lra.
Qed.

(** UNCONDITIONAL CRITICAL-STRIP ZERO-FREE REGION (`Re(s) = 1` & narrow strip):
    For EVERY `t <> 0`, constructs an explicit `delta_zfr in (0, 1/8]` such that
    `zeta_em(sg, t) <> 0` on `1 - delta_zfr < sg <= 1` AND `eta(sg, t) <> 0`
    on `1 - delta_zfr < sg < 1`, with ZERO extra hypotheses. *)
Theorem unconditional_critical_strip_zero_free_region : forall t : R,
  t <> 0 ->
  exists delta_zfr : R,
    0 < delta_zfr /\
    delta_zfr <= 1 / 8 /\
    (forall sg, 1 - delta_zfr < sg <= 1 ->
      ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
    (forall sg, 1 - delta_zfr < sg < 1 ->
      ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E)).
Proof.
  intros t Ht.
  destruct (zeta_em_horiz_lipschitz t Ht) as [L_em [HL_pos Hlip]].
  set (M2 := / Rabs (2 * t) + 4 * (2 + Rabs (2 * t))).
  assert (HM2 : 0 < M2).
  { unfold M2. assert (H2t : 0 < Rabs (2 * t)) by (apply Rabs_pos_lt; lra).
    pose proof (Rinv_0_lt_compat _ H2t); lra. }
  set (K_t := 8 * pow (L_em * (5 / 4)) 4 * M2).
  assert (HK_pos : 0 < K_t).
  { unfold K_t. assert (Hp : 0 < pow (L_em * (5 / 4)) 4) by (apply pow_lt; lra).
    nra. }
  set (delta_zfr := Rmin (1 / 8) (/ (5 * K_t + 1))).
  assert (Hd_pos : 0 < delta_zfr)
    by (unfold delta_zfr; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
  assert (Hd18 : delta_zfr <= 1 / 8) by (unfold delta_zfr; apply Rmin_l).
  assert (HdK : delta_zfr <= / (5 * K_t + 1)) by (unfold delta_zfr; apply Rmin_r).
  assert (Hzeta_contradict : forall sg d,
    3 / 4 <= sg -> sg <= 1 ->
    0 < d -> 1 + d <= 2 ->
    1 + d - sg <= (5 / 4) * d ->
    K_t * d < 1 ->
    (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em) -> False).
  { intros sg d Hsg34 Hsg1 Hd0 Hd1 Hgap HKd [Z_em [HZem HZem0]].
    unfold c_is_zero in HZem0; subst Z_em.
    set (sg' := 1 + d).
    assert (Hsg' : 1 < sg' <= 2) by (unfold sg'; lra).
    destruct (zeta_converges_re_gt_1 (sg', 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
    destruct (zeta_converges_re_gt_1 (sg', t) ltac:(cbn [fst]; lra)) as [Z1 HZ1].
    destruct (zeta_converges_re_gt_1 (sg', 2 * t) ltac:(cbn [fst]; lra)) as [Z2 HZ2].
    pose proof (zeta_341_ge_1 sg' t Z0 Z1 Z2 (proj1 Hsg') HZ0 HZ1 HZ2) as H341.
    pose proof (zeta_real_pole_bound sg' Z0 Hsg' HZ0) as HB0.
    pose proof (zeta_off_real_bound sg' (2 * t) Z2 Hsg' ltac:(lra) HZ2) as HB2.
    pose proof (zeta_em_agrees_re_gt_1 sg' t Z1 (proj1 Hsg') HZ1) as HZm1.
    pose proof (Hlip sg sg' c_zero Z1 Hsg34 ltac:(unfold sg'; lra) (proj2 Hsg') HZem HZm1) as HB1_raw.
    replace (c_sub Z1 c_zero) with Z1 in HB1_raw
      by (destruct Z1; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    assert (HB1 : c_abs Z1 <= (L_em * (5 / 4)) * d).
    { eapply Rle_trans; [exact HB1_raw |].
      unfold sg' in *. replace (L_em * (5 / 4) * d) with (L_em * ((5 / 4) * d)) by ring.
      apply Rmult_le_compat_l; [lra | exact Hgap]. }
    replace (sg' - 1) with d in HB0 by (unfold sg'; ring).
    assert (Hpow0 : pow (c_abs Z0) 3 <= 8 / pow d 3).
    { assert (Hle3 : pow (c_abs Z0) 3 <= pow (2 / d) 3).
      { simpl. pose proof (c_abs_nonneg Z0).
        assert (H2d : 0 < 2 / d) by (apply Rdiv_lt_0_compat; lra).
        assert (Hsq : c_abs Z0 * c_abs Z0 <= (2 / d) * (2 / d)) by nra. nra. }
      replace (pow (2 / d) 3) with (8 / pow d 3) in Hle3 by (simpl; field; lra).
      exact Hle3. }
    assert (Hpow1 : pow (c_abs Z1) 4 <= pow (L_em * (5 / 4)) 4 * pow d 4).
    { assert (Hle4 : pow (c_abs Z1) 4 <= pow ((L_em * (5 / 4)) * d) 4).
      { simpl. pose proof (c_abs_nonneg Z1).
        assert (Hld : 0 <= (L_em * (5 / 4)) * d) by nra.
        assert (Hsq : c_abs Z1 * c_abs Z1 <= ((L_em * (5 / 4)) * d) * ((L_em * (5 / 4)) * d)) by nra. nra. }
      replace (pow ((L_em * (5 / 4)) * d) 4) with (pow (L_em * (5 / 4)) 4 * pow d 4) in Hle4 by (simpl; ring).
      exact Hle4. }
    assert (Hupper : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2 <= K_t * d).
    { assert (Hnn0 : 0 <= pow (c_abs Z0) 3) by (apply pow_le, c_abs_nonneg).
      assert (Hnn1 : 0 <= pow (c_abs Z1) 4) by (apply pow_le, c_abs_nonneg).
      assert (Hnn2 : 0 <= c_abs Z2) by apply c_abs_nonneg.
      assert (Hp01 : pow (c_abs Z0) 3 * pow (c_abs Z1) 4 <= (8 / pow d 3) * (pow (L_em * (5 / 4)) 4 * pow d 4))
        by (apply Rmult_le_compat; assumption).
      assert (Hsimp : (8 / pow d 3) * (pow (L_em * (5 / 4)) 4 * pow d 4) = 8 * pow (L_em * (5 / 4)) 4 * d)
        by (simpl; field; lra).
      rewrite Hsimp in Hp01.
      apply Rle_trans with ((8 * pow (L_em * (5 / 4)) 4 * d) * M2);
        [apply Rmult_le_compat; [nra | exact Hnn2 | exact Hp01 | exact HB2] | unfold K_t; lra]. }
    lra. }
  assert (Hzeta_zfr : forall sg, 1 - delta_zfr < sg <= 1 ->
    ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)).
  { intros sg [Hsg_lo Hsg_hi] Hex.
    destruct Hsg_hi as [Hlt | Heq].
    - set (d := 4 * (1 - sg)).
      assert (HdK4 : K_t * d < 1).
      { unfold d.
        assert (Hdel_lt : 1 - sg < / (5 * K_t + 1)) by lra.
        apply Rlt_trans with (K_t * (4 * / (5 * K_t + 1))); [nra |].
        apply (Rmult_lt_reg_r (5 * K_t + 1)); [lra |].
        replace (K_t * (4 * / (5 * K_t + 1)) * (5 * K_t + 1))
          with (4 * K_t * (/ (5 * K_t + 1) * (5 * K_t + 1))) by ring.
        rewrite Rinv_l by lra. lra. }
      apply (Hzeta_contradict sg d ltac:(lra) ltac:(lra) ltac:(unfold d; lra)
               ltac:(unfold d; lra) ltac:(unfold d; lra) HdK4 Hex).
    - subst sg.
      set (d := Rmin (1 / 4) (/ (2 * K_t + 1))).
      assert (Hd0 : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
      assert (Hd14 : d <= 1 / 4) by (unfold d; apply Rmin_l).
      assert (HdK2 : d <= / (2 * K_t + 1)) by (unfold d; apply Rmin_r).
      assert (HKd : K_t * d < 1).
      { apply Rle_lt_trans with (K_t * / (2 * K_t + 1)); [nra |].
        apply (Rmult_lt_reg_r (2 * K_t + 1)); [lra |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; lra. }
      apply (Hzeta_contradict 1 d ltac:(lra) ltac:(lra) Hd0 ltac:(lra) ltac:(lra) HKd Hex). }
  exists delta_zfr. repeat split; try assumption.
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
