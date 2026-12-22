(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j5_PolylogZeroFreeBounds.v — Dynamic-Cutoff Growth and Horizontal
    Lipschitz Bounds for `zeta_em` in the Polylogarithmic Collar.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing
                        P87j3_EulerMaclaurinCont P87j4_StripZeroFreeRegions
                        P87j5_PolylogZeroFreeCore.

Open Scope R_scope.

Lemma zeta_em_polylog_growth : forall r0,
  0 < r0 ->
  exists C_grow : R, 0 < C_grow /\
    forall t sg Z,
      r0 < Rabs t ->
      polylog_sg_min t <= sg -> sg <= 2 ->
      c_lim (zeta_em_partial (sg, t)) Z ->
      c_abs Z <= C_grow * ln (Rabs t + 3).
Proof.
  intros r0 Hr0.
  exists (10 + 10 / r0).
  split; [assert (H10 : 0 < 10 / r0) by (apply Rdiv_lt_0_compat; lra); lra |].
  intros t sg Z Ht Hsg_lo Hsg_hi HZ.
  set (M := polylog_cutoff_M t).
  destruct (polylog_cutoff_M_spec t) as [HM2 [Htt_lt [Hrt_lt [_ Hln_SM]]]].
  fold M in HM2, Htt_lt, Hrt_lt, Hln_SM.
  assert (HM1 : (1 <= M)%nat) by lia.
  assert (HM_pos : 0 < INR M) by (apply lt_0_INR; lia).
  assert (Hsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM_pos).
  assert (Hsg34 : 3 / 4 <= sg).
  { eapply Rle_trans; [apply Rmax_l | exact Hsg_lo]. }
  assert (Ht_nz : t <> 0) by (intros ->; rewrite Rabs_R0 in Ht; lra).
  assert (Hnz : (sg, t) <> (1, 0)) by (intros Heq; inversion Heq; contradiction).
  pose proof (ln_abs_add_3_gt_1 t) as HL1.
  assert (Hpart : forall N, (M <= N)%nat ->
    c_abs (zeta_em_partial (sg, t) N) <= (10 + 10 / r0) * ln (Rabs t + 3)).
  { intros N HN.
    assert (Hsplit : zeta_em_partial (sg, t) N =
      c_add (zeta_em_partial (sg, t) M)
            (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat)).
    { unfold zeta_em_partial.
      replace N with (M + (N - M))%nat at 1 by lia.
      rewrite c_sum_split.
      destruct (c_inv (c_sub (sg, t) c_one)),
               (c_sum (zeta_em_term (sg, t)) M),
               (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat);
        unfold c_add; cbn [fst snd]; f_equal; ring. }
    rewrite Hsplit, zeta_em_partial_eq by exact Hnz.
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_sub_triang |].
    (* 1. Head sum *)
    assert (Hhead : c_abs (zeta_partial (sg, t) M) <= 2 + 4 * ln (Rabs t + 3)).
    { unfold zeta_partial, c_sum_from1.
      eapply Rle_trans; [apply c_sum_triangle |].
      assert (Hs : Rsum_nat (fun k => c_abs (nat_cpow_neg (S k) (sg, t))) M <=
                   2 * Rsum_nat (fun k => / INR (S k)) M).
      { assert (Haux : forall n, (n <= M)%nat ->
          Rsum_nat (fun k => c_abs (nat_cpow_neg (S k) (sg, t))) n <=
          2 * Rsum_nat (fun k => / INR (S k)) n).
        { clear Hsplit HN. induction n as [| n' IH]; intros HnM; cbn [Rsum_nat]; [lra |].
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [apply IH; lia |].
          rewrite nat_cpow_neg_abs; cbn [fst].
          exact (proj1 (polylog_sg_min_term_le t sg (S n') Hsg_lo ltac:(lia))). }
        apply Haux; lia. }
      eapply Rle_trans; [exact Hs |].
      pose proof (harmonic_sum_from1_le M HM1) as Hhm.
      assert (Hln_M : ln (INR M) <= 2 * ln (Rabs t + 3)).
      { eapply Rle_trans; [| exact Hln_SM].
        left; apply ln_increasing; [exact HM_pos | rewrite S_INR; lra]. }
      lra. }
    (* 2. Cutoff pole remainder *)
    assert (Hpole : c_abs (c_mul (c_inv (c_sub c_one (sg, t)))
                                 (r_cpow (INR (S M)) (c_sub c_one (sg, t)))) <= 2 / r0).
    { rewrite c_abs_mul.
      assert (Hinv : c_abs (c_inv (c_sub c_one (sg, t))) <= / r0).
      { replace (c_sub c_one (sg, t)) with (1 - sg, - t)
          by (unfold c_sub, c_one; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply c_abs_inv_t_le; lra |].
        rewrite Rabs_Ropp. apply Rinv_le_contravar; lra. }
      assert (Hpow : c_abs (r_cpow (INR (S M)) (c_sub c_one (sg, t))) <= 2).
      { rewrite r_cpow_abs. unfold c_sub, c_one; cbn [fst].
        exact (proj2 (polylog_sg_min_term_le t sg 1%nat Hsg_lo ltac:(lia))). }
      pose proof (c_abs_nonneg (c_inv (c_sub c_one (sg, t)))).
      pose proof (c_abs_nonneg (r_cpow (INR (S M)) (c_sub c_one (sg, t)))).
      eapply Rle_trans; [apply Rmult_le_compat; [assumption | assumption | exact Hinv | exact Hpow] |].
      unfold Rdiv; lra. }
    (* 3. Tail *)
    assert (Htail : c_abs (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat) <=
                    8 / r0 + 4).
    { eapply Rle_trans; [apply c_sum_triangle |].
      assert (Hs : Rsum_nat (fun j => c_abs (zeta_em_term (sg, t) (M + j)%nat)) (N - M)%nat <=
                   2 * (2 + Rabs t) * Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) (N - M)%nat).
      { clear Hsplit HN. induction (N - M)%nat as [| k IH]; cbn [Rsum_nat]; [lra |].
        rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH |].
        pose proof (zeta_em_term_bound sg t (M + k)%nat ltac:(lra) Hnz) as Hk.
        assert (Hsg_abs : Rabs sg <= 2) by (rewrite Rabs_pos_eq by lra; lra).
        pose proof (radial_decay_nonneg (3 / 2) (M + k)%nat).
        assert (Hk2 : 2 * (Rabs sg + Rabs t) * radial_decay (3 / 2) (M + k)%nat <=
                      2 * (2 + Rabs t) * radial_decay (3 / 2) (M + k)%nat) by nra.
        lra. }
      eapply Rle_trans; [exact Hs |].
      eapply Rle_trans;
        [apply Rmult_le_compat_l; [pose proof (Rabs_pos t); lra | apply radial_decay_3_2_tail_le; exact HM1] |].
      assert (Hinv_sq : / sqrt (INR M) <= / r0) by (apply Rinv_le_contravar; lra).
      assert (Hrt_sq : Rabs t / sqrt (INR M) <= 1).
      { apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra. }
      replace (2 * (2 + Rabs t) * (2 / sqrt (INR M)))
        with (8 * / sqrt (INR M) + 4 * (Rabs t / sqrt (INR M))) by (unfold Rdiv; ring).
      unfold Rdiv; lra. }
    assert (Hconst : 6 + 10 / r0 <= (6 + 10 / r0) * ln (Rabs t + 3)).
    { assert (Hnn : 0 <= 6 + 10 / r0) by (assert (H0 : 0 < 10 / r0) by (apply Rdiv_lt_0_compat; lra); lra).
      nra. }
    lra. }
  exact (c_lim_abs_le_from _ Z M _ HZ Hpart).
Qed.

Lemma zeta_em_polylog_horiz_lipschitz : forall r0,
  0 < r0 ->
  exists C_lip : R, 0 < C_lip /\
    forall t sg1 sg2 Z1 Z2,
      r0 < Rabs t ->
      polylog_sg_min t <= sg1 -> sg1 <= sg2 -> sg2 <= 2 ->
      c_lim (zeta_em_partial (sg1, t)) Z1 ->
      c_lim (zeta_em_partial (sg2, t)) Z2 ->
      c_abs (c_sub Z2 Z1) <= C_lip * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1).
Proof.
  intros r0 Hr0.
  set (C_lip := 28 + 40 / r0 + 2 / (r0 * r0)).
  assert (HC_pos : 0 < C_lip).
  { unfold C_lip.
    assert (H1 : 0 < 40 / r0) by (apply Rdiv_lt_0_compat; lra).
    assert (H2 : 0 < 2 / (r0 * r0)) by (apply Rdiv_lt_0_compat; nra).
    lra. }
  exists C_lip. split; [exact HC_pos |].
  intros t sg1 sg2 Z1 Z2 Ht Hsg1 H12 Hsg2 HZ1 HZ2.
  pose proof (ln_abs_add_3_gt_1 t) as HL1.
  assert (HL2 : 1 <= pow (ln (Rabs t + 3)) 2) by (simpl; nra).
  assert (HL12 : ln (Rabs t + 3) <= pow (ln (Rabs t + 3)) 2) by (simpl; nra).
  destruct (Rle_lt_or_eq_dec sg1 sg2 H12) as [Hlt | ->].
  - set (M := polylog_cutoff_M t).
    destruct (polylog_cutoff_M_spec t) as [HM2 [Htt_lt [Hrt_lt [_ Hln_SM]]]].
    fold M in HM2, Htt_lt, Hrt_lt, Hln_SM.
    assert (HM1 : (1 <= M)%nat) by lia.
    assert (HM_pos : 0 < INR M) by (apply lt_0_INR; lia).
    assert (Hsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM_pos).
    assert (Hsg1_34 : 3 / 4 <= sg1) by (eapply Rle_trans; [apply Rmax_l | exact Hsg1]).
    assert (Ht_nz : t <> 0) by (intros ->; rewrite Rabs_R0 in Ht; lra).
    assert (Hnz1 : (sg1, t) <> (1, 0)) by (intros Heq; inversion Heq; contradiction).
    assert (Hnz2 : (sg2, t) <> (1, 0)) by (intros Heq; inversion Heq; contradiction).
    assert (Hpart : forall N, (M <= N)%nat ->
      c_abs (c_sub (zeta_em_partial (sg2, t) N) (zeta_em_partial (sg1, t) N)) <=
      C_lip * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1)).
    { intros N HN.
      assert (Hsplit_one : forall sg, (sg, t) <> (1, 0) ->
        zeta_em_partial (sg, t) N =
        c_add (c_sub (zeta_partial (sg, t) M)
                     (c_mul (c_inv (c_sub c_one (sg, t)))
                            (r_cpow (INR (S M)) (c_sub c_one (sg, t)))))
              (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat)).
      { intros sg Hnzs.
        unfold zeta_em_partial.
        replace N with (M + (N - M))%nat at 1 by lia.
        rewrite c_sum_split.
        replace (c_add (c_inv (c_sub (sg, t) c_one))
                       (c_add (c_sum (zeta_em_term (sg, t)) M)
                              (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat)))
          with (c_add (zeta_em_partial (sg, t) M)
                      (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat))
          by (unfold zeta_em_partial;
              destruct (c_inv (c_sub (sg, t) c_one)), (c_sum (zeta_em_term (sg, t)) M),
                       (c_sum (fun j => zeta_em_term (sg, t) (M + j)%nat) (N - M)%nat);
              unfold c_add; cbn [fst snd]; f_equal; ring).
        rewrite zeta_em_partial_eq by exact Hnzs. reflexivity. }
      rewrite (Hsplit_one sg2 Hnz2), (Hsplit_one sg1 Hnz1).
      set (A1 := c_inv (c_sub c_one (sg1, t))).
      set (A2 := c_inv (c_sub c_one (sg2, t))).
      set (B1 := r_cpow (INR (S M)) (c_sub c_one (sg1, t))).
      set (B2 := r_cpow (INR (S M)) (c_sub c_one (sg2, t))).
      set (Hdiff := c_sub (zeta_partial (sg2, t) M) (zeta_partial (sg1, t) M)).
      set (Tdiff := c_sum (fun j => c_sub (zeta_em_term (sg2, t) (M + j)%nat)
                                          (zeta_em_term (sg1, t) (M + j)%nat)) (N - M)%nat).
      assert (Halg :
        c_sub (c_add (c_sub (zeta_partial (sg2, t) M) (c_mul A2 B2))
                     (c_sum (fun j => zeta_em_term (sg2, t) (M + j)%nat) (N - M)%nat))
              (c_add (c_sub (zeta_partial (sg1, t) M) (c_mul A1 B1))
                     (c_sum (fun j => zeta_em_term (sg1, t) (M + j)%nat) (N - M)%nat)) =
        c_add (c_sub Hdiff (c_add (c_mul (c_sub A2 A1) B2) (c_mul A1 (c_sub B2 B1))))
              Tdiff).
      { unfold Hdiff, Tdiff.
        rewrite <- c_sum_sub.
        destruct (zeta_partial (sg2, t) M), (zeta_partial (sg1, t) M),
                 A1, A2, B1, B2,
                 (c_sum (fun j => zeta_em_term (sg2, t) (M + j)%nat) (N - M)%nat),
                 (c_sum (fun j => zeta_em_term (sg1, t) (M + j)%nat) (N - M)%nat);
          unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
      rewrite Halg.
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_sub_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_l; apply c_abs_triang |].
      (* 1. Head difference *)
      assert (HH_bd : c_abs Hdiff <= 12 * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1)).
      { unfold Hdiff, zeta_partial, c_sum_from1.
        rewrite c_sum_sub.
        eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs : Rsum_nat (fun k => c_abs (c_sub (nat_cpow_neg (S k) (sg2, t))
                                                      (nat_cpow_neg (S k) (sg1, t)))) M <=
                     4 * ln (Rabs t + 3) * (sg2 - sg1) * Rsum_nat (fun k => / INR (S k)) M).
        { assert (Hterm_k : forall k, (k < M)%nat ->
            c_abs (c_sub (nat_cpow_neg (S k) (sg2, t)) (nat_cpow_neg (S k) (sg1, t))) <=
            4 * ln (Rabs t + 3) * (sg2 - sg1) * / INR (S k)).
          { intros k Hk.
            rewrite <- !r_cpow_nat_neg by lia; cbn [fst snd].
            assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
            eapply Rle_trans; [apply r_cpow_horiz_diff_le; [exact Hk1 | lra] |].
            pose proof (proj1 (polylog_sg_min_term_le t sg1 (S k) Hsg1 ltac:(lia))) as He_le.
            assert (Hln_k : ln (INR (S k)) <= 2 * ln (Rabs t + 3)).
            { eapply Rle_trans; [| exact Hln_SM].
              assert (Hle_in : INR (S k) <= INR (S M)) by (apply le_INR; lia).
              destruct Hle_in as [Hl | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
            assert (Hln_k_nn : 0 <= ln (INR (S k))).
            { rewrite <- ln_1. destruct Hk1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
            pose proof (exp_pos (- sg1 * ln (INR (S k)))).
            assert (Hmul : exp (- sg1 * ln (INR (S k))) * ((- sg1 - - sg2) * ln (INR (S k))) <=
                           (2 / INR (S k)) * ((sg2 - sg1) * (2 * ln (Rabs t + 3))))
              by (apply Rmult_le_compat; nra).
            lra. }
          clear Halg HN Hsplit_one.
          assert (Haux : forall n, (n <= M)%nat ->
            Rsum_nat (fun k => c_abs (c_sub (nat_cpow_neg (S k) (sg2, t))
                                            (nat_cpow_neg (S k) (sg1, t)))) n <=
            4 * ln (Rabs t + 3) * (sg2 - sg1) * Rsum_nat (fun k => / INR (S k)) n).
          { induction n as [| n' IH]; intros HnM; cbn [Rsum_nat]; [lra |].
            rewrite Rmult_plus_distr_l; apply Rplus_le_compat;
              [apply IH; lia | apply Hterm_k; lia]. }
          apply Haux; lia. }
        eapply Rle_trans; [exact Hs |].
        pose proof (harmonic_sum_from1_le M HM1) as Hhm.
        assert (Hhm2 : Rsum_nat (fun k => / INR (S k)) M <= 3 * ln (Rabs t + 3)).
        { assert (Hln_M : ln (INR M) <= 2 * ln (Rabs t + 3)).
          { eapply Rle_trans; [| exact Hln_SM]. left; apply ln_increasing; [exact HM_pos | rewrite S_INR; lra]. }
          lra. }
        replace (12 * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1))
          with (4 * ln (Rabs t + 3) * (sg2 - sg1) * (3 * ln (Rabs t + 3))) by (simpl; ring).
        apply Rmult_le_compat_l; [nra | exact Hhm2]. }
      (* 2. Pole difference part 1: (A2 - A1) * B2 *)
      assert (HA_diff : c_abs (c_sub A2 A1) <= / (r0 * r0) * (sg2 - sg1)).
      { unfold A1, A2.
        set (z1 := (1 - sg1, - t)). set (z2 := (1 - sg2, - t)).
        replace (c_sub c_one (sg1, t)) with z1 by (unfold z1, c_sub, c_one; cbn [fst snd]; f_equal; ring).
        replace (c_sub c_one (sg2, t)) with z2 by (unfold z2, c_sub, c_one; cbn [fst snd]; f_equal; ring).
        assert (Heq : c_sub (c_inv z2) (c_inv z1) = c_mul (c_sub z1 z2) (c_mul (c_inv z1) (c_inv z2))).
        { unfold z1, z2, c_sub, c_inv, c_mul, c_norm2; cbn [fst snd].
          assert (Ht2 : 0 < t * t) by nra.
          pose proof (Rle_0_sqr (1 - sg1)); pose proof (Rle_0_sqr (1 - sg2)); unfold Rsqr in *.
          f_equal; field; split; lra. }
        rewrite Heq, !c_abs_mul.
        assert (Hz12 : c_abs (c_sub z1 z2) = sg2 - sg1).
        { unfold z1, z2, c_abs, c_norm2, c_sub; cbn [fst snd].
          replace ((1 - sg1 - (1 - sg2)) * (1 - sg1 - (1 - sg2)) + (- t - - t) * (- t - - t))
            with ((sg2 - sg1) * (sg2 - sg1)) by ring.
          apply sqrt_square; lra. }
        pose proof (c_abs_inv_t_le (1 - sg1) (- t) ltac:(lra)) as Hi1.
        pose proof (c_abs_inv_t_le (1 - sg2) (- t) ltac:(lra)) as Hi2.
        fold z1 in Hi1; fold z2 in Hi2.
        rewrite Rabs_Ropp in Hi1, Hi2.
        pose proof (c_abs_nonneg (c_inv z1)); pose proof (c_abs_nonneg (c_inv z2)).
        rewrite Hz12.
        apply Rle_trans with ((sg2 - sg1) * (/ Rabs t * / Rabs t));
          [apply Rmult_le_compat_l; [lra | apply Rmult_le_compat; assumption] |].
        replace (/ Rabs t * / Rabs t) with (/ (Rabs t * Rabs t)) by (field; lra).
        assert (Hinv_r0 : / (Rabs t * Rabs t) <= / (r0 * r0))
          by (apply Rinv_le_contravar; nra).
        nra. }
      assert (HB2_le : c_abs B2 <= 2).
      { unfold B2. rewrite r_cpow_abs. unfold c_sub, c_one; cbn [fst].
        exact (proj2 (polylog_sg_min_term_le t sg2 1%nat ltac:(lra) ltac:(lia))). }
      assert (HP1_bd : c_abs (c_mul (c_sub A2 A1) B2) <= 2 / (r0 * r0) * (sg2 - sg1)).
      { rewrite c_abs_mul. pose proof (c_abs_nonneg (c_sub A2 A1)); pose proof (c_abs_nonneg B2).
        assert (Hm : c_abs (c_sub A2 A1) * c_abs B2 <= (/ (r0 * r0) * (sg2 - sg1)) * 2)
          by (apply Rmult_le_compat; assumption).
        unfold Rdiv in *; lra. }
      (* 3. Pole difference part 2: A1 * (B2 - B1) *)
      assert (HA1_le : c_abs A1 <= / r0).
      { unfold A1. replace (c_sub c_one (sg1, t)) with (1 - sg1, - t)
          by (unfold c_sub, c_one; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply c_abs_inv_t_le; lra |].
        rewrite Rabs_Ropp. apply Rinv_le_contravar; lra. }
      assert (HB_diff : c_abs (c_sub B2 B1) <= 4 * ln (Rabs t + 3) * (sg2 - sg1)).
      { unfold B1, B2. unfold c_sub at 2 3, c_one; cbn [fst snd].
        assert (HSM1 : 1 <= INR (S M)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        eapply Rle_trans; [apply r_cpow_horiz_diff_le; [exact HSM1 | lra] |].
        pose proof (proj2 (polylog_sg_min_term_le t sg1 1%nat Hsg1 ltac:(lia))) as He2.
        fold M in He2.
        assert (Hln_SM_nn : 0 <= ln (INR (S M))).
        { rewrite <- ln_1. left; apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia]. }
        pose proof (exp_pos ((1 - sg1) * ln (INR (S M)))).
        assert (Hm : exp ((1 - sg1) * ln (INR (S M))) * ((1 - sg1 - (1 - sg2)) * ln (INR (S M))) <=
                     2 * ((sg2 - sg1) * (2 * ln (Rabs t + 3))))
          by (apply Rmult_le_compat; nra).
        lra. }
      assert (HP2_bd : c_abs (c_mul A1 (c_sub B2 B1)) <= 4 / r0 * ln (Rabs t + 3) * (sg2 - sg1)).
      { rewrite c_abs_mul. pose proof (c_abs_nonneg A1); pose proof (c_abs_nonneg (c_sub B2 B1)).
        assert (Hm : c_abs A1 * c_abs (c_sub B2 B1) <= (/ r0) * (4 * ln (Rabs t + 3) * (sg2 - sg1)))
          by (apply Rmult_le_compat; assumption).
        unfold Rdiv; lra. }
      (* 4. Tail difference *)
      assert (HT_bd : c_abs Tdiff <= (36 / r0 + 16) * (sg2 - sg1)).
      { unfold Tdiff. eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs : Rsum_nat (fun j => c_abs (c_sub (zeta_em_term (sg2, t) (M + j)%nat)
                                                      (zeta_em_term (sg1, t) (M + j)%nat))) (N - M)%nat <=
                     2 * (9 + 4 * Rabs t) * (sg2 - sg1) *
                       Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) (N - M)%nat).
        { clear Halg HN Hsplit_one. induction (N - M)%nat as [| k IH]; cbn [Rsum_nat]; [lra |].
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH |].
          apply zeta_em_term_horiz_diff_bound; assumption. }
        eapply Rle_trans; [exact Hs |].
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [pose proof (Rabs_pos t); nra | apply radial_decay_3_2_tail_le; exact HM1] |].
        assert (Hinv_sq : / sqrt (INR M) <= / r0) by (apply Rinv_le_contravar; lra).
        assert (Hrt_sq : Rabs t / sqrt (INR M) <= 1).
        { apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
          unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra. }
        replace (2 * (9 + 4 * Rabs t) * (sg2 - sg1) * (2 / sqrt (INR M)))
          with ((36 * / sqrt (INR M) + 16 * (Rabs t / sqrt (INR M))) * (sg2 - sg1))
          by (unfold Rdiv; ring).
        unfold Rdiv; nra. }
      assert (HP1_pow : 2 / (r0 * r0) * (sg2 - sg1) <= 2 / (r0 * r0) * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1)).
      { apply Rmult_le_compat_r; [lra |].
        assert (Hnn : 0 <= 2 / (r0 * r0)) by (left; apply Rdiv_lt_0_compat; nra).
        nra. }
      assert (HP2_pow : 4 / r0 * ln (Rabs t + 3) * (sg2 - sg1) <= 4 / r0 * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1)).
      { apply Rmult_le_compat_r; [lra |].
        assert (Hnn : 0 <= 4 / r0) by (left; apply Rdiv_lt_0_compat; lra).
        nra. }
      assert (HT_pow : (36 / r0 + 16) * (sg2 - sg1) <= (36 / r0 + 16) * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1)).
      { apply Rmult_le_compat_r; [lra |].
        assert (Hnn : 0 <= 36 / r0 + 16) by (assert (H : 0 < 36 / r0) by (apply Rdiv_lt_0_compat; lra); lra).
        nra. }
      replace (C_lip * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1))
        with (12 * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1) +
              2 / (r0 * r0) * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1) +
              4 / r0 * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1) +
              (36 / r0 + 16) * pow (ln (Rabs t + 3)) 2 * (sg2 - sg1))
        by (unfold C_lip; field; lra).
      lra. }
    exact (c_lim_abs_le_from _ (c_sub Z2 Z1) M _ (c_lim_sub _ _ _ _ HZ2 HZ1) Hpart).
  - rewrite (c_lim_unique _ _ _ HZ1 HZ2).
    replace (c_sub Z2 Z2) with c_zero by (destruct Z2; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    unfold c_abs, c_norm2, c_zero; cbn [fst snd].
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra.
Qed.
