(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j5_PolylogZeroFree.v — Dynamic Cutoff Polylogarithmic Zero-Free
    Region O((ln(|t|+3))^(-9)) (Section 8 of P87j_BoundaryNonVanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing
                        P87j3_EulerMaclaurinCont P87j4_StripZeroFreeRegions.

Open Scope R_scope.

Lemma zeta_em_pole_nbhd_bound : forall S32 sg t Z_em,
  (forall N, Rsum_nat (radial_decay (3 / 2)) N <= S32) ->
  3 / 4 <= sg <= 2 ->
  0 < Rabs t <= 1 ->
  c_lim (zeta_em_partial (sg, t)) Z_em ->
  c_abs (c_sub Z_em (c_inv (c_sub (sg, t) c_one))) <= 6 * S32.
Proof.
  intros S32 sg t Z_em HS32 Hsg Ht HZ.
  assert (Ht_nz : t <> 0) by (intros ->; rewrite Rabs_R0 in Ht; lra).
  assert (Hnz : (sg, t) <> (1, 0)) by (intros Heq; inversion Heq; contradiction).
  assert (Hsg_abs : Rabs sg + Rabs t <= 3) by (rewrite Rabs_pos_eq by lra; lra).
  assert (Hpart : forall N,
    c_abs (c_sub (zeta_em_partial (sg, t) N) (c_inv (c_sub (sg, t) c_one))) <= 6 * S32).
  { intros N.
    replace (c_sub (zeta_em_partial (sg, t) N) (c_inv (c_sub (sg, t) c_one)))
      with (c_sum (zeta_em_term (sg, t)) N)
      by (unfold zeta_em_partial; destruct (c_inv (c_sub (sg, t) c_one)), (c_sum (zeta_em_term (sg, t)) N);
          unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_sum_triangle |].
    assert (Hs : Rsum_nat (fun k => c_abs (zeta_em_term (sg, t) k)) N <=
                 6 * Rsum_nat (radial_decay (3 / 2)) N).
    { induction N as [| m IH]; cbn [Rsum_nat]; [lra |].
      pose proof (zeta_em_term_bound sg t m ltac:(lra) Hnz) as Hm.
      pose proof (radial_decay_nonneg (3 / 2) m).
      assert (Hm6 : c_abs (zeta_em_term (sg, t) m) <= 6 * radial_decay (3 / 2) m) by nra.
      lra. }
    eapply Rle_trans; [exact Hs |].
    pose proof (HS32 N); lra. }
  apply (c_lim_abs_le_from (fun N => c_sub (zeta_em_partial (sg, t) N) (c_inv (c_sub (sg, t) c_one)))
           (c_sub Z_em (c_inv (c_sub (sg, t) c_one))) 0%nat (6 * S32)).
  - apply c_lim_sub; [exact HZ | apply c_lim_const].
  - intros N _; apply Hpart.
Qed.

Lemma zeta_em_pole_nbhd_nonzero :
  exists r0 : R, 0 < r0 /\ r0 <= 1 / 8 /\
    forall sg t,
      0 < Rabs t <= r0 ->
      1 - r0 < sg <= 1 ->
      ~ (exists Z_em, c_lim (zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em).
Proof.
  destruct pseries_3_2_ub as [S32 [HS32_ge1 HS32_le]].
  set (r0 := Rmin (1 / 8) (/ (2 * (6 * S32 + 2)))).
  assert (Hr0_pos : 0 < r0)
    by (unfold r0; apply Rmin_pos; [lra | apply Rinv_0_lt_compat; lra]).
  assert (Hr0_18 : r0 <= 1 / 8) by (unfold r0; apply Rmin_l).
  assert (Hr0_inv : r0 <= / (2 * (6 * S32 + 2))) by (unfold r0; apply Rmin_r).
  exists r0. repeat split; try assumption.
  intros sg t [Ht0 Htr0] [Hsg_lo Hsg_hi] [Z_em [HZem HZ0]].
  unfold c_is_zero in HZ0; subst Z_em.
  assert (Hbd := zeta_em_pole_nbhd_bound S32 sg t c_zero HS32_le ltac:(lra) ltac:(lra) HZem).
  replace (c_abs (c_sub c_zero (c_inv (c_sub (sg, t) c_one))))
    with (c_abs (c_inv (c_sub (sg, t) c_one))) in Hbd
    by (destruct (c_inv (c_sub (sg, t) c_one));
        unfold c_abs, c_norm2, c_sub, c_zero; cbn [fst snd]; f_equal; ring).
  assert (Hz_nz : c_sub (sg, t) c_one <> c_zero).
  { intros Heq. unfold c_sub, c_one, c_zero in Heq; inversion Heq.
    assert (Ht_zero : t = 0) by lra. rewrite Ht_zero, Rabs_R0 in Ht0; lra. }
  assert (Hz_abs_lt : c_abs (c_sub (sg, t) c_one) < 2 * r0).
  { eapply Rle_lt_trans; [apply (proj2 (proj2 (c_abs_components _))) |].
    unfold c_sub, c_one; cbn [fst snd].
    replace (t - 0) with t by ring.
    rewrite Rabs_left1 by lra; lra. }
  assert (Hz_abs_pos : 0 < c_abs (c_sub (sg, t) c_one)).
  { pose proof (proj1 (proj2 (c_abs_components (c_sub (sg, t) c_one)))) as Him.
    unfold c_sub, c_one in Him; cbn [fst snd] in Him.
    replace (t - 0) with t in Him by ring.
    unfold c_sub, c_one; cbn [fst snd]; replace (t - 0) with t by ring; lra. }
  rewrite c_abs_inv_norm in Hbd by exact Hz_nz.
  assert (H2r0_pos : 0 < 2 * r0) by lra.
  assert (Hinv_gt : / (2 * r0) < / c_abs (c_sub (sg, t) c_one))
    by (apply Rinv_lt_contravar; nra).
  assert (Hinv_ge : 6 * S32 + 2 <= / (2 * r0)).
  { apply (Rmult_le_reg_r (2 * r0)); [exact H2r0_pos |].
    rewrite Rinv_l by lra.
    apply (Rmult_le_reg_l (/ (6 * S32 + 2))); [apply Rinv_0_lt_compat; lra |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l, Rmult_1_r by lra.
    replace (/ (6 * S32 + 2)) with (2 * / (2 * (6 * S32 + 2))) by (field; lra).
    lra. }
  lra.
Qed.

Definition polylog_cutoff_M (t : R) : nat :=
  (Z.to_nat (Z.max 0 (up (t * t))) + 2)%nat.

Definition polylog_sg_min (t : R) : R :=
  Rmax (3 / 4) (1 - / (4 * ln (Rabs t + 3))).

Lemma polylog_cutoff_M_spec : forall t : R,
  let M := polylog_cutoff_M t in
  (2 <= M)%nat /\
  t * t < INR M /\
  Rabs t < sqrt (INR M) /\
  INR (S M) <= (Rabs t + 3) * (Rabs t + 3) /\
  ln (INR (S M)) <= 2 * ln (Rabs t + 3).
Proof.
  intros t M.
  assert (HM2 : (2 <= M)%nat) by (unfold M, polylog_cutoff_M; lia).
  destruct (archimed (t * t)) as [Hup_gt Hup_le].
  assert (Hz_eq : IZR (Z.max 0 (up (t * t))) = IZR (up (t * t))).
  { f_equal. apply Z.max_r. apply le_IZR; simpl.
    pose proof (Rle_0_sqr t); unfold Rsqr in *; lra. }
  assert (HM_eq : INR M = IZR (up (t * t)) + 2).
  { unfold M, polylog_cutoff_M. rewrite plus_INR, INR_IZR_INZ.
    rewrite Z2Nat.id by lia. rewrite Hz_eq. change (INR 2) with 2; ring. }
  assert (Htt_lt : t * t < INR M) by lra.
  assert (HM_pos : 0 < INR M) by (pose proof (Rle_0_sqr t); unfold Rsqr in *; lra).
  assert (Hrt2 : Rabs t * Rabs t = t * t)
    by (rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr t); unfold Rsqr in *; lra); reflexivity).
  assert (Hrt_lt : Rabs t < sqrt (INR M)).
  { rewrite <- (sqrt_Rsqr_abs t); unfold Rsqr.
    apply sqrt_lt_1; [pose proof (Rle_0_sqr t); unfold Rsqr in *; lra | lra | exact Htt_lt]. }
  assert (HSM_le : INR (S M) <= (Rabs t + 3) * (Rabs t + 3)).
  { rewrite S_INR, HM_eq. pose proof (Rabs_pos t).
    assert (H1 : (Rabs t + 3) * (Rabs t + 3) = t * t + 6 * Rabs t + 9) by (rewrite <- Hrt2; ring).
    lra. }
  assert (Hln_SM : ln (INR (S M)) <= 2 * ln (Rabs t + 3)).
  { pose proof (Rabs_pos t).
    assert (HSM_pos : 0 < INR (S M)) by (rewrite S_INR; lra).
    replace (2 * ln (Rabs t + 3)) with (ln ((Rabs t + 3) * (Rabs t + 3)))
      by (rewrite ln_mult; lra).
    destruct HSM_le as [Hlt | Heq]; [left; apply ln_increasing; lra | rewrite Heq; right; reflexivity]. }
  repeat split; assumption.
Qed.

Lemma polylog_sg_min_term_le : forall t sg n,
  polylog_sg_min t <= sg ->
  (1 <= n <= S (polylog_cutoff_M t))%nat ->
  exp (- sg * ln (INR n)) <= 2 / INR n /\
  exp ((1 - sg) * ln (INR (S (polylog_cutoff_M t)))) <= 2.
Proof.
  intros t sg n Hsg Hn.
  set (M := polylog_cutoff_M t) in *.
  destruct (polylog_cutoff_M_spec t) as [_ [_ [_ [_ Hln_SM]]]].
  fold M in Hln_SM.
  pose proof (ln_abs_add_3_gt_1 t) as HL1.
  pose proof exp_half_lt_2_and_ln_2_gt_half as [He12 _].
  assert (Hsg_inv : 1 - sg <= / (4 * ln (Rabs t + 3))).
  { unfold polylog_sg_min in Hsg.
    pose proof (Rmax_r (3 / 4) (1 - / (4 * ln (Rabs t + 3)))). lra. }
  assert (Hbound_exp : forall m, (1 <= m <= S M)%nat ->
    exp ((1 - sg) * ln (INR m)) <= 2).
  { intros m Hm.
    assert (Hm1 : 1 <= INR m) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (HmSM : INR m <= INR (S M)) by (apply le_INR; lia).
    assert (Hln_m_nn : 0 <= ln (INR m)).
    { rewrite <- ln_1. destruct Hm1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hln_m_ub : ln (INR m) <= 2 * ln (Rabs t + 3)).
    { eapply Rle_trans; [| exact Hln_SM].
      destruct HmSM as [Hl | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hprod : (1 - sg) * ln (INR m) <= 1 / 2).
    { destruct (Rle_lt_dec (1 - sg) 0) as [Hle0 | Hgt0].
      - nra.
      - apply Rle_trans with (/ (4 * ln (Rabs t + 3)) * (2 * ln (Rabs t + 3))); [nra |].
        replace (/ (4 * ln (Rabs t + 3)) * (2 * ln (Rabs t + 3))) with (1 / 2) by (field; lra). lra. }
    assert (He_le : exp ((1 - sg) * ln (INR m)) <= exp (1 / 2)).
    { destruct Hprod as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
    lra. }
  split.
  - assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    replace (- sg * ln (INR n)) with (- ln (INR n) + (1 - sg) * ln (INR n)) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln by exact Hn0.
    pose proof (Hbound_exp n Hn) as Hb.
    unfold Rdiv. rewrite Rmult_comm.
    apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hn0 | exact Hb].
  - apply Hbound_exp; lia.
Qed.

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
