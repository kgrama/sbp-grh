(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j5_PolylogZeroFreeCore.v — Pole-Neighborhood Bounds and Dynamic
    Cutoff Parameters for Polylogarithmic Zero-Free Regions.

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
