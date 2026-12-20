(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108t2_PrincipalCylNonZero.v — Unconditional Half-Plane Nonvanishing
 *   for Principal Characters ([f = 1]) on ALL [0 < Re(s)].
 *
 *  Decomposed from [P108t_PrimitiveConductorGrhDescent], reusing
 *  [N13f_KuttakaCoprimeLiftLine.gcd_1_add_mul_r],
 *  [P87aq2_PrimeGapRatioCore.c_sum_add_split],
 *  [P87ao2a_TwistedThetaCore.c_lim_ext], and
 *  [P87d_EtaZeroMirror.c_mul_zero_iff].
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute.
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N09_RadialDecayLine N09a_PrimeSieveLine
                        N13a_KuttakaSolverLine N13f_KuttakaCoprimeLiftLine
                        P00R_CylinderEquivalence P85e_EulerSieve
                        P85f1_ComplexSeriesCore P85f2_ComplexEulerSieve
                        P87d_EtaZeroMirror P87ao2a_TwistedThetaCore P87aq2_PrimeGapRatioCore
                        P87ap3a1_DirichletLogDerivCore P87k_DirichletCylinderL
                        P108s1_FiniteConductorCore P108t1_CoprimeEulerSieveL.
Import ListNotations.

Open Scope R_scope.

Lemma cos_sub_1_bound_nonneg : forall x : R,
  0 <= x -> Rabs (cos x - 1) <= x.
Proof.
  intros x [Hx | <-].
  - destruct (MVT_cor2 cos (fun u => - sin u) 0 x Hx (fun c _ => derivable_pt_lim_cos c))
      as [c [Hmv _]].
    rewrite cos_0 in Hmv. rewrite Hmv, Rabs_mult, Rabs_Ropp.
    pose proof (SIN_bound c) as [Hs1 Hs2].
    assert (Hsa : Rabs (sin c) <= 1) by (apply Rabs_le; lra).
    rewrite Rminus_0_r, (Rabs_pos_eq x ltac:(lra)). nra.
  - rewrite cos_0, Rminus_diag, Rabs_R0. lra.
Qed.

Lemma cos_sub_1_bound : forall x : R,
  Rabs (cos x - 1) <= Rabs x.
Proof.
  intro x. destruct (Rle_lt_dec 0 x) as [Hx | Hx].
  - rewrite (Rabs_pos_eq x Hx). exact (cos_sub_1_bound_nonneg x Hx).
  - rewrite <- cos_neg, (Rabs_left x Hx).
    apply cos_sub_1_bound_nonneg. lra.
Qed.

Lemma fst_c_mul_c_sum : forall (u : C) (g : nat -> C) (K : nat),
  fst (c_mul u (c_sum g K)) = Rsum_nat (fun k => fst (c_mul u (g k))) K.
Proof.
  intros [ur ui] g K. induction K as [| k IH]; cbn [c_sum Rsum_nat].
  - unfold c_mul, c_zero; cbn [fst snd]; ring.
  - rewrite <- IH. destruct (c_sum g k), (g k); unfold c_add, c_mul; cbn [fst snd]; ring.
Qed.

Lemma Rsum_nat_block_ge : forall (h : nat -> R) (M : nat) (c : R) (b : nat),
  (1 <= M)%nat ->
  (forall j : nat, 0 <= h j) ->
  (forall q : nat, (q < b)%nat -> c <= h (q * M)%nat) ->
  INR b * c <= Rsum_nat h (b * M)%nat.
Proof.
  intros h M c b HM Hnn Hblk. induction b as [| q IH].
  - cbn [INR Nat.mul Rsum_nat]. lra.
  - assert (IHq : INR q * c <= Rsum_nat h (q * M)%nat)
      by (apply IH; intros q0 Hq0; apply Hblk; lia).
    assert (Hstep_blk : forall r : nat, (1 <= r)%nat ->
      h (q * M)%nat <= Rsum_nat h (q * M + r)%nat - Rsum_nat h (q * M)%nat).
    { intros r Hr. induction r as [| r' IHr]; [lia |].
      destruct (Nat.eq_dec r' 0%nat) as [-> | Hr'].
      - rewrite Nat.add_1_r. cbn [Rsum_nat]. lra.
      - specialize (IHr ltac:(lia)).
        replace (q * M + S r')%nat with (S (q * M + r')) by lia.
        cbn [Rsum_nat]. pose proof (Hnn (q * M + r')%nat). lra. }
    pose proof (Hstep_blk M HM) as Hbl.
    replace (S q * M)%nat with (q * M + M)%nat by lia.
    pose proof (Hblk q ltac:(lia)) as Hq.
    rewrite S_INR. lra.
Qed.

Theorem principal_cyl_diverges_re_0_1 : forall M s,
  (1 <= M)%nat ->
  0 < fst s <= 1 ->
  forall L : C, ~ c_lim (dirichlet_L_partial (principal_cyl M) s) L.
Proof.
  intros M [sg t] HM [Hsg0 Hsg1] L [HLr HLi]; cbn [fst snd] in *.
  set (alpha := 1 / (2 * (Rabs t + 1))).
  assert (Halpha : 0 < alpha).
  { unfold alpha. pose proof (Rabs_pos t). apply Rdiv_lt_0_compat; lra. }
  set (delta := exp alpha).
  assert (Hdelta1 : 1 < delta) by (unfold delta; rewrite <- exp_0; apply exp_increasing; exact Halpha).
  assert (Hdelta_pos : 0 < delta) by (unfold delta; apply exp_pos).
  set (eps0 := (delta - 1) / (16 * delta * INR M)).
  assert (HMR : 0 < INR M) by (apply lt_0_INR; exact HM).
  assert (Heps0 : 0 < eps0).
  { unfold eps0. apply Rdiv_lt_0_compat; [lra | apply Rmult_lt_0_compat; [lra | exact HMR]]. }
  destruct (HLr eps0 Heps0) as [Nr HNr].
  destruct (HLi eps0 Heps0) as [Ni HNi].
  set (K0 := Nat.max Nr Ni).
  destruct (archimed (4 * INR M / (delta - 1))) as [HK_arch _].
  set (K1 := (Z.to_nat (Z.max 1 (up (4 * INR M / (delta - 1)))) + K0 + 1)%nat).
  set (N1 := (K1 * M)%nat).
  assert (HN1_K0 : (K0 <= N1)%nat).
  { unfold N1, K1.
    assert (H1M : (K1 <= K1 * M)%nat) by (destruct M; [lia | rewrite Nat.mul_comm; cbn [Nat.mul]; lia]).
    lia. }
  assert (HN1_pos : (1 <= N1)%nat) by (unfold N1, K1; destruct M; [lia | cbn [Nat.mul]; lia]).
  assert (HN1_bd : 4 * INR M / (delta - 1) <= INR N1).
  { assert (Hle_K1 : 4 * INR M / (delta - 1) <= INR K1).
    { unfold K1.
      apply Rle_trans with (IZR (Z.max 1 (up (4 * INR M / (delta - 1))))).
      - apply Rle_trans with (IZR (up (4 * INR M / (delta - 1)))); [lra | apply IZR_le; lia].
      - rewrite (INR_IZR_INZ (Z.to_nat (Z.max 1 (up (4 * INR M / (delta - 1)))) + K0 + 1)%nat).
        apply IZR_le. rewrite !Nat2Z.inj_add, Z2Nat.id by lia. lia. }
    apply Rle_trans with (INR K1); [exact Hle_K1 |].
    apply le_INR. destruct M; [lia | unfold N1; rewrite Nat.mul_comm; cbn [Nat.mul]; lia]. }
  assert (HN1_del : 4 * INR M <= (delta - 1) * INR N1).
  { apply Rmult_le_reg_r with (/ (delta - 1)); [apply Rinv_0_lt_compat; lra |].
    replace ((delta - 1) * INR N1 * / (delta - 1)) with (INR N1) by (field; lra).
    exact HN1_bd. }
  destruct (archimed (delta * INR N1)) as [Hup1 Hup2].
  set (N2 := Z.to_nat (up (delta * INR N1) - 1)).
  assert (HN2_pos_Z : (1 <= up (delta * INR N1) - 1)%Z).
  { assert (Hgt1 : 1 < delta * INR N1).
    { apply Rlt_le_trans with (1 * INR N1); [replace 1 with (INR 1) by reflexivity; rewrite Rmult_1_l; apply lt_INR; lia |].
      destruct (le_lt_dec 2 N1) as [H2 | H2].
      - assert (2 <= INR N1) by (replace 2 with (INR 2) by reflexivity; apply le_INR; exact H2). nra.
      - assert (N1 = 1%nat) by lia.
        assert (4 * INR M <= (delta - 1) * INR 1) by (rewrite <- H; exact HN1_del).
        assert (1 <= INR M) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HM).
        cbn [INR] in *. lra. }
    assert (H1up : (2 <= up (delta * INR N1))%Z).
    { destruct (Z_le_gt_dec 2 (up (delta * INR N1))) as [| Hlt2]; [assumption |].
      assert (IZR (up (delta * INR N1)) <= 1) by (replace 1 with (IZR 1) by reflexivity; apply IZR_le; lia).
      lra. }
    lia. }
  assert (HN2_bounds : delta * INR N1 - 1 < INR N2 /\ INR N2 <= delta * INR N1).
  { unfold N2. rewrite (INR_IZR_INZ (Z.to_nat (up (delta * INR N1) - 1))), Z2Nat.id by lia.
    rewrite minus_IZR; cbn [IZR]; lra. }
  assert (HN1_lt_N2 : (N1 < N2)%nat).
  { assert (H1M : 1 <= INR M) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HM).
    assert (INR N1 < INR N2) by lra.
    apply INR_lt; exact H. }
  set (m := ((N2 - N1) / M)%nat).
  assert (Hm_rem : (N2 - N1 < (m + 1) * M)%nat).
  { pose proof (Nat.div_mod (N2 - N1)%nat M ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound (N2 - N1)%nat M ltac:(lia)) as Hub.
    fold m in Hdm. rewrite Nat.mul_add_distr_r, Nat.mul_1_l. lia. }
  assert (Hm_pos : (1 <= m)%nat).
  { destruct (Nat.eq_dec m 0%nat) as [Hm0 |]; [| lia].
    exfalso.
    rewrite Hm0, Nat.add_0_l, Nat.mul_1_l in Hm_rem.
    assert (INR N2 - INR N1 < INR M).
    { rewrite <- minus_INR by lia. apply lt_INR; exact Hm_rem. }
    assert (1 <= INR M) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HM).
    lra. }
  assert (Hm_bd : (delta - 1) * INR N1 <= 2 * INR m * INR M).
  { assert (Hdiff : INR (N2 - N1)%nat < (INR m + 1) * INR M).
    { replace 1 with (INR 1) by reflexivity.
      rewrite <- plus_INR, <- mult_INR. apply lt_INR; exact Hm_rem. }
    rewrite minus_INR in Hdiff by lia.
    assert (H1M : 1 <= INR M) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HM).
    assert (H1m : 1 <= INR m) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hm_pos).
    nra. }
  assert (HmM_le : (m * M <= N2 - N1)%nat).
  { pose proof (Nat.div_mod (N2 - N1)%nat M ltac:(lia)) as Hdm.
    fold m in Hdm. rewrite Nat.mul_comm in Hdm. lia. }
  set (D := c_sub (dirichlet_L_partial (principal_cyl M) (sg, t) N2)
                  (dirichlet_L_partial (principal_cyl M) (sg, t) N1)).
  set (u := c_exp_cyl 0 (t * ln (INR N1))).
  assert (HD_split :
    D = c_sum (fun j => c_mul (cyl_decode (principal_cyl M (S (N1 + j))))
                              (nat_cpow_neg (S (N1 + j)) (sg, t))) (N2 - N1)%nat).
  { unfold D, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
    replace N2 with (N1 + (N2 - N1))%nat at 1 by lia.
    rewrite c_sum_add_split.
    destruct (c_sum (fun k => c_mul (cyl_decode (principal_cyl M (S k))) (nat_cpow_neg (S k) (sg, t))) N1),
             (c_sum (fun k => c_mul (cyl_decode (principal_cyl M (S (N1 + k)))) (nat_cpow_neg (S (N1 + k)) (sg, t))) (N2 - N1)%nat);
      unfold c_add, c_sub; cbn [fst snd]; f_equal; ring. }
  set (h := fun j =>
    fst (c_mul u (c_mul (cyl_decode (principal_cyl M (S (N1 + j))))
                        (nat_cpow_neg (S (N1 + j)) (sg, t))))).
  assert (Hh_lower : forall j, (j < N2 - N1)%nat ->
    0 <= h j /\
    (Nat.gcd (S (N1 + j)) M = 1%nat -> 1 / (2 * delta * INR N1) <= h j)).
  { intros j Hj. unfold h, principal_cyl.
    assert (Hj_pos : (1 <= S (N1 + j))%nat) by lia.
    assert (HN1R : 0 < INR N1) by (apply lt_0_INR; exact HN1_pos).
    assert (HnR : 0 < INR (S (N1 + j))) by (apply lt_0_INR; exact Hj_pos).
    assert (HN2R : 0 < INR N2) by (apply lt_0_INR; lia).
    destruct (Nat.eqb_spec (Nat.gcd (S (N1 + j)) M) 1%nat) as [Hg1 | Hne].
    - assert (Hdec1 : cyl_decode (cyl_finite 0 0) = (1, 0)).
      { unfold cyl_decode; destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0; f_equal; ring. }
      rewrite Hdec1.
      assert (Hmul_c : c_mul u (c_mul (1, 0) (nat_cpow_neg (S (N1 + j)) (sg, t))) =
                       c_exp_cyl (- sg * ln (INR (S (N1 + j))))
                                 (- t * (ln (INR (S (N1 + j))) - ln (INR N1)))).
      { unfold u, nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp, c_mul; cbn [fst snd].
        replace ((0 - 0) / 1) with 0 by field.
        replace ((- sg * ln (INR (S (N1 + j))) - 0) / 1) with (- sg * ln (INR (S (N1 + j)))) by field.
        replace (- t * (ln (INR (S (N1 + j))) - ln (INR N1)))
          with (t * ln (INR N1) + - t * ln (INR (S (N1 + j)))) by ring.
        rewrite exp_0, cos_plus, sin_plus. f_equal; ring. }
      rewrite Hmul_c.
      unfold c_exp_cyl, cyl_decode, ccx_re, cval_exp; cbn [fst snd].
      replace ((- sg * ln (INR (S (N1 + j))) - 0) / 1) with (- sg * ln (INR (S (N1 + j)))) by field.
      assert (Hln_n1 : ln (INR N1) <= ln (INR (S (N1 + j)))).
      { left. apply ln_increasing; [exact HN1R | apply lt_INR; lia]. }
      assert (Hln_n2 : ln (INR (S (N1 + j))) <= ln (delta * INR N1)).
      { assert (Hle_n2 : INR (S (N1 + j)) <= delta * INR N1)
          by (apply Rle_trans with (INR N2); [apply le_INR; lia | exact (proj2 HN2_bounds)]).
        destruct Hle_n2 as [Hlt | Heq]; [left; apply ln_increasing; lra | rewrite Heq; right; reflexivity]. }
      assert (Hln_diff : 0 <= ln (INR (S (N1 + j))) - ln (INR N1) <= alpha).
      { rewrite ln_mult in Hln_n2 by lra.
        replace (ln delta) with alpha in Hln_n2 by (unfold delta; rewrite ln_exp; reflexivity).
        lra. }
      assert (Harg : Rabs (- t * (ln (INR (S (N1 + j))) - ln (INR N1))) <= 1 / 2).
      { rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq _ (proj1 Hln_diff)).
        apply Rle_trans with (Rabs t * alpha).
        - apply Rmult_le_compat_l; [apply Rabs_pos | exact (proj2 Hln_diff)].
        - unfold alpha. pose proof (Rabs_pos t).
          apply Rmult_le_reg_r with (2 * (Rabs t + 1)); [lra |].
          replace (Rabs t * (1 / (2 * (Rabs t + 1))) * (2 * (Rabs t + 1))) with (Rabs t) by (field; lra).
          lra. }
      pose proof (cos_sub_1_bound (- t * (ln (INR (S (N1 + j))) - ln (INR N1)))) as Hcos.
      assert (Hcos_ge : 1 / 2 <= cos (- t * (ln (INR (S (N1 + j))) - ln (INR N1)))).
      { assert (Hcos' : Rabs (cos (- t * (ln (INR (S (N1 + j))) - ln (INR N1))) - 1) <= 1 / 2) by lra.
        unfold Rabs in Hcos'; destruct (Rcase_abs (cos (- t * (ln (INR (S (N1 + j))) - ln (INR N1))) - 1)); lra. }
      assert (Hexp_ge : 1 / (delta * INR N1) <= exp (- sg * ln (INR (S (N1 + j))))).
      { replace (1 / (delta * INR N1)) with (exp (- ln (delta * INR N1))).
        - assert (H0ln : 0 <= ln (INR (S (N1 + j)))).
          { rewrite <- ln_1.
            assert (Hge1 : 1 <= INR (S (N1 + j))) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hj_pos).
            destruct Hge1 as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
          assert (Hle_exp : - ln (delta * INR N1) <= - sg * ln (INR (S (N1 + j)))) by nra.
          destruct Hle_exp as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
        - rewrite exp_Ropp, exp_ln by lra. unfold Rdiv; ring. }
      assert (Hprod_ge : 1 / (2 * delta * INR N1) <=
                         exp (- sg * ln (INR (S (N1 + j)))) * cos (- t * (ln (INR (S (N1 + j))) - ln (INR N1)))).
      { replace (1 / (2 * delta * INR N1)) with ((1 / (delta * INR N1)) * (1 / 2)) by (field; lra).
        apply Rmult_le_compat; [left; apply Rdiv_lt_0_compat; lra | lra | exact Hexp_ge | exact Hcos_ge]. }
      split; [| intros _; exact Hprod_ge].
      left; eapply Rlt_le_trans; [| exact Hprod_ge]; apply Rdiv_lt_0_compat; lra.
    - split.
      + unfold cyl_decode, c_mul, c_zero; cbn [fst snd]. right; ring.
      + intro Hg1; contradiction. }
  assert (Hh_nonneg_all : forall j : nat, 0 <= if le_lt_dec (N2 - N1) j then 0 else h j).
  { intro j. destruct (le_lt_dec (N2 - N1) j); [lra | exact (proj1 (Hh_lower j l))]. }
  assert (Hsum_blk :
    INR m * (1 / (2 * delta * INR N1)) <=
    Rsum_nat (fun j => if le_lt_dec (N2 - N1) j then 0 else h j) (m * M)%nat).
  { apply Rsum_nat_block_ge; [exact HM | exact Hh_nonneg_all |].
    intros q Hq.
    assert (HqM_lt : (q * M < N2 - N1)%nat).
    { apply Nat.lt_le_trans with (m * M)%nat; [| exact HmM_le].
      apply Nat.mul_lt_mono_pos_r; lia. }
    destruct (le_lt_dec (N2 - N1) (q * M)%nat); [lia |].
    apply (proj2 (Hh_lower (q * M)%nat l)).
    replace (S (N1 + q * M))%nat with (1 + (K1 + q) * M)%nat by (unfold N1; lia).
    apply gcd_1_add_mul_r. }
  assert (Hsum_full :
    Rsum_nat (fun j => if le_lt_dec (N2 - N1) j then 0 else h j) (m * M)%nat <=
    Rsum_nat h (N2 - N1)%nat).
  { apply Rle_trans with (Rsum_nat (fun j => if le_lt_dec (N2 - N1) j then 0 else h j) (N2 - N1)%nat).
    - apply Rsum_nat_mono; [exact Hh_nonneg_all | exact HmM_le].
    - right. clear - HmM_le.
      assert (Hext : forall L, (L <= N2 - N1)%nat ->
        Rsum_nat (fun j => if le_lt_dec (N2 - N1) j then 0 else h j) L = Rsum_nat h L).
      { intros L HL. induction L as [| j IHj]; cbn [Rsum_nat]; [reflexivity |].
        rewrite IHj by lia. destruct (le_lt_dec (N2 - N1) j); [lia | reflexivity]. }
      exact (Hext (N2 - N1)%nat (le_n _)). }
  assert (HD_ge : 4 * eps0 <= c_abs D).
  { assert (Hu_abs : c_abs u = 1) by (unfold u; rewrite c_exp_cyl_abs, exp_0; reflexivity).
    assert (HD_fst : fst (c_mul u D) <= c_abs D).
    { rewrite <- Rmult_1_l with (r := c_abs D), <- Hu_abs, <- c_abs_mul.
      eapply Rle_trans; [apply Rle_abs | exact (proj1 (c_abs_components (c_mul u D)))]. }
    assert (HD_sum : fst (c_mul u D) = Rsum_nat h (N2 - N1)%nat).
    { rewrite HD_split, fst_c_mul_c_sum. reflexivity. }
    assert (Heps_bd : 4 * eps0 <= INR m * (1 / (2 * delta * INR N1))).
    { assert (HN1R : 0 < INR N1) by (apply lt_0_INR; exact HN1_pos).
      unfold eps0.
      replace (4 * ((delta - 1) / (16 * delta * INR M)))
        with (((delta - 1) * INR N1) / (2 * INR M) * (1 / (2 * delta * INR N1)))
        by (field; lra).
      apply Rmult_le_compat_r.
      - left. apply Rdiv_lt_0_compat; lra.
      - apply Rmult_le_reg_r with (2 * INR M); [lra |].
        replace ((delta - 1) * INR N1 / (2 * INR M) * (2 * INR M))
          with ((delta - 1) * INR N1) by (field; lra).
        replace (INR m * (2 * INR M)) with (2 * INR m * INR M) by ring.
        exact Hm_bd. }
    lra. }
  pose proof (HNr N1 ltac:(unfold K0 in *; lia)) as Hr1.
  pose proof (HNr N2 ltac:(unfold K0 in *; lia)) as Hr2.
  pose proof (HNi N1 ltac:(unfold K0 in *; lia)) as Hi1.
  pose proof (HNi N2 ltac:(unfold K0 in *; lia)) as Hi2.
  unfold R_dist in Hr1, Hr2, Hi1, Hi2.
  assert (Hre_D : Rabs (fst D) < 2 * eps0).
  { unfold D, c_sub; cbn [fst].
    replace (fst (dirichlet_L_partial (principal_cyl M) (sg, t) N2) -
             fst (dirichlet_L_partial (principal_cyl M) (sg, t) N1))
      with ((fst (dirichlet_L_partial (principal_cyl M) (sg, t) N2) - fst L) -
            (fst (dirichlet_L_partial (principal_cyl M) (sg, t) N1) - fst L)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  assert (Him_D : Rabs (snd D) < 2 * eps0).
  { unfold D, c_sub; cbn [snd].
    replace (snd (dirichlet_L_partial (principal_cyl M) (sg, t) N2) -
             snd (dirichlet_L_partial (principal_cyl M) (sg, t) N1))
      with ((snd (dirichlet_L_partial (principal_cyl M) (sg, t) N2) - snd L) -
            (snd (dirichlet_L_partial (principal_cyl M) (sg, t) N1) - snd L)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  assert (HD_lt : c_abs D < 4 * eps0).
  { destruct D as [dr di]; unfold c_abs, P00R_CylinderEquivalence.c_norm2; cbn [fst snd] in *.
    apply Rle_lt_trans with (Rabs dr + Rabs di); [| lra].
    rewrite <- (sqrt_square (Rabs dr + Rabs di)) by (pose proof (Rabs_pos dr); pose proof (Rabs_pos di); lra).
    apply sqrt_le_1_alt.
    assert (Hdr2 : dr * dr = Rabs dr * Rabs dr)
      by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr dr); unfold Rsqr in *; lra); reflexivity).
    assert (Hdi2 : di * di = Rabs di * Rabs di)
      by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr di); unfold Rsqr in *; lra); reflexivity).
    pose proof (Rabs_pos dr); pose proof (Rabs_pos di); nra. }
  lra.
Qed.

Theorem principal_cyl_ne_zero_re_gt_0 : forall M s L,
  (1 <= M)%nat ->
  0 < fst s ->
  c_lim (dirichlet_L_partial (principal_cyl M) s) L ->
  ~ c_is_zero L.
Proof.
  intros M s L HM Hsg Hlim Hz.
  destruct (Rle_lt_dec (fst s) 1) as [Hle1 | Hgt1].
  - exact (principal_cyl_diverges_re_0_1 M s HM (conj Hsg Hle1) L Hlim).
  - destruct (zeta_converges_re_gt_1 s Hgt1) as [Z HZ].
    pose proof (zeta_nonzero_re_gt_1 s Z Hgt1 HZ) as HZnz.
    destruct (principal_cyl_coprime_supported M HM) as [Hprinc Hpsup].
    set (ps := prime_divisors_of M).
    assert (Hps : PrimeDescList ps)
      by (unfold ps, prime_divisors_of; apply PrimeDescList_filter, primes_up_to_PrimeDescList).
    assert (Hpart_eq : forall N, dirichlet_L_partial (principal_cyl M) s N =
                                 dirichlet_L_partial (sieve_cyl ps (fun _ => cyl_finite 0 0)) s N).
    { intro N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| k IH]; cbn [c_sum]; [reflexivity | rewrite IH; f_equal; f_equal].
      assert (Hiff : Nat.gcd (S k) M = 1%nat <-> not_div_by_list ps (S k) = true).
      { rewrite nat_gcd_1_iff_Z, <- (kuttaka_gcd_z_eq (Z.of_nat (S k)) (Z.of_nat M)).
        rewrite (kuttaka_coprime_iff_no_prime_div M (S k) HM).
        fold ps. rewrite not_div_by_list_true_iff.
        split; intros Hall p Hp; [intro Hm; apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hm
                                 | intro Hdiv; apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hdiv]. }
      unfold principal_cyl, sieve_cyl.
      destruct (Nat.eqb_spec (Nat.gcd (S k) M) 1%nat) as [Hg1 | Hne].
      - rewrite (proj1 Hiff Hg1). reflexivity.
      - destruct (not_div_by_list ps (S k)) eqn:Hnd; [| reflexivity].
        exfalso; apply Hne, (proj2 Hiff); reflexivity. }
    assert (Htriv_dir : is_dirichlet_cyl 1%nat (fun _ : nat => cyl_finite 0 0)).
    { constructor; [lia | intro; cbn; reflexivity | apply cyl_equiv_refl | |]; intros;
        apply (proj2 (cyl_equiv_iff_decode_eq _ _));
        rewrite ?cyl_mul_decode; unfold cyl_decode;
        destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0;
        unfold c_mul; cbn [fst snd]; f_equal; ring. }
    assert (HL_zeta : c_lim (dirichlet_L_partial (fun _ : nat => cyl_finite 0 0) s) Z).
    { eapply c_lim_ext; [| exact HZ].
      intro N. unfold zeta_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH. f_equal. unfold cyl_decode.
      destruct (ccx_0_1_eval 0 0) as [Hr Hi]; rewrite Hr, Hi, exp_0, cos_0, sin_0.
      destruct (nat_cpow_neg (S k) s); unfold c_mul; cbn [fst snd]; f_equal; ring. }
    destruct (sieve_cyl_converges_and_euler_eq ps 1%nat (fun _ => cyl_finite 0 0) s Z
                Hps ltac:(lia) Htriv_dir Hsg HL_zeta) as [HFnz Hlim_s].
    assert (Hlim' : c_lim (dirichlet_L_partial (principal_cyl M) s)
                          (c_mul (euler_sieve_denom ps (fun _ => cyl_finite 0 0) s) Z)).
    { eapply c_lim_ext; [| exact Hlim_s]. intro N; symmetry; apply Hpart_eq. }
    pose proof (c_lim_unique _ _ _ Hlim Hlim') as HeqL.
    unfold c_is_zero in Hz. rewrite Hz in HeqL.
    symmetry in HeqL. apply (proj1 (P87d_EtaZeroMirror.c_mul_zero_iff _ _)) in HeqL as [HF0 | HZ0];
      [contradiction | apply HZnz; exact HZ0].
Qed.
