(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am3_DirichletPolylogBoundsCore.v — Height CF, Abel Tail Split &
    Polylogarithmic Growth Bound for L(s, chi_p)
    (Section 3 part 1a of P87am_DirichletRamanujanKuttaka).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N12_QuadraticLine N13_SignedCFLine
                        N15_VonMangoldtLine
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P02b_PrimePositionCylinder P03d_PrimeKuttakaCF
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85l1_GammaIntegral
                        P87h_EulerPhasePositivity P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZero P87ac_VonMangoldtHetCF
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.
From SBP Require Import P87am1_DirichletHeterodyneCF P87am2_DirichletEuler341.

Open Scope R_scope.

(** ========================================================================= *)
(** 3. UNCONDITIONAL ALL-t CRITICAL-STRIP ZERO-FREE COLLAR CF FOR L(s, chi_p) *)
(** ========================================================================= *)

Definition dirichlet_height_cf_u (p : Z) (t : R) : R :=
  (IZR p * (Rabs t + 3) - 1) / (IZR p * (Rabs t + 3) + 1).

Lemma dirichlet_height_cf_u_spec : forall (p : Z) (t : R),
  (2 < p)%Z ->
  4 / 5 <= dirichlet_height_cf_u p t /\
  dirichlet_height_cf_u p t < 1 /\
  (1 + dirichlet_height_cf_u p t) / (1 - dirichlet_height_cf_u p t) = IZR p * (Rabs t + 3).
Proof.
  intros p t Hp2. unfold dirichlet_height_cf_u.
  assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
  pose proof (Rabs_pos t) as Ht.
  set (H := IZR p * (Rabs t + 3)).
  assert (HH9 : 9 <= H) by (unfold H; nra).
  assert (Hd : 0 < H + 1) by lra.
  split; [| split].
  - apply (Rmult_le_reg_r (H + 1)); [exact Hd |].
    replace ((H - 1) / (H + 1) * (H + 1)) with (H - 1) by (field; lra). lra.
  - apply (Rmult_lt_reg_r (H + 1)); [exact Hd |].
    replace ((H - 1) / (H + 1) * (H + 1)) with (H - 1) by (field; lra). lra.
  - assert (H1m : 1 - (H - 1) / (H + 1) = 2 / (H + 1)) by (field; lra).
    assert (H1m_pos : 0 < 2 / (H + 1)) by (apply Rdiv_lt_0_compat; lra).
    rewrite H1m; field; lra.
Qed.

Theorem dirichlet_height_cf_ram_ln_converges : forall (p : Z) (t : R),
  (2 < p)%Z ->
  exists L : R,
    0 <= L /\
    Un_cv (fun k => gcf_p (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k /
                    gcf_q (ram_ln_a (dirichlet_height_cf_u p t)) ram_ln_b k) L.
Proof.
  intros p t Hp2.
  destruct (dirichlet_height_cf_u_spec p t Hp2) as [Hu_lo [Hu_hi _]].
  apply ramanujan_ln_cf_converges.
  rewrite Rabs_pos_eq by lra; lra.
Qed.

Definition qleg_cutoff_M (p : Z) (t : R) : nat :=
  (Z.to_nat (Z.max 0 (up (IZR p * IZR p * (t * t + 1)))) + 2)%nat.

Definition qleg_sg_min (p : Z) (t : R) : R :=
  Rmax (3 / 4) (1 - / (4 * ln (IZR p * (Rabs t + 3)))).

Lemma ln_pt_gt_1 : forall (p : Z) (t : R),
  (2 < p)%Z -> 1 < ln (IZR p * (Rabs t + 3)).
Proof.
  intros p t Hp2.
  assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
  pose proof (Rabs_pos t) as Ht.
  pose proof ln_3_gt_1 as H3.
  apply Rlt_le_trans with (ln 3); [exact H3 |].
  apply ln_le_compat; nra.
Qed.

Lemma qleg_cutoff_M_spec : forall (p : Z) (t : R),
  (2 < p)%Z ->
  let M := qleg_cutoff_M p t in
  (2 <= M)%nat /\
  IZR p * IZR p * (t * t + 1) < INR M /\
  IZR p < sqrt (INR M) /\
  IZR p * Rabs t < sqrt (INR M) /\
  INR (S M) <= (IZR p * (Rabs t + 3)) * (IZR p * (Rabs t + 3)) /\
  ln (INR (S M)) <= 2 * ln (IZR p * (Rabs t + 3)).
Proof.
  intros p t Hp2 M.
  assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
  assert (HM2 : (2 <= M)%nat) by (unfold M, qleg_cutoff_M; lia).
  pose proof (Rle_0_sqr t) as Htsq; unfold Rsqr in Htsq.
  destruct (archimed (IZR p * IZR p * (t * t + 1))) as [Hup_gt Hup_le].
  assert (Hz_eq : IZR (Z.max 0 (up (IZR p * IZR p * (t * t + 1)))) =
                  IZR (up (IZR p * IZR p * (t * t + 1)))).
  { f_equal; apply Z.max_r, le_IZR; simpl; nra. }
  assert (HM_eq : INR M = IZR (up (IZR p * IZR p * (t * t + 1))) + 2).
  { unfold M, qleg_cutoff_M. rewrite plus_INR, INR_IZR_INZ, Z2Nat.id by lia.
    rewrite Hz_eq; change (INR 2) with 2; ring. }
  assert (Hbd_lt : IZR p * IZR p * (t * t + 1) < INR M) by lra.
  assert (HM_pos : 0 < INR M) by nra.
  assert (Hrt2 : Rabs t * Rabs t = t * t)
    by (rewrite <- Rabs_mult, Rabs_pos_eq by exact Htsq; reflexivity).
  assert (Hp_lt_sq : IZR p < sqrt (INR M)).
  { rewrite <- (sqrt_square (IZR p)) by lra.
    apply sqrt_lt_1; nra. }
  assert (Hpt_lt_sq : IZR p * Rabs t < sqrt (INR M)).
  { pose proof (Rabs_pos t).
    rewrite <- (sqrt_square (IZR p * Rabs t)) by nra.
    apply sqrt_lt_1; [nra | lra |].
    replace ((IZR p * Rabs t) * (IZR p * Rabs t)) with (IZR p * IZR p * (t * t))
      by (rewrite <- Hrt2; ring).
    nra. }
  assert (HSM_le : INR (S M) <= (IZR p * (Rabs t + 3)) * (IZR p * (Rabs t + 3))).
  { rewrite S_INR, HM_eq. pose proof (Rabs_pos t).
    assert (H1 : (IZR p * (Rabs t + 3)) * (IZR p * (Rabs t + 3)) =
                 IZR p * IZR p * (t * t) + 6 * IZR p * IZR p * Rabs t + 9 * IZR p * IZR p)
      by (rewrite <- Hrt2; ring).
    nra. }
  assert (Hln_SM : ln (INR (S M)) <= 2 * ln (IZR p * (Rabs t + 3))).
  { pose proof (Rabs_pos t).
    assert (HSM_pos : 0 < INR (S M)) by (rewrite S_INR; lra).
    replace (2 * ln (IZR p * (Rabs t + 3)))
      with (ln ((IZR p * (Rabs t + 3)) * (IZR p * (Rabs t + 3))))
      by (rewrite ln_mult; nra).
    apply ln_le_compat; [exact HSM_pos | exact HSM_le]. }
  repeat split; assumption.
Qed.

Lemma qleg_sg_min_term_le : forall p t sg n,
  (2 < p)%Z ->
  qleg_sg_min p t <= sg ->
  (1 <= n <= S (qleg_cutoff_M p t))%nat ->
  exp (- sg * ln (INR n)) <= 2 / INR n /\
  exp ((1 - sg) * ln (INR (S (qleg_cutoff_M p t)))) <= 2.
Proof.
  intros p t sg n Hp2 Hsg Hn.
  set (M := qleg_cutoff_M p t) in *.
  destruct (qleg_cutoff_M_spec p t Hp2) as [_ [_ [_ [_ [_ Hln_SM]]]]].
  fold M in Hln_SM.
  pose proof (ln_pt_gt_1 p t Hp2) as HL1.
  pose proof exp_half_lt_2_and_ln_2_gt_half as [He12 _].
  assert (Hsg_inv : 1 - sg <= / (4 * ln (IZR p * (Rabs t + 3)))).
  { unfold qleg_sg_min in Hsg.
    pose proof (Rmax_r (3 / 4) (1 - / (4 * ln (IZR p * (Rabs t + 3))))). lra. }
  assert (Hbound_exp : forall m, (1 <= m <= S M)%nat ->
    exp ((1 - sg) * ln (INR m)) <= 2).
  { intros m Hm.
    assert (Hm1 : 1 <= INR m) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (HmSM : INR m <= INR (S M)) by (apply le_INR; lia).
    assert (Hln_m_nn : 0 <= ln (INR m)) by (rewrite <- ln_1; apply ln_le_compat; lra).
    assert (Hln_m_ub : ln (INR m) <= 2 * ln (IZR p * (Rabs t + 3)))
      by (apply Rle_trans with (ln (INR (S M))); [apply ln_le_compat; lra | exact Hln_SM]).
    assert (Hprod : (1 - sg) * ln (INR m) <= 1 / 2).
    { destruct (Rle_lt_dec (1 - sg) 0) as [Hle0 | Hgt0]; [nra |].
      apply Rle_trans with (/ (4 * ln (IZR p * (Rabs t + 3))) * (2 * ln (IZR p * (Rabs t + 3)))); [nra |].
      replace (/ (4 * ln (IZR p * (Rabs t + 3))) * (2 * ln (IZR p * (Rabs t + 3)))) with (1 / 2)
        by (field; lra). lra. }
    assert (He_le : exp ((1 - sg) * ln (INR m)) <= exp (1 / 2)).
    { destruct Hprod as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
    lra. }
  split.
  - assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    replace (- sg * ln (INR n)) with (- ln (INR n) + (1 - sg) * ln (INR n)) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln by exact Hn0.
    pose proof (Hbound_exp n Hn) as Hb.
    unfold Rdiv; rewrite Rmult_comm; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hn0 | exact Hb].
  - apply Hbound_exp; lia.
Qed.

Lemma abel_tail_split_identity : forall chi s M K,
  c_sum (fun j => c_mul (cyl_decode (chi (S (M + j)))) (nat_cpow_neg (S (M + j)) s)) K =
  c_add
    (c_sub (c_mul (char_sum chi (M + K)%nat) (nat_cpow_neg (S (M + K)) s))
           (c_mul (char_sum chi M) (nat_cpow_neg (S M) s)))
    (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                           (c_sub (nat_cpow_neg (S (M + j)) s) (nat_cpow_neg (S (S (M + j))) s))) K).
Proof.
  intros chi s M. induction K as [| k IH].
  - rewrite Nat.add_0_r. cbn [c_sum].
    destruct (c_mul (char_sum chi M) (nat_cpow_neg (S M) s)) as [a b];
      unfold c_add, c_sub, c_zero; simpl; f_equal; ring.
  - replace (M + S k)%nat with (S (M + k)) by lia.
    cbn [c_sum]. rewrite IH.
    assert (Hcs : char_sum chi (S (M + k)) =
                  c_add (char_sum chi (M + k)) (cyl_decode (chi (S (M + k))))).
    { unfold char_sum, c_sum_from1; reflexivity. }
    rewrite Hcs.
    destruct (char_sum chi (M + k)) as [s1 s2],
             (cyl_decode (chi (S (M + k)))) as [a1 a2],
             (char_sum chi M) as [m1 m2],
             (nat_cpow_neg (S M) s) as [bm1 bm2],
             (nat_cpow_neg (S (M + k)) s) as [b1 b2],
             (nat_cpow_neg (S (S (M + k))) s) as [b3 b4],
             (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                    (c_sub (nat_cpow_neg (S (M + j)) s) (nat_cpow_neg (S (S (M + j))) s))) k)
               as [t1 t2].
    unfold c_add, c_sub, c_mul; simpl; f_equal; ring.
Qed.

Lemma dirichlet_L_partial_split_abel : forall chi s M N,
  (M <= N)%nat ->
  dirichlet_L_partial chi s N =
  c_add
    (dirichlet_L_partial chi s M)
    (c_add
       (c_sub (c_mul (char_sum chi N) (nat_cpow_neg (S N) s))
              (c_mul (char_sum chi M) (nat_cpow_neg (S M) s)))
       (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                              (c_sub (nat_cpow_neg (S (M + j)) s) (nat_cpow_neg (S (S (M + j))) s)))
              (N - M)%nat)).
Proof.
  intros chi s M N HMN.
  unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
  replace N with (M + (N - M))%nat at 1 by lia.
  rewrite c_sum_split.
  replace (fun k => c_mul (cyl_decode (chi (S (M + k)))) (nat_cpow_neg (S (M + k)) s))
    with (fun j => c_mul (cyl_decode (chi (S (M + j)))) (nat_cpow_neg (S (M + j)) s))
    by reflexivity.
  rewrite abel_tail_split_identity.
  replace (M + (N - M))%nat with N by lia.
  reflexivity.
Qed.

Theorem qleg_L_polylog_growth :
  forall p t sg L,
    Z.prime p -> (2 < p)%Z ->
    qleg_sg_min p t <= sg -> sg <= 2 ->
    c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) L ->
    c_abs L <= 21 * ln (IZR p * (Rabs t + 3)).
Proof.
  intros p t sg L Hp Hp2 Hsg_lo Hsg_hi HL.
  set (chi := qleg_cyl p).
  set (M := qleg_cutoff_M p t).
  destruct (qleg_cutoff_M_spec p t Hp2) as [HM2 [Hbd_lt [Hp_lt_sq [Hpt_lt_sq [_ Hln_SM]]]]].
  fold M in HM2, Hbd_lt, Hp_lt_sq, Hpt_lt_sq, Hln_SM.
  assert (HM1 : (1 <= M)%nat) by lia.
  assert (HM_pos : 0 < INR M) by (apply lt_0_INR; lia).
  assert (Hsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM_pos).
  assert (Hsg34 : 3 / 4 <= sg) by (eapply Rle_trans; [apply Rmax_l | exact Hsg_lo]).
  pose proof (ln_pt_gt_1 p t Hp2) as HL1.
  set (Lpt := ln (IZR p * (Rabs t + 3))) in *.
  assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
  assert (Hchar_bd : forall N, c_abs (char_sum chi N) <= IZR p).
  { intros N. pose proof (char_sum_bounded (Z.to_nat p) chi (qleg_cyl_is_dirichlet p Hp Hp2)
                            (qleg_all_odd_prime_char_sum_zero p Hp Hp2) N) as Hb.
    rewrite INR_IZR_INZ, Z2Nat.id in Hb by lia; exact Hb. }
  assert (Hpart : forall N, (M <= N)%nat ->
    c_abs (dirichlet_L_partial chi (sg, t) N) <= 21 * Lpt).
  { intros N HN.
    rewrite (dirichlet_L_partial_split_abel chi (sg, t) M N HN).
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_l; apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_l; apply Rplus_le_compat_r; apply c_abs_sub_triang |].
    (* 1. Head sum *)
    assert (Hhead : c_abs (dirichlet_L_partial chi (sg, t) M) <= 2 + 4 * Lpt).
    { unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      eapply Rle_trans; [apply c_sum_triangle |].
      assert (Hs : Rsum_nat (fun k => c_abs (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t)))) M <=
                   2 * Rsum_nat (fun k => / INR (S k)) M).
      { assert (Haux : forall n, (n <= M)%nat ->
          Rsum_nat (fun k => c_abs (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg, t)))) n <=
          2 * Rsum_nat (fun k => / INR (S k)) n).
        { clear HN. induction n as [| n' IH]; intros HnM; cbn [Rsum_nat]; [lra |].
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [apply IH; lia |].
          rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
          pose proof (cyl_unit_or_zero_abs_le_1 (chi (S n'))
                        (dchi_unit (Z.to_nat p) chi (qleg_cyl_is_dirichlet p Hp Hp2) (S n'))).
          pose proof (proj1 (qleg_sg_min_term_le p t sg (S n') Hp2 Hsg_lo ltac:(lia))).
          pose proof (c_abs_nonneg (cyl_decode (chi (S n')))); pose proof (exp_pos (- sg * ln (INR (S n')))).
          nra. }
        apply Haux; lia. }
      eapply Rle_trans; [exact Hs |].
      pose proof (harmonic_sum_from1_le M HM1) as Hhm.
      assert (Hln_M : ln (INR M) <= 2 * Lpt).
      { eapply Rle_trans; [| exact Hln_SM].
        left; apply ln_increasing; [exact HM_pos | rewrite S_INR; lra]. }
      lra. }
    (* 2. Far boundary *)
    assert (Hfar : c_abs (c_mul (char_sum chi N) (nat_cpow_neg (S N) (sg, t))) <= 1).
    { rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
      pose proof (Hchar_bd N).
      assert (Hexp_N : exp (- sg * ln (INR (S N))) <= / sqrt (INR M)).
      { replace (/ sqrt (INR M)) with (exp (- (1 / 2) * ln (INR M))).
        - assert (Hln_MN : ln (INR M) <= ln (INR (S N))) by (apply ln_le_compat; [exact HM_pos | apply le_INR; lia]).
          assert (Hln_M_nn : 0 <= ln (INR M)) by (rewrite <- ln_1; apply ln_le_compat; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; lia]).
          assert (Harg : - sg * ln (INR (S N)) <= - (1 / 2) * ln (INR M)) by nra.
          destruct Harg as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity].
        - replace (- (1 / 2) * ln (INR M)) with (- (ln (sqrt (INR M)))).
          + rewrite exp_Ropp, exp_ln by exact Hsqrt_pos; reflexivity.
          + replace (ln (INR M)) with (ln (sqrt (INR M) * sqrt (INR M)))
              by (rewrite sqrt_sqrt by lra; reflexivity).
            rewrite ln_mult by exact Hsqrt_pos; field. }
      assert (Hp_sq_le : IZR p * / sqrt (INR M) <= 1).
      { apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra. }
      pose proof (c_abs_nonneg (char_sum chi N)); pose proof (exp_pos (- sg * ln (INR (S N)))); nra. }
    (* 3. Cutoff boundary *)
    assert (Hcut : c_abs (c_mul (char_sum chi M) (nat_cpow_neg (S M) (sg, t))) <= 2).
    { rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
      pose proof (Hchar_bd M).
      pose proof (proj1 (qleg_sg_min_term_le p t sg (S M) Hp2 Hsg_lo ltac:(lia))).
      assert (Hp_SM : IZR p * (2 / INR (S M)) <= 2).
      { assert (HSM_pos : 0 < INR (S M)) by (apply lt_0_INR; lia).
        assert (Hp_le_SM : IZR p <= INR (S M)).
        { rewrite S_INR. pose proof (Rle_0_sqr t) as Htsq; unfold Rsqr in Htsq. nra. }
        apply (Rmult_le_reg_r (INR (S M))); [exact HSM_pos |].
        unfold Rdiv; replace (IZR p * (2 * / INR (S M)) * INR (S M)) with (2 * IZR p * (/ INR (S M) * INR (S M))) by ring.
        rewrite Rinv_l by lra; lra. }
      pose proof (c_abs_nonneg (char_sum chi M)); pose proof (exp_pos (- sg * ln (INR (S M)))); nra. }
    (* 4. Tail *)
    assert (Htail : c_abs (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                                 (c_sub (nat_cpow_neg (S (M + j)) (sg, t))
                                                        (nat_cpow_neg (S (S (M + j))) (sg, t)))) (N - M)%nat) <= 12).
    { eapply Rle_trans; [apply c_sum_triangle |].
      assert (Hs : Rsum_nat (fun j => c_abs (c_mul (char_sum chi (S (M + j)))
                                                   (c_sub (nat_cpow_neg (S (M + j)) (sg, t))
                                                          (nat_cpow_neg (S (S (M + j))) (sg, t))))) (N - M)%nat <=
                   IZR p * (2 * (2 + Rabs t)) * Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) (N - M)%nat).
      { clear HN. induction (N - M)%nat as [| k IH]; cbn [Rsum_nat]; [lra |].
        rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH |].
        rewrite c_abs_mul.
        pose proof (Hchar_bd (S (M + k))).
        pose proof (nat_cpow_neg_step_bound sg t (S (M + k)) ltac:(lra) ltac:(lia)) as Hst.
        replace (S (M + k) - 1)%nat with (M + k)%nat in Hst by lia.
        pose proof (radial_decay_antitone (3 / 2) (sg + 1) (M + k)%nat ltac:(lra)) as Hrm.
        pose proof (Rabs_pos t).
        assert (Hst2 : c_abs (c_sub (nat_cpow_neg (S (M + k)) (sg, t)) (nat_cpow_neg (S (S (M + k))) (sg, t))) <=
                       2 * (2 + Rabs t) * radial_decay (3 / 2) (M + k)%nat).
        { pose proof (radial_decay_nonneg (3 / 2) (M + k)%nat).
          pose proof (radial_decay_nonneg (sg + 1) (M + k)%nat).
          assert (H1_step : 2 * (sg + Rabs t) * radial_decay (sg + 1) (M + k)%nat <=
                            2 * (2 + Rabs t) * radial_decay (3 / 2) (M + k)%nat) by nra.
          lra. }
        pose proof (c_abs_nonneg (char_sum chi (S (M + k)))).
        pose proof (c_abs_nonneg (c_sub (nat_cpow_neg (S (M + k)) (sg, t)) (nat_cpow_neg (S (S (M + k))) (sg, t)))).
        nra. }
      eapply Rle_trans; [exact Hs |].
      eapply Rle_trans;
        [apply Rmult_le_compat_l; [pose proof (Rabs_pos t); nra | apply radial_decay_3_2_tail_le; exact HM1] |].
      apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
      unfold Rdiv; replace (IZR p * (2 * (2 + Rabs t)) * (2 * / sqrt (INR M)) * sqrt (INR M))
        with (4 * (2 * IZR p + IZR p * Rabs t) * (/ sqrt (INR M) * sqrt (INR M))) by ring.
      rewrite Rinv_l by lra; lra. }
    lra. }
  exact (c_lim_abs_le_from _ L M _ HL Hpart).
Qed.
