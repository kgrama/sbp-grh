(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87am3_DirichletPolylogBounds.v — Polylogarithmic Growth & Horizontal
    Lipschitz Bounds for L(s, chi_p)
    (Section 3 part 1 of P87am_DirichletRamanujanKuttaka).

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

Lemma nat_cpow_neg_horiz_step_diff_bound : forall sg1 sg2 t n,
  3 / 4 <= sg1 -> sg1 < sg2 -> sg2 <= 2 -> (1 <= n)%nat ->
  c_abs (c_sub (c_sub (nat_cpow_neg n (sg2, t)) (nat_cpow_neg (S n) (sg2, t)))
               (c_sub (nat_cpow_neg n (sg1, t)) (nat_cpow_neg (S n) (sg1, t)))) <=
  2 * (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat.
Proof.
  intros sg1 sg2 t n Hsg1 H12 Hsg2 Hn.
  set (a := INR n). set (b := INR (S n)).
  assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
  assert (Hab : a < b) by (unfold a, b; apply lt_INR; lia).
  assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
  set (g_re := fun u => fst (r_cpow u (- sg2, - t)) - fst (r_cpow u (- sg1, - t))).
  set (g_im := fun u => snd (r_cpow u (- sg2, - t)) - snd (r_cpow u (- sg1, - t))).
  assert (Heq_re : fst (c_sub (c_sub (nat_cpow_neg n (sg2, t)) (nat_cpow_neg (S n) (sg2, t)))
                              (c_sub (nat_cpow_neg n (sg1, t)) (nat_cpow_neg (S n) (sg1, t)))) =
                   g_re a - g_re b).
  { rewrite <- !r_cpow_nat_neg by lia. unfold g_re, a, b, c_sub; cbn [fst snd]; ring. }
  assert (Heq_im : snd (c_sub (c_sub (nat_cpow_neg n (sg2, t)) (nat_cpow_neg (S n) (sg2, t)))
                              (c_sub (nat_cpow_neg n (sg1, t)) (nat_cpow_neg (S n) (sg1, t)))) =
                   g_im a - g_im b).
  { rewrite <- !r_cpow_nat_neg by lia. unfold g_im, a, b, c_sub; cbn [fst snd]; ring. }
  assert (Hdec_bd : forall c, a <= c <= b ->
    exp (- sg2 * ln c) / c <= radial_decay (3 / 2) (n - 1)%nat /\
    exp (- sg1 * ln c) / c * ln c <= 4 * radial_decay (3 / 2) (n - 1)%nat).
  { intros c [Hc1 Hc2].
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_a : 0 <= ln a) by (rewrite <- ln_1; apply ln_le_compat; lra).
    assert (Hln_ac : ln a <= ln c) by (apply ln_le_compat; lra).
    unfold radial_decay, Rdiv; replace (S (n - 1)) with n by lia; fold a.
    replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
    split.
    - rewrite <- exp_plus; replace (- sg2 * ln c + - ln c) with (- (sg2 + 1) * ln c) by ring.
      assert (Hle : - (sg2 + 1) * ln c <= - (3 / 2) * ln a) by nra.
      destruct Hle as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity].
    - rewrite <- exp_plus; replace (- sg1 * ln c + - ln c) with (- (sg1 + 1) * ln c) by ring.
      assert (H74 : exp (- (sg1 + 1) * ln c) <= exp (- (7 / 4) * ln c)).
      { assert (Hle : - (sg1 + 1) * ln c <= - (7 / 4) * ln c) by nra.
        destruct Hle as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity]. }
      pose proof (ln_le_4_root4 c ltac:(lra)) as Hln4.
      apply Rle_trans with (exp (- (7 / 4) * ln c) * (4 * exp (ln c / 4)));
        [apply Rmult_le_compat; [left; apply exp_pos | lra | exact H74 | exact Hln4] |].
      replace (exp (- (7 / 4) * ln c) * (4 * exp (ln c / 4)))
        with (4 * (exp (- (7 / 4) * ln c) * exp (ln c / 4))) by ring.
      rewrite <- exp_plus; replace (- (7 / 4) * ln c + ln c / 4) with (- (3 / 2) * ln c) by field.
      assert (Hle : - (3 / 2) * ln c <= - (3 / 2) * ln a) by nra.
      destruct Hle as [Hl | He]; [pose proof (exp_increasing _ _ Hl); lra | rewrite He; lra]. }
  assert (Hexp_diff_bd : forall c, a <= c <= b ->
    Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
      (sg2 - sg1) * (4 * radial_decay (3 / 2) (n - 1)%nat)).
  { intros c [Hc1 Hc2].
    assert (Hc0 : 0 < c) by lra.
    assert (Hln_c : 0 <= ln c) by (rewrite <- ln_1; apply ln_le_compat; lra).
    replace ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c)
      with (- (exp (- sg1 * ln c) / c * (1 - exp (- ((sg2 - sg1) * ln c)))))
      by (replace (- sg2 * ln c) with (- sg1 * ln c + - ((sg2 - sg1) * ln c)) by ring; rewrite exp_plus; field; lra).
    rewrite Rabs_Ropp, Rabs_mult, Rabs_pos_eq by (left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0]).
    assert (H1m_nn : 0 <= 1 - exp (- ((sg2 - sg1) * ln c))).
    { assert (Hle0 : - ((sg2 - sg1) * ln c) <= 0) by nra.
      destruct Hle0 as [Hl | He]; [pose proof (exp_increasing _ _ Hl); rewrite exp_0 in *; lra | rewrite He, exp_0; lra]. }
    rewrite Rabs_pos_eq by exact H1m_nn.
    pose proof (one_sub_exp_neg_le ((sg2 - sg1) * ln c) ltac:(nra)) as H1m.
    apply Rle_trans with (exp (- sg1 * ln c) / c * ((sg2 - sg1) * ln c));
      [apply Rmult_le_compat_l; [left; apply Rdiv_lt_0_compat; [apply exp_pos | exact Hc0] | exact H1m] |].
    replace (exp (- sg1 * ln c) / c * ((sg2 - sg1) * ln c))
      with ((sg2 - sg1) * (exp (- sg1 * ln c) / c * ln c)) by ring.
    apply Rmult_le_compat_l; [lra | exact (proj2 (Hdec_bd c ltac:(lra)))]. }
  assert (Hre_le : Rabs (g_re a - g_re b) <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat).
  { set (dg := fun u =>
      (- sg2 * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg2 * ln u) / u -
      (- sg1 * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg1 * ln u) / u).
    destruct (MVT_cor2 g_re dg a b Hab
                (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                   (proj1 (r_cpow_neg_deriv sg2 t c ltac:(lra)))
                   (proj1 (r_cpow_neg_deriv sg1 t c ltac:(lra)))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Rabs_minus_sym, Hdiff, Hlen, Rmult_1_r.
    replace (dg c) with
      (- (sg2 - sg1) * cos (- t * ln c) * (exp (- sg2 * ln c) / c) +
       (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) * ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))
      by (unfold dg; field; lra).
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg2 - sg1) by lra.
    rewrite Rabs_pos_eq with (x := exp (- sg2 * ln c) / c)
      by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Hcos : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsin : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsg1_abs : Rabs sg1 <= 2) by (rewrite Rabs_pos_eq by lra; lra).
    assert (Htrig : Rabs (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) <= 2 + Rabs t).
    { eapply Rle_trans; [apply Rabs_triang |]. rewrite !Rabs_mult, Rabs_Ropp.
      pose proof (Rabs_pos sg1); pose proof (Rabs_pos (cos (- t * ln c)));
      pose proof (Rabs_pos (sin (- t * ln c))); pose proof (Rabs_pos t); nra. }
    pose proof (proj1 (Hdec_bd c ltac:(lra))) as Hd1.
    pose proof (Hexp_diff_bd c ltac:(lra)) as Hd2.
    pose proof (Rabs_pos (cos (- t * ln c)));
    pose proof (Rabs_pos (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)));
    pose proof (Rabs_pos ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c));
    pose proof (Rabs_pos t); pose proof (radial_decay_nonneg (3 / 2) (n - 1)%nat);
    pose proof (Rdiv_lt_0_compat (exp (- sg2 * ln c)) c (exp_pos _) ltac:(lra)).
    assert (Ht1 : (sg2 - sg1) * Rabs (cos (- t * ln c)) * (exp (- sg2 * ln c) / c) <=
                  (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat).
    { apply Rle_trans with ((sg2 - sg1) * (exp (- sg2 * ln c) / c));
        [replace ((sg2 - sg1) * (exp (- sg2 * ln c) / c)) with ((sg2 - sg1) * 1 * (exp (- sg2 * ln c) / c)) by ring;
         apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]
        | apply Rmult_le_compat_l; [lra | exact Hd1]]. }
    assert (Ht2 : Rabs (- sg1 * cos (- t * ln c) + t * sin (- t * ln c)) *
                  Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
                  (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) (n - 1)%nat))).
    { apply Rmult_le_compat; [lra | lra | exact Htrig | exact Hd2]. }
    nra. }
  assert (Him_le : Rabs (g_im a - g_im b) <= (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat).
  { set (dg := fun u =>
      (- sg2 * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg2 * ln u) / u -
      (- sg1 * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg1 * ln u) / u).
    destruct (MVT_cor2 g_im dg a b Hab
                (fun c Hc => derivable_pt_lim_minus _ _ c _ _
                   (proj2 (r_cpow_neg_deriv sg2 t c ltac:(lra)))
                   (proj2 (r_cpow_neg_deriv sg1 t c ltac:(lra)))))
      as [c [Hdiff [Hc1 Hc2]]].
    rewrite Rabs_minus_sym, Hdiff, Hlen, Rmult_1_r.
    replace (dg c) with
      (- (sg2 - sg1) * sin (- t * ln c) * (exp (- sg2 * ln c) / c) +
       (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) * ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c))
      by (unfold dg; field; lra).
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult, Rabs_Ropp, Rabs_pos_eq with (x := sg2 - sg1) by lra.
    rewrite Rabs_pos_eq with (x := exp (- sg2 * ln c) / c)
      by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
    pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
    assert (Hcos : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsin : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
    assert (Hsg1_abs : Rabs sg1 <= 2) by (rewrite Rabs_pos_eq by lra; lra).
    assert (Htrig : Rabs (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) <= 2 + Rabs t).
    { replace (- sg1 * sin (- t * ln c) - t * cos (- t * ln c))
        with (- sg1 * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
      eapply Rle_trans; [apply Rabs_triang |]. rewrite !Rabs_mult, !Rabs_Ropp.
      pose proof (Rabs_pos sg1); pose proof (Rabs_pos (cos (- t * ln c)));
      pose proof (Rabs_pos (sin (- t * ln c))); pose proof (Rabs_pos t); nra. }
    pose proof (proj1 (Hdec_bd c ltac:(lra))) as Hd1.
    pose proof (Hexp_diff_bd c ltac:(lra)) as Hd2.
    pose proof (Rabs_pos (sin (- t * ln c)));
    pose proof (Rabs_pos (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)));
    pose proof (Rabs_pos ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c));
    pose proof (Rabs_pos t); pose proof (radial_decay_nonneg (3 / 2) (n - 1)%nat);
    pose proof (Rdiv_lt_0_compat (exp (- sg2 * ln c)) c (exp_pos _) ltac:(lra)).
    assert (Ht1 : (sg2 - sg1) * Rabs (sin (- t * ln c)) * (exp (- sg2 * ln c) / c) <=
                  (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat).
    { apply Rle_trans with ((sg2 - sg1) * (exp (- sg2 * ln c) / c));
        [replace ((sg2 - sg1) * (exp (- sg2 * ln c) / c)) with ((sg2 - sg1) * 1 * (exp (- sg2 * ln c) / c)) by ring;
         apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]
        | apply Rmult_le_compat_l; [lra | exact Hd1]]. }
    assert (Ht2 : Rabs (- sg1 * sin (- t * ln c) - t * cos (- t * ln c)) *
                  Rabs ((exp (- sg2 * ln c) - exp (- sg1 * ln c)) / c) <=
                  (2 + Rabs t) * ((sg2 - sg1) * (4 * radial_decay (3 / 2) (n - 1)%nat))).
    { apply Rmult_le_compat; [lra | lra | exact Htrig | exact Hd2]. }
    nra. }
  pose proof (proj2 (proj2 (c_abs_components (c_sub (c_sub (nat_cpow_neg n (sg2, t)) (nat_cpow_neg (S n) (sg2, t)))
                                                   (c_sub (nat_cpow_neg n (sg1, t)) (nat_cpow_neg (S n) (sg1, t))))))) as Hcomp.
  rewrite Heq_re, Heq_im in Hcomp.
  assert (Hsum2 : (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat +
                  (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat =
                  2 * (9 + 4 * Rabs t) * (sg2 - sg1) * radial_decay (3 / 2) (n - 1)%nat) by ring.
  lra.
Qed.

Theorem qleg_L_polylog_horiz_lipschitz :
  forall p t sg1 sg2 L1 L2,
    Z.prime p -> (2 < p)%Z ->
    qleg_sg_min p t <= sg1 -> sg1 <= sg2 -> sg2 <= 2 ->
    c_lim (dirichlet_L_partial (qleg_cyl p) (sg1, t)) L1 ->
    c_lim (dirichlet_L_partial (qleg_cyl p) (sg2, t)) L2 ->
    c_abs (c_sub L2 L1) <= 72 * pow (ln (IZR p * (Rabs t + 3))) 2 * (sg2 - sg1).
Proof.
  intros p t sg1 sg2 L1 L2 Hp Hp2 Hsg1 H12 Hsg2 HL1 HL2.
  set (Lpt := ln (IZR p * (Rabs t + 3))).
  pose proof (ln_pt_gt_1 p t Hp2) as HL_gt1. fold Lpt in HL_gt1.
  assert (HL2_ge1 : 1 <= pow Lpt 2) by (simpl; nra).
  assert (HL12 : Lpt <= pow Lpt 2) by (simpl; nra).
  destruct (Rle_lt_or_eq_dec sg1 sg2 H12) as [Hlt | ->].
  - set (chi := qleg_cyl p).
    set (M := qleg_cutoff_M p t).
    destruct (qleg_cutoff_M_spec p t Hp2) as [HM2 [Hbd_lt [Hp_lt_sq [Hpt_lt_sq [_ Hln_SM]]]]].
    fold M in HM2, Hbd_lt, Hp_lt_sq, Hpt_lt_sq, Hln_SM.
    fold Lpt in Hln_SM.
    assert (HM1 : (1 <= M)%nat) by lia.
    assert (HM_pos : 0 < INR M) by (apply lt_0_INR; lia).
    assert (Hsqrt_pos : 0 < sqrt (INR M)) by (apply sqrt_lt_R0; exact HM_pos).
    assert (Hsg1_34 : 3 / 4 <= sg1) by (eapply Rle_trans; [apply Rmax_l | exact Hsg1]).
    assert (HpR : 3 <= IZR p) by (apply IZR_le; lia).
    assert (Hchar_bd : forall N, c_abs (char_sum chi N) <= IZR p).
    { intros N. pose proof (char_sum_bounded (Z.to_nat p) chi (qleg_cyl_is_dirichlet p Hp Hp2)
                              (qleg_all_odd_prime_char_sum_zero p Hp Hp2) N) as Hb.
      rewrite INR_IZR_INZ, Z2Nat.id in Hb by lia; exact Hb. }
    assert (Hpart : forall N, (M <= N)%nat ->
      c_abs (c_sub (dirichlet_L_partial chi (sg2, t) N) (dirichlet_L_partial chi (sg1, t) N)) <=
      72 * pow Lpt 2 * (sg2 - sg1)).
    { intros N HN.
      rewrite !(dirichlet_L_partial_split_abel chi _ M N HN).
      set (Hdiff := c_sub (dirichlet_L_partial chi (sg2, t) M) (dirichlet_L_partial chi (sg1, t) M)).
      set (Fdiff := c_mul (char_sum chi N) (c_sub (nat_cpow_neg (S N) (sg2, t)) (nat_cpow_neg (S N) (sg1, t)))).
      set (Cdiff := c_mul (char_sum chi M) (c_sub (nat_cpow_neg (S M) (sg1, t)) (nat_cpow_neg (S M) (sg2, t)))).
      set (Tdiff := c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                          (c_sub (c_sub (nat_cpow_neg (S (M + j)) (sg2, t))
                                                        (nat_cpow_neg (S (S (M + j))) (sg2, t)))
                                                 (c_sub (nat_cpow_neg (S (M + j)) (sg1, t))
                                                        (nat_cpow_neg (S (S (M + j))) (sg1, t))))) (N - M)%nat).
      assert (Halg :
        c_sub (c_add (dirichlet_L_partial chi (sg2, t) M)
                     (c_add (c_sub (c_mul (char_sum chi N) (nat_cpow_neg (S N) (sg2, t)))
                                   (c_mul (char_sum chi M) (nat_cpow_neg (S M) (sg2, t))))
                            (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                                   (c_sub (nat_cpow_neg (S (M + j)) (sg2, t))
                                                          (nat_cpow_neg (S (S (M + j))) (sg2, t)))) (N - M)%nat)))
              (c_add (dirichlet_L_partial chi (sg1, t) M)
                     (c_add (c_sub (c_mul (char_sum chi N) (nat_cpow_neg (S N) (sg1, t)))
                                   (c_mul (char_sum chi M) (nat_cpow_neg (S M) (sg1, t))))
                            (c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                                   (c_sub (nat_cpow_neg (S (M + j)) (sg1, t))
                                                          (nat_cpow_neg (S (S (M + j))) (sg1, t)))) (N - M)%nat))) =
        c_add (c_add Hdiff (c_add Fdiff Cdiff)) Tdiff).
      { unfold Hdiff, Fdiff, Cdiff, Tdiff.
        set (S2 := c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                         (c_sub (nat_cpow_neg (S (M + j)) (sg2, t))
                                                (nat_cpow_neg (S (S (M + j))) (sg2, t)))) (N - M)%nat).
        set (S1 := c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                         (c_sub (nat_cpow_neg (S (M + j)) (sg1, t))
                                                (nat_cpow_neg (S (S (M + j))) (sg1, t)))) (N - M)%nat).
        assert (HS : c_sub S2 S1 =
          c_sum (fun j => c_mul (char_sum chi (S (M + j)))
                                (c_sub (c_sub (nat_cpow_neg (S (M + j)) (sg2, t))
                                              (nat_cpow_neg (S (S (M + j))) (sg2, t)))
                                       (c_sub (nat_cpow_neg (S (M + j)) (sg1, t))
                                              (nat_cpow_neg (S (S (M + j))) (sg1, t))))) (N - M)%nat).
        { unfold S2, S1. rewrite c_sum_sub.
          induction (N - M)%nat as [| k IHk]; cbn [c_sum]; [reflexivity |].
          rewrite IHk. f_equal.
          destruct (char_sum chi (S (M + k))), (nat_cpow_neg (S (M + k)) (sg2, t)),
                   (nat_cpow_neg (S (S (M + k))) (sg2, t)), (nat_cpow_neg (S (M + k)) (sg1, t)),
                   (nat_cpow_neg (S (S (M + k))) (sg1, t));
            unfold c_mul, c_sub; simpl; f_equal; ring. }
        rewrite <- HS.
        destruct (dirichlet_L_partial chi (sg2, t) M), (dirichlet_L_partial chi (sg1, t) M),
                 (char_sum chi N), (char_sum chi M),
                 (nat_cpow_neg (S N) (sg2, t)), (nat_cpow_neg (S N) (sg1, t)),
                 (nat_cpow_neg (S M) (sg2, t)), (nat_cpow_neg (S M) (sg1, t)),
                 S2, S1;
          unfold c_add, c_sub, c_mul; simpl; f_equal; ring. }
      rewrite Halg.
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_l; apply c_abs_triang |].
      (* 1. Head diff *)
      assert (HH_bd : c_abs Hdiff <= 12 * pow Lpt 2 * (sg2 - sg1)).
      { unfold Hdiff, dirichlet_L_partial, dirichlet_partial, c_sum_from1.
        rewrite c_sum_sub.
        eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs : Rsum_nat (fun k => c_abs (c_sub (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg2, t)))
                                                      (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg1, t))))) M <=
                     4 * Lpt * (sg2 - sg1) * Rsum_nat (fun k => / INR (S k)) M).
        { assert (Hterm_k : forall k, (k < M)%nat ->
            c_abs (c_sub (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg2, t)))
                         (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg1, t)))) <=
            4 * Lpt * (sg2 - sg1) * / INR (S k)).
          { intros k Hk.
            replace (c_sub (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg2, t)))
                           (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg1, t))))
              with (c_mul (cyl_decode (chi (S k))) (c_sub (nat_cpow_neg (S k) (sg2, t)) (nat_cpow_neg (S k) (sg1, t))))
              by (destruct (cyl_decode (chi (S k))), (nat_cpow_neg (S k) (sg2, t)), (nat_cpow_neg (S k) (sg1, t));
                  unfold c_mul, c_sub; simpl; f_equal; ring).
            rewrite c_abs_mul.
            pose proof (cyl_unit_or_zero_abs_le_1 (chi (S k))
                          (dchi_unit (Z.to_nat p) chi (qleg_cyl_is_dirichlet p Hp Hp2) (S k))).
            rewrite <- !r_cpow_nat_neg by lia; cbn [fst snd].
            assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
            assert (Hhd : c_abs (c_sub (r_cpow (INR (S k)) (- sg2, - t)) (r_cpow (INR (S k)) (- sg1, - t))) <=
                          4 * Lpt * (sg2 - sg1) * / INR (S k)).
            { eapply Rle_trans; [apply r_cpow_horiz_diff_le; [exact Hk1 | lra] |].
              pose proof (proj1 (qleg_sg_min_term_le p t sg1 (S k) Hp2 Hsg1 ltac:(lia))) as He_le.
              assert (Hln_k : ln (INR (S k)) <= 2 * Lpt).
              { apply Rle_trans with (ln (INR (S M))); [apply ln_le_compat; [lra | apply le_INR; lia] | exact Hln_SM]. }
              assert (Hln_k_nn : 0 <= ln (INR (S k))) by (rewrite <- ln_1; apply ln_le_compat; lra).
              pose proof (exp_pos (- sg1 * ln (INR (S k)))).
              assert (Hm : exp (- sg1 * ln (INR (S k))) * ((- sg1 - - sg2) * ln (INR (S k))) <=
                           4 * Lpt * (sg2 - sg1) * / INR (S k)).
              { replace (4 * Lpt * (sg2 - sg1) * / INR (S k))
                  with ((2 / INR (S k)) * ((sg2 - sg1) * (2 * Lpt)))
                  by (unfold Rdiv; ring).
                apply Rmult_le_compat; nra. }
              lra. }
            pose proof (c_abs_nonneg (cyl_decode (chi (S k)))).
            pose proof (c_abs_nonneg (c_sub (r_cpow (INR (S k)) (- sg2, - t)) (r_cpow (INR (S k)) (- sg1, - t)))).
            nra. }
          clear Halg HN.
          assert (Haux : forall n, (n <= M)%nat ->
            Rsum_nat (fun k => c_abs (c_sub (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg2, t)))
                                            (c_mul (cyl_decode (chi (S k))) (nat_cpow_neg (S k) (sg1, t))))) n <=
            4 * Lpt * (sg2 - sg1) * Rsum_nat (fun k => / INR (S k)) n).
          { induction n as [| n' IH]; intros HnM; cbn [Rsum_nat]; [lra |].
            rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [apply IH; lia | apply Hterm_k; lia]. }
          apply Haux; lia. }
        eapply Rle_trans; [exact Hs |].
        pose proof (harmonic_sum_from1_le M HM1) as Hhm.
        assert (Hhm2 : Rsum_nat (fun k => / INR (S k)) M <= 3 * Lpt).
        { assert (Hln_M : ln (INR M) <= 2 * Lpt)
            by (apply Rle_trans with (ln (INR (S M))); [apply ln_le_compat; [exact HM_pos | rewrite S_INR; lra] | exact Hln_SM]).
          lra. }
        replace (12 * pow Lpt 2 * (sg2 - sg1))
          with (4 * Lpt * (sg2 - sg1) * (3 * Lpt)) by (simpl; ring).
        apply Rmult_le_compat_l; [nra | exact Hhm2]. }
      (* 2. Far boundary diff *)
      assert (HF_bd : c_abs Fdiff <= 4 * pow Lpt 2 * (sg2 - sg1)).
      { unfold Fdiff; rewrite c_abs_mul.
        pose proof (Hchar_bd N).
        rewrite <- !r_cpow_nat_neg by lia; cbn [fst snd].
        assert (HSN1 : 1 <= INR (S N)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        pose proof (r_cpow_horiz_diff_le (INR (S N)) (- sg1) (- sg2) (- t) HSN1 ltac:(lra)) as Hhd.
        assert (Hln_le : ln (INR (S N)) <= 4 * exp (ln (INR (S N)) / 4)) by (apply ln_le_4_root4; exact HSN1).
        assert (Hexp_N : exp (- sg1 * ln (INR (S N))) * ((- sg1 - - sg2) * ln (INR (S N))) <=
                         4 * / sqrt (INR M) * (sg2 - sg1)).
        { assert (Hln_N_nn : 0 <= ln (INR (S N))) by (rewrite <- ln_1; apply ln_le_compat; lra).
          assert (H74 : exp (- sg1 * ln (INR (S N))) <= exp (- (3 / 4) * ln (INR (S N)))).
          { assert (Hle : - sg1 * ln (INR (S N)) <= - (3 / 4) * ln (INR (S N))) by nra.
            destruct Hle as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity]. }
          assert (Hmul : exp (- sg1 * ln (INR (S N))) * ln (INR (S N)) <= 4 * / sqrt (INR M)).
          { apply Rle_trans with (exp (- (3 / 4) * ln (INR (S N))) * (4 * exp (ln (INR (S N)) / 4)));
              [apply Rmult_le_compat; [left; apply exp_pos | exact Hln_N_nn | exact H74 | exact Hln_le] |].
            replace (exp (- (3 / 4) * ln (INR (S N))) * (4 * exp (ln (INR (S N)) / 4)))
              with (4 * (exp (- (3 / 4) * ln (INR (S N))) * exp (ln (INR (S N)) / 4))) by ring.
            rewrite <- exp_plus. replace (- (3 / 4) * ln (INR (S N)) + ln (INR (S N)) / 4)
              with (- (1 / 2) * ln (INR (S N))) by field.
            assert (Hln_MN : ln (INR M) <= ln (INR (S N))) by (apply ln_le_compat; [exact HM_pos | apply le_INR; lia]).
            assert (He_M : exp (- (1 / 2) * ln (INR (S N))) <= exp (- (1 / 2) * ln (INR M))).
            { assert (Hle : - (1 / 2) * ln (INR (S N)) <= - (1 / 2) * ln (INR M)) by nra.
              destruct Hle as [Hl | He]; [left; apply exp_increasing; exact Hl | rewrite He; right; reflexivity]. }
            replace (exp (- (1 / 2) * ln (INR M))) with (/ sqrt (INR M)) in He_M.
            - lra.
            - replace (- (1 / 2) * ln (INR M)) with (- ln (sqrt (INR M)))
                by (replace (ln (INR M)) with (ln (sqrt (INR M) * sqrt (INR M)))
                      by (rewrite sqrt_sqrt by lra; reflexivity);
                    rewrite ln_mult by exact Hsqrt_pos; field).
              rewrite exp_Ropp, exp_ln by exact Hsqrt_pos; reflexivity. }
          replace (exp (- sg1 * ln (INR (S N))) * ((- sg1 - - sg2) * ln (INR (S N))))
            with ((exp (- sg1 * ln (INR (S N))) * ln (INR (S N))) * (sg2 - sg1)) by ring.
          nra. }
        assert (Hp_sq_le : IZR p * / sqrt (INR M) <= 1).
        { apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; lra. }
        pose proof (c_abs_nonneg (char_sum chi N));
        pose proof (c_abs_nonneg (c_sub (r_cpow (INR (S N)) (- sg2, - t)) (r_cpow (INR (S N)) (- sg1, - t))));
        nra. }
      (* 3. Cutoff boundary diff *)
      assert (HC_bd : c_abs Cdiff <= 4 * pow Lpt 2 * (sg2 - sg1)).
      { unfold Cdiff; rewrite c_abs_mul.
        pose proof (Hchar_bd M).
        replace (c_abs (c_sub (nat_cpow_neg (S M) (sg1, t)) (nat_cpow_neg (S M) (sg2, t))))
          with (c_abs (c_sub (nat_cpow_neg (S M) (sg2, t)) (nat_cpow_neg (S M) (sg1, t))))
          by (destruct (nat_cpow_neg (S M) (sg1, t)), (nat_cpow_neg (S M) (sg2, t));
              unfold c_abs, c_norm2, c_sub; simpl; f_equal; ring).
        rewrite <- !r_cpow_nat_neg by lia; cbn [fst snd].
        assert (HSM1 : 1 <= INR (S M)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        pose proof (r_cpow_horiz_diff_le (INR (S M)) (- sg1) (- sg2) (- t) HSM1 ltac:(lra)) as Hhd.
        pose proof (proj1 (qleg_sg_min_term_le p t sg1 (S M) Hp2 Hsg1 ltac:(lia))) as He_le.
        assert (Hln_SM_nn : 0 <= ln (INR (S M))) by (rewrite <- ln_1; apply ln_le_compat; lra).
        pose proof (exp_pos (- sg1 * ln (INR (S M)))).
        assert (Hmul : exp (- sg1 * ln (INR (S M))) * ((- sg1 - - sg2) * ln (INR (S M))) <=
                       (2 / INR (S M)) * ((sg2 - sg1) * (2 * Lpt))) by (apply Rmult_le_compat; nra).
        assert (Hp_SM : IZR p * (2 / INR (S M)) <= 2).
        { assert (HSM_pos : 0 < INR (S M)) by (apply lt_0_INR; lia).
          assert (Hp_le_SM : IZR p <= INR (S M))
            by (rewrite S_INR; pose proof (Rle_0_sqr t) as Htsq; unfold Rsqr in Htsq; nra).
          apply (Rmult_le_reg_r (INR (S M))); [exact HSM_pos |].
          unfold Rdiv; replace (IZR p * (2 * / INR (S M)) * INR (S M)) with (2 * IZR p * (/ INR (S M) * INR (S M))) by ring.
          rewrite Rinv_l by lra; lra. }
        pose proof (c_abs_nonneg (char_sum chi M)) as Hcn.
        pose proof (c_abs_nonneg (c_sub (r_cpow (INR (S M)) (- sg2, - t)) (r_cpow (INR (S M)) (- sg1, - t)))) as Hsn.
        assert (Hstep_le : c_abs (c_sub (r_cpow (INR (S M)) (- sg2, - t)) (r_cpow (INR (S M)) (- sg1, - t))) <=
                           (2 / INR (S M)) * ((sg2 - sg1) * (2 * Lpt))) by lra.
        assert (Hbd1 : c_abs (char_sum chi M) *
                       c_abs (c_sub (r_cpow (INR (S M)) (- sg2, - t)) (r_cpow (INR (S M)) (- sg1, - t))) <=
                       4 * Lpt * (sg2 - sg1)).
        { apply Rle_trans with (IZR p * ((2 / INR (S M)) * ((sg2 - sg1) * (2 * Lpt))));
            [apply Rmult_le_compat; [exact Hcn | exact Hsn | assumption | exact Hstep_le] |].
          replace (IZR p * ((2 / INR (S M)) * ((sg2 - sg1) * (2 * Lpt))))
            with ((IZR p * (2 / INR (S M))) * ((sg2 - sg1) * (2 * Lpt))) by ring.
          replace (4 * Lpt * (sg2 - sg1)) with (2 * ((sg2 - sg1) * (2 * Lpt))) by ring.
          apply Rmult_le_compat_r; [nra | exact Hp_SM]. }
        nra. }
      (* 4. Tail diff *)
      assert (HT_bd : c_abs Tdiff <= 52 * pow Lpt 2 * (sg2 - sg1)).
      { unfold Tdiff. eapply Rle_trans; [apply c_sum_triangle |].
        assert (Hs : Rsum_nat (fun j => c_abs (c_mul (char_sum chi (S (M + j)))
                                                     (c_sub (c_sub (nat_cpow_neg (S (M + j)) (sg2, t))
                                                                   (nat_cpow_neg (S (S (M + j))) (sg2, t)))
                                                            (c_sub (nat_cpow_neg (S (M + j)) (sg1, t))
                                                                   (nat_cpow_neg (S (S (M + j))) (sg1, t)))))) (N - M)%nat <=
                     IZR p * (2 * (9 + 4 * Rabs t)) * (sg2 - sg1) *
                     Rsum_nat (fun j => radial_decay (3 / 2) (M + j)%nat) (N - M)%nat).
        { clear Halg HN. induction (N - M)%nat as [| k IH]; cbn [Rsum_nat]; [lra |].
          rewrite Rmult_plus_distr_l; apply Rplus_le_compat; [exact IH |].
          rewrite c_abs_mul.
          pose proof (Hchar_bd (S (M + k))).
          pose proof (nat_cpow_neg_horiz_step_diff_bound sg1 sg2 t (S (M + k)) Hsg1_34 Hlt Hsg2 ltac:(lia)) as Hhs.
          replace (S (M + k) - 1)%nat with (M + k)%nat in Hhs by lia.
          pose proof (c_abs_nonneg (char_sum chi (S (M + k))));
          pose proof (c_abs_nonneg (c_sub (c_sub (nat_cpow_neg (S (M + k)) (sg2, t)) (nat_cpow_neg (S (S (M + k))) (sg2, t)))
                                          (c_sub (nat_cpow_neg (S (M + k)) (sg1, t)) (nat_cpow_neg (S (S (M + k))) (sg1, t))))).
          nra. }
        eapply Rle_trans; [exact Hs |].
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [pose proof (Rabs_pos t); repeat apply Rmult_le_pos; lra | apply radial_decay_3_2_tail_le; exact HM1] |].
        assert (Hbd52 : IZR p * (2 * (9 + 4 * Rabs t)) * (sg2 - sg1) * (2 / sqrt (INR M)) <= 52 * (sg2 - sg1)).
        { apply (Rmult_le_reg_r (sqrt (INR M))); [exact Hsqrt_pos |].
          unfold Rdiv; replace (IZR p * (2 * (9 + 4 * Rabs t)) * (sg2 - sg1) * (2 * / sqrt (INR M)) * sqrt (INR M))
            with (4 * (sg2 - sg1) * (9 * IZR p + 4 * (IZR p * Rabs t)) * (/ sqrt (INR M) * sqrt (INR M))) by ring.
          rewrite Rinv_l by lra.
          assert (H13 : 9 * IZR p + 4 * (IZR p * Rabs t) <= 13 * sqrt (INR M)) by lra.
          nra. }
        nra. }
      lra. }
    exact (c_lim_abs_le_from _ (c_sub L2 L1) M _ (c_lim_sub _ _ _ _ HL2 HL1) Hpart).
  - rewrite (c_lim_unique _ _ _ HL1 HL2).
    replace (c_sub L2 L2) with c_zero by (destruct L2; unfold c_sub, c_zero; simpl; f_equal; ring).
    unfold c_abs, c_norm2, c_zero; simpl; replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra.
Qed.
