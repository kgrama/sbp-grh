(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87v_QuadraticL1NonZeroBounds.v — Lower/Upper Bounds on `S_mertens` and
    Non-Vanishing & Positivity of Quadratic Dirichlet L-Functions at s = 1.

    Mertens hyperbola bounds and main positivity theorems for
    [P87v_QuadraticL1NonZero]:
      4. Lower bound `sum_{m=1}^M 1/m <= S(M^2)` (from `a(n) >= 0` and `a(m^2) >= 1`)
         vs upper bound `S(M^2) <= 2*M * Re(L(1, chi_p)) + 14*p + 2`.
      5. Contradiction if `Re(L(1, chi_p)) <= 0`, yielding:
         - `qleg_L1_pos`        : `0 < fst L /\ snd L = 0`
         - `qleg_L1_nonzero`    : `L <> c_zero`
         - `qleg_L1_exists_pos` : combines with `P87u.qleg_all_odd_prime_L_converges_re_pos`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra List.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        N12_QuadraticLine N14_DivisorConvLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder
                        P87u_AllOddPrimePeriodZero
                        P87v_QuadraticL1NonZeroCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. LOWER BOUND & UPPER BOUND ON S_mertens p M                             *)
(** ========================================================================= *)

Theorem S_mertens_lower : forall p M,
  Z.prime p -> (2 < p)%Z ->
  Rsum1 (fun m => / INR m) M <= S_mertens p M.
Proof.
  intros p M Hp Hp2.
  induction M as [| m IH]; [unfold S_mertens; cbn [Nat.mul Rsum1]; lra |].
  unfold S_mertens in *.
  assert (Hle : (m * m <= S m * S m)%nat) by nia.
  rewrite (Rsum1_split _ (m * m) (S m * S m) Hle).
  assert (Hdiff : (S m * S m - m * m = S (2 * m))%nat) by lia.
  rewrite Hdiff; cbn [Rsum1].
  assert (Hmid : 0 <= Rsum1 (fun k => IZR (div_conv_qleg p (m * m + k)) / sqrt (INR (m * m + k))) (2 * m)).
  { rewrite <- (Rmult_0_r (INR (2 * m))), <- Rsum1_const.
    apply Rsum1_le; intros k Hk.
    apply Rdiv_le_0_compat; [| apply sqrt_INR_pos; lia].
    apply IZR_le, (div_conv_qleg_nonneg p _ Hp Hp2); lia. }
  assert (Hlast : / INR (S m) <= IZR (div_conv_qleg p (m * m + S (2 * m))) / sqrt (INR (m * m + S (2 * m)))).
  { replace (m * m + S (2 * m))%nat with (S m * S m)%nat by lia.
    rewrite mult_INR, sqrt_square by (apply pos_INR).
    assert (H1 : 1 <= IZR (div_conv_qleg p (S m * S m)))
      by (apply IZR_le, (div_conv_qleg_sq_ge_1 p _ Hp Hp2); lia).
    assert (HpSm : 0 < INR (S m)) by (apply lt_0_INR; lia).
    assert (0 < / INR (S m)) by (apply Rinv_0_lt_compat; exact HpSm); unfold Rdiv; nra. }
  lra.
Qed.

Lemma dirichlet_L_partial_qleg_1 : forall p N,
  dirichlet_L_partial (qleg_cyl p) (1, 0) N =
  (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N, 0).
Proof.
  intros p N; induction N as [| k IH].
  - reflexivity.
  - unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1 in *; cbn [c_sum Rsum1].
    rewrite IH.
    unfold qleg_cyl; rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
    unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp; cbn [fst snd].
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    replace ((Ropp 1 * ln (INR (S k)) - 0) / 1) with (- ln (INR (S k))) by field.
    rewrite cos_0, sin_0, exp_Ropp, exp_ln by (apply lt_0_INR; lia).
    unfold c_mul, c_add, Rdiv; cbn [fst snd]; f_equal; ring.
Qed.

Lemma qleg_L1_tail_bound : forall p L M,
  Z.prime p -> (2 < p)%Z -> (1 <= M)%nat ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <= 2 * IZR p / INR M.
Proof.
  intros p L M Hp Hp2 HM Hlim.
  destruct (Rle_lt_dec (Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M))
                       (2 * IZR p / INR M)) as [Hok | Hgt]; [exact Hok | exfalso].
  set (eps := (Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) - 2 * IZR p / INR M) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct Hlim as [Hlim_re _].
  destruct (Hlim_re eps Heps) as [N0 HN0].
  set (N := Nat.max N0 (S M)).
  pose proof (HN0 N ltac:(unfold N; lia)) as Hre.
  rewrite dirichlet_L_partial_qleg_1 in Hre; cbn [fst] in Hre; unfold R_dist in Hre.
  assert (Htail : Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
                        Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <= 2 * IZR p / INR M).
  { assert (H1 : Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * / INR d) N -
                       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * / INR d) M) <=
                 2 * IZR p * / INR (S M)).
    { apply (abel_tail_decr_bound (fun d => IZR (qleg p (Z.of_nat d))) (fun d => / INR d) M N (IZR p)).
      - unfold N; lia.
      - apply IZR_le; lia.
      - intros k; apply qleg_partial_sum_bound; assumption.
      - intros k Hk; left; apply Rinv_0_lt_compat, lt_0_INR; lia.
      - intros k Hk; apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; lia]. }
    eapply Rle_trans; [exact H1 |].
    unfold Rdiv; apply Rmult_le_compat_l; [assert (0 <= IZR p) by (apply IZR_le; lia); lra |].
    apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; lia]. }
  assert (Htri : Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <=
                 Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N - fst L) +
                 Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
                       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)).
  { replace (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)
      with (-(Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N - fst L) +
            (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
             Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)) by ring.
    eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  unfold eps in *; lra.
Qed.

Theorem S_mertens_upper : forall p L M,
  Z.prime p -> (2 < p)%Z -> (1 <= M)%nat ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  S_mertens p M <= 2 * INR M * fst L + 14 * IZR p + 2.
Proof.
  intros p L M Hp Hp2 HM Hlim.
  assert (Hp0 : 0 <= IZR p) by (apply IZR_le; lia).
  assert (HMpos : 0 < INR M) by (apply lt_0_INR; lia).
  rewrite mertens_hyperbola_identity by exact HM.
  (* Bound Piece 2 - Piece 3 <= 4 * p *)
  assert (Hpiece2 :
    Rsum1 (fun k => / sqrt (INR k) *
      (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) (M * M / k)%nat -
       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M)) M <= 4 * IZR p).
  { assert (H1 : Rsum1 (fun k => / sqrt (INR k) *
                   (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) (M * M / k)%nat -
                    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M)) M <=
                 Rsum1 (fun k => / sqrt (INR k) * (2 * IZR p / sqrt (INR M))) M).
    { apply Rsum1_le; intros k Hk.
      apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia |].
      destruct (Nat.eq_dec M (M * M / k)%nat) as [Heq | Hne].
      - rewrite <- Heq; unfold Rdiv; rewrite Rminus_diag_eq by reflexivity.
        apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia].
      - assert (Hlt : (M < M * M / k)%nat) by (assert (M <= M * M / k)%nat by (apply Nat.div_le_lower_bound; nia); lia).
        eapply Rle_trans; [apply Rle_abs |].
        eapply Rle_trans.
        + apply (abel_tail_decr_bound (fun d => IZR (qleg p (Z.of_nat d))) (fun d => / sqrt (INR d)) M (M * M / k)%nat (IZR p)).
          * exact Hlt.
          * exact Hp0.
          * intros j; apply qleg_partial_sum_bound; assumption.
          * intros j Hj; left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia.
          * intros j Hj; apply Rinv_le_contravar; [apply sqrt_INR_pos; lia | apply sqrt_le_1_alt, le_INR; lia].
        + unfold Rdiv; apply Rmult_le_compat_l; [lra |].
          apply Rinv_le_contravar; [apply sqrt_INR_pos; lia | apply sqrt_le_1_alt, le_INR; lia]. }
    eapply Rle_trans; [exact H1 |].
    rewrite (Rsum1_ext _ (fun k => (2 * IZR p / sqrt (INR M)) * / sqrt (INR k))) by (intros; ring).
    rewrite Rsum1_scale.
    fold (inv_sqrt_sum M).
    assert (Hs : inv_sqrt_sum M <= 2 * sqrt (INR M)) by (apply inv_sqrt_sum_le; exact HM).
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_INR_pos; exact HM).
    eapply Rle_trans; [apply Rmult_le_compat_l; [apply Rdiv_le_0_compat; lra | exact Hs] |].
    replace (2 * IZR p / sqrt (INR M) * (2 * sqrt (INR M))) with (4 * IZR p) by (field; lra); lra. }
  (* Split Piece 1 into Main + FloorError + HsqrtError *)
  set (K := fun d => (M * M / d)%nat).
  assert (Hpiece1_split :
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * inv_sqrt_sum (K d)) M =
    2 * INR M * Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M +
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d)))) M +
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * (h_sqrt (K d) / sqrt (INR d))) M).
  { rewrite <- Rsum1_scale, <- !Rsum1_add; apply Rsum1_ext; intros d Hd.
    unfold h_sqrt.
    assert (Hsd : 0 < sqrt (INR d)) by (apply sqrt_INR_pos; lia).
    assert (Hsq : sqrt (INR d) * sqrt (INR d) = INR d) by (apply sqrt_sqrt, pos_INR).
    unfold Rdiv.
    replace (/ INR d) with (/ sqrt (INR d) * / sqrt (INR d))
      by (rewrite <- Rinv_mult, Hsq; reflexivity); ring. }
  rewrite Hpiece1_split.
  (* 1a. Main term <= 2 * M * fst L + 4 * p *)
  assert (Hmain : 2 * INR M * Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M <=
                  2 * INR M * fst L + 4 * IZR p).
  { pose proof (qleg_L1_tail_bound p L M Hp Hp2 HM Hlim) as Htb.
    assert (Hle_tb : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M - fst L <= 2 * IZR p / INR M)
      by (unfold Rabs in Htb; destruct (Rcase_abs _) in Htb; lra).
    assert (Hmul : 2 * INR M * (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M - fst L) <=
                   2 * INR M * (2 * IZR p / INR M)) by (apply Rmult_le_compat_l; lra).
    replace (2 * INR M * (2 * IZR p / INR M)) with (4 * IZR p) in Hmul by (field; lra).
    lra. }
  (* 1b. Floor error <= 2 *)
  assert (Hfloor : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) *
                     (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d)))) M <= 2).
  { eapply Rle_trans; [apply Rle_abs |].
    eapply Rle_trans; [apply Rsum1_abs_le |].
    assert (H2 : Rsum1 (fun d => Rabs (IZR (qleg p (Z.of_nat d)) / sqrt (INR d) *
                   (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d))))) M <=
                 Rsum1 (fun _ => 2 / INR M) M).
    { apply Rsum1_le; intros d Hd.
      assert (Hsd : 0 < sqrt (INR d)) by (apply sqrt_INR_pos; lia).
      assert (Hsq : sqrt (INR d) * sqrt (INR d) = INR d) by (apply sqrt_sqrt, pos_INR).
      assert (Hqabs : Rabs (IZR (qleg p (Z.of_nat d))) <= 1).
      { destruct (qleg_range p (Z.of_nat d)) as [H | [H | H]]; rewrite H;
          unfold Rabs; destruct (Rcase_abs _); lra. }
      assert (HKrng : INR M * INR M / INR d - 1 <= INR (K d) <= INR M * INR M / INR d).
      { unfold K; pose proof (Nat.div_mod (M * M) d ltac:(lia)) as Hdm;
        pose proof (Nat.mod_upper_bound (M * M) d ltac:(lia)) as Hmod.
        assert (HdmR : INR (M * M) = INR d * INR (M * M / d) + INR (M * M mod d))
          by (rewrite <- mult_INR, <- plus_INR, <- Hdm; reflexivity).
        rewrite mult_INR in HdmR.
        assert (HmodR : 0 <= INR (M * M mod d) /\ INR (M * M mod d) < INR d)
          by (split; [apply pos_INR | apply lt_INR; exact Hmod]).
        assert (Hdpos : 0 < INR d) by (apply lt_0_INR; lia).
        split; [apply Rmult_le_reg_l with (r := INR d); [lra | field_simplify; lra] |
                apply Rmult_le_reg_l with (r := INR d); [lra | field_simplify; lra]]. }
      assert (Hdiff_bd : Rabs (sqrt (INR (K d)) - INR M / sqrt (INR d)) <= sqrt (INR d) / INR M).
      { assert (HsqM : (INR M / sqrt (INR d)) * (INR M / sqrt (INR d)) = INR M * INR M / INR d).
        { unfold Rdiv; replace (/ INR d) with (/ sqrt (INR d) * / sqrt (INR d)) by (rewrite <- Rinv_mult, Hsq; reflexivity); ring. }
        assert (Hle : sqrt (INR (K d)) <= INR M / sqrt (INR d)).
        { replace (INR M / sqrt (INR d)) with (sqrt (INR M * INR M / INR d)).
          - apply sqrt_le_1_alt; exact (proj2 HKrng).
          - rewrite <- HsqM, sqrt_square; [reflexivity | apply Rdiv_le_0_compat; lra]. }
        rewrite Rabs_left1 by lra.
        assert (Hsum_pos : INR M / sqrt (INR d) <= INR M / sqrt (INR d) + sqrt (INR (K d)))
          by (pose proof (sqrt_pos (INR (K d))); lra).
        apply Rmult_le_reg_l with (r := INR M / sqrt (INR d) + sqrt (INR (K d)));
          [assert (0 < INR M / sqrt (INR d)) by (apply Rdiv_lt_0_compat; lra); lra |].
        replace ((INR M / sqrt (INR d) + sqrt (INR (K d))) * - (sqrt (INR (K d)) - INR M / sqrt (INR d)))
          with ((INR M / sqrt (INR d)) * (INR M / sqrt (INR d)) - sqrt (INR (K d)) * sqrt (INR (K d))) by ring.
        rewrite HsqM, sqrt_sqrt by (apply pos_INR).
        assert (Hrhs : 1 <= (INR M / sqrt (INR d) + sqrt (INR (K d))) * (sqrt (INR d) / INR M)).
        { replace ((INR M / sqrt (INR d) + sqrt (INR (K d))) * (sqrt (INR d) / INR M))
            with (1 + sqrt (INR (K d)) * (sqrt (INR d) / INR M)) by (field; lra).
          assert (0 <= sqrt (INR (K d)) * (sqrt (INR d) / INR M))
            by (apply Rmult_le_pos; [apply sqrt_pos | apply Rdiv_le_0_compat; lra]); lra. }
        lra. }
      unfold Rdiv at 1; rewrite !Rabs_mult, Rabs_pos_eq with (x := 2) by lra.
      rewrite Rabs_pos_eq with (x := / sqrt (INR d)) by (left; apply Rinv_0_lt_compat; exact Hsd).
      eapply Rle_trans.
      - apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; exact Hsd] |
                                apply Rmult_le_pos; [lra | apply Rabs_pos] |
                                apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hsd | exact Hqabs] |
                                apply Rmult_le_compat_l; [lra | exact Hdiff_bd]].
      - replace (1 * / sqrt (INR d) * (2 * (sqrt (INR d) / INR M))) with (2 / INR M) by (field; lra); lra. }
    eapply Rle_trans; [exact H2 | rewrite Rsum1_const; replace (INR M * (2 / INR M)) with 2 by (field; lra); lra]. }
  (* 1c. h_sqrt error <= 6 * p *)
  assert (Hherr : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * (h_sqrt (K d) / sqrt (INR d))) M <= 6 * IZR p).
  { eapply Rle_trans; [apply Rle_abs |].
    eapply Rle_trans; [apply (abel_bound_1 _ (fun d => h_sqrt (K d) / sqrt (INR d)) M (IZR p) HM Hp0
                                (fun j => qleg_partial_sum_bound p j Hp Hp2)) |].
    assert (HK1 : forall d, (1 <= d <= M)%nat -> (1 <= K d)%nat).
    { intros d Hd; unfold K; apply Nat.div_le_lower_bound; nia. }
    assert (HKdec : forall d, (1 <= d < M)%nat -> (K (S d) <= K d)%nat).
    { intros d Hd; unfold K; apply Nat.div_le_compat_l; lia. }
    assert (HbM : Rabs (h_sqrt (K M) / sqrt (INR M)) <= 2).
    { pose proof (h_sqrt_bounds (K M) (HK1 M ltac:(lia))).
      assert (HsM : 1 <= sqrt (INR M)) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      unfold Rdiv; rewrite Rabs_mult, Rabs_pos_eq with (x := / sqrt (INR M)) by (left; apply Rinv_0_lt_compat; lra).
      assert (Rabs (h_sqrt (K M)) <= 2) by (apply Rabs_le; lra).
      assert (/ sqrt (INR M) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
      pose proof (Rabs_pos (h_sqrt (K M))); assert (0 < / sqrt (INR M)) by (apply Rinv_0_lt_compat; lra); nra. }
    assert (Hvar : Rsum1 (fun d => Rabs (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))) (M - 1) <= 4).
    { assert (Hstep : Rsum1 (fun d => Rabs (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))) (M - 1) <=
                      Rsum1 (fun d => (h_sqrt (K (S d)) - h_sqrt (K d)) + 2 * (/ sqrt (INR d) - / sqrt (INR (S d)))) (M - 1)).
      { apply Rsum1_le; intros d Hd.
        assert (Hsd : 1 <= sqrt (INR d)) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hsd1 : 1 <= sqrt (INR (S d))) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hinc : h_sqrt (K d) <= h_sqrt (K (S d)))
          by (apply h_sqrt_antitone; split; [apply HK1; lia | apply HKdec; lia]).
        pose proof (h_sqrt_bounds (K (S d)) (HK1 (S d) ltac:(lia))) as Hb1.
        assert (Hinv : / sqrt (INR (S d)) <= / sqrt (INR d))
          by (apply Rinv_le_contravar; [lra | apply sqrt_le_1_alt, le_INR; lia]).
        replace (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))
          with ((h_sqrt (K d) - h_sqrt (K (S d))) / sqrt (INR d) +
                h_sqrt (K (S d)) * (/ sqrt (INR d) - / sqrt (INR (S d)))) by (unfold Rdiv; ring).
        eapply Rle_trans; [apply Rabs_triang |].
        unfold Rdiv; rewrite !Rabs_mult.
        rewrite Rabs_pos_eq with (x := / sqrt (INR d)) by (left; apply Rinv_0_lt_compat; lra).
        rewrite Rabs_pos_eq with (x := / sqrt (INR d) - / sqrt (INR (S d))) by lra.
        rewrite Rabs_left1 with (a := h_sqrt (K d) - h_sqrt (K (S d))) by lra.
        assert (Rabs (h_sqrt (K (S d))) <= 2) by (apply Rabs_le; lra).
        assert (/ sqrt (INR d) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
        pose proof (Rabs_pos (h_sqrt (K (S d)))); assert (0 < / sqrt (INR d)) by (apply Rinv_0_lt_compat; lra); nra. }
      eapply Rle_trans; [exact Hstep |].
      rewrite Rsum1_add, Rsum1_scale.
      assert (Htel_gen : forall (g : nat -> R) m, Rsum1 (fun d => g (S d) - g d) m = g (S m) - g 1%nat)
        by (intros g m; induction m as [| m' IH]; cbn [Rsum1]; [ring | rewrite IH; ring]).
      assert (Htel1 : Rsum1 (fun d => h_sqrt (K (S d)) - h_sqrt (K d)) (M - 1) = h_sqrt (K M) - h_sqrt (K 1%nat)).
      { rewrite (Htel_gen (fun d => h_sqrt (K d)) (M - 1)%nat); replace (S (M - 1)) with M by lia; reflexivity. }
      assert (Htel2 : Rsum1 (fun d => / sqrt (INR d) - / sqrt (INR (S d))) (M - 1) = / sqrt (INR 1) - / sqrt (INR M)).
      { replace (Rsum1 (fun d => / sqrt (INR d) - / sqrt (INR (S d))) (M - 1))
          with ((- 1) * Rsum1 (fun d => / sqrt (INR (S d)) - / sqrt (INR d)) (M - 1))
          by (rewrite <- Rsum1_scale; apply Rsum1_ext; intros; ring).
        rewrite (Htel_gen (fun d => / sqrt (INR d)) (M - 1)%nat); replace (S (M - 1)) with M by lia; ring. }
      rewrite Htel1, Htel2.
      pose proof (h_sqrt_bounds (K M) (HK1 M ltac:(lia))).
      pose proof (h_sqrt_bounds (K 1%nat) (HK1 1%nat ltac:(lia))).
      replace (INR 1) with 1 by reflexivity; rewrite sqrt_1, Rinv_1.
      assert (0 < / sqrt (INR M)) by (apply Rinv_0_lt_compat, sqrt_INR_pos; exact HM).
      lra. }
    nra. }
  eapply Rle_trans; [apply Rplus_le_compat; [apply Rplus_le_compat; [apply Rplus_le_compat; [exact Hmain | exact Hfloor] | exact Hherr] | exact Hpiece2] | lra].
Qed.

(** ========================================================================= *)
(** 5. MAIN THEOREMS: L(1, qleg_cyl p) > 0 AND L(1, qleg_cyl p) <> 0          *)
(** ========================================================================= *)

Theorem qleg_L1_pos : forall p L,
  Z.prime p -> (2 < p)%Z ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  0 < fst L /\ snd L = 0.
Proof.
  intros p L Hp Hp2 Hlim.
  assert (Him : snd L = 0).
  { destruct (Req_dec (snd L) 0) as [H0 | Hnz]; [exact H0 | exfalso].
    destruct Hlim as [_ Hlim_im].
    destruct (Hlim_im (Rabs (snd L)) (Rabs_pos_lt _ Hnz)) as [N HN].
    pose proof (HN N (Nat.le_refl N)) as Hc.
    rewrite dirichlet_L_partial_qleg_1 in Hc; cbn [snd] in Hc; unfold R_dist in Hc.
    rewrite Rminus_0_l, Rabs_Ropp in Hc; lra. }
  split; [| exact Him].
  destruct (Rlt_le_dec 0 (fst L)) as [Hpos | Hle]; [exact Hpos | exfalso].
  set (r := (28 * Z.to_nat p + 4)%nat).
  set (M := Nat.pow 2 r).
  assert (HM : (1 <= M)%nat) by (unfold M; apply Nat.pow_lower_bound; lia).
  pose proof (harmonic_dyadic_lower r) as Hlow1.
  pose proof (S_mertens_lower p M Hp Hp2) as Hlow2.
  pose proof (S_mertens_upper p L M Hp Hp2 HM Hlim) as Hup.
  assert (Hnonpos : 2 * INR M * fst L <= 0) by (assert (0 <= INR M) by apply pos_INR; nra).
  assert (Hr : INR r = 28 * IZR p + 4).
  { unfold r; rewrite plus_INR, mult_INR, (INR_IZR_INZ (Z.to_nat p)), Z2Nat.id by lia.
    replace (INR 28) with 28 by (simpl; ring); replace (INR 4) with 4 by (simpl; ring); ring. }
  fold M in Hlow1; lra.
Qed.

Theorem qleg_L1_nonzero : forall p L,
  Z.prime p -> (2 < p)%Z ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  L <> c_zero.
Proof.
  intros p L Hp Hp2 Hlim Hz.
  destruct (qleg_L1_pos p L Hp Hp2 Hlim) as [Hpos _].
  rewrite Hz in Hpos; unfold c_zero in Hpos; cbn [fst] in Hpos; lra.
Qed.

Theorem qleg_L1_exists_pos : forall p,
  Z.prime p -> (2 < p)%Z ->
  exists L : C,
    c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L /\
    0 < fst L /\ snd L = 0.
Proof.
  intros p Hp Hp2.
  destruct (qleg_all_odd_prime_L_converges_re_pos p (1, 0) Hp Hp2 ltac:(cbn [fst]; lra)) as [L Hlim].
  destruct (qleg_L1_pos p L Hp Hp2 Hlim) as [Hpos Him].
  exists L; split; [exact Hlim | split; [exact Hpos | exact Him]].
Qed.
