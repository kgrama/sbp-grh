(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab1_QuadLogDerivLandau.v — Quadratic Dirichlet Log-Derivative Identity
 *   & Landau Half-Plane Polar Zero-Free Bridge (Sections 1–3 of P87ab)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N12_QuadraticLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85g3_ImproperPosIntegral P85n_PrimeRemainderAbel
                        P87l_LandauCylinderCriterion P87q_PolarLogDerivPole
                        P87v_QuadraticL1NonZero P87w_EulerLogDeriv.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. STEP 4: QUADRATIC DIRICHLET LOG-DERIVATIVE IDENTITY ON Re(s) > 1       *)
(** ========================================================================= *)

Definition qleg_R (d : Z) (n : nat) : R := IZR (qleg d (Z.of_nat n)).

Definition qleg_L_partial (d : Z) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (qleg_R d n, 0)) s N.

Definition qleg_vm_partial (d : Z) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (qleg_R d n * von_mangoldt n, 0)) s N.

Definition neg_qleg_L_deriv_partial (d : Z) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (qleg_R d n * ln (INR n), 0)) s N.

Definition unfiltered_prime_coeff (d : Z) (n : nat) : R :=
  von_mangoldt n * (1 - qleg_R d n).

Definition unfiltered_prime_dirichlet (d : Z) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => (unfiltered_prime_coeff d n, 0)) s N.

Lemma c_abs_real : forall x : R, c_abs (x, 0) = Rabs x.
Proof.
  intros x. unfold c_abs, c_norm2; cbn [fst snd].
  rewrite Rmult_0_l, Rplus_0_r.
  unfold Rabs. destruct (Rcase_abs x) as [Hlt | Hge].
  - replace (x * x) with ((- x) * (- x)) by ring.
    apply sqrt_square; lra.
  - apply sqrt_square; lra.
Qed.

Lemma qleg_R_abs_le_1 : forall d n,
  Rabs (qleg_R d n) <= 1.
Proof.
  intros d n. unfold qleg_R.
  destruct (qleg_range d (Z.of_nat n)) as [H | [H | H]]; rewrite H; simpl;
    unfold Rabs; destruct (Rcase_abs _); lra.
Qed.

Lemma qleg_R_mul : forall d a b,
  Z.prime d -> (2 < d)%Z ->
  qleg_R d (a * b)%nat = qleg_R d a * qleg_R d b.
Proof.
  intros d a b Hd Hd2. unfold qleg_R.
  rewrite Nat2Z.inj_mul, qleg_mul by assumption.
  apply mult_IZR.
Qed.

Theorem qleg_L_converges_re_gt_1 : forall d s,
  1 < fst s ->
  exists L : C, c_lim (qleg_L_partial d s) L.
Proof.
  intros d s Hsg.
  assert (Hbd : forall n, (1 <= n)%nat -> c_abs (qleg_R d n, 0) <= 1).
  { intros n _. rewrite c_abs_real. apply qleg_R_abs_le_1. }
  destruct (dirichlet_converges_re_gt_1 (fun n => (qleg_R d n, 0)) 1 s ltac:(lra) Hbd Hsg)
    as [L [HL _]].
  exists L; exact HL.
Qed.

Theorem neg_qleg_L_deriv_converges_re_gt_1 : forall d s,
  1 < fst s ->
  exists D : C, c_lim (neg_qleg_L_deriv_partial d s) D.
Proof.
  intros d [sg t] Hsg; cbn [fst] in Hsg.
  set (eps := (sg - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hsh : 1 < fst (sg - eps, t)) by (cbn [fst]; unfold eps; lra).
  assert (Hbd : forall n, (1 <= n)%nat ->
    c_abs (qleg_R d n * ln (INR n) * exp (- eps * ln (INR n)), 0) <= / eps).
  { intros n Hn.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (ln_le_exp_div eps (INR n) Heps Hn1) as [Hln0 Hln_le].
    rewrite c_abs_real, !Rabs_mult.
    pose proof (qleg_R_abs_le_1 d n) as Hq.
    rewrite (Rabs_pos_eq (ln (INR n))) by exact Hln0.
    rewrite (Rabs_pos_eq (exp (- eps * ln (INR n)))) by (left; apply exp_pos).
    assert (H1 : Rabs (qleg_R d n) * ln (INR n) <= 1 * (exp (eps * ln (INR n)) / eps)).
    { apply Rmult_le_compat; [apply Rabs_pos | exact Hln0 | exact Hq | exact Hln_le]. }
    assert (Hprod : Rabs (qleg_R d n) * ln (INR n) * exp (- eps * ln (INR n)) <=
                    (exp (eps * ln (INR n)) / eps) * exp (- eps * ln (INR n)))
      by (apply Rmult_le_compat_r; [left; apply exp_pos | lra]).
    eapply Rle_trans; [exact Hprod |].
    unfold Rdiv; rewrite Rmult_assoc, Rmult_comm with (r1 := / eps), <- Rmult_assoc, <- exp_plus.
    replace (eps * ln (INR n) + - eps * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1
              (fun n => (qleg_R d n * ln (INR n) * exp (- eps * ln (INR n)), 0))
              (/ eps) (sg - eps, t) ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh)
    as [D [HD _]].
  exists D; unfold neg_qleg_L_deriv_partial.
  destruct HD as [Hre Him]; split; intros e He.
  - destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => qleg_R d k * ln (INR k)) sg t eps n Heps);
      exact (HN n Hn).
  - destruct (Him e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => qleg_R d k * ln (INR k)) sg t eps n Heps);
      exact (HN n Hn).
Qed.

Theorem qleg_vm_converges_re_gt_1 : forall d s,
  1 < fst s ->
  exists V : C, c_lim (qleg_vm_partial d s) V.
Proof.
  intros d [sg t] Hsg; cbn [fst] in Hsg.
  set (eps := (sg - 1) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  assert (Hsh : 1 < fst (sg - eps, t)) by (cbn [fst]; unfold eps; lra).
  assert (Hbd : forall n, (1 <= n)%nat ->
    c_abs (qleg_R d n * von_mangoldt n * exp (- eps * ln (INR n)), 0) <= / eps).
  { intros n Hn.
    assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
    destruct (ln_le_exp_div eps (INR n) Heps Hn1) as [Hln0 Hln_le].
    pose proof (von_mangoldt_nonneg n) as Hvm0.
    pose proof (von_mangoldt_le_ln n Hn) as Hvm_le.
    pose proof (qleg_R_abs_le_1 d n) as Hq.
    rewrite c_abs_real, !Rabs_mult.
    rewrite (Rabs_pos_eq (von_mangoldt n)) by exact Hvm0.
    rewrite (Rabs_pos_eq (exp (- eps * ln (INR n)))) by (left; apply exp_pos).
    assert (H1 : Rabs (qleg_R d n) * von_mangoldt n <= 1 * (exp (eps * ln (INR n)) / eps)).
    { apply Rmult_le_compat; [apply Rabs_pos | exact Hvm0 | exact Hq | lra]. }
    assert (Hprod : Rabs (qleg_R d n) * von_mangoldt n * exp (- eps * ln (INR n)) <=
                    (exp (eps * ln (INR n)) / eps) * exp (- eps * ln (INR n)))
      by (apply Rmult_le_compat_r; [left; apply exp_pos | lra]).
    eapply Rle_trans; [exact Hprod |].
    unfold Rdiv; rewrite Rmult_assoc, Rmult_comm with (r1 := / eps), <- Rmult_assoc, <- exp_plus.
    replace (eps * ln (INR n) + - eps * ln (INR n)) with 0 by ring; rewrite exp_0; lra. }
  destruct (dirichlet_converges_re_gt_1
              (fun n => (qleg_R d n * von_mangoldt n * exp (- eps * ln (INR n)), 0))
              (/ eps) (sg - eps, t) ltac:(left; apply Rinv_0_lt_compat; exact Heps) Hbd Hsh)
    as [V [HV _]].
  exists V; unfold qleg_vm_partial.
  destruct HV as [Hre Him]; split; intros e He.
  - destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => qleg_R d k * von_mangoldt k) sg t eps n Heps);
      exact (HN n Hn).
  - destruct (Him e He) as [N HN]; exists N; intros n Hn.
    rewrite (dirichlet_partial_real_shift (fun k => qleg_R d k * von_mangoldt k) sg t eps n Heps);
      exact (HN n Hn).
Qed.

Lemma qleg_L_mul_vm_conv_diff : forall d s N,
  Z.prime d -> (2 < d)%Z ->
  c_sub (c_mul (qleg_L_partial d s N) (qleg_vm_partial d s N))
        (neg_qleg_L_deriv_partial d s N) =
  Csum1 (fun a => Csum1 (fun b =>
    if Nat.leb (a * b) N then c_zero
    else c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N.
Proof.
  intros d s N Hd Hd2.
  unfold qleg_L_partial, qleg_vm_partial, neg_qleg_L_deriv_partial.
  rewrite !Csum1_eq_dirichlet, Csum1_mul_r.
  assert (Hprod :
    Csum1 (fun a => c_mul (c_mul (qleg_R d a, 0) (nat_cpow_neg a s))
                          (Csum1 (fun b => c_mul (qleg_R d b * von_mangoldt b, 0) (nat_cpow_neg b s)) N)) N =
    Csum1 (fun a => Csum1 (fun b => c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N).
  { apply Csum1_ext; intros a Ha; rewrite Csum1_mul_l; apply Csum1_ext; intros b Hb.
    rewrite (nat_cpow_neg_mul a b s ltac:(lia) ltac:(lia)), (qleg_R_mul d a b Hd Hd2).
    destruct (nat_cpow_neg a s) as [xa ya], (nat_cpow_neg b s) as [xb yb].
    unfold c_mul; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hprod.
  assert (Hsplit :
    Csum1 (fun a => Csum1 (fun b => c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N =
    c_add (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s) else c_zero) N) N)
          (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_zero else c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N)).
  { rewrite <- Csum1_add; apply Csum1_ext; intros a Ha; rewrite <- Csum1_add; apply Csum1_ext; intros b Hb.
    destruct (Nat.leb (a * b) N); unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hsplit.
  assert (Hmatch :
    Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s) else c_zero) N) N =
    Csum1 (fun n => c_mul (qleg_R d n * ln (INR n), 0) (nat_cpow_neg n s)) N).
  { assert (Hcomp : forall (proj : C -> R),
      (forall z w, proj (c_add z w) = proj z + proj w) ->
      (forall r z, proj (c_mul (r, 0) z) = r * proj z) ->
      proj c_zero = 0 ->
      Rsum1 (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N) N =
      Rsum1 (fun n => qleg_R d n * ln (INR n) * proj (nat_cpow_neg n s)) N).
    { intros proj Hadd Hmul Hz.
      assert (Hrhs :
        Rsum1 (fun n => qleg_R d n * ln (INR n) * proj (nat_cpow_neg n s)) N =
        Rsum1 (fun n => Rsum1 (fun b => if Nat.eqb (n mod b) 0 then qleg_R d n * von_mangoldt b * proj (nat_cpow_neg n s) else 0) N) N).
      { apply Rsum1_ext; intros n Hn.
        rewrite Rsum_l_div_vm_eq_Rsum1 by lia.
        replace (qleg_R d n * Rsum1 (fun b => if Nat.eqb (n mod b) 0 then von_mangoldt b else 0) n * proj (nat_cpow_neg n s))
          with ((qleg_R d n * proj (nat_cpow_neg n s)) * Rsum1 (fun b => if Nat.eqb (n mod b) 0 then von_mangoldt b else 0) n) by ring.
        rewrite <- Rsum1_scale, (Rsum1_zero_if_gt _ n N ltac:(lia)).
        - apply Rsum1_ext; intros b Hb; destruct (Nat.eqb (n mod b) 0); ring.
        - intros b Hb; rewrite (proj2 (Nat.eqb_neq _ _)); [ring | rewrite Nat.mod_small by lia; lia]. }
      rewrite Hrhs.
      rewrite (Rsum1_swap (fun n b => if Nat.eqb (n mod b) 0 then qleg_R d n * von_mangoldt b * proj (nat_cpow_neg n s) else 0) N N).
      rewrite (Rsum1_swap (fun a b => if Nat.leb (a * b) N then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N N).
      apply Rsum1_ext; intros b Hb.
      assert (Hcol : forall K, (K <= N)%nat ->
        Rsum1 (fun n => if Nat.eqb (n mod b) 0 then qleg_R d n * von_mangoldt b * proj (nat_cpow_neg n s) else 0) K =
        Rsum1 (fun a => if Nat.leb (a * b) K then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N).
      { intros K HK; induction K as [| K' IH].
        - cbn [Rsum1]; symmetry; rewrite (Rsum1_ext _ (fun _ => 0)); [rewrite Rsum1_const; ring |].
          intros a Ha; rewrite (proj2 (Nat.leb_gt _ _)) by nia; reflexivity.
        - cbn [Rsum1]; rewrite IH by lia.
          destruct (Nat.eqb_spec (S K' mod b) 0) as [Hdiv | Hndiv].
          + assert (Hex : exists a0, (1 <= a0 <= N)%nat /\ (a0 * b = S K')%nat).
            { exists (S K' / b)%nat; pose proof (Nat.div_mod (S K') b ltac:(lia)); split; nia. }
            destruct Hex as [a0 [Ha0 Ha0b]].
            assert (Hstep :
              Rsum1 (fun a => if Nat.leb (a * b) (S K') then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N =
              Rsum1 (fun a => if Nat.leb (a * b) K' then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N +
              qleg_R d (a0 * b) * von_mangoldt b * proj (nat_cpow_neg (a0 * b) s)).
            { assert (Hadd' :
                Rsum1 (fun a => (if Nat.leb (a * b) K' then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) +
                                (if Nat.eqb a a0 then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0)) N =
                Rsum1 (fun a => if Nat.leb (a * b) (S K') then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) N).
              { apply Rsum1_ext; intros a Ha; destruct (Nat.eqb_spec a a0) as [-> | Hne].
                - rewrite (proj2 (Nat.leb_gt _ _)) by lia; rewrite (proj2 (Nat.leb_le _ _)) by lia; ring.
                - destruct (Nat.leb_spec (a * b) K');
                    [rewrite (proj2 (Nat.leb_le _ _)) by lia; ring |
                     rewrite (proj2 (Nat.leb_gt _ _)) by nia; ring]. }
              rewrite <- Hadd', Rsum1_add; f_equal.
              assert (Hsing : forall m, (a0 <= m)%nat ->
                Rsum1 (fun a => if Nat.eqb a a0 then qleg_R d (a * b) * von_mangoldt b * proj (nat_cpow_neg (a * b) s) else 0) m =
                qleg_R d (a0 * b) * von_mangoldt b * proj (nat_cpow_neg (a0 * b) s)).
              { intros m Hm; induction m as [| m' IHm]; [lia |].
                cbn [Rsum1]; destruct (Nat.eqb_spec (S m') a0) as [<- | Hne].
                - rewrite (Rsum1_ext _ (fun _ => 0))
                    by (intros j Hj; rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity).
                  rewrite Rsum1_const; ring.
                - rewrite IHm by lia; ring. }
              apply Hsing; lia. }
            rewrite Hstep, Ha0b; reflexivity.
          + rewrite Rplus_0_r; apply Rsum1_ext; intros a Ha.
            destruct (Nat.leb_spec (a * b) K') as [Hle | Hgt].
            * rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity.
            * rewrite (proj2 (Nat.leb_gt _ _)); [reflexivity |].
              destruct (Nat.eq_dec (a * b) (S K')) as [Heq | Hne]; [| lia].
              exfalso; apply Hndiv; rewrite <- Heq, Nat.Div0.mod_mul; reflexivity. }
      symmetry; apply Hcol; lia. }
    apply injective_projections.
    - rewrite !Csum1_fst.
      transitivity (Rsum1 (fun n => qleg_R d n * ln (INR n) * fst (nat_cpow_neg n s)) N).
      + rewrite <- (Hcomp fst (fun z w => eq_refl) (fun r z => ltac:(destruct z as [x y]; unfold c_mul; cbn [fst snd]; ring)) eq_refl).
        apply Rsum1_ext; intros a Ha; rewrite Csum1_fst; apply Rsum1_ext; intros b Hb.
        destruct (Nat.leb (a * b) N); [unfold c_mul; cbn [fst snd]; ring | reflexivity].
      + apply Rsum1_ext; intros n Hn; unfold c_mul; cbn [fst snd]; ring.
    - rewrite !Csum1_snd.
      transitivity (Rsum1 (fun n => qleg_R d n * ln (INR n) * snd (nat_cpow_neg n s)) N).
      + rewrite <- (Hcomp snd (fun z w => eq_refl) (fun r z => ltac:(destruct z as [x y]; unfold c_mul; cbn [fst snd]; ring)) eq_refl).
        apply Rsum1_ext; intros a Ha; rewrite Csum1_snd; apply Rsum1_ext; intros b Hb.
        destruct (Nat.leb (a * b) N); [unfold c_mul; cbn [fst snd]; ring | reflexivity].
      + apply Rsum1_ext; intros n Hn; unfold c_mul; cbn [fst snd]; ring. }
  rewrite Hmatch.
  destruct (Csum1 (fun n => c_mul (qleg_R d n * ln (INR n), 0) (nat_cpow_neg n s)) N) as [x1 y1],
           (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_zero else c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N) N) as [x2 y2].
  unfold c_add, c_sub; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma qleg_L_mul_vm_diff_bound : forall d s M,
  Z.prime d -> (2 < d)%Z -> (1 <= M)%nat ->
  c_abs (c_sub (c_mul (qleg_L_partial d s (M * M)) (qleg_vm_partial d s (M * M)))
               (neg_qleg_L_deriv_partial d s (M * M))) <=
  (Rsum1 (fun a => exp (- fst s * ln (INR a))) (M * M) - Rsum1 (fun a => exp (- fst s * ln (INR a))) M) *
  Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) (M * M) +
  Rsum1 (fun a => exp (- fst s * ln (INR a))) (M * M) *
  (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) (M * M) -
   Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M).
Proof.
  intros d s M Hd Hd2 HM.
  rewrite (qleg_L_mul_vm_conv_diff d s (M * M) Hd Hd2).
  set (N := (M * M)%nat).
  eapply Rle_trans; [apply Csum1_abs_le |].
  assert (Hinner :
    Rsum1 (fun a => c_abs (Csum1 (fun b =>
      if Nat.leb (a * b) N then c_zero
      else c_mul (qleg_R d (a * b) * von_mangoldt b, 0) (nat_cpow_neg (a * b) s)) N)) N <=
    Rsum1 (fun a => Rsum1 (fun b =>
      if Nat.leb (a * b) N then 0
      else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N).
  { apply Rsum1_le; intros a Ha.
    eapply Rle_trans; [apply Csum1_abs_le |].
    apply Rsum1_le; intros b Hb.
    destruct (Nat.leb (a * b) N).
    - unfold c_abs, c_norm2, c_zero; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_r, sqrt_0; lra.
    - rewrite c_abs_mul, c_abs_real, Rabs_mult, nat_cpow_neg_abs.
      rewrite (Rabs_pos_eq (von_mangoldt b)) by apply von_mangoldt_nonneg.
      rewrite mult_INR, ln_mult by (apply lt_0_INR; lia).
      replace (- fst s * (ln (INR a) + ln (INR b)))
        with (- fst s * ln (INR a) + - fst s * ln (INR b)) by ring.
      rewrite exp_plus.
      pose proof (qleg_R_abs_le_1 d (a * b)) as Hq.
      pose proof (von_mangoldt_nonneg b) as Hvm.
      pose proof (exp_pos (- fst s * ln (INR a))) as Hea.
      pose proof (exp_pos (- fst s * ln (INR b))) as Heb.
      pose proof (Rabs_pos (qleg_R d (a * b))) as Hq0.
      assert (Hqvm : Rabs (qleg_R d (a * b)) * von_mangoldt b <= von_mangoldt b) by nra.
      assert (Hmul : Rabs (qleg_R d (a * b)) * von_mangoldt b * (exp (- fst s * ln (INR a)) * exp (- fst s * ln (INR b))) <=
                     von_mangoldt b * (exp (- fst s * ln (INR a)) * exp (- fst s * ln (INR b))))
        by (apply Rmult_le_compat_r; [apply Rmult_le_pos; lra | exact Hqvm]).
      lra. }
  eapply Rle_trans; [exact Hinner |].
  assert (Hcov :
    Rsum1 (fun a => Rsum1 (fun b =>
      if Nat.leb (a * b) N then 0
      else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N <=
    Rsum1 (fun a => Rsum1 (fun b =>
      (if Nat.leb a M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) +
      (if Nat.leb b M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b))))) N) N).
  { apply Rsum1_le; intros a Ha; apply Rsum1_le; intros b Hb.
    pose proof (exp_pos (- fst s * ln (INR a))) as Hea.
    pose proof (exp_pos (- fst s * ln (INR b))) as Heb.
    pose proof (von_mangoldt_nonneg b) as Hvm.
    assert (Hnn : 0 <= exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b))))
      by (apply Rmult_le_pos; [lra | apply Rmult_le_pos; lra]).
    destruct (Nat.leb_spec (a * b) N) as [Hle | Hgt].
    - destruct (Nat.leb a M), (Nat.leb b M); lra.
    - destruct (Nat.leb_spec a M) as [HaM | HaM]; destruct (Nat.leb_spec b M) as [HbM | HbM];
        [exfalso; unfold N in Hgt; nia | lra | lra | lra]. }
  eapply Rle_trans; [exact Hcov |].
  assert (Hsum_split :
    Rsum1 (fun a => Rsum1 (fun b =>
      (if Nat.leb a M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) +
      (if Nat.leb b M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b))))) N) N =
    Rsum1 (fun a => Rsum1 (fun b => if Nat.leb a M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N +
    Rsum1 (fun a => Rsum1 (fun b => if Nat.leb b M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N).
  { rewrite <- Rsum1_add; apply Rsum1_ext; intros a Ha; apply Rsum1_add. }
  rewrite Hsum_split.
  assert (Hterm1 :
    Rsum1 (fun a => Rsum1 (fun b => if Nat.leb a M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N =
    (Rsum1 (fun a => exp (- fst s * ln (INR a))) N - Rsum1 (fun a => exp (- fst s * ln (INR a))) M) *
    Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N).
  { assert (H1 : Rsum1 (fun a => Rsum1 (fun b => if Nat.leb a M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N =
                 Rsum1 (fun a => (if Nat.leb a M then 0 else exp (- fst s * ln (INR a))) * Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N) N).
    { apply Rsum1_ext; intros a Ha; destruct (Nat.leb a M).
      - rewrite Rmult_0_l, Rsum1_const; ring.
      - rewrite Rsum1_scale; reflexivity. }
    rewrite H1.
    assert (H2 : Rsum1 (fun a => (if Nat.leb a M then 0 else exp (- fst s * ln (INR a))) * Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N) N =
                 Rsum1 (fun a => if Nat.leb a M then 0 else exp (- fst s * ln (INR a))) N * Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N).
    { rewrite Rmult_comm, <- Rsum1_scale; apply Rsum1_ext; intros a Ha; ring. }
    rewrite H2; f_equal.
    rewrite (Rsum1_split (fun a => exp (- fst s * ln (INR a))) M N ltac:(unfold N; nia)).
    rewrite (Rsum1_split (fun a => if Nat.leb a M then 0 else exp (- fst s * ln (INR a))) M N ltac:(unfold N; nia)).
    assert (Hz : Rsum1 (fun a => if Nat.leb a M then 0 else exp (- fst s * ln (INR a))) M = 0).
    { rewrite (Rsum1_ext _ (fun _ => 0)) by (intros a Ha; rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity).
      rewrite Rsum1_const; ring. }
    rewrite Hz, Rplus_0_l.
    replace (Rsum1 (fun a => exp (- fst s * ln (INR a))) M +
             Rsum1 (fun k => exp (- fst s * ln (INR (M + k)))) (N - M) -
             Rsum1 (fun a => exp (- fst s * ln (INR a))) M)
      with (Rsum1 (fun k => exp (- fst s * ln (INR (M + k)))) (N - M)) by ring.
    apply Rsum1_ext; intros k Hk; rewrite (proj2 (Nat.leb_gt _ _)) by lia; reflexivity. }
  assert (Hterm2 :
    Rsum1 (fun a => Rsum1 (fun b => if Nat.leb b M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N =
    Rsum1 (fun a => exp (- fst s * ln (INR a))) N *
    (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) N -
     Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M)).
  { assert (H1 : Rsum1 (fun a => Rsum1 (fun b => if Nat.leb b M then 0 else exp (- fst s * ln (INR a)) * (von_mangoldt b * exp (- fst s * ln (INR b)))) N) N =
                 Rsum1 (fun a => exp (- fst s * ln (INR a)) * Rsum1 (fun b => if Nat.leb b M then 0 else von_mangoldt b * exp (- fst s * ln (INR b))) N) N).
    { apply Rsum1_ext; intros a Ha; rewrite <- Rsum1_scale; apply Rsum1_ext; intros b Hb; destruct (Nat.leb b M); ring. }
    rewrite H1.
    assert (H2 : Rsum1 (fun a => exp (- fst s * ln (INR a)) * Rsum1 (fun b => if Nat.leb b M then 0 else von_mangoldt b * exp (- fst s * ln (INR b))) N) N =
                 Rsum1 (fun a => exp (- fst s * ln (INR a))) N * Rsum1 (fun b => if Nat.leb b M then 0 else von_mangoldt b * exp (- fst s * ln (INR b))) N).
    { rewrite Rmult_comm, <- Rsum1_scale; apply Rsum1_ext; intros a Ha; ring. }
    rewrite H2; f_equal.
    rewrite (Rsum1_split (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M N ltac:(unfold N; nia)).
    rewrite (Rsum1_split (fun b => if Nat.leb b M then 0 else von_mangoldt b * exp (- fst s * ln (INR b))) M N ltac:(unfold N; nia)).
    assert (Hz : Rsum1 (fun b => if Nat.leb b M then 0 else von_mangoldt b * exp (- fst s * ln (INR b))) M = 0).
    { rewrite (Rsum1_ext _ (fun _ => 0)) by (intros b Hb; rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity).
      rewrite Rsum1_const; ring. }
    rewrite Hz, Rplus_0_l.
    replace (Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M +
             Rsum1 (fun k => von_mangoldt (M + k) * exp (- fst s * ln (INR (M + k)))) (N - M) -
             Rsum1 (fun b => von_mangoldt b * exp (- fst s * ln (INR b))) M)
      with (Rsum1 (fun k => von_mangoldt (M + k) * exp (- fst s * ln (INR (M + k)))) (N - M)) by ring.
    apply Rsum1_ext; intros k Hk; rewrite (proj2 (Nat.leb_gt _ _)) by lia; reflexivity. }
  rewrite Hterm1, Hterm2; right; reflexivity.
Qed.

(** Exact quadratic Dirichlet log-derivative identity on [Re(s) > 1]:
    [L(s, chi_d) * (sum chi_d(n) Lambda(n) n^(-s)) = - L'(s, chi_d)]. *)
Theorem qleg_L_mul_vm_eq_neg_deriv : forall d s L V D,
  Z.prime d -> (2 < d)%Z ->
  1 < fst s ->
  c_lim (qleg_L_partial d s) L ->
  c_lim (qleg_vm_partial d s) V ->
  c_lim (neg_qleg_L_deriv_partial d s) D ->
  c_mul L V = D.
Proof.
  intros d [sg t] L V D Hd Hd2 Hsg HL HV HD; cbn [fst] in Hsg.
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Zr HZr].
  destruct (von_mangoldt_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Vr HVr].
  assert (HZ_cv : Un_cv (Rsum1 (fun a => exp (- sg * ln (INR a)))) (fst Zr)).
  { destruct HZr as [Hre _]; intros e He; destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    pose proof (HN n Hn) as H1.
    assert (Heq : fst (zeta_partial (sg, 0) n) = Rsum1 (fun a => exp (- sg * ln (INR a))) n).
    { rewrite Csum1_eq_zeta, Csum1_fst; apply Rsum1_ext; intros a Ha.
      unfold nat_cpow_neg, c_exp_cyl, cyl_decode, c_mul, c_one; cbn [fst snd].
      destruct (ccx_0_1_eval (- sg * ln (INR a)) (- 0 * ln (INR a))) as [Hr Hi].
      rewrite Hr, Hi; replace (- 0 * ln (INR a)) with 0 by ring; rewrite cos_0, sin_0; ring. }
    rewrite Heq in H1; exact H1. }
  assert (HV_cv : Un_cv (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b)))) (fst Vr)).
  { destruct HVr as [Hre _]; intros e He; destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    pose proof (HN n Hn) as H1; unfold von_mangoldt_partial in H1.
    rewrite real_dirichlet_pos_fst in H1; exact H1. }
  destruct (nonneg_Rsum1_cv_tail_small (fun a => exp (- sg * ln (INR a))) (fst Zr)
              (fun a _ => Rlt_le _ _ (exp_pos _)) HZ_cv) as [HZ_le HZ_tail].
  destruct (nonneg_Rsum1_cv_tail_small (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (fst Vr)
              (fun b _ => Rmult_le_pos _ _ (von_mangoldt_nonneg b) (Rlt_le _ _ (exp_pos _))) HV_cv) as [HV_le HV_tail].
  assert (HZr0 : 0 <= fst Zr) by (pose proof (HZ_le 0%nat); cbn [Rsum1] in *; lra).
  assert (HVr0 : 0 <= fst Vr) by (pose proof (HV_le 0%nat); cbn [Rsum1] in *; lra).
  assert (Hdiff_zero : c_abs (c_sub (c_mul L V) D) = 0).
  { destruct (Req_dec (c_abs (c_sub (c_mul L V) D)) 0) as [H0 | Hnz]; [exact H0 | exfalso].
    assert (Hpos : 0 < c_abs (c_sub (c_mul L V) D)) by (pose proof (c_abs_nonneg (c_sub (c_mul L V) D)); lra).
    set (eps := c_abs (c_sub (c_mul L V) D) / 4).
    assert (Heps : 0 < eps) by (unfold eps; lra).
    pose proof (c_lim_mul_pair _ _ L V HL HV) as HLV.
    assert (HM1 : exists M1, forall M, (M1 <= M)%nat ->
      c_abs (c_sub (c_mul (qleg_L_partial d (sg, t) (M * M)) (qleg_vm_partial d (sg, t) (M * M))) (c_mul L V)) < eps).
    { destruct HLV as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros M HM.
      assert (Hsq : (Nat.max N1 N2 <= M * M)%nat) by nia.
      pose proof (HN1 (M * M)%nat ltac:(lia)) as H1; pose proof (HN2 (M * M)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    assert (HM2 : exists M2, forall M, (M2 <= M)%nat ->
      c_abs (c_sub (neg_qleg_L_deriv_partial d (sg, t) (M * M)) D) < eps).
    { destruct HD as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros M HM.
      assert (Hsq : (Nat.max N1 N2 <= M * M)%nat) by nia.
      pose proof (HN1 (M * M)%nat ltac:(lia)) as H1; pose proof (HN2 (M * M)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    set (B := fst Zr + fst Vr + 1).
    assert (HB : 0 < B) by (unfold B; lra).
    destruct (HZ_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [M3 HM3].
    destruct (HV_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [M4 HM4].
    destruct HM1 as [M1 HM1]; destruct HM2 as [M2 HM2].
    set (M := Nat.max (Nat.max M1 M2) (Nat.max M3 (Nat.max M4 1))).
    pose proof (HM1 M ltac:(unfold M; lia)) as Hc1.
    pose proof (HM2 M ltac:(unfold M; lia)) as Hc2.
    pose proof (HM3 M ltac:(unfold M; lia)) as Ht1.
    pose proof (HM4 M ltac:(unfold M; lia)) as Ht2.
    pose proof (qleg_L_mul_vm_diff_bound d (sg, t) M Hd Hd2 ltac:(unfold M; lia)) as Hconv; cbn [fst] in Hconv.
    assert (Hconv_eps : c_abs (c_sub (c_mul (qleg_L_partial d (sg, t) (M * M)) (qleg_vm_partial d (sg, t) (M * M)))
                                     (neg_qleg_L_deriv_partial d (sg, t) (M * M))) <= eps).
    { eapply Rle_trans; [exact Hconv |].
      pose proof (HZ_le (M * M)%nat); pose proof (HV_le (M * M)%nat).
      assert (Hnn1 : 0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) M).
      { rewrite (Rsum1_split _ M (M * M)%nat ltac:(unfold M; nia)).
        assert (0 <= Rsum1 (fun k => exp (- sg * ln (INR (M + k)))) (M * M - M)%nat)
          by (rewrite <- (Rmult_0_r (INR (M * M - M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos); lra. }
      assert (Hnn2 : 0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat -
                          Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) M).
      { rewrite (Rsum1_split _ M (M * M)%nat ltac:(unfold M; nia)).
        assert (0 <= Rsum1 (fun k => von_mangoldt (M + k) * exp (- sg * ln (INR (M + k)))) (M * M - M)%nat)
          by (rewrite <- (Rmult_0_r (INR (M * M - M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]); lra. }
      assert (Hvnn : 0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat)
        by (rewrite <- (Rmult_0_r (INR (M * M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]).
      assert (Hznn : 0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat)
        by (rewrite <- (Rmult_0_r (INR (M * M)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos).
      assert (Hp1 : (Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) M) *
                    Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat <= eps / (2 * B) * B)
        by (apply Rmult_le_compat; [exact Hnn1 | exact Hvnn | lra | unfold B; lra]).
      assert (Hp2 : Rsum1 (fun a => exp (- sg * ln (INR a))) (M * M)%nat *
                    (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (M * M)%nat -
                     Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) M) <= B * (eps / (2 * B)))
        by (apply Rmult_le_compat; [exact Hznn | exact Hnn2 | unfold B; lra | lra]).
      assert (Hsimp : eps / (2 * B) * B + B * (eps / (2 * B)) = eps) by (field; lra).
      lra. }
    set (P := c_mul (qleg_L_partial d (sg, t) (M * M)) (qleg_vm_partial d (sg, t) (M * M))).
    set (Q := neg_qleg_L_deriv_partial d (sg, t) (M * M)).
    assert (Htri : c_abs (c_sub (c_mul L V) D) <=
                   c_abs (c_sub (c_mul L V) P) + c_abs (c_sub P Q) + c_abs (c_sub Q D)).
    { replace (c_sub (c_mul L V) D) with (c_add (c_add (c_sub (c_mul L V) P) (c_sub P Q)) (c_sub Q D))
        by (destruct (c_mul L V), P, Q, D; unfold c_add, c_sub; apply injective_projections; cbn [fst snd]; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      pose proof (c_abs_triang (c_sub (c_mul L V) P) (c_sub P Q)); lra. }
    rewrite (c_abs_sub_sym (c_mul L V) P) in Htri.
    unfold P, Q in Htri; unfold eps in *; lra. }
  destruct (c_mul L V) as [x1 y1], D as [x2 y2].
  unfold c_abs, c_norm2, c_sub in Hdiff_zero; cbn [fst snd] in Hdiff_zero.
  assert (Hsq0 : (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) = 0).
  { pose proof (Rle_0_sqr (x1 - x2)); pose proof (Rle_0_sqr (y1 - y2)); unfold Rsqr in *.
    destruct (Req_dec ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) 0) as [Heq0 | Hnz]; [exact Heq0 |].
    pose proof (sqrt_lt_R0 ((x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2)) ltac:(lra)); lra. }
  pose proof (Rle_0_sqr (x1 - x2)); pose proof (Rle_0_sqr (y1 - y2)); unfold Rsqr in *.
  apply injective_projections; cbn [fst snd]; nra.
Qed.

Corollary qleg_vm_eq_neg_log_deriv : forall d s L V D,
  Z.prime d -> (2 < d)%Z ->
  1 < fst s ->
  L <> c_zero ->
  c_lim (qleg_L_partial d s) L ->
  c_lim (qleg_vm_partial d s) V ->
  c_lim (neg_qleg_L_deriv_partial d s) D ->
  V = c_mul D (c_inv L).
Proof.
  intros d s L V D Hd Hd2 Hsg HLnz HL HV HD.
  pose proof (qleg_L_mul_vm_eq_neg_deriv d s L V D Hd Hd2 Hsg HL HV HD) as Hmul.
  rewrite <- Hmul.
  assert (Hassoc : c_mul (c_mul L V) (c_inv L) = c_mul V (c_mul L (c_inv L))).
  { destruct L as [a b], V as [c e], (c_inv (a, b)) as [u v];
      unfold c_mul; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hassoc, c_mul_inv_r by exact HLnz.
  destruct V as [c e]; unfold c_mul, c_one; apply injective_projections; cbn [fst snd]; ring.
Qed.

Lemma unfiltered_prime_dirichlet_eq_sub : forall d s N,
  unfiltered_prime_dirichlet d s N =
  c_sub (von_mangoldt_partial s N) (qleg_vm_partial d s N).
Proof.
  intros d s N. induction N as [| k IH].
  - unfold unfiltered_prime_dirichlet, von_mangoldt_partial, qleg_vm_partial,
           dirichlet_partial, c_sum_from1; cbn [c_sum].
    unfold c_sub, c_zero; apply injective_projections; cbn [fst snd]; ring.
  - unfold unfiltered_prime_dirichlet, von_mangoldt_partial, qleg_vm_partial,
           dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
    rewrite IH. unfold unfiltered_prime_coeff.
    destruct (c_sum (fun m => c_mul (von_mangoldt (S m), 0) (nat_cpow_neg (S m) s)) k) as [x1 y1],
             (c_sum (fun m => c_mul (qleg_R d (S m) * von_mangoldt (S m), 0) (nat_cpow_neg (S m) s)) k) as [x2 y2],
             (nat_cpow_neg (S k) s) as [xn yn].
    unfold c_add, c_sub, c_mul; apply injective_projections; cbn [fst snd]; ring.
Qed.

Theorem unfiltered_prime_dirichlet_eq_log_deriv_diff :
  forall d s Z L Vz Vl Dz Dl,
  Z.prime d -> (2 < d)%Z ->
  1 < fst s ->
  L <> c_zero ->
  c_lim (zeta_partial s) Z ->
  c_lim (von_mangoldt_partial s) Vz ->
  c_lim (neg_zeta_deriv_partial s) Dz ->
  c_lim (qleg_L_partial d s) L ->
  c_lim (qleg_vm_partial d s) Vl ->
  c_lim (neg_qleg_L_deriv_partial d s) Dl ->
  c_lim (unfiltered_prime_dirichlet d s) (c_sub (c_mul Dz (c_inv Z)) (c_mul Dl (c_inv L))).
Proof.
  intros d s Z L Vz Vl Dz Dl Hd Hd2 Hsg HLnz HZ HVz HDz HL HVl HDl.
  pose proof (von_mangoldt_eq_neg_log_deriv s Z Vz Dz Hsg HZ HVz HDz) as Hz_eq.
  pose proof (qleg_vm_eq_neg_log_deriv d s L Vl Dl Hd Hd2 Hsg HLnz HL HVl HDl) as Hl_eq.
  rewrite <- Hz_eq, <- Hl_eq.
  destruct HVz as [Hre1 Him1], HVl as [Hre2 Him2].
  split; intros e He.
  - destruct (Hre1 (e / 2) ltac:(lra)) as [N1 HN1].
    destruct (Hre2 (e / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    rewrite unfiltered_prime_dirichlet_eq_sub.
    pose proof (HN1 n ltac:(lia)) as H1; pose proof (HN2 n ltac:(lia)) as H2.
    unfold R_dist, c_sub in *; cbn [fst snd] in *.
    destruct (Rabs_def2 _ _ H1), (Rabs_def2 _ _ H2).
    apply Rabs_def1; lra.
  - destruct (Him1 (e / 2) ltac:(lra)) as [N1 HN1].
    destruct (Him2 (e / 2) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N1 N2); intros n Hn.
    rewrite unfiltered_prime_dirichlet_eq_sub.
    pose proof (HN1 n ltac:(lia)) as H1; pose proof (HN2 n ltac:(lia)) as H2.
    unfold R_dist, c_sub in *; cbn [fst snd] in *.
    destruct (Rabs_def2 _ _ H1), (Rabs_def2 _ _ H2).
    apply Rabs_def1; lra.
Qed.

(** ========================================================================= *)
(** 2. STEP 5: LANDAU HALF-PLANE CONVERGENCE & POLAR ZERO-FREE BRIDGE         *)
(** ========================================================================= *)

(** Upgrades [P85n_PrimeRemainderAbel.prime_remainder_tail] via
    [P87l_LandauCylinderCriterion.landau_nonneg_converges_of_real_bound] to
    full complex half-plane convergence with uniform modulus bound [<= M]. *)
Theorem prime_remainder_tail_landau_converges :
  forall d q phi_q c_q C0 eps sg0 M sg theta,
  (forall n, (1 <= n)%nat ->
     prime_remainder d q n phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR n))) ->
  (forall K,
     fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg0, 0) K) <= M) ->
  sg0 <= sg ->
  exists L : C,
    c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg, theta)) L /\
    c_abs L <= M.
Proof.
  intros d q phi_q c_q C0 eps sg0 M sg theta Hrem Hbd Hsg.
  apply (landau_nonneg_converges_of_real_bound
           (prime_remainder_tail d q phi_q c_q C0 eps) sg0 M sg theta).
  - intros n Hn. apply prime_remainder_tail_nonneg, Hrem; exact Hn.
  - exact Hbd.
  - exact Hsg.
Qed.

(** End-to-end Step 4 + Step 5 bridge:
    combining the [P85n] Landau half-plane bound [c_abs L <= M] on [sg0 <= u]
    with [P87q_PolarLogDerivPole] guarantees that any differentiable polar
    path [(rho, theta)] whose real log-derivative [rho'] is bounded by [M]
    on [(a, b]] (with [sg0 <= a < b]) is uniformly bounded away from
    [cyl_zero] and cannot approach a zero as [u -> a+]. *)
Theorem prime_remainder_landau_blocks_polar_zero :
  forall d q phi_q c_q C0 eps sg0 M (rho theta rho' : R -> R) a b,
  (forall n, (1 <= n)%nat ->
     prime_remainder d q n phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR n))) ->
  (forall K,
     fst (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (sg0, 0) K) <= M) ->
  0 <= M -> sg0 <= a -> a < b ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b -> rho' u <= M) ->
  (forall u th, a < u <= b ->
     exists L : C,
       c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C0 eps n, 0)) (u, th)) L /\
       c_abs L <= M) /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M * (b - a)) /\
     exp (rho b - M * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))) /\
  ~ (forall e, 0 < e -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < e).
Proof.
  intros d q phi_q c_q C0 eps sg0 M rho theta rho' a b Hrem Hbd HM Hsg0 Hab Hder Hrho.
  split.
  - intros u th Hu.
    apply (prime_remainder_tail_landau_converges d q phi_q c_q C0 eps sg0 M u th Hrem Hbd).
    lra.
  - split.
    + intros u Hu.
      exact (polar_bounded_log_deriv_no_zero rho theta rho' a b M Hab HM Hder Hrho u Hu).
    + intros Hto0.
      apply (polar_zero_forces_log_deriv_pole rho theta rho' a b Hab Hder Hto0 M).
      exact Hrho.
Qed.

(** Link 4a End-to-End Mirror-Sentinel Mellin Bound -> Polar Zero-Freeness:
    on any interval [(a, b]] staying strictly to the right of the sentinel [0]
    and the decay pole [eps - 1/2], the explicit pole envelope
      [M_pole := Rabs c_q / a + / (Rabs phi_q * a * a) + Rabs C0 / (a + 1/2 - eps)]
    uniformly bounds [I_sum(u)] for every [u in (a, b]] and directly feeds
    [P87q_PolarLogDerivPole] to block zeros of any polar path with [rho' u <= I_sum u]. *)
Theorem prime_remainder_mellin_mirror_pole_blocks_zero :
  forall (P_sum : R -> R) phi_q c_q C0 eps (I_tail : R -> R)
         (rho theta rho' : R -> R) a b,
  0 < a -> a < b -> eps - 1 / 2 < a -> phi_q <> 0 ->
  let P_tail := fun t => C0 * exp ((eps - 1 / 2) * ln t) - (P_sum t - ln t / phi_q - c_q) in
  (forall t, 1 <= t -> 0 <= P_tail t) ->
  (forall u, a < u <= b ->
     forall B, 1 <= B -> inhabited (Riemann_integrable (fun t => P_sum t * exp ((- u - 1) * ln t)) 1 B)) ->
  (forall u, a < u <= b ->
     improper_int_1_inf (fun t => P_tail t * exp ((- u - 1) * ln t)) (I_tail u)) ->
  (forall u, a < u <= b -> derivable_pt_lim rho u (rho' u)) ->
  (forall u, a < u <= b ->
     rho' u <= c_q / u + / (phi_q * u * u) + C0 / (u + 1 / 2 - eps) - I_tail u) ->
  let M_pole := Rabs c_q / a + / (Rabs phi_q * a * a) + Rabs C0 / (a + 1 / 2 - eps) in
  0 <= M_pole /\
  (forall u, a < u <= b ->
     0 < exp (rho b - M_pole * (b - a)) /\
     exp (rho b - M_pole * (b - a)) <= c_abs (cyl_decode (cyl_finite (rho u) (theta u)))) /\
  ~ (forall e, 0 < e -> exists u, a < u <= b /\ c_abs (cyl_decode (cyl_finite (rho u) (theta u))) < e).
Proof.
  intros P_sum phi_q c_q C0 eps I_tail rho theta rho' a b
         Ha Hab Hmir Hphi P_tail Hnn Hri Hint Hder Hrho M_pole.
  assert (Hphi_pos : 0 < Rabs phi_q) by (apply Rabs_pos_lt; exact Hphi).
  assert (Ha2 : 0 < a * a) by nra.
  assert (Hma : 0 < a + 1 / 2 - eps) by lra.
  assert (HM_nn : 0 <= M_pole).
  { unfold M_pole, Rdiv.
    pose proof (Rabs_pos c_q); pose proof (Rabs_pos C0).
    assert (H1 : 0 <= Rabs c_q * / a) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Ha]).
    assert (H2 : 0 <= / (Rabs phi_q * a * a)) by (left; apply Rinv_0_lt_compat; nra).
    assert (H3 : 0 <= Rabs C0 * / (a + 1 / 2 - eps)) by (apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact Hma]).
    lra. }
  assert (Hrho_bd : forall u, a < u <= b -> rho' u <= M_pole).
  { intros u Hu.
    assert (Hu0 : 0 < u) by lra.
    assert (Hum : eps - 1 / 2 < u) by lra.
    destruct (mellin_prime_remainder_pole_split P_sum phi_q c_q C0 eps u (I_tail u)
                Hu0 Hum Hphi Hnn (Hri u Hu) (Hint u Hu)) as [_ Hsplit].
    pose proof (Hrho u Hu) as Hru.
    assert (H1 : c_q / u <= Rabs c_q / a).
    { unfold Rdiv.
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hu0 | apply Rle_abs] |].
      apply Rmult_le_compat_l; [apply Rabs_pos | apply Rinv_le_contravar; lra]. }
    assert (H2 : / (phi_q * u * u) <= / (Rabs phi_q * a * a)).
    { eapply Rle_trans; [apply Rle_abs |].
      rewrite Rabs_inv, !Rabs_mult, (Rabs_pos_eq u) by lra.
      assert (Huu : a * a <= u * u) by nra.
      assert (Hle_den : Rabs phi_q * a * a <= Rabs phi_q * u * u) by nra.
      apply Rinv_le_contravar; [nra | exact Hle_den]. }
    assert (H3 : C0 / (u + 1 / 2 - eps) <= Rabs C0 / (a + 1 / 2 - eps)).
    { unfold Rdiv.
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | apply Rle_abs] |].
      apply Rmult_le_compat_l; [apply Rabs_pos | apply Rinv_le_contravar; lra]. }
    unfold M_pole. lra. }
  split; [exact HM_nn | split].
  - intros u Hu.
    exact (polar_bounded_log_deriv_no_zero rho theta rho' a b M_pole Hab HM_nn Hder Hrho_bd u Hu).
  - intros Hto0.
    apply (polar_zero_forces_log_deriv_pole rho theta rho' a b Hab Hder Hto0 M_pole).
    exact Hrho_bd.
Qed.

(** ========================================================================= *)
(** 3. LINK 4b: POLAR RADIAL LOG-DERIVATIVE [d/du ln|L| = Re(L'/L)] &         *)
(**             DIRECT ZERO-BLOCKING FOR DIRICHLET SERIES (eta / L(s, chi))   *)
(** ========================================================================= *)

Lemma c_norm2_pos_of_neq_zero : forall z : C,
  z <> c_zero -> 0 < c_norm2 z.
Proof.
  intros [x y] Hnz. unfold c_norm2; cbn [fst snd].
  pose proof (Rle_0_sqr x); pose proof (Rle_0_sqr y); unfold Rsqr in *.
  destruct (Req_dec (x * x + y * y) 0) as [Heq0 | Hpos]; [| lra].
  exfalso. apply Hnz. unfold c_zero.
  apply injective_projections; cbn [fst snd]; nra.
Qed.

Lemma ln_c_abs_eq_half_ln_norm2 : forall z : C,
  z <> c_zero ->
  ln (c_abs z) = / 2 * ln (c_norm2 z).
Proof.
  intros z Hnz.
  pose proof (c_norm2_pos_of_neq_zero z Hnz) as Hpos.
  unfold c_abs.
  assert (Hsq : 0 < sqrt (c_norm2 z)) by (apply sqrt_lt_R0; exact Hpos).
  assert (H2 : ln (sqrt (c_norm2 z)) + ln (sqrt (c_norm2 z)) = ln (c_norm2 z)).
  { rewrite <- ln_mult by exact Hsq. rewrite sqrt_sqrt by lra. reflexivity. }
  lra.
Qed.

(** Exact polar radial log-derivative without branch cuts:
    for any differentiable complex path [L : R -> C] with [L u <> c_zero],
      [d/du (ln (c_abs (L u))) = fst (c_mul (L' u) (c_inv (L u))) = Re(L'(u)/L(u))]. *)
Theorem complex_nonzero_polar_rho_deriv :
  forall (L : R -> C) u dL,
  L u <> c_zero ->
  derivable_pt_lim (fun v => fst (L v)) u (fst dL) ->
  derivable_pt_lim (fun v => snd (L v)) u (snd dL) ->
  derivable_pt_lim (fun v => ln (c_abs (L v))) u (fst (c_mul dL (c_inv (L u)))).
Proof.
  intros L u dL Hnz Hdre Hdim.
  pose proof (c_norm2_pos_of_neq_zero (L u) Hnz) as Hn2_pos.
  assert (Hsq_re : derivable_pt_lim (fun v => fst (L v) * fst (L v)) u
                     (fst dL * fst (L u) + fst (L u) * fst dL))
    by (exact (derivable_pt_lim_mult (fun v => fst (L v)) (fun v => fst (L v)) u (fst dL) (fst dL) Hdre Hdre)).
  assert (Hsq_im : derivable_pt_lim (fun v => snd (L v) * snd (L v)) u
                     (snd dL * snd (L u) + snd (L u) * snd dL))
    by (exact (derivable_pt_lim_mult (fun v => snd (L v)) (fun v => snd (L v)) u (snd dL) (snd dL) Hdim Hdim)).
  assert (Hn2_der : derivable_pt_lim (fun v => c_norm2 (L v)) u
                      (2 * (fst dL * fst (L u) + snd dL * snd (L u)))).
  { assert (Hp := derivable_pt_lim_plus _ _ u _ _ Hsq_re Hsq_im).
    intros eps Heps. destruct (Hp eps Heps) as [d Hd]. exists d. intros h Hh Hhd.
    unfold c_norm2.
    replace (2 * (fst dL * fst (L u) + snd dL * snd (L u)))
      with ((fst dL * fst (L u) + fst (L u) * fst dL) + (snd dL * snd (L u) + snd (L u) * snd dL)) by ring.
    apply Hd; assumption. }
  assert (Hln_n2 : derivable_pt_lim (fun v => ln (c_norm2 (L v))) u
                     (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u)))))
    by (exact (derivable_pt_lim_comp (fun v => c_norm2 (L v)) ln u
                 (2 * (fst dL * fst (L u) + snd dL * snd (L u))) (/ c_norm2 (L u))
                 Hn2_der (derivable_pt_lim_ln (c_norm2 (L u)) Hn2_pos))).
  assert (Hhalf : derivable_pt_lim (fun v => / 2 * ln (c_norm2 (L v))) u
                    (/ 2 * (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u))))))
    by (apply derivable_pt_lim_scal; exact Hln_n2).
  assert (Hval_eq :
    / 2 * (/ c_norm2 (L u) * (2 * (fst dL * fst (L u) + snd dL * snd (L u)))) =
    fst (c_mul dL (c_inv (L u)))).
  { unfold c_norm2 in Hn2_pos. destruct (L u) as [x y], dL as [dx dy];
      unfold c_mul, c_inv, c_norm2; cbn [fst snd] in *.
    field; lra. }
  rewrite Hval_eq in Hhalf.
  (* Continuity of c_norm2 (L v) at u ensures L (u + h) <> c_zero for small h *)
  assert (Hn2_cont : continuity_pt (fun v => c_norm2 (L v)) u).
  { apply derivable_continuous_pt. exists (2 * (fst dL * fst (L u) + snd dL * snd (L u))). exact Hn2_der. }
  intros eps Heps.
  destruct (Hhalf eps Heps) as [[d1 Hd1] Hh1].
  destruct (Hn2_cont (c_norm2 (L u) / 2) ltac:(lra)) as [d2 [Hd2 Hc2]].
  set (d := Rmin d1 d2).
  assert (Hd : 0 < d) by (unfold d; apply Rmin_glb_lt; assumption).
  exists (mkposreal d Hd). intros h Hh Hhd. simpl in Hhd.
  assert (Hhd1 : Rabs h < d1) by (unfold d in Hhd; pose proof (Rmin_l d1 d2); lra).
  assert (Hhd2 : Rabs h < d2) by (unfold d in Hhd; pose proof (Rmin_r d1 d2); lra).
  assert (Hnz_uh : L (u + h) <> c_zero).
  { intros H0.
    assert (Hdist : Rabs (c_norm2 (L (u + h)) - c_norm2 (L u)) < c_norm2 (L u) / 2).
    { apply Hc2. split; [split; [exact I | lra] | simpl; unfold R_dist; replace (u + h - u) with h by ring; exact Hhd2]. }
    rewrite H0 in Hdist.
    replace (c_norm2 c_zero) with 0 in Hdist by (unfold c_norm2, c_zero; cbn [fst snd]; ring).
    replace (0 - c_norm2 (L u)) with (- c_norm2 (L u)) in Hdist by ring.
    rewrite Rabs_Ropp, Rabs_pos_eq in Hdist by lra. lra. }
  rewrite (ln_c_abs_eq_half_ln_norm2 (L (u + h)) Hnz_uh), (ln_c_abs_eq_half_ln_norm2 (L u) Hnz).
  apply Hh1; assumption.
Qed.

(** Link 4b End-to-End Theorem:
    for ANY Dirichlet series [L(u, t)] (such as [eta_partial] or
    [dirichlet_L_partial (qleg_cyl d)]) whose derived series converges uniformly
    on [[a, b']] ([a < b < b']) and which is non-vanishing on [(a, b]] with
    bounded real log-derivative [Re(L'(u)/L(u)) <= M] ([0 <= M]):
      1. [0 < exp (ln (c_abs (L b)) - M * (b - a)) <= c_abs (L u)] for all [u in (a, b]];
      2. If [L] is continuous at [a], then [L a <> c_zero]! *)
Theorem dirichlet_horiz_deriv_blocks_zero :
  forall (a_coeff : nat -> C) (L L' : R -> C) a b b' t M,
  a < b -> b < b' -> 0 <= M ->
  (forall u, a <= u <= b' -> c_lim (dirichlet_partial a_coeff (u, t)) (L u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b' ->
       Rabs (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - fst (L' u)) < eps /\
       Rabs (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (a_coeff n)) (u, t) N) - snd (L' u)) < eps) ->
  (forall u, a < u <= b -> continuity_pt (fun v => fst (L' v)) u /\ continuity_pt (fun v => snd (L' v)) u) ->
  (forall u, a < u <= b -> L u <> c_zero) ->
  (forall u, a < u <= b -> fst (c_mul (L' u) (c_inv (L u))) <= M) ->
  (forall u, a < u <= b ->
     0 < exp (ln (c_abs (L b)) - M * (b - a)) /\
     exp (ln (c_abs (L b)) - M * (b - a)) <= c_abs (L u)) /\
  (continuity_pt (fun v => fst (L v)) a ->
   continuity_pt (fun v => snd (L v)) a ->
   L a <> c_zero).
Proof.
  intros a_coeff L L' a b b' t M Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd.
  set (rho := fun u => ln (c_abs (L u))).
  set (drho := fun u => fst (c_mul (L' u) (c_inv (L u)))).
  assert (Hrho_der : forall u, a < u <= b -> derivable_pt_lim rho u (drho u)).
  { intros u Hu.
    destruct (dirichlet_uniform_horiz_deriv a_coeff L L' a b' u t ltac:(lra) ltac:(lra) Hcv Hucv
                (proj1 (Hcont' u Hu)) (proj2 (Hcont' u Hu))) as [Hre Him].
    exact (complex_nonzero_polar_rho_deriv L u (L' u) (Hnz u Hu) Hre Him). }
  assert (Hlower : forall u, a < u <= b ->
    0 < exp (rho b - M * (b - a)) /\ exp (rho b - M * (b - a)) <= c_abs (L u)).
  { intros u Hu.
    pose proof (polar_bounded_log_deriv_no_zero rho (fun _ => 0) drho a b M Hab HM Hrho_der Hbd u Hu) as [Hpos Hle].
    split; [exact Hpos |].
    change (cyl_decode (cyl_finite (rho u) 0)) with (c_exp_cyl (rho u) 0) in Hle.
    rewrite c_exp_cyl_abs in Hle.
    unfold rho in Hle.
    assert (Habs_pos : 0 < c_abs (L u))
      by (unfold c_abs; apply sqrt_lt_R0, c_norm2_pos_of_neq_zero, Hnz; exact Hu).
    rewrite exp_ln in Hle by exact Habs_pos.
    exact Hle. }
  split; [exact Hlower |].
  intros Hcre Hcim Ha0.
  set (lb := exp (rho b - M * (b - a))).
  assert (Hlb : 0 < lb) by (unfold lb; apply exp_pos).
  destruct (Hcre (lb / 3) ltac:(lra)) as [d1 [Hd1 Hc1]].
  destruct (Hcim (lb / 3) ltac:(lra)) as [d2 [Hd2 Hc2]].
  set (u := a + Rmin (b - a) (Rmin d1 d2 / 2)).
  assert (Hu : a < u <= b).
  { unfold u.
    pose proof (Rmin_l (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    lra. }
  assert (Hdu1 : Rabs (u - a) < d1).
  { unfold u. replace (a + Rmin (b - a) (Rmin d1 d2 / 2) - a) with (Rmin (b - a) (Rmin d1 d2 / 2)) by ring.
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_l d1 d2).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    rewrite Rabs_pos_eq by lra. lra. }
  assert (Hdu2 : Rabs (u - a) < d2).
  { unfold u. replace (a + Rmin (b - a) (Rmin d1 d2 / 2) - a) with (Rmin (b - a) (Rmin d1 d2 / 2)) by ring.
    pose proof (Rmin_r (b - a) (Rmin d1 d2 / 2)).
    pose proof (Rmin_r d1 d2).
    assert (Hpos : 0 < Rmin (b - a) (Rmin d1 d2 / 2))
      by (apply Rmin_glb_lt; [lra | assert (0 < Rmin d1 d2) by (apply Rmin_glb_lt; lra); lra]).
    rewrite Rabs_pos_eq by lra. lra. }
  assert (Hau : a <> u) by lra.
  assert (H1 : Rabs (fst (L u)) < lb / 3).
  { pose proof (Hc1 u (conj (conj I Hau) Hdu1)) as H.
    simpl in H; unfold R_dist in H; rewrite Ha0 in H; unfold c_zero in H; cbn [fst] in H; rewrite Rminus_0_r in H; exact H. }
  assert (H2 : Rabs (snd (L u)) < lb / 3).
  { pose proof (Hc2 u (conj (conj I Hau) Hdu2)) as H.
    simpl in H; unfold R_dist in H; rewrite Ha0 in H; unfold c_zero in H; cbn [snd] in H; rewrite Rminus_0_r in H; exact H. }
  pose proof (c_abs_le_re_im (L u)) as Htri.
  pose proof (proj2 (Hlower u Hu)) as Hge.
  unfold lb in *; lra.
Qed.

