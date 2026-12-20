(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a1_DirichletLogDerivCore.v — Complex Exponential & Power-Difference
    Box Bounds, Dirichlet L Logarithmic Derivative Identity on Re(s) > 1,
    and Principal Euler Factor E_q(s) via Kuttaka Coprimality.

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09a_PrimeSieveLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85e_EulerSieve P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87v_QuadraticL1NonZero P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity.
Import ListNotations.

Open Scope R_scope.
From SBP Require Export P87ap3a0_ExpBoxBounds.

(** ========================================================================= *)
(** 1. DIRICHLET L DERIVATIVE & VON MANGOLDT LOG-DERIVATIVE IDENTITY (Re > 1) *)
(** ========================================================================= *)

Definition dirichlet_L_deriv_partial (chi : nat -> cyl_val) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => c_scale (- ln (INR n)) (cyl_decode (chi n))) s N.

Definition dirichlet_vm_partial (chi : nat -> cyl_val) (s : C) (N : nat) : C :=
  dirichlet_partial (fun n => c_scale (von_mangoldt n) (cyl_decode (chi n))) s N.

Lemma Csum1_scale_c : forall c (f : nat -> C) N,
  Csum1 (fun n => c_mul c (f n)) N = c_mul c (Csum1 f N).
Proof.
  intros c f; induction N as [| k IH]; cbn [Csum1].
  - destruct c; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite IH. destruct c, (Csum1 f k), (f (S k)); unfold c_add, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma dirichlet_chi_mul_conv_diff : forall M chi s N,
  is_dirichlet_cyl M chi ->
  c_add (c_mul (dirichlet_L_partial chi s N) (dirichlet_vm_partial chi s N))
        (dirichlet_L_deriv_partial chi s N) =
  Csum1 (fun a => Csum1 (fun b =>
    if Nat.leb (a * b) N then c_zero
    else c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)) N) N.
Proof.
  intros M chi s N Hchi.
  unfold dirichlet_L_partial, dirichlet_vm_partial, dirichlet_L_deriv_partial.
  rewrite !Csum1_eq_dirichlet, Csum1_mul_r.
  assert (Hmul_chi : forall a b,
    c_mul (cyl_decode (chi a)) (cyl_decode (chi b)) = cyl_decode (chi (a * b)%nat)).
  { intros a b. rewrite <- cyl_mul_decode. symmetry.
    apply (proj1 (cyl_equiv_iff_decode_eq _ _)). apply (dchi_mul M chi Hchi a b). }
  assert (Hprod :
    Csum1 (fun a => c_mul (c_mul (cyl_decode (chi a)) (nat_cpow_neg a s))
                          (Csum1 (fun b => c_mul (c_scale (von_mangoldt b) (cyl_decode (chi b)))
                                                 (nat_cpow_neg b s)) N)) N =
    Csum1 (fun a => Csum1 (fun b =>
      c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)) N) N).
  { apply Csum1_ext; intros a Ha; rewrite Csum1_mul_l; apply Csum1_ext; intros b Hb.
    rewrite (nat_cpow_neg_mul a b s ltac:(lia) ltac:(lia)), <- (Hmul_chi a b).
    destruct (cyl_decode (chi a)), (cyl_decode (chi b)), (nat_cpow_neg a s), (nat_cpow_neg b s);
      unfold c_mul, c_scale; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hprod.
  assert (Hsplit :
    Csum1 (fun a => Csum1 (fun b =>
      c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)) N) N =
    c_add (Csum1 (fun a => Csum1 (fun b =>
             if Nat.leb (a * b) N
             then c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)
             else c_zero) N) N)
          (Csum1 (fun a => Csum1 (fun b =>
             if Nat.leb (a * b) N then c_zero
             else c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)) N) N)).
  { rewrite <- Csum1_add; apply Csum1_ext; intros a Ha; rewrite <- Csum1_add; apply Csum1_ext; intros b Hb.
    destruct (Nat.leb (a * b) N); unfold c_add, c_zero; apply injective_projections; cbn [fst snd]; ring. }
  rewrite Hsplit.
  assert (Hcomp : forall (g : nat -> R),
    Rsum1 (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * g (a * b)%nat else 0) N) N =
    Rsum1 (fun n => ln (INR n) * g n) N).
  { intro g.
    assert (Hrhs : Rsum1 (fun n => ln (INR n) * g n) N =
                   Rsum1 (fun n => Rsum1 (fun b => if Nat.eqb (n mod b) 0 then von_mangoldt b * g n else 0) N) N).
    { apply Rsum1_ext; intros n Hn.
      rewrite Rsum_l_div_vm_eq_Rsum1 by lia.
      rewrite Rmult_comm, <- Rsum1_scale, (Rsum1_zero_if_gt _ n N ltac:(lia)).
      - apply Rsum1_ext; intros b Hb; destruct (Nat.eqb (n mod b) 0); ring.
      - intros b Hb; rewrite (proj2 (Nat.eqb_neq _ _)); [ring | rewrite Nat.mod_small by lia; lia]. }
    rewrite Hrhs.
    rewrite (Rsum1_swap (fun n b => if Nat.eqb (n mod b) 0 then von_mangoldt b * g n else 0) N N).
    rewrite (Rsum1_swap (fun a b => if Nat.leb (a * b) N then von_mangoldt b * g (a * b)%nat else 0) N N).
    apply Rsum1_ext; intros b Hb.
    assert (Hcol : forall K, (K <= N)%nat ->
      Rsum1 (fun n => if Nat.eqb (n mod b) 0 then von_mangoldt b * g n else 0) K =
      Rsum1 (fun a => if Nat.leb (a * b) K then von_mangoldt b * g (a * b)%nat else 0) N).
    { intros K HK; induction K as [| K' IH]; cbn [Rsum1].
      - symmetry; rewrite (Rsum1_ext _ (fun _ => 0)); [rewrite Rsum1_const; ring |].
        intros a Ha; rewrite (proj2 (Nat.leb_gt _ _)) by nia; reflexivity.
      - rewrite IH by lia; destruct (Nat.eqb_spec (S K' mod b) 0) as [Hdiv | Hndiv].
        + assert (Hex : exists a0, (1 <= a0 <= N)%nat /\ (a0 * b = S K')%nat)
            by (exists (S K' / b)%nat; pose proof (Nat.div_mod (S K') b ltac:(lia)); split; nia).
          destruct Hex as [a0 [Ha0 Ha0b]].
          assert (Hstep : Rsum1 (fun a => if Nat.leb (a * b) (S K') then von_mangoldt b * g (a * b)%nat else 0) N =
                          Rsum1 (fun a => if Nat.leb (a * b) K' then von_mangoldt b * g (a * b)%nat else 0) N +
                          von_mangoldt b * g (a0 * b)%nat).
          { assert (Hadd' : Rsum1 (fun a => (if Nat.leb (a * b) K' then von_mangoldt b * g (a * b)%nat else 0) +
                                            (if Nat.eqb a a0 then von_mangoldt b * g (a * b)%nat else 0)) N =
                            Rsum1 (fun a => if Nat.leb (a * b) (S K') then von_mangoldt b * g (a * b)%nat else 0) N).
            { apply Rsum1_ext; intros a Ha; destruct (Nat.eqb_spec a a0) as [-> | Hne].
              - rewrite (proj2 (Nat.leb_gt _ _)) by lia; rewrite (proj2 (Nat.leb_le _ _)) by lia; ring.
              - destruct (Nat.leb_spec (a * b) K');
                  [rewrite (proj2 (Nat.leb_le _ _)) by lia; ring | rewrite (proj2 (Nat.leb_gt _ _)) by nia; ring]. }
            rewrite <- Hadd', Rsum1_add; f_equal.
            assert (Hsing : forall m, (a0 <= m)%nat ->
              Rsum1 (fun a => if Nat.eqb a a0 then von_mangoldt b * g (a * b)%nat else 0) m =
              von_mangoldt b * g (a0 * b)%nat).
            { intros m Hm; induction m as [| m' IHm]; [lia |]; cbn [Rsum1].
              destruct (Nat.eqb_spec (S m') a0) as [<- | Hne].
              - rewrite (Rsum1_ext _ (fun _ => 0)) by (intros j Hj; rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity).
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
  assert (Hcancel :
    c_add (Csum1 (fun a => Csum1 (fun b =>
             if Nat.leb (a * b) N
             then c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)
             else c_zero) N) N)
          (Csum1 (fun n => c_mul (c_scale (- ln (INR n)) (cyl_decode (chi n))) (nat_cpow_neg n s)) N) = c_zero).
  { apply injective_projections; unfold c_add, c_zero; cbn [fst snd].
    - rewrite !Csum1_fst.
      rewrite (Rsum1_ext (fun a => fst (Csum1 _ N))
                         (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * fst (c_mul (cyl_decode (chi (a * b)%nat)) (nat_cpow_neg (a * b) s)) else 0) N)).
      + rewrite (Hcomp (fun n => fst (c_mul (cyl_decode (chi n)) (nat_cpow_neg n s)))).
        rewrite (Rsum1_ext (fun n => fst (c_mul (c_scale (- ln (INR n)) (cyl_decode (chi n))) (nat_cpow_neg n s)))
                           (fun n => (- 1) * (ln (INR n) * fst (c_mul (cyl_decode (chi n)) (nat_cpow_neg n s)))))
          by (intros n _; destruct (cyl_decode (chi n)), (nat_cpow_neg n s); unfold c_scale, c_mul; cbn [fst snd]; ring).
        rewrite Rsum1_scale; ring.
      + intros a _; rewrite Csum1_fst; apply Rsum1_ext; intros b _.
        destruct (Nat.leb (a * b) N); [destruct (cyl_decode (chi (a * b)%nat)), (nat_cpow_neg (a * b) s); unfold c_scale, c_mul; cbn [fst snd]; ring | reflexivity].
    - rewrite !Csum1_snd.
      rewrite (Rsum1_ext (fun a => snd (Csum1 _ N))
                         (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then von_mangoldt b * snd (c_mul (cyl_decode (chi (a * b)%nat)) (nat_cpow_neg (a * b) s)) else 0) N)).
      + rewrite (Hcomp (fun n => snd (c_mul (cyl_decode (chi n)) (nat_cpow_neg n s)))).
        rewrite (Rsum1_ext (fun n => snd (c_mul (c_scale (- ln (INR n)) (cyl_decode (chi n))) (nat_cpow_neg n s)))
                           (fun n => (- 1) * (ln (INR n) * snd (c_mul (cyl_decode (chi n)) (nat_cpow_neg n s)))))
          by (intros n _; destruct (cyl_decode (chi n)), (nat_cpow_neg n s); unfold c_scale, c_mul; cbn [fst snd]; ring).
        rewrite Rsum1_scale; ring.
      + intros a _; rewrite Csum1_snd; apply Rsum1_ext; intros b _.
        destruct (Nat.leb (a * b) N); [destruct (cyl_decode (chi (a * b)%nat)), (nat_cpow_neg (a * b) s); unfold c_scale, c_mul; cbn [fst snd]; ring | reflexivity]. }
  destruct (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s) else c_zero) N) N) as [x1 y1],
           (Csum1 (fun a => Csum1 (fun b => if Nat.leb (a * b) N then c_zero else c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) s)) N) N) as [x2 y2],
           (Csum1 (fun n => c_mul (c_scale (- ln (INR n)) (cyl_decode (chi n))) (nat_cpow_neg n s)) N) as [x3 y3].
  unfold c_add, c_zero in *; cbn [fst snd] in *.
  inversion Hcancel; f_equal; lra.
Qed.

Theorem dirichlet_L_mul_vm_eq_neg_deriv : forall M chi s L V D,
  is_dirichlet_cyl M chi ->
  1 < fst s ->
  c_lim (dirichlet_L_partial chi s) L ->
  c_lim (dirichlet_vm_partial chi s) V ->
  c_lim (dirichlet_L_deriv_partial chi s) D ->
  c_mul L V = c_sub c_zero D.
Proof.
  intros M chi [sg t] L V D Hchi Hsg HL HV HD; cbn [fst] in Hsg.
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Zr HZr].
  destruct (von_mangoldt_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg)) as [Vr HVr].
  assert (HZ_cv : Un_cv (Rsum1 (fun a => exp (- sg * ln (INR a)))) (fst Zr)).
  { destruct HZr as [Hre _]; intros e He; destruct (Hre e He) as [N HN]; exists N; intros n Hn.
    pose proof (HN n Hn) as H1.
    assert (Heq : fst (zeta_partial (sg, 0) n) = Rsum1 (fun a => exp (- sg * ln (INR a))) n).
    { rewrite Csum1_eq_zeta, Csum1_fst; apply Rsum1_ext; intros a Ha.
      unfold nat_cpow_neg, c_mul, c_one; rewrite c_exp_cyl_eval; cbn [fst snd]; replace (- 0 * ln (INR a)) with 0 by ring; rewrite cos_0; ring. }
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
  assert (Hconv_bd : forall K, (1 <= K)%nat ->
    c_abs (c_add (c_mul (dirichlet_L_partial chi (sg, t) (K * K))
                        (dirichlet_vm_partial chi (sg, t) (K * K)))
                 (dirichlet_L_deriv_partial chi (sg, t) (K * K))) <=
    (Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K) - Rsum1 (fun a => exp (- sg * ln (INR a))) K) *
    Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K) +
    Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K) *
    (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K) -
     Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K)).
  { intros K HK. set (N := (K * K)%nat).
    rewrite (dirichlet_chi_mul_conv_diff M chi (sg, t) N Hchi).
    assert (Htri1 : c_abs (Csum1 (fun a => Csum1 (fun b =>
      if Nat.leb (a * b) N then c_zero
      else c_mul (c_scale (von_mangoldt b) (cyl_decode (chi (a * b)%nat))) (nat_cpow_neg (a * b) (sg, t))) N) N) <=
      Rsum1 (fun a => Rsum1 (fun b => if Nat.leb (a * b) N then 0 else
        exp (- sg * ln (INR a)) * (von_mangoldt b * exp (- sg * ln (INR b)))) N) N).
    { eapply Rle_trans; [apply Csum1_abs_le |]. apply Rsum1_le; intros a Ha.
      eapply Rle_trans; [apply Csum1_abs_le |]. apply Rsum1_le; intros b Hb.
      destruct (Nat.leb (a * b) N); [rewrite c_abs_zero; lra |].
      rewrite c_abs_mul, c_abs_scale, nat_cpow_neg_abs; cbn [fst].
      rewrite Rabs_pos_eq by apply von_mangoldt_nonneg.
      pose proof (cyl_unit_or_zero_abs_le_1 _ (dchi_unit M chi Hchi (a * b)%nat)) as Hcu.
      assert (Hexp_ab : exp (- sg * ln (INR (a * b))) = exp (- sg * ln (INR a)) * exp (- sg * ln (INR b))).
      { rewrite mult_INR, ln_mult by (apply lt_0_INR; lia).
        replace (- sg * (ln (INR a) + ln (INR b))) with (- sg * ln (INR a) + - sg * ln (INR b)) by ring.
        apply exp_plus. }
      rewrite Hexp_ab.
      pose proof (von_mangoldt_nonneg b); pose proof (c_abs_nonneg' (cyl_decode (chi (a * b)%nat))).
      assert (H1 : von_mangoldt b * c_abs (cyl_decode (chi (a * b)%nat)) <= von_mangoldt b) by nra.
      replace (von_mangoldt b * c_abs (cyl_decode (chi (a * b)%nat)) *
               (exp (- sg * ln (INR a)) * exp (- sg * ln (INR b))))
        with ((von_mangoldt b * c_abs (cyl_decode (chi (a * b)%nat))) *
              (exp (- sg * ln (INR a)) * exp (- sg * ln (INR b)))) by ring.
      replace (exp (- sg * ln (INR a)) * (von_mangoldt b * exp (- sg * ln (INR b))))
        with (von_mangoldt b * (exp (- sg * ln (INR a)) * exp (- sg * ln (INR b)))) by ring.
      apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; apply exp_pos | exact H1]. }
    eapply Rle_trans; [exact Htri1 |].
    assert (Hle : (K <= N)%nat) by (unfold N; nia).
    rewrite (Rsum1_split _ K N Hle).
    assert (Hpart1 : Rsum1 (fun a => Rsum1 (fun b =>
                       if Nat.leb (a * b) N then 0
                       else exp (- sg * ln (INR a)) * (von_mangoldt b * exp (- sg * ln (INR b)))) N) K <=
                     Rsum1 (fun a => exp (- sg * ln (INR a))) N *
                     (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) N -
                      Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K)).
    { assert (Hinner : Rsum1 (fun a => Rsum1 (fun b =>
                         if Nat.leb (a * b) N then 0
                         else exp (- sg * ln (INR a)) * (von_mangoldt b * exp (- sg * ln (INR b)))) N) K <=
                       Rsum1 (fun a => exp (- sg * ln (INR a)) *
                         (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) N -
                          Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K)) K).
      { apply Rsum1_le; intros a Ha.
        rewrite (Rsum1_split _ K N Hle).
        assert (Hz : Rsum1 (fun b => if Nat.leb (a * b) N then 0
                       else exp (- sg * ln (INR a)) * (von_mangoldt b * exp (- sg * ln (INR b)))) K = 0).
        { rewrite (Rsum1_ext _ (fun _ => 0)); [rewrite Rsum1_const; ring |].
          intros b Hb; rewrite (proj2 (Nat.leb_le _ _)) by (unfold N; nia); reflexivity. }
        rewrite Hz, Rplus_0_l, (Rsum1_split (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K N Hle).
        ring_simplify (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K +
                       Rsum1 (fun b => von_mangoldt (K + b) * exp (- sg * ln (INR (K + b)))) (N - K) -
                       Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K).
        rewrite <- Rsum1_scale; apply Rsum1_le; intros j Hj.
        destruct (Nat.leb (a * (K + j)) N); [| lra].
        apply Rmult_le_pos; [left; apply exp_pos | apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]]. }
      eapply Rle_trans; [exact Hinner |].
      rewrite (Rsum1_ext _ (fun a => (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) N -
                                      Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K) *
                                     exp (- sg * ln (INR a)))) by (intros; ring).
      rewrite Rsum1_scale, Rmult_comm.
      apply Rmult_le_compat_r.
      - rewrite (Rsum1_split _ K N Hle).
        assert (0 <= Rsum1 (fun j => von_mangoldt (K + j) * exp (- sg * ln (INR (K + j)))) (N - K))
          by (rewrite <- (Rmult_0_r (INR (N - K))), <- Rsum1_const; apply Rsum1_le; intros;
              apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]); lra.
      - rewrite (Rsum1_split _ K N Hle).
        assert (0 <= Rsum1 (fun j => exp (- sg * ln (INR (K + j)))) (N - K))
          by (rewrite <- (Rmult_0_r (INR (N - K))), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos); lra. }
    assert (Hpart2 : Rsum1 (fun j => Rsum1 (fun b =>
                       if Nat.leb ((K + j) * b) N then 0
                       else exp (- sg * ln (INR (K + j))) * (von_mangoldt b * exp (- sg * ln (INR b)))) N) (N - K) <=
                     (Rsum1 (fun a => exp (- sg * ln (INR a))) N - Rsum1 (fun a => exp (- sg * ln (INR a))) K) *
                     Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) N).
    { rewrite (Rsum1_split (fun a => exp (- sg * ln (INR a))) K N Hle).
      ring_simplify (Rsum1 (fun a => exp (- sg * ln (INR a))) K +
                     Rsum1 (fun j => exp (- sg * ln (INR (K + j)))) (N - K) -
                     Rsum1 (fun a => exp (- sg * ln (INR a))) K).
      rewrite Rmult_comm, <- Rsum1_scale; apply Rsum1_le; intros j Hj.
      rewrite Rmult_comm with (r2 := exp (- sg * ln (INR (K + j)))), <- Rsum1_scale; apply Rsum1_le; intros b Hb.
      destruct (Nat.leb ((K + j) * b) N); [| lra].
      apply Rmult_le_pos; [left; apply exp_pos | apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]]. }
    lra. }
  assert (Hsum_zero : c_abs (c_add (c_mul L V) D) = 0).
  { destruct (Req_dec (c_abs (c_add (c_mul L V) D)) 0) as [H0 | Hnz]; [exact H0 | exfalso].
    assert (Hpos : 0 < c_abs (c_add (c_mul L V) D)) by (pose proof (c_abs_nonneg (c_add (c_mul L V) D)); lra).
    set (eps := c_abs (c_add (c_mul L V) D) / 4).
    assert (Heps : 0 < eps) by (unfold eps; lra).
    pose proof (c_lim_mul_pair _ _ L V HL HV) as HLV.
    assert (HM1 : exists K1, forall K, (K1 <= K)%nat ->
      c_abs (c_sub (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K))) (c_mul L V)) < eps).
    { destruct HLV as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros K HK.
      assert (Hsq : (Nat.max N1 N2 <= K * K)%nat) by nia.
      pose proof (HN1 (K * K)%nat ltac:(lia)) as H1; pose proof (HN2 (K * K)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    assert (HM2 : exists K2, forall K, (K2 <= K)%nat ->
      c_abs (c_sub (dirichlet_L_deriv_partial chi (sg, t) (K * K)) D) < eps).
    { destruct HD as [Hre Him].
      destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1]; destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
      exists (Nat.max N1 (Nat.max N2 1)); intros K HK.
      assert (Hsq : (Nat.max N1 N2 <= K * K)%nat) by nia.
      pose proof (HN1 (K * K)%nat ltac:(lia)) as H1; pose proof (HN2 (K * K)%nat ltac:(lia)) as H2; unfold R_dist in *.
      eapply Rle_lt_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra]. }
    set (B := fst Zr + fst Vr + 1).
    assert (HB : 0 < B) by (unfold B; lra).
    destruct (HZ_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [K3 HK3].
    destruct (HV_tail (eps / (2 * B)) ltac:(apply Rdiv_lt_0_compat; lra)) as [K4 HK4].
    destruct HM1 as [K1 HK1]; destruct HM2 as [K2 HK2].
    set (K := Nat.max (Nat.max K1 K2) (Nat.max K3 (Nat.max K4 1))).
    pose proof (HK1 K ltac:(unfold K; lia)) as Hc1.
    pose proof (HK2 K ltac:(unfold K; lia)) as Hc2.
    pose proof (HK3 K ltac:(unfold K; lia)) as Ht1.
    pose proof (HK4 K ltac:(unfold K; lia)) as Ht2.
    pose proof (Hconv_bd K ltac:(unfold K; lia)) as Hconv.
    assert (Hconv_eps : c_abs (c_add (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K)))
                                     (dirichlet_L_deriv_partial chi (sg, t) (K * K))) <= eps).
    { eapply Rle_trans; [exact Hconv |].
      pose proof (HZ_le (K * K)%nat); pose proof (HV_le (K * K)%nat).
      assert (Hnn1 : 0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) K).
      { rewrite (Rsum1_split _ K (K * K)%nat ltac:(unfold K; nia)).
        assert (0 <= Rsum1 (fun j => exp (- sg * ln (INR (K + j)))) (K * K - K)%nat)
          by (rewrite <- (Rmult_0_r (INR (K * K - K)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos); lra. }
      assert (Hnn2 : 0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K)%nat -
                          Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K).
      { rewrite (Rsum1_split _ K (K * K)%nat ltac:(unfold K; nia)).
        assert (0 <= Rsum1 (fun j => von_mangoldt (K + j) * exp (- sg * ln (INR (K + j)))) (K * K - K)%nat)
          by (rewrite <- (Rmult_0_r (INR (K * K - K)%nat)), <- Rsum1_const; apply Rsum1_le; intros;
              apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]); lra. }
      assert (Hp1 : (Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K)%nat - Rsum1 (fun a => exp (- sg * ln (INR a))) K) *
                    Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K)%nat <= eps / (2 * B) * B)
        by (assert (0 <= Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K)%nat)
              by (rewrite <- (Rmult_0_r (INR (K * K)%nat)), <- Rsum1_const; apply Rsum1_le; intros;
                  apply Rmult_le_pos; [apply von_mangoldt_nonneg | left; apply exp_pos]); unfold B in *; nra).
      assert (Hp2 : Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K)%nat *
                    (Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) (K * K)%nat -
                     Rsum1 (fun b => von_mangoldt b * exp (- sg * ln (INR b))) K) <= B * (eps / (2 * B)))
        by (assert (0 <= Rsum1 (fun a => exp (- sg * ln (INR a))) (K * K)%nat)
              by (rewrite <- (Rmult_0_r (INR (K * K)%nat)), <- Rsum1_const; apply Rsum1_le; intros; left; apply exp_pos);
            unfold B in *; nra).
      replace (eps / (2 * B) * B) with (eps / 2) in Hp1 by (field; lra).
      replace (B * (eps / (2 * B))) with (eps / 2) in Hp2 by (field; lra). lra. }
    assert (Htri : c_abs (c_add (c_mul L V) D) <=
                   c_abs (c_sub (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K))) (c_mul L V)) +
                   c_abs (c_add (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K)))
                                (dirichlet_L_deriv_partial chi (sg, t) (K * K))) +
                   c_abs (c_sub (dirichlet_L_deriv_partial chi (sg, t) (K * K)) D)).
    { replace (c_add (c_mul L V) D)
        with (c_sub (c_add (c_add (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K)))
                                  (dirichlet_L_deriv_partial chi (sg, t) (K * K)))
                           (c_sub (c_mul L V) (c_mul (dirichlet_L_partial chi (sg, t) (K * K)) (dirichlet_vm_partial chi (sg, t) (K * K)))))
                    (c_sub (dirichlet_L_deriv_partial chi (sg, t) (K * K)) D))
        by (unfold c_sub, c_add; cbn [fst snd]; apply injective_projections; cbn [fst snd]; ring).
      eapply Rle_trans; [apply c_abs_sub_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r, c_abs_triang |].
      rewrite (c_abs_sub_sym (c_mul L V)); lra. }
    unfold eps in *; lra. }
  pose proof (proj2 (proj2 (c_is_zero_iff_norm (c_add (c_mul L V) D))) Hsum_zero) as Hz.
  destruct (c_mul L V) as [p1 p2], D as [d1 d2].
  unfold c_is_zero, c_add, c_sub, c_zero in *; cbn [fst snd] in *.
  injection Hz as H1 H2. apply injective_projections; cbn [fst snd]; lra.
Qed.

(** ========================================================================= *)
(** 2. FINITE EULER FACTOR E_q(s) VIA KUTTAKA COPRIMALITY & HOLOMORPHICITY    *)
(** ========================================================================= *)

Definition prime_divisors_of (q_n : nat) : list nat :=
  filter (fun p => Nat.eqb (q_n mod p) 0%nat) (primes_up_to q_n).

Definition euler_zero_factor (p : nat) (s : C) : C :=
  c_sub c_one (nat_cpow_neg p s).

Definition euler_zero_factor' (p : nat) (s : C) : C :=
  c_scale (ln (INR p)) (nat_cpow_neg p s).

Definition E_q (q_n : nat) (s : C) : C :=
  c_hol_prod (map (fun p => (euler_zero_factor p, euler_zero_factor' p))
                  (prime_divisors_of q_n)) s.

Definition E_q' (q_n : nat) (s : C) : C :=
  c_hol_prod_deriv (map (fun p => (euler_zero_factor p, euler_zero_factor' p))
                        (prime_divisors_of q_n)) s.

Theorem E_q_hol_re_pos : forall q_n : nat,
  is_hol_halfplane 0 (E_q q_n) (E_q' q_n).
Proof.
  intro q_n. unfold E_q, E_q'. apply hol_halfplane_list_prod.
  intros [F F'] Hp. apply in_map_iff in Hp. destruct Hp as [p [Heq Hin]].
  inversion Heq; subst; cbn [fst snd].
  unfold prime_divisors_of in Hin; apply filter_In in Hin; destruct Hin as [Hp_in _].
  apply In_primes_up_to in Hp_in; destruct Hp_in as [Hp_prime _].
  apply is_prime_natb_iff_Zprime in Hp_prime; pose proof (Z.prime_ge_2 _ Hp_prime) as Hp2.
  assert (Hext1 : forall s, euler_zero_factor p s = c_sub c_one (nat_cpow_neg p s)) by reflexivity.
  assert (Hext2 : forall s, euler_zero_factor' p s = c_sub c_zero (c_scale (- ln (INR p)) (nat_cpow_neg p s))).
  { intro s. unfold euler_zero_factor'. destruct (nat_cpow_neg p s); unfold c_sub, c_zero, c_scale; cbn [fst snd]; f_equal; ring. }
  pose proof (hol_halfplane_sub 0 (fun _ => c_one) (fun _ => c_zero)
                (fun s => nat_cpow_neg p s) (fun s => c_scale (- ln (INR p)) (nat_cpow_neg p s))
                (hol_halfplane_const 0 c_one) (hol_halfplane_nat_cpow_neg 0 p ltac:(lia))) as Hsub.
  intros a b c d Ha Hab Hcd.
  destruct (Hsub a b c d Ha Hab Hcd) as [K [HK [H1 H2]]].
  exists K; split; [exact HK | split].
  - intros z Hz. rewrite Hext1, Hext2. exact (H1 z Hz).
  - intros z h Hz Hzh. rewrite !Hext1, !Hext2. exact (H2 z h Hz Hzh).
Qed.

Theorem kuttaka_coprime_iff_no_prime_div : forall q_n n : nat,
  (1 <= q_n)%nat ->
  (kuttaka_gcd_z (Z.of_nat n) (Z.of_nat q_n) = 1%Z <->
   forall p, In p (prime_divisors_of q_n) -> ~ Nat.divide p n).
Proof.
  intros q_n n Hq. rewrite kuttaka_gcd_z_eq, gcd_Z_of_nat. split.
  - intros Hg p Hp Hdiv.
    unfold prime_divisors_of in Hp; apply filter_In in Hp; destruct Hp as [Hp_in Hmod].
    apply In_primes_up_to in Hp_in; destruct Hp_in as [Hp_pr _].
    apply is_prime_natb_iff_Zprime in Hp_pr; pose proof (Z.prime_ge_2 _ Hp_pr) as Hp2.
    assert (Hp_pos : p <> 0%nat) by lia.
    apply Nat.eqb_eq in Hmod; apply (Nat.Lcm0.mod_divide q_n p) in Hmod.
    assert (Hd_gcd : Nat.divide p (Nat.gcd n q_n)) by (apply Nat.gcd_greatest; assumption).
    assert (Hg1 : Nat.gcd n q_n = 1%nat) by lia.
    rewrite Hg1 in Hd_gcd. apply Nat.divide_1_r in Hd_gcd. lia.
  - intros Hndiv.
    set (g := Nat.gcd n q_n).
    assert (Hg_pos : (1 <= g)%nat).
    { destruct (Nat.eq_dec g 0) as [Hg0 |]; [| lia].
      exfalso. pose proof (Nat.gcd_divide_r n q_n) as Hdiv.
      change (Nat.gcd n q_n) with g in Hdiv; rewrite Hg0 in Hdiv.
      destruct Hdiv as [k Hk]. lia. }
    destruct (Nat.eq_dec g 1) as [-> | Hg_ne]; [reflexivity | exfalso].
    destruct (exists_prime_divisor g ltac:(lia)) as [p [Hp_pr [Hp_le Hp_mod]]].
    pose proof Hp_pr as Hp_Z. apply is_prime_natb_iff_Zprime in Hp_Z; pose proof (Z.prime_ge_2 _ Hp_Z) as Hp2.
    assert (Hp_div_g : Nat.divide p g) by (apply Nat.Lcm0.mod_divide; exact Hp_mod).
    assert (Hp_div_q : Nat.divide p q_n) by (eapply Nat.divide_trans; [exact Hp_div_g | apply Nat.gcd_divide_r]).
    assert (Hp_div_n : Nat.divide p n) by (eapply Nat.divide_trans; [exact Hp_div_g | apply Nat.gcd_divide_l]).
    assert (Hp_le_q : (p <= q_n)%nat).
    { destruct Hp_div_q as [k Hk]. destruct k; [lia | nia]. }
    assert (Hp_in : In p (prime_divisors_of q_n)).
    { unfold prime_divisors_of; apply filter_In; split.
      - apply In_primes_up_to; split; assumption.
      - apply Nat.eqb_eq, Nat.Lcm0.mod_divide; exact Hp_div_q. }
    exact (Hndiv p Hp_in Hp_div_n).
Qed.

Lemma PrimeDescList_filter : forall f ps,
  PrimeDescList ps -> PrimeDescList (filter f ps).
Proof.
  intros f ps Hps. induction Hps as [| p tl Hp Hlt _ IH]; simpl; [constructor |].
  destruct (f p); [| exact IH].
  constructor; [exact Hp | intros q Hq; apply Hlt; apply filter_In in Hq; exact (proj1 Hq) | exact IH].
Qed.

Theorem dirichlet_L_principal_eq_euler_zeta : forall q s L0 Zval,
  (1 < q)%Z ->
  1 < fst s ->
  c_lim (dirichlet_L_partial (phase_char_cyl q (fun _ : Z => 0)) s) L0 ->
  c_lim (zeta_partial s) Zval ->
  L0 = c_mul (E_q (Z.to_nat q) s) Zval.
Proof.
  intros q s L0 Zval Hq Hsg HL0 HZ.
  set (ps := prime_divisors_of (Z.to_nat q)).
  assert (Hps : PrimeDescList ps) by (unfold ps, prime_divisors_of; apply PrimeDescList_filter, primes_up_to_PrimeDescList).
  assert (HE_eq : E_q (Z.to_nat q) s = euler_denom_prod ps s).
  { unfold E_q. change (prime_divisors_of (Z.to_nat q)) with ps.
    clear - ps. induction ps as [| p tl IH]; simpl; [reflexivity |].
    rewrite IH; reflexivity. }
  assert (Hpart_eq : forall N, dirichlet_L_partial (phase_char_cyl q (fun _ : Z => 0)) s N = sieve_partial ps s N).
  { intro N. unfold dirichlet_L_partial, dirichlet_partial, sieve_partial, c_sum_from1.
    induction N as [| k IH]; cbn [c_sum]; [reflexivity |].
    rewrite IH; f_equal.
    rewrite phase_char_cyl_decode.
    unfold phase_char_re, phase_char_im.
    assert (Hq_nat : (1 <= Z.to_nat q)%nat) by lia.
    assert (Hiff : (Z.gcd (Z.of_nat (S k)) q = 1%Z <-> not_div_by_list ps (S k) = true)).
    { replace q with (Z.of_nat (Z.to_nat q)) at 1 by lia.
      rewrite <- kuttaka_gcd_z_eq, (kuttaka_coprime_iff_no_prime_div (Z.to_nat q) (S k) Hq_nat).
      fold ps. rewrite not_div_by_list_true_iff.
      split; intros Hall p Hp.
      - intro Hm. apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hm.
      - intro Hdiv. apply (Hall p Hp), Nat.Lcm0.mod_divide; exact Hdiv. }
    destruct (Z.eqb_spec (Z.gcd (Z.of_nat (S k)) q) 1%Z) as [Hg1 | Hg_ne].
    - assert (Hnd : not_div_by_list ps (S k) = true) by (apply (proj1 Hiff); exact Hg1).
      rewrite Hnd; cbn beta; rewrite ccx_unit_re, ccx_unit_im, cos_0, sin_0.
      destruct (nat_cpow_neg (S k) s) as [r i]; unfold c_mul; cbn [fst snd]; f_equal; ring.
    - destruct (not_div_by_list ps (S k)) eqn:Hnd.
      + exfalso; apply Hg_ne, (proj2 Hiff); reflexivity.
      + destruct (nat_cpow_neg (S k) s) as [r i]; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring. }
  assert (Hsieve_lim : c_lim (sieve_partial ps s) L0).
  { destruct HL0 as [Hr Hi]; split; intros eps Heps;
      [destruct (Hr eps Heps) as [N HN] | destruct (Hi eps Heps) as [N HN]];
      exists N; intros n Hn; rewrite <- Hpart_eq; apply (HN n Hn). }
  rewrite HE_eq. exact (sieve_limit_eq_denom_mul_zeta ps s Zval L0 Hps Hsg HZ Hsieve_lim).
Qed.

