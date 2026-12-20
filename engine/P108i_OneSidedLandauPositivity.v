(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108i_OneSidedLandauPositivity.v — One-Sided Landau Positivity &
 *   Generalized Half-Plane Log-Derivative Closure
 *
 *  Ports the purely analytic one-sided Landau positivity mechanism
 *  (matching [grh-lean/Lib/Analytic/Landau.lean] & Landau 1905) and
 *  generalizes [P87ap_LandauRightHalfZeroFree] to ANY holomorphic continuation
 *  of [-P_q'/P_q] on a right half-plane [beta < Re(s)] (with [1/2 <= beta < 1]):
 *    1. [landau_nonneg_dirichlet_abscissa_shift]:
 *         Finite Taylor majorization + [exp_series_cv] proves convergence and
 *         uniform modulus bounds on [sg <= sg'] for non-negative Dirichlet series.
 *    2. [landau_negative_residue_impossible]:
 *         Real-pole negative-residue obstruction on non-negative Dirichlet transforms.
 *    3. [landau_one_sided_prime_tail_halfplane]:
 *         Applies Landau's abscissa-shift theorem to the ONE-SIDED prime-remainder
 *         tail [prime_remainder_tail] (no [Rabs] required!).
 *    4. [hol_logderiv_V_closes_beta_zero_free] & [hol_logderiv_V_closes_grh_and_rh]:
 *         Any holomorphic pair [(V, V')] on [beta < Re(s)] agreeing with
 *         [P87ap]'s prime-progression Dirichlet series on [Re(s) > 2] excludes
 *         zeros of [L(s, chi)] and [eta(s)] on [beta < Re(s)], closing GRH + RH
 *         when [beta = 1/2].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N13c_RamanujanExpPadeLine N15_VonMangoldtLine
                        N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85f1_ComplexSeriesCore P85f2_ComplexEulerSieve
                        P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87w_EulerLogDeriv
                        P87ab2_RealPoleCFBridge
                        P87an1_ComplexPrimitiveCylCore
                        P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup P87ap2a_HolomorphicBoxCore
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3a1_DirichletLogDerivCore P87ap3a_DirichletLogDerivHol
                        P87ap3_ZetaRegAndDirichletHol P87ap5a_HolAntiderivExtend
                        P87ap5b_DirichletSeriesHol P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta P108e_GrhLayerContracts.
Import ListNotations.

Open Scope R_scope.

Ltac c_eq_p108i :=
  apply injective_projections;
  unfold c_add, c_sub, c_mul, c_scale, c_zero, c_one; cbn [fst snd]; field.

(** ========================================================================= *)
(** 1. DISCRETE LANDAU ABSCISSA-SHIFT FOR NON-NEGATIVE DIRICHLET SERIES       *)
(** ========================================================================= *)

Definition dirichlet_real_partial (a : nat -> R) (sg : R) (N : nat) : R :=
  Rsum_from1 (fun n => a n * exp (- sg * ln (INR n))) N.

Definition dirichlet_deriv_coeff (a : nat -> R) (s0 : R) (k N : nat) : R :=
  Rsum_from1 (fun n => a n * pow (ln (INR n)) k * exp (- s0 * ln (INR n))) N /
  INR (fact k).

Lemma Rsum_from1_eq_Rsum_nat : forall (f : nat -> R) (N : nat),
  Rsum_from1 f N = Rsum_nat (fun k => f (S k)) N.
Proof.
  intros f; induction N as [| k IH]; cbn [Rsum_from1 Rsum_nat];
    [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma Rsum_from1_add : forall (f g : nat -> R) (N : nat),
  Rsum_from1 (fun n => f n + g n) N = Rsum_from1 f N + Rsum_from1 g N.
Proof.
  intros f g; induction N as [| k IH]; cbn [Rsum_from1]; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_from1_scale_r : forall (f : nat -> R) (c : R) (N : nat),
  Rsum_from1 (fun n => f n * c) N = Rsum_from1 f N * c.
Proof.
  intros f c; induction N as [| k IH]; cbn [Rsum_from1]; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_from1_swap_sum_f_R0 : forall (G : nat -> nat -> R) (K N : nat),
  Rsum_from1 (fun n => sum_f_R0 (fun k => G k n) K) N =
  sum_f_R0 (fun k => Rsum_from1 (fun n => G k n) N) K.
Proof.
  intros G K N. induction K as [| k IH]; cbn [sum_f_R0]; [reflexivity |].
  rewrite <- IH, <- Rsum_from1_add. reflexivity.
Qed.

Lemma Rsum_from1_le_compat : forall (f g : nat -> R) (N : nat),
  (forall n, (1 <= n <= N)%nat -> f n <= g n) ->
  Rsum_from1 f N <= Rsum_from1 g N.
Proof.
  intros f g; induction N as [| k IH]; intro Hle; cbn [Rsum_from1]; [lra |].
  assert (Hk : Rsum_from1 f k <= Rsum_from1 g k) by (apply IH; intros n Hn; apply Hle; lia).
  assert (Hs : f (S k) <= g (S k)) by (apply Hle; lia).
  lra.
Qed.

Lemma sum_f_R0_le_compat : forall (f g : nat -> R) (K : nat),
  (forall k, (k <= K)%nat -> f k <= g k) ->
  sum_f_R0 f K <= sum_f_R0 g K.
Proof.
  intros f g; induction K as [| k IH]; intro Hle; cbn [sum_f_R0];
    [apply Hle; lia |].
  assert (Hk : sum_f_R0 f k <= sum_f_R0 g k) by (apply IH; intros j Hj; apply Hle; lia).
  assert (Hs : f (S k) <= g (S k)) by (apply Hle; lia).
  lra.
Qed.

Lemma Rsum_nat_le_compat_i : forall (f g : nat -> R) (N : nat),
  (forall k, (k < N)%nat -> f k <= g k) ->
  Rsum_nat f N <= Rsum_nat g N.
Proof.
  intros f g; induction N as [| k IH]; intro Hle; cbn [Rsum_nat]; [lra |].
  assert (Hk : Rsum_nat f k <= Rsum_nat g k) by (apply IH; intros j Hj; apply Hle; lia).
  assert (Hs : f k <= g k) by (apply Hle; lia).
  lra.
Qed.

Lemma Un_cv_Rsum_from1 : forall (F : nat -> nat -> R) (L : nat -> R) (N : nat),
  (forall n, (1 <= n <= N)%nat -> Un_cv (fun K => F K n) (L n)) ->
  Un_cv (fun K => Rsum_from1 (fun n => F K n) N) (Rsum_from1 L N).
Proof.
  intros F L; induction N as [| k IH]; intro Hcv; cbn [Rsum_from1].
  - intros eps Heps; exists 0%nat; intros n _; unfold R_dist.
    rewrite Rminus_0_r, Rabs_R0; exact Heps.
  - apply CV_plus.
    + apply IH. intros n Hn; apply Hcv; lia.
    + apply Hcv; lia.
Qed.

Lemma un_cv_le : forall (u v : nat -> R) (lu lv : R),
  Un_cv u lu -> Un_cv v lv -> (forall k, u k <= v k) -> lu <= lv.
Proof.
  intros u v lu lv Hu Hv Hle.
  destruct (Rle_lt_dec lu lv) as [Hok | Hbad]; [exact Hok | exfalso].
  set (eps := (lu - lv) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (Hu eps Heps) as [N1 HN1], (Hv eps Heps) as [N2 HN2].
  set (K := Nat.max N1 N2).
  pose proof (HN1 K (Nat.le_max_l N1 N2)) as H1.
  pose proof (HN2 K (Nat.le_max_r N1 N2)) as H2.
  pose proof (Hle K) as H3.
  unfold R_dist in H1, H2. apply Rabs_def2 in H1; apply Rabs_def2 in H2.
  unfold eps in *; lra.
Qed.

Theorem landau_nonneg_dirichlet_abscissa_shift :
  forall (a c : nat -> R) (sg s0 T : R),
    (forall n, (1 <= n)%nat -> 0 <= a n) ->
    sg < s0 ->
    (forall k, 0 <= c k) ->
    (forall k N, dirichlet_deriv_coeff a s0 k N <= c k) ->
    Un_cv (fun K => sum_f_R0 (fun k => c k * pow (s0 - sg) k) K) T ->
    (forall N, dirichlet_real_partial a sg N <= T) /\
    (exists L : R, Un_cv (dirichlet_real_partial a sg) L /\ 0 <= L <= T) /\
    (forall sg' t N, sg <= sg' ->
       c_abs (dirichlet_partial (fun n => (a n, 0)) (sg', t) N) <= T) /\
    (forall sg' t, sg <= sg' ->
       exists L : C, c_lim (dirichlet_partial (fun n => (a n, 0)) (sg', t)) L /\ c_abs L <= T).
Proof.
  intros a c sg s0 T Ha Hsg Hc Hcoeff HT.
  assert (Hle_T : forall N, dirichlet_real_partial a sg N <= T).
  { intro N.
    set (G := fun k n =>
      a n * pow (ln (INR n)) k * exp (- s0 * ln (INR n)) / INR (fact k) * pow (s0 - sg) k).
    assert (Hcv_lhs :
      Un_cv (fun K => Rsum_from1 (fun n => sum_f_R0 (fun k => G k n) K) N)
            (dirichlet_real_partial a sg N)).
    { unfold dirichlet_real_partial.
      apply Un_cv_Rsum_from1. intros n Hn.
      pose proof (exp_series_cv ((s0 - sg) * ln (INR n))) as Hexp.
      assert (Hsc :
        Un_cv (fun K => (a n * exp (- s0 * ln (INR n))) *
                        sum_f_R0 (fun j => pow ((s0 - sg) * ln (INR n)) j / INR (fact j)) K)
              ((a n * exp (- s0 * ln (INR n))) * exp ((s0 - sg) * ln (INR n)))).
      { apply (CV_mult (fun _ => a n * exp (- s0 * ln (INR n))) _
                       (a n * exp (- s0 * ln (INR n))) (exp ((s0 - sg) * ln (INR n))));
          [intros eps Heps; exists 0%nat; intros k _; unfold R_dist;
           rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact Heps
          | exact Hexp]. }
      replace (a n * exp (- sg * ln (INR n)))
        with ((a n * exp (- s0 * ln (INR n))) * exp ((s0 - sg) * ln (INR n))).
      - intros eps Heps. destruct (Hsc eps Heps) as [K0 HK0].
        exists K0. intros K HK. specialize (HK0 K HK).
        replace (sum_f_R0 (fun k => G k n) K)
          with ((a n * exp (- s0 * ln (INR n))) *
                sum_f_R0 (fun j => pow ((s0 - sg) * ln (INR n)) j / INR (fact j)) K).
        + exact HK0.
        + clear - G. induction K as [| k IH]; cbn [sum_f_R0].
          * unfold G; cbn [pow fact INR]; field.
          * rewrite Rmult_plus_distr_l, IH. unfold G.
            rewrite (Rpow_mult_distr (s0 - sg) (ln (INR n)) (S k)).
            pose proof (fact_INR_pos (S k)). field; lra.
      - replace (- sg * ln (INR n)) with (- s0 * ln (INR n) + (s0 - sg) * ln (INR n)) by ring.
        rewrite exp_plus; ring. }
    assert (Hdom_K : forall K,
      Rsum_from1 (fun n => sum_f_R0 (fun k => G k n) K) N <=
      sum_f_R0 (fun k => c k * pow (s0 - sg) k) K).
    { intro K. rewrite Rsum_from1_swap_sum_f_R0.
      apply sum_f_R0_le_compat. intros k _.
      replace (Rsum_from1 (fun n => G k n) N)
        with (dirichlet_deriv_coeff a s0 k N * pow (s0 - sg) k).
      - apply Rmult_le_compat_r; [apply pow_le; lra | apply Hcoeff].
      - unfold dirichlet_deriv_coeff, G.
        rewrite Rsum_from1_scale_r. unfold Rdiv.
        rewrite <- Rsum_from1_scale_r. f_equal. }
    exact (un_cv_le _ _ _ _ Hcv_lhs HT Hdom_K). }
  assert (Hgrow : Un_growing (dirichlet_real_partial a sg)).
  { intro N. unfold dirichlet_real_partial; cbn [Rsum_from1].
    assert (0 <= a (S N) * exp (- sg * ln (INR (S N))))
      by (apply Rmult_le_pos; [apply Ha; lia | left; apply exp_pos]).
    lra. }
  assert (Hub : has_ub (dirichlet_real_partial a sg))
    by (exists T; intros x [N ->]; exact (Hle_T N)).
  destruct (growing_cv (dirichlet_real_partial a sg) Hgrow Hub) as [L HL].
  assert (HL0 : 0 <= L <= T).
  { split.
    - pose proof (growing_ineq (dirichlet_real_partial a sg) L Hgrow HL 0%nat) as H0.
      cbn [dirichlet_real_partial Rsum_from1] in H0. exact H0.
    - apply (un_cv_le (dirichlet_real_partial a sg) (fun _ => T) L T HL); [| exact Hle_T].
      intros eps Heps; exists 0%nat; intros k _; unfold R_dist.
      rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact Heps. }
  assert (Habs_bd : forall sg' t N, sg <= sg' ->
    c_abs (dirichlet_partial (fun n => (a n, 0)) (sg', t) N) <= T).
  { intros sg' t N Hsg'.
    eapply Rle_trans; [| exact (Hle_T N)].
    unfold dirichlet_partial, c_sum_from1, dirichlet_real_partial.
    eapply Rle_trans; [apply c_sum_triangle |].
    rewrite Rsum_from1_eq_Rsum_nat.
    apply Rsum_nat_le_compat_i. intros k _.
    rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
    unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_r, Rplus_0_r, sqrt_square by (apply Ha; lia).
    apply Rmult_le_compat_l; [apply Ha; lia |].
    apply exp_le_compat.
    pose proof (ln_INR_S_nonneg k) as Hln.
    nra. }
  repeat split; try exact Hle_T.
  - exists L; split; assumption.
  - exact Habs_bd.
  - intros sg' t Hsg'.
    assert (Hdom : exists Lz : C, c_lim (dirichlet_partial (fun n => (a n, 0)) (sg', t)) Lz).
    { apply (dirichlet_dom_converges
               (fun n => (a n, 0))
               (fun k => a (S k) * exp (- sg * ln (INR (S k))))
               (sg', t) T).
      - intro k. rewrite c_abs_mul, nat_cpow_neg_abs; cbn [fst].
        unfold c_abs, c_norm2; cbn [fst snd].
        rewrite Rmult_0_r, Rplus_0_r, sqrt_square by (apply Ha; lia).
        apply Rmult_le_compat_l; [apply Ha; lia |].
        apply exp_le_compat. pose proof (ln_INR_S_nonneg k); nra.
      - intro N.
        rewrite <- (Rsum_from1_eq_Rsum_nat (fun n => a n * exp (- sg * ln (INR n))) N).
        exact (Hle_T N). }
    destruct Hdom as [Lz HLz].
    exists Lz; split; [exact HLz |].
    apply (c_lim_le_const _ Lz T HLz (fun N => Habs_bd sg' t N Hsg')).
Qed.

(** Real-pole negative-residue obstruction (Landau's lemma): a non-negative
    function on [beta < sg] cannot have a strictly negative residue at [beta]. *)
Theorem landau_negative_residue_impossible :
  forall (F : R -> R) (beta r : R),
    0 < r ->
    (forall sg, beta < sg -> 0 <= F sg) ->
    ~ (exists d : R, 0 < d /\ forall sg, beta < sg < beta + d -> (sg - beta) * F sg <= - r).
Proof.
  intros F beta r Hr HF [d [Hd Hpole]].
  set (sg := beta + d / 2).
  assert (Hsg1 : beta < sg) by (unfold sg; lra).
  assert (Hsg2 : beta < sg < beta + d) by (unfold sg; lra).
  pose proof (HF sg Hsg1) as HFnn.
  pose proof (Hpole sg Hsg2) as Hneg.
  nra.
Qed.

(** One-sided Landau theorem for [prime_remainder_tail]: a purely UPPER
    bound [prime_remainder <= C * X^(eps - 1/2)] (no [Rabs]) keeps the tail
    non-negative and extends its Dirichlet transform across any half-plane
    [sg <= sg'] controlled by majorant Taylor coefficients at [s0 > sg]. *)
Theorem landau_one_sided_prime_tail_halfplane :
  forall (d : Z) (q : nat) (phi_q c_q C_bd eps sg s0 T : R) (c : nat -> R),
    (forall X : nat, (1 <= X)%nat ->
       prime_remainder d q X phi_q c_q <= C_bd * exp ((eps - 1 / 2) * ln (INR X))) ->
    sg < s0 ->
    (forall k, 0 <= c k) ->
    (forall k N,
       dirichlet_deriv_coeff (prime_remainder_tail d q phi_q c_q C_bd eps) s0 k N <= c k) ->
    Un_cv (fun K => sum_f_R0 (fun k => c k * pow (s0 - sg) k) K) T ->
    forall sg' t : R, sg <= sg' ->
      exists L : C,
        c_lim (dirichlet_partial (fun n => (prime_remainder_tail d q phi_q c_q C_bd eps n, 0))
                                 (sg', t)) L /\
        c_abs L <= T.
Proof.
  intros d q phi_q c_q C_bd eps sg s0 T c Hrem Hsg Hc Hcoeff HT.
  destruct (landau_nonneg_dirichlet_abscissa_shift
              (prime_remainder_tail d q phi_q c_q C_bd eps) c sg s0 T
              (fun n Hn => prime_remainder_tail_nonneg d q phi_q c_q C_bd eps n (Hrem n Hn))
              Hsg Hc Hcoeff HT) as [_ [_ [_ Hconv]]].
  exact Hconv.
Qed.

(** ========================================================================= *)
(** 2. GENERALIZED BETA HOLOMORPHIC LOG-DERIVATIVE ODE -> GRH/RH CLOSURE      *)
(** ========================================================================= *)

Lemma eta_zero_iff_cyl_p108i : forall s : C, eta_zero s <-> eta_zero_cyl s.
Proof. intro s; reflexivity. Qed.

Theorem hol_logderiv_V_closes_beta_zero_free :
  forall (q : Z) (phi : Z -> R) (c_q beta : R) (V V' : C -> C),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    is_hol_halfplane beta V V' ->
    (forall s H : C, 2 < fst s ->
       c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
       c_mul (c_sub s c_one) (V s) =
       c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros q phi c_q beta V V' Hq Hprim Hbeta HV HVeq.
  destruct (finite_char_dual_group_exists q phi Hq Hprim) as [nonprinc Hgrp].
  cbv zeta in Hgrp.
  destruct Hgrp as [Hlen [Hpc0 [Hnp [[psi0 [Hin0 Hpsi0]] Horth]]]].
  assert (Hphi : INR (phi_totient (Z.to_nat q)) = INR (S (length nonprinc))).
  { unfold phi_totient. rewrite <- Hlen. reflexivity. }
  set (P := P_q q nonprinc).
  set (P' := P_q' q nonprinc).
  assert (HP : is_hol_halfplane beta P P')
    by (apply (hol_halfplane_weaken_p5 (1 / 2) beta P P' (proj1 Hbeta));
        apply P_q_hol_halfplane).
  pose proof (hol_halfplane_mul beta V V' P P' HV HP) as HW.
  assert (Hode2 : forall s, 2 < fst s -> c_add (P' s) (c_mul (V s) (P s)) = c_zero).
  { intros s Hs.
    assert (Hs1 : 1 < fst s) by lra.
    assert (Hpc0' : is_phase_dirichlet_char q (fun _ : Z => 0))
      by (apply principal_phase_char; lia).
    destruct (zeta_converges_re_gt_1 s Hs1) as [Zv HZ].
    destruct (von_mangoldt_converges_re_gt_1 s Hs1) as [VZ HVZ].
    destruct (neg_zeta_deriv_converges_re_gt_1 s Hs1) as [Dv HDv].
    destruct (dirichlet_vm_converges_re_gt_1 _ _ s (phase_char_cyl_is_dirichlet q _ Hpc0') Hs1)
      as [V0 HV0].
    destruct (Forall2_exists_p5
                (fun psi v => c_lim (dirichlet_vm_partial (phase_char_cyl q psi) s) v) nonprinc)
      as [vs Hvs].
    { intros psi Hin. apply (dirichlet_vm_converges_re_gt_1 (Z.to_nat q));
        [apply phase_char_cyl_is_dirichlet; exact (proj1 (Hnp psi Hin)) | exact Hs1]. }
    set (w := c_sub s c_one).
    assert (Hw : w <> c_zero).
    { intro E; apply (f_equal fst) in E; unfold w, c_sub, c_one, c_zero in E; cbn [fst] in E; lra. }
    set (A := c_sub (c_inv w) VZ). set (B := c_sub VZ V0).
    set (Vsum := c_add V0 (c_sum_l vs)).
    set (phiq := INR (S (length nonprinc))) in *.
    assert (Hphiq : 0 < phiq) by (unfold phiq; apply lt_0_INR; lia).
    assert (Hfac : Forall2 (fun (p : (C -> C) * (C -> C)) v => snd p s = c_mul v (fst p s))
                     (P_q_list q nonprinc) (A :: B :: map (fun v => c_sub c_zero v) vs)).
    { unfold P_q_list. constructor; [| constructor]; cbn [fst snd].
      - rewrite (Z_star_eq_re_gt_1 s Zv Hs1 HZ), (Z_star_deriv_eq_re_gt_1 s Zv Dv Hs1 HZ HDv).
        rewrite <- (zeta_mul_von_mangoldt_eq_neg_deriv s Zv VZ Dv Hs1 HZ HVZ HDv).
        fold w.
        replace (c_mul A (c_mul w Zv))
          with (c_sub (c_mul (c_mul w (c_inv w)) Zv) (c_mul w (c_mul Zv VZ)))
          by (unfold A; c_eq_p108i).
        rewrite (c_mul_inv_cancel_l w Hw). c_eq_p108i.
      - exact (E_q_log_deriv_re_gt_1 q s Zv VZ V0 Hq Hpc0' Hs1 HZ HVZ HV0).
      - exact (nonprinc_log_deriv_forall2 q s Hq Hs1 nonprinc vs Hvs Hnp). }
    pose proof (c_hol_prod_deriv_log_vals (P_q_list q nonprinc) _ s Hfac) as Hlog.
    cbn [c_sum_l] in Hlog. rewrite c_sum_l_neg_map in Hlog.
    assert (Hsum : c_lim (fun N => c_scale phiq (prime_prog_dirichlet 1%Z (Z.to_nat q) s N)) Vsum).
    { eapply c_lim_ext;
        [| exact (c_lim_add _ _ _ _ HV0
                    (c_lim_forall2_sum
                       (fun psi => dirichlet_vm_partial (phase_char_cyl q psi) s) nonprinc vs Hvs))].
      intro N; cbn beta.
      rewrite <- (vm_char_sum_partial q ((fun _ : Z => 0) :: nonprinc) phiq s N Horth).
      reflexivity. }
    set (H := c_scale (/ phiq) Vsum).
    assert (HH : c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H).
    { eapply c_lim_ext; [| exact (c_lim_scale _ (/ phiq) _ Hsum)].
      intro N; cbn beta.
      apply injective_projections; unfold c_scale; cbn [fst snd]; field; lra. }
    assert (HphiH : c_scale phiq H = Vsum).
    { unfold H. apply injective_projections; unfold c_scale; cbn [fst snd]; field; lra. }
    pose proof (HVeq s H Hs HH) as HVs.
    rewrite Hphi in HVs. fold w in HVs. rewrite HphiH in HVs.
    set (Sg := c_add A (c_add B (c_sub c_zero (c_sum_l vs)))) in *.
    assert (HwSV : c_mul w (c_add Sg (V s)) = c_zero).
    { replace (c_mul w (c_add Sg (V s)))
        with (c_add (c_sub (c_mul w (c_inv w)) (c_mul w Vsum)) (c_mul w (V s)))
        by (unfold Sg, A, B, Vsum; c_eq_p108i).
      rewrite HVs, (c_mul_inv_cancel_l w Hw). c_eq_p108i. }
    apply c_mul_zero_iff in HwSV. destruct HwSV as [Hw0 | HSV]; [exfalso; exact (Hw Hw0) |].
    unfold P', P, P_q', P_q. rewrite Hlog.
    replace (c_add (c_mul Sg (c_hol_prod (P_q_list q nonprinc) s))
                   (c_mul (V s) (c_hol_prod (P_q_list q nonprinc) s)))
      with (c_mul (c_add Sg (V s)) (c_hol_prod (P_q_list q nonprinc) s)) by c_eq_p108i.
    rewrite HSV. c_eq_p108i. }
  assert (Hode : forall z, beta < fst z -> c_add (P' z) (c_mul (V z) (P z)) = c_zero).
  { apply (hol_antideriv_extend beta 2 P P' (fun z => c_mul (V z) (P z))
             (fun z => c_add (c_mul (V' z) (P z)) (c_mul (V z) (P' z)))
             ltac:(lra) HP HW Hode2). }
  assert (Hnz : forall sg t, beta < sg -> P_q q nonprinc (sg, t) <> c_zero).
  { intros sg t Hsg.
    destruct (Rle_lt_dec 3 sg) as [H3 | H3].
    - apply P_q_nonzero_re_ge_3; [exact Hq | exact Hnp | cbn [fst]; exact H3].
    - destruct (hol_halfplane_horiz_deriv beta P P' sg 3 t Hsg ltac:(lra) HP) as [HdP _].
      destruct (hol_halfplane_horiz_deriv beta V V' sg 3 t Hsg ltac:(lra) HV) as [_ [M HM]].
      assert (HodeR : forall u, sg <= u <= 3 ->
        P' (u, t) = c_sub c_zero (c_mul (V (u, t)) (P (u, t)))).
      { intros u Hu. apply c_add_zero_eq_neg. apply Hode; cbn [fst]; lra. }
      assert (Hb : P (3, t) <> c_zero)
        by (apply P_q_nonzero_re_ge_3; [exact Hq | exact Hnp | cbn [fst]; lra]).
      exact (proj2 (proj2 (dirichlet_ode_ray_zero_free_from_endpoint
                             (fun u => P (u, t)) (fun u => P' (u, t)) (fun u => V (u, t))
                             sg 3 M ltac:(lra) HdP HodeR HM Hb sg ltac:(lra)))). }
  assert (Hdir : forall s L, beta < fst s ->
    c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L).
  { intros [sg t] L Hs HL Hz; cbn [fst] in Hs. unfold c_is_zero in Hz.
    assert (HL' : c_lim (dirichlet_L_partial (phase_char_cyl q psi0) (sg, t)) L).
    { eapply c_lim_ext; [| exact HL].
      intro N. unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1.
      induction N as [| n IH]; cbn [c_sum]; [reflexivity |].
      rewrite IH, Hpsi0; reflexivity. }
    pose proof (L_val_spec q psi0 (sg, t) Hq (Hnp psi0 Hin0) ltac:(cbn [fst]; lra)) as Hspec.
    pose proof (c_lim_unique _ _ _ HL' Hspec) as E.
    apply (c_hol_prod_factor_nonzero (P_q_list q nonprinc) (sg, t) (Hnz sg t Hs)
             (L_val q psi0, L_deriv_val q psi0)).
    - unfold P_q_list. right; right.
      exact (in_map (fun psi => (L_val q psi, L_deriv_val q psi)) nonprinc psi0 Hin0).
    - cbn [fst]. rewrite <- E. exact Hz. }
  assert (Heta : forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)).
  { intros sg t [Hsg1 Hsg2] [E [HE HEz]]. unfold c_is_zero in HEz.
    pose proof (eta_val_spec (sg, t) ltac:(cbn [fst]; lra)) as Hspec.
    pose proof (Z_star_eta_relation (sg, t) ltac:(cbn [fst]; lra)) as Hrel.
    rewrite <- (c_lim_unique _ _ _ HE Hspec), HEz in Hrel.
    assert (H0 : c_mul (c_sub (sg, t) c_one) c_zero = c_zero) by c_eq_p108i.
    rewrite H0 in Hrel.
    apply c_mul_zero_iff in Hrel. destruct Hrel as [Hf | HZs].
    - exact (eta_factor_nonzero_strip (sg, t) ltac:(cbn [fst]; lra) Hf).
    - apply (c_hol_prod_factor_nonzero (P_q_list q nonprinc) (sg, t) (Hnz sg t Hsg1)
               (Z_star, Z_star')); [unfold P_q_list; left; reflexivity | exact HZs]. }
  split; [exact Hdir | split; [exact Heta |]].
  intros [sg t] [Hgt0 Hlt1] Hz; cbn [fst snd] in *.
  destruct (Rle_lt_dec sg beta) as [Hle_b | Hgt_b].
  - destruct (Rle_lt_dec (1 - beta) sg) as [Hge_b | Hlt_b]; [split; assumption | exfalso].
    assert (Hmir : beta < u_not_sign sg < 1) by (unfold u_not_sign; lra).
    apply (Heta (u_not_sign sg) t Hmir).
    apply (proj1 (eta_zero_mirror_iff sg t (conj Hgt0 Hlt1))). exact Hz.
  - exfalso. exact (Heta sg t (conj Hgt_b Hlt1) Hz).
Qed.

Theorem hol_logderiv_V_closes_grh_and_rh :
  forall (q : Z) (phi : Z -> R) (V V' : C -> C),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    is_hol_halfplane (1 / 2) V V' ->
    (forall s H : C, 2 < fst s ->
       c_lim (prime_prog_dirichlet 1%Z (Z.to_nat q) s) H ->
       c_mul (c_sub s c_one) (V s) =
       c_sub (c_mul (c_sub s c_one) (c_scale (INR (phi_totient (Z.to_nat q))) H)) c_one) ->
    (forall s L, 1 / 2 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi V V' Hq Hprim HV HVeq.
  destruct (hol_logderiv_V_closes_beta_zero_free q phi 0 (1 / 2) V V' Hq Hprim
              ltac:(lra) HV HVeq) as [Hdir [_ Hconf]].
  assert (Hrh : riemann_hypothesis).
  { intros s Hs Hz. destruct (Hconf s Hs Hz) as [H1 H2].
    unfold u_sign_mirror. lra. }
  split; [exact Hdir | split; [exact Hrh |]].
  intros zeta_full Hin Hout.
  exact (proj2 (riemann_hypothesis_mathlib_iff_strip zeta_full Hin Hout) Hrh).
Qed.
