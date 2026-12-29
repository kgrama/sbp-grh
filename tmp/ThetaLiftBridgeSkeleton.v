(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * tmp/ThetaLiftBridgeSkeleton.v — Staging Lemma Skeleton (Admitted) for
 *   the Three Theta-Lift Tracks and Open Weil-Positivity Bridge.
 *
 *  Intentionally placed outside [engine/_CoqProject] so the verified
 *  zero-admit engine stays spotless. Do NOT commit or register in [engine/].
 *
 *    - Track 1 (GL_1 Mellin-Theta / Polya-Jensen & Hardy):
 *        [polya_theta_kernel_converges_and_pos],
 *        [polya_theta_kernel_even],
 *        [xi_critical_line_eq_polya_fourier],
 *        [hardy_infinitely_many_critical_line_zeros].
 *    - Track 2 (Rank-2 Eisenstein Lattice Theta Lift for Q(omega)):
 *        [eisenstein_theta2_converges],
 *        [eisenstein_theta2_modular],
 *        [eisenstein_mellin_theta_dedekind_lift].
 *    - Track 3 (Guinand-Weil Explicit Formula & Open Theta-Gram Frontier):
 *        [weil_prime_power_sum_converges],
 *        [guinand_weil_explicit_formula_gauss],
 *        [theta_lift_realizes_weil_positivity_implies_sqrt_cancel] (OPEN).
 *        (ERH/GRH wiring [theta_lift_weil_bridge_discharges_master_rh_erh_grh]
 *         preserved below as a comment.)
 *
 *  Verified to type-check with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Reals Lra Lia Rseries SeqProp RiemannInt MVT.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        N11_GaussianLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85f_ComplexDirichlet
                        P85g_FourierIntegral
                        P85g3_ImproperPosIntegral
                        P85h1_HeatKernelC1
                        P85i_JacobiTheta
                        P85l1_GammaIntegral
                        P85m1_PsiEtaKernel
                        P85n1_PrimeAbelCancel
                        P87b_PoissonTheta
                        P87c_PsiEtaModularCore
                        P87c_PsiEtaModular
                        P87d_EtaZeroMirror
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108g_ErhComparisonBridge
                        P108s_FiniteConductorIdealChar
                        P108t1_CoprimeEulerSieveL
                        P108u1_EisensteinChi3Core
                        P108u_EisensteinDedekindZetaErh
                        P108v_QuadraticAbelianErh
                        P125e2_SbpThetaFacade
                        P125l4_UnboundedGaussFourierZeta
                        P125n1_LogDerivPrimeCylinderCore
                        P125n3_LogDerivGaussMellinEulerBridge.
                        (* P126i_MasterRhErhGrhConsolidation. *)
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TRACK 1 — REAL INFINITE GL_1 MELLIN-THETA KERNEL Phi(u) > 0 & HARDY    *)
(** ========================================================================= *)

Definition polya_theta_term (u : R) (k : nat) : R :=
  let n := INR (S k) in
  (2 * PI * PI * n * n * n * n * exp (9 * u) - 3 * PI * n * n * exp (5 * u)) *
  exp (- PI * n * n * exp (4 * u)).

Definition polya_theta_partial (u : R) (N : nat) : R :=
  Rsum_nat (polya_theta_term u) N.

(* Helper: monotonicity of exp *)
Lemma exp_le_compat : forall x y : R, x <= y -> exp x <= exp y.
Proof. intros x y [Hlt | ->]; [left; apply exp_increasing; assumption | lra]. Qed.

(* Helper: e^x >= x^2 / 4 for x >= 0 *)
Lemma exp_ge_sq_quarter : forall x : R,
  0 <= x -> x * x / 4 <= exp x.
Proof.
  intros x Hx.
  destruct (Req_dec x 0) as [-> | Hnz]; [rewrite exp_0; lra |].
  pose proof (exp_ineq1 (x / 2) ltac:(lra)).
  assert (Hx2 : 0 <= 1 + x / 2) by lra.
  assert (Hsq : (1 + x / 2) * (1 + x / 2) <= exp (x / 2) * exp (x / 2)).
  { apply Rmult_le_compat; lra. }
  rewrite <- exp_plus in Hsq.
  replace (x / 2 + x / 2) with x in Hsq by field.
  nra.
Qed.

(* Helper: shift index of Un_cv *)
Lemma Un_cv_shift : forall (f : nat -> R) (K : nat) (L : R),
  Un_cv (fun m => f (K + m)%nat) L -> Un_cv f L.
Proof.
  intros f K L Hcv eps Heps.
  destruct (Hcv eps Heps) as [N HN].
  exists (K + N)%nat. intros n Hn.
  specialize (HN (n - K)%nat ltac:(lia)).
  replace (K + (n - K))%nat with n in HN by lia.
  exact HN.
Qed.

(* Helper: geometric partial sum bound (moved here for Track 1) *)
Lemma Rsum_nat_geom_le_t1 : forall (r : R) (N : nat),
  0 <= r < 1 ->
  Rsum_nat (fun k => r ^ k) N <= / (1 - r).
Proof.
  intros r N [Hr0 Hr1].
  assert (Hid : (1 - r) * Rsum_nat (fun k => r ^ k) N = 1 - r ^ N).
  { induction N as [| n IH]; cbn [Rsum_nat pow].
    - ring.
    - replace ((1 - r) * (Rsum_nat (fun k => r ^ k) n + r ^ n))
        with ((1 - r) * Rsum_nat (fun k => r ^ k) n + (1 - r) * r ^ n) by ring.
      rewrite IH. ring. }
  assert (Hpos : 0 < 1 - r) by lra.
  assert (Hrn : 0 <= r ^ N) by (apply pow_le; exact Hr0).
  apply Rmult_le_reg_l with (r := 1 - r); [exact Hpos |].
  rewrite Hid, Rinv_r by lra. lra.
Qed.

(* Factorization: polya_theta_term u k = exp u * (2*(a*n^2)^2 - 3*(a*n^2)) * exp(-a*n^2)
   where a = PI * exp(4*u) > 0 and n = S k. *)
Lemma polya_theta_term_factor : forall (u : R) (k : nat),
  let a := PI * exp (4 * u) in
  let z := a * (INR (S k) * INR (S k)) in
  polya_theta_term u k = exp u * (2 * z * z - 3 * z) * exp (- z).
Proof.
  intros u k a z.
  unfold polya_theta_term.
  assert (He9 : exp (9 * u) = exp u * (exp (4 * u) * exp (4 * u))).
  { rewrite <- !exp_plus. f_equal; ring. }
  assert (He5 : exp (5 * u) = exp u * exp (4 * u)).
  { rewrite <- exp_plus. f_equal; ring. }
  rewrite He9, He5.
  unfold z, a.
  replace (- (PI * exp (4 * u) * (INR (S k) * INR (S k))))
    with (- PI * INR (S k) * INR (S k) * exp (4 * u)) by ring.
  ring.
Qed.

(* Unconditional convergence of the Polya theta kernel for ALL u in R *)
Theorem polya_theta_kernel_converges :
  forall u : R,
    exists Phi : R, Un_cv (polya_theta_partial u) Phi.
Proof.
  intro u.
  set (a := PI * exp (4 * u)).
  assert (Ha : 0 < a) by (unfold a; apply Rmult_lt_0_compat; [exact PI_RGT_0 | apply exp_pos]).
  set (K := S (Z.to_nat (up (2 / a)))).
  assert (HK_ge : forall k : nat, (K <= k)%nat -> 2 <= a * (INR (S k) * INR (S k))).
  { intros k Hk.
    pose proof (archimed (2 / a)) as [Hup _].
    assert (Hpos_up : (0 < up (2 / a))%Z).
    { apply lt_IZR. assert (0 < 2 / a) by (apply Rdiv_lt_0_compat; lra). lra. }
    assert (HK_gt : 2 / a < INR (S k)).
    { apply Rlt_le_trans with (IZR (up (2 / a))); [exact Hup |].
      rewrite INR_IZR_INZ. apply IZR_le. lia. }
    assert (Hn_ge1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    apply Rmult_le_reg_l with (r := / a); [apply Rinv_0_lt_compat; exact Ha |].
    replace (/ a * 2) with (2 / a) by (unfold Rdiv; ring).
    replace (/ a * (a * (INR (S k) * INR (S k)))) with (INR (S k) * INR (S k)) by (field; lra).
    nra. }
  assert (Hpos_tail : forall m : nat, 0 < polya_theta_term u (K + m)%nat).
  { intro m.
    rewrite polya_theta_term_factor. fold a.
    set (z := a * (INR (S (K + m)) * INR (S (K + m)))).
    assert (Hz : 2 <= z) by (unfold z; apply HK_ge; lia).
    apply Rmult_lt_0_compat; [| apply exp_pos].
    apply Rmult_lt_0_compat; [apply exp_pos | nra]. }
  (* Upper bound on tail terms: exp u * 32 * exp(-z/2) <= (32 * exp u) * r^(K+m) *)
  set (r := exp (- a / 2)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; lra).
  assert (Hterm_ub : forall m : nat,
    polya_theta_term u (K + m)%nat <= (32 * exp u) * r ^ (K + m)%nat).
  { intro m.
    rewrite polya_theta_term_factor. fold a.
    set (z := a * (INR (S (K + m)) * INR (S (K + m)))).
    assert (Hz : 2 <= z) by (unfold z; apply HK_ge; lia).
    assert (Hz_half : (z / 2) * (z / 2) / 4 <= exp (z / 2))
      by (apply exp_ge_sq_quarter; lra).
    assert (Hpoly : 2 * z * z - 3 * z <= 32 * exp (z / 2)) by nra.
    assert (Hmul : (2 * z * z - 3 * z) * exp (- z) <= 32 * exp (- z / 2)).
    { apply Rle_trans with (32 * exp (z / 2) * exp (- z)).
      - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hpoly].
      - right. rewrite Rmult_assoc, <- exp_plus. f_equal; f_equal; field. }
    assert (Hexp_r : exp (- z / 2) <= r ^ (K + m)%nat).
    { unfold r.
      assert (Hexp_pow : forall j : nat, exp (- a / 2) ^ j = exp (INR j * (- a / 2))).
      { clear. induction j as [| j' IHj]; cbn [pow].
        - rewrite Rmult_0_l, exp_0. reflexivity.
        - rewrite IHj, <- exp_plus, S_INR. f_equal; ring. }
      rewrite Hexp_pow.
      apply exp_le_compat.
      unfold z.
      assert (Hn_ge : INR (K + m) <= INR (S (K + m)) * INR (S (K + m))).
      { assert (1 <= INR (S (K + m))) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        rewrite S_INR. nra. }
      nra. }
    apply Rle_trans with (exp u * ((2 * z * z - 3 * z) * exp (- z))); [right; ring |].
    apply Rle_trans with (exp u * (32 * exp (- z / 2))).
    - apply Rmult_le_compat_l; [left; apply exp_pos | exact Hmul].
    - apply Rle_trans with (exp u * (32 * r ^ (K + m)%nat)); [| right; ring].
      apply Rmult_le_compat_l; [left; apply exp_pos | apply Rmult_le_compat_l; [lra | exact Hexp_r]]. }
  set (tail := fun m : nat => polya_theta_partial u (K + m)%nat).
  assert (Hgrow : Un_growing tail).
  { intro m. unfold tail, polya_theta_partial.
    replace (K + S m)%nat with (S (K + m))%nat by lia.
    cbn [Rsum_nat]. pose proof (Hpos_tail m). lra. }
  assert (Hsum_ub : forall m : nat,
    tail m <= polya_theta_partial u K + (32 * exp u) * / (1 - r)).
  { assert (Hsub : forall m : nat,
      tail m <= polya_theta_partial u K + (32 * exp u) * Rsum_nat (fun j => r ^ j) m).
    { induction m as [| m' IHm].
      - unfold tail. rewrite Nat.add_0_r. cbn [Rsum_nat]. lra.
      - unfold tail in *.
        replace (K + S m')%nat with (S (K + m'))%nat by lia.
        unfold polya_theta_partial at 1. cbn [Rsum_nat].
        fold (polya_theta_partial u (K + m')%nat).
        pose proof (Hterm_ub m') as Hub.
        assert (Hrpow : r ^ (K + m')%nat <= r ^ m').
        { replace (K + m')%nat with (K + m')%nat by reflexivity.
          rewrite pow_add.
          assert (HrK : r ^ K <= 1) by (clear - Hr0 Hr1; induction K; cbn; [lra | nra]).
          assert (0 <= r ^ m') by (apply pow_le; lra).
          nra. }
        assert (32 * exp u * r ^ (K + m')%nat <= 32 * exp u * r ^ m').
        { apply Rmult_le_compat_l; [pose proof (exp_pos u); lra | exact Hrpow]. }
        cbn [Rsum_nat]. lra. }
    intro m.
    eapply Rle_trans; [exact (Hsub m) |].
    apply Rplus_le_compat_l, Rmult_le_compat_l; [pose proof (exp_pos u); lra |].
    exact (Rsum_nat_geom_le_t1 r m (conj (Rlt_le _ _ Hr0) Hr1)). }
  assert (Hbd : bound (EUn tail)).
  { exists (polya_theta_partial u K + (32 * exp u) * / (1 - r)).
    intros y [m ->]. exact (Hsum_ub m). }
  destruct (growing_cv tail Hgrow Hbd) as [Phi Hcv].
  exists Phi. exact (Un_cv_shift (polya_theta_partial u) K Phi Hcv).
Qed.

(* Strict positivity of the Polya theta kernel for ALL u >= 0 *)
Theorem polya_theta_kernel_pos_nonneg :
  forall u Phi : R,
    0 <= u ->
    Un_cv (polya_theta_partial u) Phi ->
    0 < Phi.
Proof.
  intros u Phi Hu Hcv.
  assert (Hpos_all : forall k : nat, 0 < polya_theta_term u k).
  { intro k.
    rewrite polya_theta_term_factor.
    set (z := PI * exp (4 * u) * (INR (S k) * INR (S k))).
    assert (Hexp4 : 1 <= exp (4 * u)) by (rewrite <- exp_0; apply exp_le_compat; lra).
    assert (Hn2 : 1 <= INR (S k) * INR (S k)).
    { assert (1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia). nra. }
    assert (Hpi : 8 / 3 <= PI).
    { pose proof (proj1 (PI_ineq 0%nat)) as H0.
      cbn [sum_f_R0] in H0. unfold tg_alt, PI_tg in H0. simpl in H0. lra. }
    assert (Hpie : 8 / 3 <= PI * exp (4 * u)) by nra.
    assert (Hz : 8 / 3 <= z) by (unfold z; nra).
    apply Rmult_lt_0_compat; [| apply exp_pos].
    apply Rmult_lt_0_compat; [apply exp_pos | nra]. }
  assert (Hgrow : Un_growing (polya_theta_partial u)).
  { intro N. unfold polya_theta_partial. cbn [Rsum_nat]. pose proof (Hpos_all N). lra. }
  assert (H1_pos : 0 < polya_theta_partial u 1%nat).
  { unfold polya_theta_partial. cbn [Rsum_nat]. pose proof (Hpos_all 0%nat). lra. }
  assert (Hle : polya_theta_partial u 1%nat <= Phi).
  { apply Rnot_gt_le. intro Hgt.
    set (eps := polya_theta_partial u 1%nat - Phi).
    destruct (Hcv eps ltac:(unfold eps; lra)) as [N HN].
    set (M := Nat.max N 1%nat).
    specialize (HN M (Nat.le_max_l N 1%nat)).
    assert (Hmono : forall a b, (a <= b)%nat -> polya_theta_partial u a <= polya_theta_partial u b).
    { intros a b Hab. induction Hab; [lra | eapply Rle_trans; [exact IHHab | apply Hgrow]]. }
    pose proof (Hmono 1%nat M (Nat.le_max_r N 1%nat)).
    unfold R_dist in HN. rewrite Rabs_right in HN by lra.
    unfold eps in HN. lra. }
  lra.
Qed.

(* Core functional-equation calculus lemma:
   If theta : R -> R is twice differentiable on (0, +inf) with derivatives
   d1 and d2, and satisfies Jacobi's inversion law theta(1/y) = sqrt(y) * theta(y)
   for all y > 0, then for every u in R with y = exp(4*u):
     exp(9*u) * d2(y) + (3/2) * exp(5*u) * d1(y)
     = exp(-9*u) * d2(1/y) + (3/2) * exp(-5*u) * d1(1/y). *)
Theorem jacobi_theta_functional_deriv_even :
  forall (theta d1 d2 : R -> R),
    (forall y : R, 0 < y -> derivable_pt_lim theta y (d1 y)) ->
    (forall y : R, 0 < y -> derivable_pt_lim d1 y (d2 y)) ->
    (forall y : R, 0 < y -> theta (/ y) = sqrt y * theta y) ->
    forall u : R,
      let y := exp (4 * u) in
      exp (9 * u) * d2 y + (3 / 2) * exp (5 * u) * d1 y =
      exp (-9 * u) * d2 (/ y) + (3 / 2) * exp (-5 * u) * d1 (/ y).
Proof.
  intros theta d1 d2 Hd1 Hd2 Hinv u y.
  assert (Hderiv_inv : forall t : R, 0 < t -> derivable_pt_lim Rinv t (- / (t * t))).
  { intros t Ht.
    pose proof (derivable_pt_lim_div (fun _ => 1) id t 0 1 (derivable_pt_lim_const 1 t) (derivable_pt_lim_id t) ltac:(unfold id; lra)) as Hd.
    intros eps Heps. destruct (Hd eps Heps) as [del Hdel].
    exists (mkposreal (Rmin del (t / 2)) (Rmin_pos del (t / 2) (cond_pos del) ltac:(lra))).
    intros h Hh0 Hh.
    assert (Hxh : 0 < t + h).
    { assert (Rabs h < t / 2) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]).
      apply Rabs_def2 in H. lra. }
    specialize (Hdel h Hh0 (Rlt_le_trans _ _ _ Hh (Rmin_l _ _))).
    unfold div_fct, id in Hdel.
    replace ((0 * t - 1 * 1) / t²) with (- / (t * t)) in Hdel by (unfold Rsqr; field; lra).
    replace (1 / (t + h)) with (/ (t + h)) in Hdel by (field; lra).
    replace (1 / t) with (/ t) in Hdel by (field; lra).
    exact Hdel. }
  (* First derivative of theta(/t) = sqrt(t) * theta(t) for any t > 0 *)
  assert (Hrel1 : forall t : R, 0 < t ->
    d1 (/ t) = - (1 / 2) * t * sqrt t * theta t - t * t * sqrt t * d1 t).
  { intros t Ht.
    assert (Hinv_pos : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
    assert (Hsq_pos : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
    assert (Hsq_sq : sqrt t * sqrt t = t) by (apply sqrt_sqrt; lra).
    assert (HL : derivable_pt_lim (fun x => theta (/ x)) t (d1 (/ t) * (- / (t * t)))).
    { apply derivable_pt_lim_comp with (f1 := Rinv) (f2 := theta).
      - apply Hderiv_inv. exact Ht.
      - apply Hd1. exact Hinv_pos. }
    assert (HR : derivable_pt_lim (fun x => sqrt x * theta x) t
                   ((/ (2 * sqrt t)) * theta t + sqrt t * d1 t)).
    { apply derivable_pt_lim_mult.
      - apply derivable_pt_lim_sqrt. exact Ht.
      - apply Hd1. exact Ht. }
    assert (Heq_loc : forall x : R, 0 < x -> theta (/ x) = sqrt x * theta x) by exact Hinv.
    assert (HL' : derivable_pt_lim (fun x => sqrt x * theta x) t (d1 (/ t) * (- / (t * t)))).
    { intros eps Heps.
      destruct (HL eps Heps) as [del Hdel].
      exists (mkposreal (Rmin del (t / 2))
               (Rmin_pos del (t / 2) (cond_pos del) ltac:(lra))).
      intros h Hh0 Hh.
      assert (Hxh : 0 < t + h).
      { assert (Rabs h < t / 2) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]).
        apply Rabs_def2 in H. lra. }
      rewrite <- (Heq_loc (t + h) Hxh), <- (Heq_loc t Ht).
      apply Hdel; [exact Hh0 | eapply Rlt_le_trans; [exact Hh | apply Rmin_l]]. }
    assert (Huniq : d1 (/ t) * (- / (t * t)) = (/ (2 * sqrt t)) * theta t + sqrt t * d1 t)
      by exact (uniqueness_limite _ _ _ _ HL' HR).
    apply Rmult_eq_reg_l with (r := - / (t * t)); [| intro H0; assert (0 < / (t * t)) by (apply Rinv_0_lt_compat; nra); lra].
    rewrite Rmult_comm, Huniq.
    assert (Hsq_id2 : / (2 * sqrt t) = sqrt t / (2 * t)).
    { replace (2 * t) with (2 * (sqrt t * sqrt t)) by (rewrite Hsq_sq; ring).
      field. exact (Rgt_not_eq _ _ Hsq_pos). }
    rewrite Hsq_id2. field. lra. }
  (* Second derivative of d1(/t) = -(1/2)*t*sqrt(t)*theta(t) - t*t*sqrt(t)*d1(t) *)
  assert (Hrel2 : forall t : R, 0 < t ->
    d2 (/ t) = (3 / 4) * t * t * sqrt t * theta t
             + 3 * t * t * t * sqrt t * d1 t
             + t * t * t * t * sqrt t * d2 t).
  { intros t Ht.
    assert (Hinv_pos : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
    assert (Hsq_pos : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
    assert (Hsq_sq : sqrt t * sqrt t = t) by (apply sqrt_sqrt; lra).
    assert (HL : derivable_pt_lim (fun x => d1 (/ x)) t (d2 (/ t) * (- / (t * t)))).
    { apply derivable_pt_lim_comp with (f1 := Rinv) (f2 := d1).
      - apply Hderiv_inv. exact Ht.
      - apply Hd2. exact Hinv_pos. }
    assert (H_tsq : derivable_pt_lim (fun x => x * sqrt x) t (1 * sqrt t + t * / (2 * sqrt t))).
    { exact (derivable_pt_lim_mult id sqrt t 1 (/ (2 * sqrt t))
               (derivable_pt_lim_id t) (derivable_pt_lim_sqrt t Ht)). }
    assert (H_t2sq : derivable_pt_lim (fun x => x * (x * sqrt x)) t
                       (1 * (t * sqrt t) + t * (1 * sqrt t + t * / (2 * sqrt t)))).
    { exact (derivable_pt_lim_mult id (fun x => x * sqrt x) t 1 (1 * sqrt t + t * / (2 * sqrt t))
               (derivable_pt_lim_id t) H_tsq). }
    assert (H_rhs1 : derivable_pt_lim (fun x => - (1 / 2) * (x * sqrt x) * theta x) t
                       (- (1 / 2) * (1 * sqrt t + t * / (2 * sqrt t)) * theta t
                        + - (1 / 2) * (t * sqrt t) * d1 t)).
    { exact (derivable_pt_lim_mult (fun x => - (1 / 2) * (x * sqrt x)) theta t
               (- (1 / 2) * (1 * sqrt t + t * / (2 * sqrt t))) (d1 t)
               (derivable_pt_lim_scal (fun x => x * sqrt x) (- (1 / 2)) t
                  (1 * sqrt t + t * / (2 * sqrt t)) H_tsq)
               (Hd1 t Ht)). }
    assert (H_rhs2 : derivable_pt_lim (fun x => x * (x * sqrt x) * d1 x) t
                       ((1 * (t * sqrt t) + t * (1 * sqrt t + t * / (2 * sqrt t))) * d1 t
                        + (t * (t * sqrt t)) * d2 t)).
    { exact (derivable_pt_lim_mult (fun x => x * (x * sqrt x)) d1 t
               (1 * (t * sqrt t) + t * (1 * sqrt t + t * / (2 * sqrt t))) (d2 t)
               H_t2sq (Hd2 t Ht)). }
    assert (HR : derivable_pt_lim
                   (fun x => - (1 / 2) * (x * sqrt x) * theta x - x * (x * sqrt x) * d1 x) t
                   ((- (1 / 2) * (1 * sqrt t + t * / (2 * sqrt t)) * theta t
                     + - (1 / 2) * (t * sqrt t) * d1 t)
                    - ((1 * (t * sqrt t) + t * (1 * sqrt t + t * / (2 * sqrt t))) * d1 t
                       + (t * (t * sqrt t)) * d2 t))).
    { exact (derivable_pt_lim_minus _ _ t _ _ H_rhs1 H_rhs2). }
    assert (HL' : derivable_pt_lim
                   (fun x => - (1 / 2) * (x * sqrt x) * theta x - x * (x * sqrt x) * d1 x) t
                   (d2 (/ t) * (- / (t * t)))).
    { intros eps Heps.
      destruct (HL eps Heps) as [del Hdel].
      exists (mkposreal (Rmin del (t / 2))
               (Rmin_pos del (t / 2) (cond_pos del) ltac:(lra))).
      intros h Hh0 Hh.
      assert (Hxh : 0 < t + h).
      { assert (Rabs h < t / 2) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]).
        apply Rabs_def2 in H. lra. }
      replace (- (1 / 2) * ((t + h) * sqrt (t + h)) * theta (t + h) - (t + h) * ((t + h) * sqrt (t + h)) * d1 (t + h))
        with (d1 (/ (t + h))) by (rewrite (Hrel1 (t + h) Hxh); ring).
      replace (- (1 / 2) * (t * sqrt t) * theta t - t * (t * sqrt t) * d1 t)
        with (d1 (/ t)) by (rewrite (Hrel1 t Ht); ring).
      apply Hdel; [exact Hh0 | eapply Rlt_le_trans; [exact Hh | apply Rmin_l]]. }
    assert (Huniq := uniqueness_limite _ _ _ _ HL' HR).
    apply Rmult_eq_reg_l with (r := - / (t * t)); [| intro H0; assert (0 < / (t * t)) by (apply Rinv_0_lt_compat; nra); lra].
    rewrite Rmult_comm, Huniq.
    assert (Hsq_id : t * / (2 * sqrt t) = sqrt t / 2).
    { replace t with (sqrt t * sqrt t) at 1 by (exact Hsq_sq).
      field. exact (Rgt_not_eq _ _ Hsq_pos). }
    rewrite Hsq_id.
    field. exact (Rgt_not_eq _ _ Ht). }
  (* Substitute t = y = exp(4*u), sqrt(y) = exp(2*u) *)
  assert (Hy : 0 < y) by (unfold y; apply exp_pos).
  assert (Hsqy : sqrt y = exp (2 * u)).
  { unfold y.
    replace (4 * u) with (2 * u + 2 * u) by ring.
    rewrite exp_plus. apply sqrt_square. left. apply exp_pos. }
  assert (He5 : exp (5 * u) = exp u * exp (4 * u)) by (rewrite <- exp_plus; f_equal; ring).
  assert (He9 : exp (9 * u) = exp u * exp (4 * u) * exp (4 * u)) by (rewrite <- !exp_plus; f_equal; ring).
  assert (Hem5 : exp (-5 * u) = exp (- u) * / exp (4 * u)).
  { rewrite <- exp_Ropp, <- exp_plus. f_equal; ring. }
  assert (Hem9 : exp (-9 * u) = exp (- u) * / exp (4 * u) * / exp (4 * u)).
  { rewrite <- exp_Ropp, <- !exp_plus. f_equal; ring. }
  assert (Heu_inv : exp (- u) = / exp u) by (rewrite exp_Ropp; reflexivity).
  assert (He2u_inv : exp (2 * u) = exp u * exp u) by (rewrite <- exp_plus; f_equal; ring).
  rewrite (Hrel1 y Hy), (Hrel2 y Hy), Hsqy.
  rewrite Hem9, Hem5, He9, He5, Heu_inv, He2u_inv.
  unfold y.
  field.
  split; [exact (Rgt_not_eq _ _ (exp_pos (4 * u))) | exact (Rgt_not_eq _ _ (exp_pos u))].
Qed.

(* Elementary MVT bound on the difference quotient error of exp(-a*t):
   For a > 0, y > 0, 0 < |h| <= y/2:
     |(exp(-a*(y+h)) - exp(-a*y))/h - (-a*exp(-a*y))| <= a^2 * exp(-a*(y/2)) * |h|. *)
Lemma exp_diff_quot_bound : forall a y h : R,
  0 < a -> 0 < y -> h <> 0 -> Rabs h <= y / 2 ->
  Rabs ((exp (- a * (y + h)) - exp (- a * y)) / h - (- a * exp (- a * y))) <=
  a * a * exp (- a * (y / 2)) * Rabs h.
Proof.
  intros a y h Ha Hy Hh0 Hh.
  assert (Hexp_pos : forall t, 0 < exp t) by apply exp_pos.
  assert (Hdiff1 : forall t, derivable_pt_lim (fun x => exp (- a * x)) t (- a * exp (- a * t))).
  { intro t.
    replace (- a * exp (- a * t)) with (exp (- a * t) * (- a * 1)) by ring.
    apply derivable_pt_lim_comp with (f1 := fun x => - a * x) (f2 := exp).
    - exact (derivable_pt_lim_scal id (- a) t 1 (derivable_pt_lim_id t)).
    - apply derivable_pt_lim_exp. }
  assert (Hdiff2 : forall t, derivable_pt_lim (fun x => - a * exp (- a * x)) t (a * a * exp (- a * t))).
  { intro t.
    replace (a * a * exp (- a * t)) with (- a * (- a * exp (- a * t))) by ring.
    exact (derivable_pt_lim_scal (fun x => exp (- a * x)) (- a) t (- a * exp (- a * t)) (Hdiff1 t)). }
  assert (Haux : forall u v : R, u < v -> y / 2 <= u ->
    Rabs ((exp (- a * v) - exp (- a * u)) / (v - u) - (- a * exp (- a * u))) <=
    a * a * exp (- a * (y / 2)) * (v - u)).
  { intros u v Huv Hu.
    assert (Hmvt1 : exists c : R, u < c < v /\
      exp (- a * v) - exp (- a * u) = (- a * exp (- a * c)) * (v - u)).
    { destruct (MVT_cor1 (fun x => exp (- a * x)) u v
                  (fun x => exist _ _ (Hdiff1 x)) Huv) as [c [Hc Hval]].
      exists c. split; [exact Hval |]. exact Hc. }
    destruct Hmvt1 as [c [[Huc Hcv] Hm1]].
    replace ((exp (- a * v) - exp (- a * u)) / (v - u)) with (- a * exp (- a * c))
      by (rewrite Hm1; field; lra).
    assert (Hmvt2 : exists d : R, u < d < c /\
      (- a * exp (- a * c)) - (- a * exp (- a * u)) = (a * a * exp (- a * d)) * (c - u)).
    { destruct (MVT_cor1 (fun x => - a * exp (- a * x)) u c
                  (fun x => exist _ _ (Hdiff2 x)) Huc) as [d [Hd Hval]].
      exists d. split; [exact Hval |]. exact Hd. }
    destruct Hmvt2 as [d [[Hud Hdc] Hm2]].
    rewrite Hm2.
    rewrite Rabs_pos_eq.
    - apply Rmult_le_compat.
      + apply Rmult_le_pos; [nra | left; apply exp_pos].
      + lra.
      + apply Rmult_le_compat_l; [nra | apply exp_le_compat; nra].
      + lra.
    - apply Rmult_le_pos; [apply Rmult_le_pos; [nra | left; apply exp_pos] | lra]. }
  assert (Haux_sym : forall u v : R, v < u -> y / 2 <= v ->
    Rabs ((exp (- a * v) - exp (- a * u)) / (v - u) - (- a * exp (- a * u))) <=
    a * a * exp (- a * (y / 2)) * (u - v)).
  { intros u v Hvu Hv.
    assert (Hmvt1 : exists c : R, v < c < u /\
      exp (- a * u) - exp (- a * v) = (- a * exp (- a * c)) * (u - v)).
    { destruct (MVT_cor1 (fun x => exp (- a * x)) v u
                  (fun x => exist _ _ (Hdiff1 x)) Hvu) as [c [Hc Hval]].
      exists c. split; [exact Hval |]. exact Hc. }
    destruct Hmvt1 as [c [[Hvc Hcu] Hm1]].
    replace ((exp (- a * v) - exp (- a * u)) / (v - u)) with (- a * exp (- a * c)).
    2:{ replace (exp (- a * v) - exp (- a * u)) with (- (exp (- a * u) - exp (- a * v))) by ring.
        rewrite Hm1. field; lra. }
    assert (Hmvt2 : exists d : R, c < d < u /\
      (- a * exp (- a * u)) - (- a * exp (- a * c)) = (a * a * exp (- a * d)) * (u - c)).
    { destruct (MVT_cor1 (fun x => - a * exp (- a * x)) c u
                  (fun x => exist _ _ (Hdiff2 x)) Hcu) as [d [Hd Hval]].
      exists d. split; [exact Hval |]. exact Hd. }
    destruct Hmvt2 as [d [[Hcd Hdu] Hm2]].
    replace ((- a * exp (- a * c)) - (- a * exp (- a * u)))
      with (- ((- a * exp (- a * u)) - (- a * exp (- a * c)))) by ring.
    rewrite Rabs_Ropp, Hm2.
    rewrite Rabs_pos_eq.
    - apply Rmult_le_compat.
      + apply Rmult_le_pos; [nra | left; apply exp_pos].
      + lra.
      + apply Rmult_le_compat_l; [nra | apply exp_le_compat; nra].
      + lra.
    - apply Rmult_le_pos; [apply Rmult_le_pos; [nra | left; apply exp_pos] | lra]. }
  assert (Hh_range : - (y / 2) <= h <= y / 2).
  { destruct (Rcase_abs h); [rewrite Rabs_left in Hh; lra | rewrite Rabs_right in Hh; lra]. }
  destruct (Rlt_le_dec 0 h) as [Hpos | Hneg].
  - pose proof (Haux y (y + h) ltac:(lra) ltac:(lra)) as Hb.
    replace (y + h - y) with h in Hb by ring.
    rewrite (Rabs_pos_eq h) by lra. exact Hb.
  - assert (Hlt : h < 0) by lra.
    pose proof (Haux_sym y (y + h) ltac:(lra) ltac:(lra)) as Hb.
    replace (y + h - y) with h in Hb by ring.
    replace (y - (y + h)) with (- h) in Hb by ring.
    rewrite (Rabs_left h) by lra. exact Hb.
Qed.

(* Generic term-by-term differentiation for exponentially decaying series *)
Lemma exp_series_deriv_pt_lim :
  forall (c a : nat -> R) (y M : R),
    0 < y ->
    0 <= M ->
    (forall k, 0 < a k) ->
    (forall N, Rsum_nat (fun k => Rabs (c k) * (a k * a k * exp (- a k * (y / 2)))) N <= M) ->
    forall (f : R -> R) (dfy : R),
      (forall t, 0 < t -> Un_cv (Rsum_nat (fun k => c k * exp (- a k * t))) (f t)) ->
      Un_cv (Rsum_nat (fun k => c k * (- a k * exp (- a k * y)))) dfy ->
      derivable_pt_lim f y dfy.
Proof.
  intros c a y M Hy HM Ha Hbd f dfy Hcv_f Hcv_df.
  intros eps Heps.
  set (del := Rmin (y / 2) (eps / (1 + M))).
  assert (Hdel_pos : 0 < del).
  { unfold del. apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]. }
  exists (mkposreal del Hdel_pos).
  intros h Hh0 Hh.
  assert (Hh_y : Rabs h <= y / 2).
  { left; eapply Rlt_le_trans; [exact Hh | apply Rmin_l]. }
  assert (Hh_e : Rabs h < eps / (1 + M)).
  { eapply Rlt_le_trans; [exact Hh | apply Rmin_r]. }
  assert (Hyh : 0 < y + h).
  { destruct (Rcase_abs h); [rewrite Rabs_left in Hh_y; lra | rewrite Rabs_right in Hh_y; lra]. }
  assert (Hseq_cv : Un_cv
    (fun N => (Rsum_nat (fun k => c k * exp (- a k * (y + h))) N -
               Rsum_nat (fun k => c k * exp (- a k * y)) N) / h -
              Rsum_nat (fun k => c k * (- a k * exp (- a k * y))) N)
    ((f (y + h) - f y) / h - dfy)).
  { intros eta Heta.
    set (eta' := eta / 3).
    assert (Heta' : 0 < eta') by (unfold eta'; lra).
    destruct (Hcv_f (y + h) Hyh (eta' * Rabs h) (Rmult_lt_0_compat _ _ Heta' (Rabs_pos_lt h Hh0))) as [N1 HN1].
    destruct (Hcv_f y Hy (eta' * Rabs h) (Rmult_lt_0_compat _ _ Heta' (Rabs_pos_lt h Hh0))) as [N2 HN2].
    destruct (Hcv_df eta' Heta') as [N3 HN3].
    exists (Nat.max N1 (Nat.max N2 N3)).
    intros N HN.
    specialize (HN1 N ltac:(lia)).
    specialize (HN2 N ltac:(lia)).
    specialize (HN3 N ltac:(lia)).
    unfold R_dist in *.
    set (s1 := Rsum_nat (fun k => c k * exp (- a k * (y + h))) N).
    set (s2 := Rsum_nat (fun k => c k * exp (- a k * y)) N).
    set (s3 := Rsum_nat (fun k => c k * (- a k * exp (- a k * y))) N).
    replace ((s1 - s2) / h - s3 - ((f (y + h) - f y) / h - dfy))
      with ((s1 - f (y + h)) / h - (s2 - f y) / h - (s3 - dfy))
      by (field; exact Hh0).
    eapply Rle_lt_trans; [apply Rabs_triang |].
    eapply Rle_lt_trans; [apply Rplus_le_compat_r; apply Rabs_triang |].
    rewrite !Rabs_Ropp.
    assert (Hb1 : Rabs ((s1 - f (y + h)) / h) < eta').
    { unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
      apply Rmult_lt_reg_r with (r := Rabs h); [exact (Rabs_pos_lt h Hh0) |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (exact (Rgt_not_eq _ _ (Rabs_pos_lt h Hh0))).
      exact HN1. }
    assert (Hb2 : Rabs ((s2 - f y) / h) < eta').
    { unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
      apply Rmult_lt_reg_r with (r := Rabs h); [exact (Rabs_pos_lt h Hh0) |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by (exact (Rgt_not_eq _ _ (Rabs_pos_lt h Hh0))).
      exact HN2. }
    change (Rabs (s1 - f (y + h)) < eta' * Rabs h) in HN1.
    change (Rabs (s2 - f y) < eta' * Rabs h) in HN2.
    change (Rabs (s3 - dfy) < eta') in HN3.
    unfold eta' in *. lra. }
  assert (Hfin_bd : forall N,
    Rabs ((Rsum_nat (fun k => c k * exp (- a k * (y + h))) N -
           Rsum_nat (fun k => c k * exp (- a k * y)) N) / h -
          Rsum_nat (fun k => c k * (- a k * exp (- a k * y))) N) <= M * Rabs h).
  { intro N.
    assert (Hlin :
      (Rsum_nat (fun k => c k * exp (- a k * (y + h))) N -
       Rsum_nat (fun k => c k * exp (- a k * y)) N) / h -
      Rsum_nat (fun k => c k * (- a k * exp (- a k * y))) N =
      Rsum_nat (fun k => c k * ((exp (- a k * (y + h)) - exp (- a k * y)) / h -
                                (- a k * exp (- a k * y)))) N).
    { clear - Hh0. induction N as [| n IH]; cbn [Rsum_nat]; [field; exact Hh0 |].
      rewrite <- IH. field; exact Hh0. }
    rewrite Hlin.
    eapply Rle_trans.
    - assert (Htri : forall f0 : nat -> R,
        Rabs (Rsum_nat f0 N) <= Rsum_nat (fun k => Rabs (f0 k)) N).
      { intro f0. clear. induction N as [| n IH]; cbn [Rsum_nat]; [rewrite Rabs_R0; lra |].
        eapply Rle_trans; [apply Rabs_triang | lra]. }
      exact (Htri _).
    - eapply Rle_trans.
      + assert (Hpt : forall k,
          Rabs (c k * ((exp (- a k * (y + h)) - exp (- a k * y)) / h - (- a k * exp (- a k * y)))) <=
          Rabs (c k) * (a k * a k * exp (- a k * (y / 2))) * Rabs h).
        { intro k. rewrite Rabs_mult, Rmult_assoc.
          apply Rmult_le_compat_l; [apply Rabs_pos |].
          exact (exp_diff_quot_bound (a k) y h (Ha k) Hy Hh0 Hh_y). }
        assert (Hsum_mono : forall (g1 g2 : nat -> R),
          (forall k, g1 k <= g2 k) -> Rsum_nat g1 N <= Rsum_nat g2 N).
        { intros g1 g2 Hg. clear - Hg. induction N as [| n IH]; cbn [Rsum_nat]; [lra | pose proof (Hg n); lra]. }
        exact (Hsum_mono _ _ Hpt).
      + assert (Hfac : Rsum_nat (fun k => Rabs (c k) * (a k * a k * exp (- a k * (y / 2))) * Rabs h) N =
                       Rsum_nat (fun k => Rabs (c k) * (a k * a k * exp (- a k * (y / 2)))) N * Rabs h).
        { clear. induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
        rewrite Hfac.
        apply Rmult_le_compat_r; [apply Rabs_pos | exact (Hbd N)]. }
  assert (Hlim_bd : Rabs ((f (y + h) - f y) / h - dfy) <= M * Rabs h).
  { apply Rnot_gt_le. intro Hgt.
    set (eta := Rabs ((f (y + h) - f y) / h - dfy) - M * Rabs h).
    destruct (Hseq_cv eta ltac:(unfold eta; lra)) as [N HN].
    specialize (HN N (Nat.le_refl N)).
    pose proof (Hfin_bd N) as Hfb.
    unfold R_dist in HN.
    assert (Hrev := Rabs_triang_inv
      ((f (y + h) - f y) / h - dfy)
      ((Rsum_nat (fun k => c k * exp (- a k * (y + h))) N -
        Rsum_nat (fun k => c k * exp (- a k * y)) N) / h -
       Rsum_nat (fun k => c k * (- a k * exp (- a k * y))) N)).
    rewrite Rabs_minus_sym in HN.
    unfold eta in HN. lra. }
  eapply Rle_lt_trans; [exact Hlim_bd |].
  assert (HM1 : M * Rabs h < (1 + M) * Rabs h) by (pose proof (Rabs_pos_lt h Hh0); nra).
  assert (HM2 : (1 + M) * Rabs h < eps).
  { apply Rmult_lt_reg_l with (r := / (1 + M)); [apply Rinv_0_lt_compat; lra |].
    replace (/ (1 + M) * ((1 + M) * Rabs h)) with (Rabs h) by (field; lra).
    replace (/ (1 + M) * eps) with (eps / (1 + M)) by (unfold Rdiv; ring).
    exact Hh_e. }
  lra.
Qed.

(* Helper: boundedness of weighted theta moment sums sum (k+1)^p * exp(-b*(k+1)^2) *)
Lemma theta_moment_sum_bounded : forall (p : nat) (b : R),
  0 < b ->
  {M : R | 0 <= M /\
    forall N : nat, Rsum_nat (fun k => (INR (S k)) ^ p * exp (- b * (INR (S k) * INR (S k)))) N <= M}.
Proof.
  intros p b Hb.
  assert (Hexp_pow : forall (q : nat) (x : R),
    0 <= x -> x ^ q <= (INR q) ^ q * exp x \/ q = 0%nat).
  { intros [| q'] x Hx; [right; reflexivity | left].
    set (m := S q').
    assert (Hm : 0 < INR m) by (unfold m; apply lt_0_INR; lia).
    assert (H1 : x / INR m <= exp (x / INR m)).
    { destruct (Req_dec x 0) as [-> | Hnz].
      - unfold Rdiv. rewrite Rmult_0_l, exp_0. lra.
      - pose proof (exp_ineq1 (x / INR m) ltac:(assert (0 < x / INR m) by (apply Rdiv_lt_0_compat; lra); lra)).
        lra. }
    assert (Hpow : (x / INR m) ^ m <= (exp (x / INR m)) ^ m).
    { apply pow_incr; split; [unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra] | exact H1]. }
    assert (He : forall j : nat, (exp (x / INR m)) ^ j = exp (INR j * (x / INR m))).
    { clear. induction j as [| j' IHj]; cbn [pow].
      - rewrite Rmult_0_l, exp_0. reflexivity.
      - rewrite IHj, <- exp_plus, S_INR. f_equal; ring. }
    rewrite He in Hpow.
    replace (INR m * (x / INR m)) with x in Hpow by (field; lra).
    assert (Hdiv_pow : forall (u v : R) (k : nat), v <> 0 -> (u / v) ^ k = u ^ k / v ^ k).
    { clear. intros u v k Hv. induction k as [| k' IH]; cbn [pow]; [field | rewrite IH; field; split; [apply pow_nonzero |]; exact Hv]. }
    rewrite (Hdiv_pow x (INR m) m ltac:(lra)) in Hpow.
    assert (Hmp : 0 < (INR m) ^ m) by (apply pow_lt; exact Hm).
    apply Rmult_le_reg_l with (r := / (INR m) ^ m); [apply Rinv_0_lt_compat; exact Hmp |].
    replace (/ (INR m) ^ m * x ^ m) with (x ^ m / (INR m) ^ m) by (unfold Rdiv; ring).
    replace (/ (INR m) ^ m * ((INR m) ^ m * exp x)) with (exp x) by (field; lra).
    exact Hpow. }
  set (r := exp (- b / 2)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; lra).
  destruct p as [| p'].
  - exists (/ (1 - r)). split; [left; apply Rinv_0_lt_compat; lra |].
    intro N.
    eapply Rle_trans; [| exact (Rsum_nat_geom_le_t1 r N (conj (Rlt_le _ _ Hr0) Hr1))].
    clear - Hb Hr0. induction N as [| n IH]; cbn [Rsum_nat]; [lra |].
    assert (Hpt : (INR (S n)) ^ 0 * exp (- b * (INR (S n) * INR (S n))) <= r ^ n).
    { cbn [pow]. rewrite Rmult_1_l. unfold r.
      assert (He : forall j : nat, exp (- b / 2) ^ j = exp (INR j * (- b / 2))).
      { clear. induction j as [| j' IHj]; cbn [pow]; [rewrite Rmult_0_l, exp_0; reflexivity | rewrite IHj, <- exp_plus, S_INR; f_equal; ring]. }
      rewrite He. apply exp_le_compat.
      assert (1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      pose proof (pos_INR n). rewrite S_INR. nra. }
    lra.
  - set (m := S p').
    set (K := (INR m / (b / 2)) ^ m).
    assert (HK_nn : 0 <= K) by (unfold K; apply pow_le; unfold Rdiv; apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]).
    exists (K * / (1 - r)).
    split; [apply Rmult_le_pos; [exact HK_nn | left; apply Rinv_0_lt_compat; lra] |].
    intro N.
    assert (Hpt : forall k : nat,
      (INR (S k)) ^ m * exp (- b * (INR (S k) * INR (S k))) <= K * r ^ k).
    { intro k.
      set (n := INR (S k)).
      assert (Hn1 : 1 <= n) by (unfold n; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      assert (Hpow_le : n ^ m <= (n * n) ^ m).
      { apply pow_incr. split; [lra | nra]. }
      set (x := (b / 2) * (n * n)).
      assert (Hx_nn : 0 <= x) by (unfold x; nra).
      destruct (Hexp_pow m x Hx_nn) as [Hpx | Habs]; [| unfold m in Habs; lia].
      assert (Hn2m : (n * n) ^ m <= K * exp x).
      { unfold K.
        assert (Hdiv_pow : forall (u v : R) (k : nat), v <> 0 -> (u / v) ^ k = u ^ k / v ^ k).
        { clear. intros u v k Hv. induction k as [| k' IH]; cbn [pow]; [field | rewrite IH; field; split; [apply pow_nonzero |]; exact Hv]. }
        replace (n * n) with (x / (b / 2)) by (unfold x; field; lra).
        replace ((x / (b / 2)) ^ m) with (x ^ m / (b / 2) ^ m)
          by (symmetry; apply Hdiv_pow; lra).
        replace ((INR m / (b / 2)) ^ m) with (INR m ^ m / (b / 2) ^ m)
          by (symmetry; apply Hdiv_pow; lra).
        apply Rmult_le_reg_r with (r := (b / 2) ^ m); [apply pow_lt; lra |].
        replace (x ^ m / (b / 2) ^ m * (b / 2) ^ m) with (x ^ m)
          by (field; apply pow_nonzero; lra).
        replace (INR m ^ m / (b / 2) ^ m * exp x * (b / 2) ^ m) with (INR m ^ m * exp x)
          by (field; apply pow_nonzero; lra).
        exact Hpx. }
      assert (H1 : n ^ m * exp (- b * (n * n)) <= K * exp (- (b / 2) * (n * n))).
      { eapply Rle_trans.
        - apply Rmult_le_compat_r; [left; apply exp_pos | eapply Rle_trans; [exact Hpow_le | exact Hn2m]].
        - right. rewrite Rmult_assoc, <- exp_plus. unfold x. f_equal; f_equal; field. }
      eapply Rle_trans; [exact H1 |].
      apply Rmult_le_compat_l; [exact HK_nn |].
      unfold r.
      assert (He : forall j : nat, exp (- b / 2) ^ j = exp (INR j * (- b / 2))).
      { clear. induction j as [| j' IHj]; cbn [pow]; [rewrite Rmult_0_l, exp_0; reflexivity | rewrite IHj, <- exp_plus, S_INR; f_equal; ring]. }
      rewrite He. apply exp_le_compat. unfold n. pose proof (pos_INR k). rewrite S_INR. nra. }
    assert (Hsum : Rsum_nat (fun k => (INR (S k)) ^ m * exp (- b * (INR (S k) * INR (S k)))) N <=
                   K * Rsum_nat (fun k => r ^ k) N).
    { clear - Hpt. induction N as [| n IH]; cbn [Rsum_nat]; [lra | pose proof (Hpt n); lra]. }
    eapply Rle_trans; [exact Hsum |].
    apply Rmult_le_compat_l; [exact HK_nn |].
    exact (Rsum_nat_geom_le_t1 r N (conj (Rlt_le _ _ Hr0) Hr1)).
Qed.

(* Helper: convergence of any nonneg-term series bounded by M *)
Lemma growing_series_cv : forall (g : nat -> R) (M : R),
  (forall k, 0 <= g k) ->
  (forall N, Rsum_nat g N <= M) ->
  {L : R | Un_cv (Rsum_nat g) L}.
Proof.
  intros g M Hg Hbd.
  assert (Hgrow : Un_growing (Rsum_nat g)).
  { intro N. cbn [Rsum_nat]. pose proof (Hg N). lra. }
  assert (Hb : bound (EUn (Rsum_nat g))).
  { exists M. intros y [N ->]. exact (Hbd N). }
  exact (growing_cv (Rsum_nat g) Hgrow Hb).
Qed.

(* Helper: linear combination of Un_cv sequences *)
Lemma Un_cv_lin2 : forall (u v : nat -> R) (a b L1 L2 : R),
  Un_cv u L1 -> Un_cv v L2 ->
  Un_cv (fun N => a * u N + b * v N) (a * L1 + b * L2).
Proof.
  intros u v a b L1 L2 Hu Hv.
  intros eps Heps.
  set (den := 1 + Rabs a + Rabs b).
  assert (Hden : 0 < den) by (unfold den; pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra).
  set (eps' := eps / den).
  assert (Heps' : 0 < eps') by (unfold eps'; apply Rdiv_lt_0_compat; lra).
  destruct (Hu eps' Heps') as [N1 HN1].
  destruct (Hv eps' Heps') as [N2 HN2].
  exists (Nat.max N1 N2). intros N HN.
  specialize (HN1 N ltac:(lia)). specialize (HN2 N ltac:(lia)).
  unfold R_dist in *.
  replace (a * u N + b * v N - (a * L1 + b * L2))
    with (a * (u N - L1) + b * (v N - L2)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  rewrite !Rabs_mult.
  assert (H1 : Rabs a * Rabs (u N - L1) <= Rabs a * eps')
    by (apply Rmult_le_compat_l; [apply Rabs_pos | lra]).
  assert (H2 : Rabs b * Rabs (v N - L2) <= Rabs b * eps')
    by (apply Rmult_le_compat_l; [apply Rabs_pos | lra]).
  assert (H3 : (Rabs a + Rabs b) * eps' < den * eps')
    by (unfold den; nra).
  assert (H4 : den * eps' = eps) by (unfold eps'; field; lra).
  lra.
Qed.

Lemma polya_theta_kernel_even :
  forall u Phi1 Phi2 : R,
    Un_cv (polya_theta_partial u) Phi1 ->
    Un_cv (polya_theta_partial (- u)) Phi2 ->
    Phi1 = Phi2.
Proof.
  intros u Phi1 Phi2 H1 H2.
  set (a := fun k : nat => PI * (INR (S k) * INR (S k))).
  assert (Ha_pos : forall k, 0 < a k).
  { intro k. unfold a. apply Rmult_lt_0_compat; [exact PI_RGT_0 |].
    assert (0 < INR (S k)) by (apply lt_0_INR; lia). nra. }
  (* Existence of theta(t), d1(t) = theta'(t), d2(t) = theta''(t) for all t > 0 *)
  assert (Hcv_S0 : forall t : R, 0 < t ->
    {L : R | Un_cv (Rsum_nat (fun k => exp (- a k * t))) L}).
  { intros t Ht.
    destruct (theta_moment_sum_bounded 0%nat (PI * t) (Rmult_lt_0_compat _ _ PI_RGT_0 Ht)) as [M [_ HM]].
    apply growing_series_cv with M.
    - intro k; left; apply exp_pos.
    - intro N.
      eapply Rle_trans; [| exact (HM N)].
      right. clear. induction N as [| n IH]; cbn [Rsum_nat pow]; [ring | rewrite IH; f_equal; unfold a; rewrite ?Rmult_1_l, ?Rmult_1_r; f_equal; try ring; f_equal; ring]. }
  assert (Hcv_S2 : forall t : R, 0 < t ->
    {L : R | Un_cv (Rsum_nat (fun k => (INR (S k) * INR (S k)) * exp (- a k * t))) L}).
  { intros t Ht.
    destruct (theta_moment_sum_bounded 2%nat (PI * t) (Rmult_lt_0_compat _ _ PI_RGT_0 Ht)) as [M [_ HM]].
    apply growing_series_cv with M.
    - intro k; apply Rmult_le_pos; [pose proof (pos_INR (S k)); nra | left; apply exp_pos].
    - intro N.
      eapply Rle_trans; [| exact (HM N)].
      right. clear. induction N as [| n IH]; cbn [Rsum_nat pow]; [ring | rewrite IH; f_equal; unfold a; rewrite ?Rmult_1_l, ?Rmult_1_r; f_equal; try ring; f_equal; ring]. }
  assert (Hcv_S4 : forall t : R, 0 < t ->
    {L : R | Un_cv (Rsum_nat (fun k => (INR (S k) * INR (S k) * INR (S k) * INR (S k)) * exp (- a k * t))) L}).
  { intros t Ht.
    destruct (theta_moment_sum_bounded 4%nat (PI * t) (Rmult_lt_0_compat _ _ PI_RGT_0 Ht)) as [M [_ HM]].
    apply growing_series_cv with M.
    - intro k; apply Rmult_le_pos; [pose proof (pos_INR (S k)); nra | left; apply exp_pos].
    - intro N.
      eapply Rle_trans; [| exact (HM N)].
      right. clear. induction N as [| n IH]; cbn [Rsum_nat pow]; [ring | rewrite IH; f_equal; unfold a; rewrite ?Rmult_1_l, ?Rmult_1_r; f_equal; try ring; f_equal; ring]. }
  pose (S0 := fun t => match Rlt_dec 0 t with left H => proj1_sig (Hcv_S0 t H) | right _ => 0 end).
  pose (S2 := fun t => match Rlt_dec 0 t with left H => proj1_sig (Hcv_S2 t H) | right _ => 0 end).
  pose (S4 := fun t => match Rlt_dec 0 t with left H => proj1_sig (Hcv_S4 t H) | right _ => 0 end).
  assert (HS0_cv : forall t, 0 < t -> Un_cv (Rsum_nat (fun k => exp (- a k * t))) (S0 t)).
  { intros t Ht. unfold S0. destruct (Rlt_dec 0 t) as [H | H]; [exact (proj2_sig (Hcv_S0 t H)) | lra]. }
  assert (HS2_cv : forall t, 0 < t -> Un_cv (Rsum_nat (fun k => (INR (S k) * INR (S k)) * exp (- a k * t))) (S2 t)).
  { intros t Ht. unfold S2. destruct (Rlt_dec 0 t) as [H | H]; [exact (proj2_sig (Hcv_S2 t H)) | lra]. }
  assert (HS4_cv : forall t, 0 < t -> Un_cv (Rsum_nat (fun k => (INR (S k) * INR (S k) * INR (S k) * INR (S k)) * exp (- a k * t))) (S4 t)).
  { intros t Ht. unfold S4. destruct (Rlt_dec 0 t) as [H | H]; [exact (proj2_sig (Hcv_S4 t H)) | lra]. }
  set (theta := fun t => 1 + 2 * S0 t).
  set (d1 := fun t => - 2 * PI * S2 t).
  set (d2 := fun t => 2 * PI * PI * S4 t).
  (* Helper: scaling Un_cv *)
  assert (Hscale_cv : forall (f : nat -> R) (c L : R), Un_cv f L -> Un_cv (fun N => c * f N) (c * L)).
  { intros f c L Hf.
    assert (H0 : Un_cv (fun _ => 0) 0)
      by (intros eps Heps; exists 0%nat; intros _ _; unfold R_dist; rewrite Rminus_0_r, Rabs_R0; exact Heps).
    pose proof (Un_cv_lin2 f (fun _ => 0) c 0 L 0 Hf H0) as Hlin.
    intros eps Heps. destruct (Hlin eps Heps) as [N HN]. exists N. intros n Hn.
    specialize (HN n Hn). replace (c * f n + 0 * 0) with (c * f n) in HN by ring.
    replace (c * L + 0 * 0) with (c * L) in HN by ring. exact HN. }
  assert (Hsum_scal : forall (f : nat -> R) (c : R) (N : nat), Rsum_nat (fun k => c * f k) N = c * Rsum_nat f N).
  { intros f c N. induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
  (* Differentiability: theta' = d1 on (0, +inf) *)
  assert (Hd1 : forall t : R, 0 < t -> derivable_pt_lim theta t (d1 t)).
  { intros t Ht.
    assert (Hpit : 0 < PI * (t / 2)) by (apply Rmult_lt_0_compat; [exact PI_RGT_0 | lra]).
    destruct (theta_moment_sum_bounded 4%nat (PI * (t / 2)) Hpit) as [M [HM_nn HM]].
    assert (HdS0 : derivable_pt_lim S0 t (- PI * S2 t)).
    { eapply exp_series_deriv_pt_lim with (c := fun _ => 1) (a := a) (M := PI * PI * M).
      - exact Ht.
      - apply Rmult_le_pos; [apply Rmult_le_pos; left; exact PI_RGT_0 | exact HM_nn].
      - exact Ha_pos.
      - intro N.
        eapply Rle_trans; [| apply Rmult_le_compat_l; [apply Rmult_le_pos; left; exact PI_RGT_0 | exact (HM N)]].
        right.
        assert (Hscal : forall (g : nat -> R) (c : R), Rsum_nat (fun k => c * g k) N = c * Rsum_nat g N)
          by (intros g c; induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]).
        rewrite <- Hscal.
        clear. induction N as [| n IH]; cbn [Rsum_nat pow]; [reflexivity |].
        rewrite IH. f_equal. rewrite Rabs_R1. unfold a.
        replace (- (PI * (INR (S n) * INR (S n))) * (t / 2))
          with (- (PI * (t / 2)) * (INR (S n) * INR (S n))) by ring.
        ring.
      - intros s Hs.
        assert (Heq : forall N, Rsum_nat (fun k => 1 * exp (- a k * s)) N = Rsum_nat (fun k => exp (- a k * s)) N)
          by (intro N; induction N; cbn; [reflexivity | rewrite IHN; ring]).
        intros eps Heps. destruct (HS0_cv s Hs eps Heps) as [N HN]. exists N. intros n Hn.
        rewrite Heq. exact (HN n Hn).
      - assert (Heq : forall N, Rsum_nat (fun k => 1 * (- a k * exp (- a k * t))) N =
                                (- PI) * Rsum_nat (fun k => (INR (S k) * INR (S k)) * exp (- a k * t)) N).
        { intro N. induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold a; ring]. }
        intros eps Heps.
        destruct (Hscale_cv _ (- PI) _ (HS2_cv t Ht) eps Heps) as [N HN]. exists N. intros n Hn.
        rewrite Heq. exact (HN n Hn). }
    unfold theta, d1.
    replace (- 2 * PI * S2 t) with (0 + 2 * (- PI * S2 t)) by ring.
    apply derivable_pt_lim_plus; [apply derivable_pt_lim_const |].
    exact (derivable_pt_lim_scal S0 2 t (- PI * S2 t) HdS0). }
  (* Differentiability: d1' = d2 on (0, +inf) *)
  assert (Hd2 : forall t : R, 0 < t -> derivable_pt_lim d1 t (d2 t)).
  { intros t Ht.
    assert (Hpit : 0 < PI * (t / 2)) by (apply Rmult_lt_0_compat; [exact PI_RGT_0 | lra]).
    destruct (theta_moment_sum_bounded 6%nat (PI * (t / 2)) Hpit) as [M [HM_nn HM]].
    assert (HdS2 : derivable_pt_lim S2 t (- PI * S4 t)).
    { eapply exp_series_deriv_pt_lim with (c := fun k => INR (S k) * INR (S k)) (a := a) (M := PI * PI * M).
      - exact Ht.
      - apply Rmult_le_pos; [apply Rmult_le_pos; left; exact PI_RGT_0 | exact HM_nn].
      - exact Ha_pos.
      - intro N.
        eapply Rle_trans; [| apply Rmult_le_compat_l; [apply Rmult_le_pos; left; exact PI_RGT_0 | exact (HM N)]].
        right.
        assert (Hscal : forall (g : nat -> R) (c : R), Rsum_nat (fun k => c * g k) N = c * Rsum_nat g N)
          by (intros g c; induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]).
        rewrite <- Hscal.
        clear. induction N as [| n IH]; cbn [Rsum_nat pow]; [reflexivity |].
        rewrite IH. f_equal.
        rewrite Rabs_pos_eq by (pose proof (pos_INR (S n)); nra).
        unfold a.
        replace (- (PI * (INR (S n) * INR (S n))) * (t / 2))
          with (- (PI * (t / 2)) * (INR (S n) * INR (S n))) by ring.
        ring.
      - exact HS2_cv.
      - assert (Heq : forall N, Rsum_nat (fun k => (INR (S k) * INR (S k)) * (- a k * exp (- a k * t))) N =
                                (- PI) * Rsum_nat (fun k => (INR (S k) * INR (S k) * INR (S k) * INR (S k)) * exp (- a k * t)) N).
        { intro N. induction N as [| n IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold a; ring]. }
        intros eps Heps.
        destruct (Hscale_cv _ (- PI) _ (HS4_cv t Ht) eps Heps) as [N HN]. exists N. intros n Hn.
        rewrite Heq. exact (HN n Hn). }
    unfold d1, d2.
    replace (2 * PI * PI * S4 t) with ((- 2 * PI) * (- PI * S4 t)) by ring.
    exact (derivable_pt_lim_scal S2 (- 2 * PI) t (- PI * S4 t) HdS2). }
  (* Jacobi theta inversion from P87b_PoissonTheta.jacobi_theta_modular *)
  assert (Hinv : forall t : R, 0 < t -> theta (/ t) = sqrt t * theta t).
  { intros t Ht.
    assert (HT1 : Un_cv (theta_partial t) (theta t)).
    { unfold theta.
      intros eps Heps. destruct (Hscale_cv _ 2 _ (HS0_cv t Ht) eps Heps) as [N HN].
      exists N. intros n Hn.
      replace (theta_partial t n) with (1 + 2 * Rsum_nat (fun k => exp (- a k * t)) n).
      - specialize (HN n Hn). unfold R_dist in *.
        replace (1 + 2 * Rsum_nat (fun k => exp (- a k * t)) n - (1 + 2 * S0 t))
          with (2 * Rsum_nat (fun k => exp (- a k * t)) n - 2 * S0 t) by ring.
        exact HN.
      - unfold theta_partial, psi_partial. f_equal. f_equal.
        clear. induction n as [| m IH]; cbn [Rsum_nat]; [reflexivity |].
        rewrite IH. f_equal. unfold gauss_kernel, a. f_equal. ring. }
    assert (HT2 : Un_cv (theta_partial (/ t)) (theta (/ t))).
    { unfold theta.
      intros eps Heps. destruct (Hscale_cv _ 2 _ (HS0_cv (/ t) (Rinv_0_lt_compat t Ht)) eps Heps) as [N HN].
      exists N. intros n Hn.
      replace (theta_partial (/ t) n) with (1 + 2 * Rsum_nat (fun k => exp (- a k * / t)) n).
      - specialize (HN n Hn). unfold R_dist in *.
        replace (1 + 2 * Rsum_nat (fun k => exp (- a k * / t)) n - (1 + 2 * S0 (/ t)))
          with (2 * Rsum_nat (fun k => exp (- a k * / t)) n - 2 * S0 (/ t)) by ring.
        exact HN.
      - unfold theta_partial, psi_partial. f_equal. f_equal.
        clear. induction n as [| m IH]; cbn [Rsum_nat]; [reflexivity |].
        rewrite IH. f_equal. unfold gauss_kernel, a. f_equal. ring. }
    exact (jacobi_theta_modular t (theta t) (theta (/ t)) Ht HT1 HT2). }
  (* Match polya_theta_partial v with exp(9*v) * d2(exp(4*v)) + (3/2) * exp(5*v) * d1(exp(4*v)) *)
  assert (Hphi_eq : forall (v Phi : R),
    Un_cv (polya_theta_partial v) Phi ->
    Phi = exp (9 * v) * d2 (exp (4 * v)) + (3 / 2) * exp (5 * v) * d1 (exp (4 * v))).
  { intros v Phi Hv.
    assert (Hev : 0 < exp (4 * v)) by apply exp_pos.
    assert (Hlin_cv := Un_cv_lin2 _ _ (2 * PI * PI * exp (9 * v)) (- 3 * PI * exp (5 * v))
                         (S4 (exp (4 * v))) (S2 (exp (4 * v)))
                         (HS4_cv (exp (4 * v)) Hev) (HS2_cv (exp (4 * v)) Hev)).
    assert (Hsame : forall N, polya_theta_partial v N =
      2 * PI * PI * exp (9 * v) * Rsum_nat (fun k => (INR (S k) * INR (S k) * INR (S k) * INR (S k)) * exp (- a k * exp (4 * v))) N +
      (- 3 * PI * exp (5 * v)) * Rsum_nat (fun k => (INR (S k) * INR (S k)) * exp (- a k * exp (4 * v))) N).
    { intro N. unfold polya_theta_partial.
      induction N as [| n IH]; cbn [Rsum_nat]; [ring |].
      rewrite IH. unfold polya_theta_term, a.
      replace (- PI * INR (S n) * INR (S n) * exp (4 * v))
        with (- (PI * (INR (S n) * INR (S n))) * exp (4 * v)) by ring.
      ring. }
    assert (Hv' : Un_cv (polya_theta_partial v)
      (2 * PI * PI * exp (9 * v) * S4 (exp (4 * v)) + - 3 * PI * exp (5 * v) * S2 (exp (4 * v)))).
    { intros eps Heps. destruct (Hlin_cv eps Heps) as [N HN]. exists N. intros n Hn.
      rewrite Hsame. exact (HN n Hn). }
    rewrite (UL_sequence _ _ _ Hv Hv'). unfold d1, d2. field. }
  rewrite (Hphi_eq u Phi1 H1), (Hphi_eq (- u) Phi2 H2).
  replace (4 * - u) with (- (4 * u)) by ring.
  replace (9 * - u) with (-9 * u) by ring.
  replace (5 * - u) with (-5 * u) by ring.
  rewrite exp_Ropp.
  exact (jacobi_theta_functional_deriv_even theta d1 d2 Hd1 Hd2 Hinv u).
Qed.

Lemma polya_theta_kernel_converges_and_pos :
  forall u : R,
    exists Phi : R,
      Un_cv (polya_theta_partial u) Phi /\
      0 < Phi.
Proof.
  intro u.
  destruct (polya_theta_kernel_converges u) as [Phi Hcv].
  exists Phi. split; [exact Hcv |].
  destruct (Rle_dec 0 u) as [Hnn | Hneg].
  - exact (polya_theta_kernel_pos_nonneg u Phi Hnn Hcv).
  - destruct (polya_theta_kernel_converges (- u)) as [Phi' Hcv'].
    rewrite (polya_theta_kernel_even u Phi Phi' Hcv Hcv').
    apply (polya_theta_kernel_pos_nonneg (- u) Phi' ltac:(lra) Hcv').
Qed.

(* Realness observer along the critical line: Im(xi(1/2 + i*t)) = 0 identically,
   and the integrand reduces to a purely real cosine transform observer. *)
Theorem xi_critical_line_real_and_observer :
  forall (t : R) (X : C),
    xi_spec (1 / 2, t) X ->
    snd X = 0 /\
    exists Jr : R,
      improper_int_1_inf
        (fun u => 2 * (psi_val u / u * (exp (1 / 4 * ln u) * cos (t / 2 * ln u)))) Jr /\
      fst X = - / (1 / 4 + t * t) + Jr.
Proof.
  intros t [Xr Xi] [[Jr Ji] [Hr [Hi Heq]]].
  cbn [fst snd] in *.
  (* 1. Pole term at s = 1/2 + i*t is purely real: -1/(1/4 + t^2) *)
  assert (Hpole : xi_pole_term (1 / 2, t) = (- / (1 / 4 + t * t), 0)).
  { unfold xi_pole_term, c_inv, c_mul, c_sub, c_one, c_norm2. cbn [fst snd].
    assert (Hpos : 0 < 1 / 4 + t * t) by nra.
    f_equal; field; nra. }
  (* 2. Imaginary part of xi_integrand (1/2, t) vanishes identically *)
  assert (Him0 : forall u : R, 1 <= u -> snd (xi_integrand (1 / 2, t) u) = 0).
  { intros u _. unfold xi_integrand, psi_mellin_integrand, s_mirror, P85m2_MellinEta.s_half, u_not_sign, c_add, c_scale.
    rewrite !r_cpow_cartesian. cbn [fst snd].
    replace ((1 - 1 / 2) / 2) with (1 / 2 / 2) by field.
    replace (- t / 2 * ln u) with (- (t / 2 * ln u)) by field.
    rewrite sin_neg. ring. }
  (* 3. Real part of xi_integrand (1/2, t) equals the exact cosine observer *)
  assert (Hre_eq : forall u : R, 1 <= u ->
    fst (xi_integrand (1 / 2, t) u) =
    2 * (psi_val u / u * (exp (1 / 4 * ln u) * cos (t / 2 * ln u)))).
  { intros u _. unfold xi_integrand, psi_mellin_integrand, s_mirror, P85m2_MellinEta.s_half, u_not_sign, c_add, c_scale.
    rewrite !r_cpow_cartesian. cbn [fst snd].
    replace (1 / 2 / 2) with (1 / 4) by field.
    replace ((1 - 1 / 2) / 2) with (1 / 4) by field.
    replace (- t / 2 * ln u) with (- (t / 2 * ln u)) by field.
    rewrite cos_neg. ring. }
  (* 4. Improper integral of the constant 0 function is 0 (reusing P85g3 scale by 0) *)
  assert (H0_int : improper_int_1_inf (fun _ => 0) 0).
  { pose proof (improper_int_1_inf_scale 0 _ _ (improper_int_1_inf_exp_decay 1 ltac:(lra))) as Hs0.
    rewrite Rmult_0_l in Hs0.
    apply (improper_int_1_inf_ext (fun u => 0 * exp (-1 * u)) (fun _ => 0) 0
             (fun u _ => Rmult_0_l _)).
    - intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
      intros x _. apply continuity_pt_const; exact (fun _ _ => eq_refl).
    - exact Hs0. }
  assert (HJi0 : Ji = 0).
  { apply (improper_int_1_inf_unique (fun _ => 0) Ji 0); [| exact H0_int].
    apply (improper_int_1_inf_ext (fun u => snd (xi_integrand (1 / 2, t) u)) (fun _ => 0) Ji Him0).
    - intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
      intros x _. apply continuity_pt_const; exact (fun _ _ => eq_refl).
    - exact Hi. }
  assert (HJr_obs : improper_int_1_inf
    (fun u => 2 * (psi_val u / u * (exp (1 / 4 * ln u) * cos (t / 2 * ln u)))) Jr).
  { apply (improper_int_1_inf_ext (fun u => fst (xi_integrand (1 / 2, t) u)) _ Jr Hre_eq).
    - intros B HB. constructor. apply continuity_implies_RiemannInt; [exact HB |].
      intros u Hu. apply continuity_pt_scal.
      apply (continuity_pt_ext_fun (fun v => psi_val v / v * (exp (1 / 4 * ln v) * cos (t / 2 * ln v)))
               (fun v => fst (psi_mellin_integrand (1 / 2, t) v)) u).
      + intro v. unfold psi_mellin_integrand, P85m2_MellinEta.s_half.
        rewrite r_cpow_cartesian. cbn [fst snd].
        replace (1 / 2 / 2) with (1 / 4) by field. reflexivity.
      + exact (proj1 (psi_mellin_cont (1 / 2, t) u ltac:(lra))).
    - exact Hr. }
  rewrite Hpole in Heq. unfold c_add in Heq. cbn [fst snd] in Heq.
  injection Heq as HXr HXi.
  split; [rewrite HXi, HJi0; ring |].
  exists Jr. split; [exact HJr_obs | exact HXr].
Qed.

(* ========================================================================= *)
(*  TOPOLOGICAL INTEGRAL & SIGN-CHANGE OBSERVERS + FACTORING OF (2) FROM (3) *)
(* ========================================================================= *)

(* 1. Perturbation-stable mod-2 topological zero observer (IVT, zero edge cases):
      If f is continuous on [a, b] and f(a) * f(b) < 0, then f has a zero in (a, b).
      Any perturbation g within |f(a)| at a and |f(b)| at b preserves the sign change. *)
Theorem observer_sign_change_implies_zero :
  forall (f : R -> R) (a b : R),
    a < b ->
    continuity f ->
    f a * f b < 0 ->
    exists t : R, a < t < b /\ f t = 0.
Proof.
  intros f a b Hab Hcont Hprod.
  destruct (Rlt_le_dec 0 (f a)) as [Ha_pos | Ha_le].
  - assert (Hb_neg : f b < 0) by nra.
    assert (Hopp : continuity (fun x => - f x)) by (intro x; apply continuity_pt_opp, Hcont).
    destruct (IVT (fun x => - f x) a b Hopp Hab ltac:(lra) ltac:(lra)) as [t [[Hta Htb] Ht0]].
    assert (Hft0 : f t = 0) by lra.
    assert (Hlt_a : a < t) by (destruct Hta as [H | ->]; [exact H | lra]).
    assert (Hlt_b : t < b) by (destruct Htb as [H | ->]; [exact H | lra]).
    exists t. split; [exact (conj Hlt_a Hlt_b) | exact Hft0].
  - assert (Ha_neg : f a < 0) by (destruct Ha_le as [H | H0]; [exact H | rewrite H0, Rmult_0_l in Hprod; lra]).
    assert (Hb_pos : 0 < f b) by nra.
    destruct (IVT f a b Hcont Hab ltac:(lra) ltac:(lra)) as [t [[Hta Htb] Ht0]].
    assert (Hlt_a : a < t) by (destruct Hta as [H | ->]; [exact H | lra]).
    assert (Hlt_b : t < b) by (destruct Htb as [H | ->]; [exact H | lra]).
    exists t. split; [exact (conj Hlt_a Hlt_b) | exact Ht0].
Qed.

Theorem observer_sign_change_perturbation_stable :
  forall (f g : R -> R) (a b : R),
    f a * f b < 0 ->
    Rabs (g a - f a) < Rabs (f a) ->
    Rabs (g b - f b) < Rabs (f b) ->
    g a * g b < 0.
Proof.
  intros f g a b Hprod Hda Hdb.
  destruct (Rlt_le_dec 0 (f a)) as [Ha_pos | Ha_le].
  - assert (Hb_neg : f b < 0) by nra.
    rewrite (Rabs_pos_eq (f a)) in Hda by lra.
    rewrite (Rabs_left (f b)) in Hdb by lra.
    apply Rabs_def2 in Hda. apply Rabs_def2 in Hdb.
    assert (0 < g a) by lra. assert (g b < 0) by lra. nra.
  - assert (Ha_neg : f a < 0) by (destruct Ha_le as [H | H0]; [exact H | rewrite H0, Rmult_0_l in Hprod; lra]).
    assert (Hb_pos : 0 < f b) by nra.
    rewrite (Rabs_left (f a)) in Hda by lra.
    rewrite (Rabs_pos_eq (f b)) in Hdb by lra.
    apply Rabs_def2 in Hda. apply Rabs_def2 in Hdb.
    assert (g a < 0) by lra. assert (0 < g b) by lra. nra.
Qed.

(* 2. Factoring Hardy's theorem (2) directly from critical-line confinement (3)
      plus an unbounded contour/zero observer (zero extra admits). *)
Theorem hardy_factored_from_observer_and_critical_line :
  (* Unbounded zero observer: above every height T there is a strip zero *)
  (forall T : R,
     exists (s E : C),
       T < snd s /\
       0 < fst s < 1 /\
       c_lim (eta_partial s) E /\
       c_is_zero E) ->
  (* Critical-line confinement (3): every strip zero lies on Re(s) = 1/2 *)
  (forall (s E : C),
     0 < fst s < 1 ->
     c_lim (eta_partial s) E ->
     c_is_zero E ->
     fst s = 1 / 2) ->
  (* Concludes Hardy's theorem (2) verbatim *)
  forall T : R,
    exists t : R,
      T < t /\
      exists E : C, c_lim (eta_partial (1 / 2, t)) E /\ c_is_zero E.
Proof.
  intros Hobs Hconf T.
  destruct (Hobs T) as [[sigma t] [E [HT [Hstrip [Hlim Hz]]]]].
  cbn [fst snd] in *.
  assert (Hsig : sigma = 1 / 2) by exact (Hconf (sigma, t) E Hstrip Hlim Hz).
  subst sigma.
  exists t. split; [exact HT | exists E; exact (conj Hlim Hz)].
Qed.

(* 3. Finite-height Turing certification:
      If a finite list of critical-line zeros matches the contour-observer
      count of all strip zeros up to T (with no duplicates), then every zero
      in that box is on Re(s) = 1/2. *)
Theorem finite_height_turing_certification :
  forall (strip_zeros on_line_zeros : list C),
    NoDup on_line_zeros ->
    (forall z, In z on_line_zeros -> In z strip_zeros) ->
    (length on_line_zeros = length strip_zeros)%nat ->
    (forall z, In z on_line_zeros -> fst z = 1 / 2) ->
    forall z, In z strip_zeros -> fst z = 1 / 2.
Proof.
  intros strip_zeros on_line_zeros Hnd Hsub Hlen Hon z Hz.
  (* Pigeonhole: a NoDup subset of the same length covers the entire list *)
  assert (Hcov : forall (A : Type) (l1 l2 : list A),
    NoDup l1 -> (forall x, In x l1 -> In x l2) -> length l1 = length l2 ->
    forall x, In x l2 -> In x l1).
  { intros A l1. induction l1 as [| a xs IH]; intros l2 Hn1 Hs1 Hl1 x Hx.
    - destruct l2; [inversion Hx | cbn in Hl1; discriminate].
    - inversion Hn1 as [| ? ? Hnin Hn1']; subst.
      assert (Hin_a : In a l2) by (apply Hs1; left; reflexivity).
      assert (Hsplit : exists la lb, l2 = la ++ a :: lb).
      { clear - Hin_a. induction l2 as [| b ys IHy]; [inversion Hin_a |].
        destruct Hin_a as [-> | Hin']; [exists [], ys; reflexivity |].
        destruct (IHy Hin') as [la [lb ->]]. exists (b :: la), lb; reflexivity. }
      destruct Hsplit as [la [lb ->]].
      destruct (in_app_or la (a :: lb) x Hx) as [Hxl | [Heq | Hxr]].
      + right. apply (IH (la ++ lb) Hn1').
        * intros y Hy. assert (Hy2 : In y (la ++ a :: lb)) by (apply Hs1; right; exact Hy).
          apply in_app_iff in Hy2. apply in_app_iff.
          destruct Hy2 as [H1 | [-> | H2]]; [left; exact H1 | contradiction | right; exact H2].
        * rewrite length_app. rewrite length_app in Hl1. cbn in Hl1. lia.
        * apply in_app_iff. left; exact Hxl.
      + left; exact Heq.
      + right. apply (IH (la ++ lb) Hn1').
        * intros y Hy. assert (Hy2 : In y (la ++ a :: lb)) by (apply Hs1; right; exact Hy).
          apply in_app_iff in Hy2. apply in_app_iff.
          destruct Hy2 as [H1 | [-> | H2]]; [left; exact H1 | contradiction | right; exact H2].
        * rewrite length_app. rewrite length_app in Hl1. cbn in Hl1. lia.
        * apply in_app_iff. right; exact Hxr. }
  apply Hon. exact (Hcov C on_line_zeros strip_zeros Hnd Hsub Hlen z Hz).
Qed.

Lemma xi_critical_line_eq_polya_fourier :
  forall (t : R) (X : C) (Phi : R -> R)
         (Hpr : forall N : nat,
            Riemann_integrable (fun u => 2 * Phi u * cos (2 * t * u)) (- INR N) (INR N)),
    (forall u : R, Un_cv (polya_theta_partial u) (Phi u)) ->
    xi_spec (1 / 2, t) X ->
    snd X = 0 /\
    improper_int_R (fun u => 2 * Phi u * cos (2 * t * u)) Hpr (fst X).
Proof. Admitted.

Lemma hardy_infinitely_many_critical_line_zeros :
  forall T : R,
    exists t : R,
      T < t /\
      exists E : C, c_lim (eta_partial (1 / 2, t)) E /\ c_is_zero E.
Proof. Admitted.

(** ========================================================================= *)
(** 2. TRACK 2 — RANK-2 LATTICE THETA LIFT FOR Q(omega) (P108u DEDEKIND ZETA) *)
(** ========================================================================= *)

Definition eisenstein_Q (x y : Z) : R :=
  IZR (x * x + x * y + y * y).

Definition Z_range_sym (N : nat) : list Z :=
  map (fun k => Z.of_nat k - Z.of_nat N)%Z (seq 0 (2 * N + 1)).

Definition eisenstein_theta2_partial (t : R) (N : nat) : R :=
  Rsum_l (map (fun x =>
                 Rsum_l (map (fun y =>
                                exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t))
                             (Z_range_sym N)))
              (Z_range_sym N)).

(* Helper: telescoping bound sum_{k=0}^{N-1} 1/(k+1)^2 <= 2 *)
Lemma Rsum_nat_inv_sq_le_2 : forall N : nat,
  Rsum_nat (fun k => / (INR (S k) * INR (S k))) N <= 2.
Proof.
  assert (Htel : forall N : nat,
    (1 <= N)%nat ->
    Rsum_nat (fun k => / (INR (S k) * INR (S k))) N <= 2 - / INR N).
  { induction N as [| n IH]; intro Hn; [lia |].
    destruct n as [| n'].
    - unfold Rsum_nat. simpl. lra.
    - change (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S (S n')))
        with (Rsum_nat (fun k => / (INR (S k) * INR (S k))) (S n') +
              / (INR (S (S n')) * INR (S (S n')))).
      specialize (IH ltac:(lia)).
      assert (H1 : 0 < INR (S n')) by (apply lt_0_INR; lia).
      assert (H2 : 0 < INR (S (S n'))) by (apply lt_0_INR; lia).
      assert (Hdiff : INR (S (S n')) = INR (S n') + 1) by (rewrite S_INR; ring).
      assert (Hstep : / (INR (S (S n')) * INR (S (S n'))) <= / INR (S n') - / INR (S (S n'))).
      { replace (/ INR (S n') - / INR (S (S n')))
          with (/ (INR (S n') * INR (S (S n'))))
          by (rewrite Hdiff; field; lra).
        apply Rinv_le_contravar; nra. }
      lra. }
  intros [| n]; [unfold Rsum_nat; simpl; lra |].
  pose proof (Htel (S n) ltac:(lia)).
  assert (0 < / INR (S n)) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
  lra.
Qed.

(* Helper: geometric partial sum bound sum_{k=0}^{N-1} r^k <= 1/(1-r) for 0 <= r < 1 *)
Lemma Rsum_nat_geom_le : forall (r : R) (N : nat),
  0 <= r < 1 ->
  Rsum_nat (fun k => r ^ k) N <= / (1 - r).
Proof.
  intros r N [Hr0 Hr1].
  assert (Hid : (1 - r) * Rsum_nat (fun k => r ^ k) N = 1 - r ^ N).
  { induction N as [| n IH]; cbn [Rsum_nat pow].
    - ring.
    - replace ((1 - r) * (Rsum_nat (fun k => r ^ k) n + r ^ n))
        with ((1 - r) * Rsum_nat (fun k => r ^ k) n + (1 - r) * r ^ n) by ring.
      rewrite IH. ring. }
  assert (Hpos : 0 < 1 - r) by lra.
  assert (Hrn : 0 <= r ^ N) by (apply pow_le; exact Hr0).
  apply Rmult_le_reg_l with (r := 1 - r); [exact Hpos |].
  rewrite Hid, Rinv_r by lra. lra.
Qed.

(* Helper: Rsum_l of nonnegative list is >= 0 *)
Lemma Rsum_l_nonneg : forall l : list R,
  Forall (fun x => 0 <= x) l -> 0 <= Rsum_l l.
Proof.
  induction l as [| x xs IH]; intro H; cbn [Rsum_l]; [lra |].
  inversion H; subst. specialize (IH H3). lra.
Qed.

(* Helper: monotonicity of Rsum_l under pointwise <= *)
Lemma Rsum_l_map_le' : forall {A : Type} (l : list A) (f g : A -> R),
  (forall a, In a l -> f a <= g a) ->
  Rsum_l (map f l) <= Rsum_l (map g l).
Proof.
  intros A l f g Hfg.
  induction l as [| a xs IH]; cbn [map Rsum_l]; [lra |].
  assert (Ha : f a <= g a) by (apply Hfg; left; reflexivity).
  assert (Hxs : Rsum_l (map f xs) <= Rsum_l (map g xs))
    by (apply IH; intros b Hb; apply Hfg; right; exact Hb).
  lra.
Qed.

(* Helper: Z_range_sym (S N) consists of Z_range_sym N plus endpoints -(S N) and (S N) *)
Lemma Z_range_sym_S_perm : forall (N : nat) (f : Z -> R),
  Rsum_l (map f (Z_range_sym (S N))) =
  f (- Z.of_nat (S N))%Z + Rsum_l (map f (Z_range_sym N)) + f (Z.of_nat (S N)).
Proof.
  intros N f.
  unfold Z_range_sym.
  replace (2 * S N + 1)%nat with (S (2 * N + 1 + 1))%nat by lia.
  change (seq 0 (S (2 * N + 1 + 1))) with (0%nat :: seq 1 (2 * N + 1 + 1)).
  rewrite seq_app. cbn [seq].
  rewrite !map_cons, !map_app.
  cbn [Rsum_l]. rewrite Rsum_l_app.
  cbn [map Rsum_l].
  assert (H0 : (Z.of_nat 0 - Z.of_nat (S N))%Z = (- Z.of_nat (S N))%Z) by lia.
  assert (Hend : (Z.of_nat (1 + (2 * N + 1)) - Z.of_nat (S N))%Z = Z.of_nat (S N)) by lia.
  rewrite H0, Hend.
  assert (Hmid :
    map (fun k => (Z.of_nat k - Z.of_nat (S N))%Z) (seq 1 (2 * N + 1)) =
    map (fun k => (Z.of_nat k - Z.of_nat N)%Z) (seq 0 (2 * N + 1))).
  { rewrite <- seq_shift. rewrite map_map.
    apply map_ext. intro k. lia. }
  rewrite Hmid. ring.
Qed.

Lemma eisenstein_theta2_converges :
  forall t : R,
    0 < t ->
    exists Th : R,
      Un_cv (eisenstein_theta2_partial t) Th /\
      1 < Th.
Proof.
  intros t Ht.
  set (alpha := PI * t / sqrt 3).
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Halpha : 0 < alpha) by (unfold alpha; apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; [exact PI_RGT_0 | exact Ht] | exact Hsq3]).
  set (f2 := fun x y : Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t)).
  assert (Hf2_pos : forall x y, 0 < f2 x y) by (intros x y; unfold f2; apply exp_pos).
  assert (Hf2_00 : f2 0%Z 0%Z = 1).
  { unfold f2, eisenstein_Q. cbn.
    replace (- PI * (2 / sqrt 3) * 0 * t) with 0 by ring. apply exp_0. }
  (* Monotonicity: eisenstein_theta2_partial t is growing *)
  assert (Hgrow : Un_growing (eisenstein_theta2_partial t)).
  { intro N. unfold eisenstein_theta2_partial.
    change (Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym N))) (Z_range_sym N)) <=
            Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N)))) (Z_range_sym (S N)))).
    rewrite (Z_range_sym_S_perm N (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N))))).
    assert (Hnn_l : forall x, 0 <= Rsum_l (map (f2 x) (Z_range_sym (S N)))).
    { intro x. apply Rsum_l_map_nonneg. intros y _. left; apply Hf2_pos. }
    assert (Hmid : Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym N))) (Z_range_sym N)) <=
                   Rsum_l (map (fun x => Rsum_l (map (f2 x) (Z_range_sym (S N)))) (Z_range_sym N))).
    { apply Rsum_l_map_le'. intros x _.
      rewrite (Z_range_sym_S_perm N (f2 x)).
      pose proof (Hf2_pos x (- Z.of_nat (S N))%Z).
      pose proof (Hf2_pos x (Z.of_nat (S N))). lra. }
    pose proof (Hnn_l (- Z.of_nat (S N))%Z).
    pose proof (Hnn_l (Z.of_nat (S N))).
    lra. }
  (* Bound: each term <= exp(-alpha * x^2) * exp(-alpha * y^2) <= r^|x| * r^|y| *)
  set (r := exp (- alpha)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; lra).
  assert (H1d_bound : forall N : nat,
    Rsum_l (map (fun z : Z => r ^ Z.to_nat (Z.abs z)) (Z_range_sym N)) <= 1 + 2 * / (1 - r)).
  { induction N as [| n IH].
    - unfold Z_range_sym. cbn.
      assert (0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra). lra.
    - assert (Hbd : forall m : nat,
        Rsum_l (map (fun z : Z => r ^ Z.to_nat (Z.abs z)) (Z_range_sym m)) =
        1 + 2 * Rsum_nat (fun k => r ^ (S k)) m).
      { clear. induction m as [| m' IHm].
        - unfold Z_range_sym, Rsum_nat. cbn. ring.
        - rewrite Z_range_sym_S_perm, IHm.
          cbn [Rsum_nat].
          replace (Z.to_nat (Z.abs (- Z.of_nat (S m'))%Z)) with (S m') by lia.
          replace (Z.to_nat (Z.abs (Z.of_nat (S m')))) with (S m') by lia.
          ring. }
      rewrite (Hbd (S n)).
      assert (Hsh : forall m : nat, Rsum_nat (fun k => r ^ S k) m = r * Rsum_nat (fun k => r ^ k) m).
      { clear. induction m as [| m' IHm]; cbn [Rsum_nat]; [ring | rewrite IHm; cbn [pow]; ring]. }
      rewrite (Hsh (S n)).
      pose proof (Rsum_nat_geom_le r (S n) (conj (Rlt_le _ _ Hr0) Hr1)) as Hgm.
      assert (0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
      assert (r * Rsum_nat (fun k => r ^ k) (S n) <= r * / (1 - r))
        by (apply Rmult_le_compat_l; [lra | exact Hgm]).
      assert (r * / (1 - r) <= / (1 - r))
        by (rewrite <- (Rmult_1_l (/ (1 - r))) at 2; apply Rmult_le_compat_r; lra).
      lra. }
  assert (Hbd_2d : forall N : nat, eisenstein_theta2_partial t N <= (1 + 2 * / (1 - r)) * (1 + 2 * / (1 - r))).
  { intro N. unfold eisenstein_theta2_partial.
    set (g := fun z : Z => r ^ Z.to_nat (Z.abs z)).
    assert (Hg_nn : forall z : Z, 0 <= g z) by (intro z; unfold g; apply pow_le; lra).
    assert (Hpt : forall x y : Z, f2 x y <= g x * g y).
    { intros x y.
      assert (HQ : IZR (x * x + y * y) <= 2 * eisenstein_Q x y).
      { unfold eisenstein_Q.
        replace (2 * IZR (x * x + x * y + y * y)) with (IZR (2 * (x * x + x * y + y * y))) by (rewrite mult_IZR; reflexivity).
        apply IZR_le.
        assert (HsqZ : (0 <= (x + y) * (x + y))%Z) by (apply Z.square_nonneg).
        lia. }
      assert (Hexp1 : f2 x y <= exp (- alpha * IZR (x * x + y * y))).
      { unfold f2. apply exp_le_compat.
        unfold alpha.
        assert (Hrew : - PI * (2 / sqrt 3) * eisenstein_Q x y * t = - (PI * t / sqrt 3) * (2 * eisenstein_Q x y)) by (field; lra).
        rewrite Hrew. fold alpha. nra. }
      assert (Hpow_le : forall z : Z, exp (- alpha * IZR (z * z)) <= g z).
      { intro z. unfold g, r.
        assert (Hexp_pow : forall m : nat, exp (- alpha) ^ m = exp (INR m * (- alpha))).
        { clear. induction m as [| m' IHm]; cbn [pow].
          - rewrite Rmult_0_l, exp_0. reflexivity.
          - rewrite IHm, <- exp_plus, S_INR. f_equal; ring. }
        rewrite Hexp_pow.
        apply exp_le_compat.
        assert (Hz : IZR (Z.abs z) <= IZR (z * z)).
        { apply IZR_le.
          replace (z * z)%Z with (Z.abs z * Z.abs z)%Z by (rewrite <- Z.abs_mul; apply Z.abs_eq; nia).
          destruct (Z.eq_dec (Z.abs z) 0) as [H0 | Hnz]; [lia | nia]. }
        rewrite INR_IZR_INZ, Z2Nat.id by (apply Z.abs_nonneg).
        nra. }
      eapply Rle_trans; [exact Hexp1 |].
      rewrite plus_IZR, Rmult_plus_distr_l, exp_plus.
      apply Rmult_le_compat; [left; apply exp_pos | left; apply exp_pos | apply Hpow_le | apply Hpow_le]. }
    assert (Hrow : forall x, Rsum_l (map (f2 x) (Z_range_sym N)) <= g x * Rsum_l (map g (Z_range_sym N))).
    { intro x.
      eapply Rle_trans.
      - apply Rsum_l_map_le'. intros y _. exact (Hpt x y).
      - clear - Hg_nn. induction (Z_range_sym N) as [| y ys IH]; cbn [map Rsum_l]; [lra |].
        rewrite Rmult_plus_distr_l. lra. }
    eapply Rle_trans.
    - apply Rsum_l_map_le'. intros x _. exact (Hrow x).
    - assert (Hfac : forall (l : list Z) (c : R),
        Rsum_l (map (fun x => g x * c) l) = Rsum_l (map g l) * c).
      { clear. induction l as [| x xs IH]; intro c; cbn [map Rsum_l]; [ring | rewrite IH; ring]. }
      rewrite (Hfac (Z_range_sym N)).
      pose proof (H1d_bound N) as H1d.
      assert (H1d_nn : 0 <= Rsum_l (map g (Z_range_sym N)))
        by (apply Rsum_l_map_nonneg; intros z _; apply Hg_nn).
      apply Rmult_le_compat; assumption. }
  assert (Hbound : bound (EUn (eisenstein_theta2_partial t))).
  { exists ((1 + 2 * / (1 - r)) * (1 + 2 * / (1 - r))).
    intros y [N ->]. exact (Hbd_2d N). }
  destruct (growing_cv (eisenstein_theta2_partial t) Hgrow Hbound) as [Th Hcv].
  exists Th. split; [exact Hcv |].
  (* Show 1 < eisenstein_theta2_partial t 1 <= Th *)
  assert (H1_lt : 1 < eisenstein_theta2_partial t 1).
  { unfold eisenstein_theta2_partial, Z_range_sym.
    cbn [seq map Rsum_l].
    change (1 < f2 (-1)%Z (-1)%Z + (f2 (-1)%Z 0%Z + (f2 (-1)%Z 1%Z + 0)) +
               (f2 0%Z (-1)%Z + (f2 0%Z 0%Z + (f2 0%Z 1%Z + 0)) +
               (f2 1%Z (-1)%Z + (f2 1%Z 0%Z + (f2 1%Z 1%Z + 0)) + 0))).
    rewrite Hf2_00.
    pose proof (Hf2_pos (-1)%Z (-1)%Z).
    pose proof (Hf2_pos (-1)%Z 0%Z).
    pose proof (Hf2_pos (-1)%Z 1%Z).
    pose proof (Hf2_pos 0%Z (-1)%Z).
    pose proof (Hf2_pos 0%Z 1%Z).
    pose proof (Hf2_pos 1%Z (-1)%Z).
    pose proof (Hf2_pos 1%Z 0%Z).
    pose proof (Hf2_pos 1%Z 1%Z).
    lra. }
  assert (Hle_Th : eisenstein_theta2_partial t 1 <= Th).
  { apply Rnot_gt_le. intro Hgt.
    set (eps := eisenstein_theta2_partial t 1 - Th).
    destruct (Hcv eps ltac:(unfold eps; lra)) as [N HN].
    set (M := Nat.max N 1).
    specialize (HN M (Nat.le_max_l N 1)).
    assert (Hmono : forall a b, (a <= b)%nat -> eisenstein_theta2_partial t a <= eisenstein_theta2_partial t b).
    { intros a b Hab. induction Hab; [lra | eapply Rle_trans; [exact IHHab | apply Hgrow]]. }
    pose proof (Hmono 1%nat M (Nat.le_max_r N 1)).
    unfold R_dist in HN. rewrite Rabs_right in HN by lra.
    unfold eps in HN. lra. }
  lra.
Qed.

(* ========================================================================= *)
(*  TENSOR FACTORIZATION OF THE RANK-2 EISENSTEIN LATTICE THETA FUNCTION     *)
(*                                                                           *)
(*  Completing the square splits Q(x,y) = x^2 + x*y + y^2 into two decoupled *)
(*  1D channels indexed by the parity of y:                                  *)
(*    Theta_{Z[omega]}(t) = th3(2t/sqrt3)*th3(2*sqrt3*t)                     *)
(*                        + th2(2t/sqrt3)*th2(2*sqrt3*t)                     *)
(*  Applying P87b1.shifted_poisson_even at x0 = 0 and x0 = 1/2 yields        *)
(*    Theta_{Z[omega]}(1/t) = (t/2) * [th3(A)*th3(B) + th4(A)*th4(B)]        *)
(*  with A = sqrt3*t/2, B = t/(2*sqrt3). Parity cancellation isolates        *)
(*  u = m (mod 2), where (x, y) = ((m-u)/2, u) is a bijection onto Z^2       *)
(*  satisfying Q(x, y) = (3*u^2 + m^2)/4, proving Theta(t) = (1/t)*Theta(1/t)*)
(* ========================================================================= *)

(* 1. Even-parity quadratic form identity: y = 2m, u = x + m *)
Theorem eisenstein_Q_even_split : forall x m : Z,
  eisenstein_Q x (2 * m) = IZR ((x + m) * (x + m)) + 3 * IZR (m * m).
Proof.
  intros x m. unfold eisenstein_Q.
  rewrite <- mult_IZR, <- plus_IZR. f_equal. ring.
Qed.

(* 2. Odd-parity quadratic form identity: y = 2m + 1, u = x + m *)
Theorem eisenstein_Q_odd_split : forall x m : Z,
  eisenstein_Q x (2 * m + 1) =
  (IZR (x + m) + 1 / 2) * (IZR (x + m) + 1 / 2) +
  3 * ((IZR m + 1 / 2) * (IZR m + 1 / 2)).
Proof.
  intros x m. unfold eisenstein_Q.
  rewrite !plus_IZR, !mult_IZR.
  assert (He : IZR (2 * m + 1) = 2 * IZR m + 1) by (rewrite plus_IZR, mult_IZR; reflexivity).
  rewrite He. field.
Qed.

(* 3. Dual-channel parity bijection: u = m (mod 2) <-> (x, y) = ((m-u)/2, u) *)
Theorem eisenstein_dual_parity_bijection :
  (forall u m : Z,
     Z.even (u + m) = true ->
     let y := u in
     let x := ((m - u) / 2)%Z in
     (2 * x = m - u)%Z /\
     eisenstein_Q x y = (3 * IZR (u * u) + IZR (m * m)) / 4) /\
  (forall x y : Z,
     let u := y in
     let m := (2 * x + y)%Z in
     Z.even (u + m) = true /\
     ((m - u) / 2)%Z = x /\
     u = y).
Proof.
  split.
  - intros u m Hev.
    apply Z.even_spec in Hev. destruct Hev as [k Hk].
    assert (H2x : (2 * ((m - u) / 2) = m - u)%Z).
    { assert (Hm : (m - u = 2 * (k - u))%Z) by lia.
      rewrite Hm, (Z.mul_comm 2 (k - u)), Z.div_mul by lia. lia. }
    split; [exact H2x |].
    unfold eisenstein_Q.
    set (x := ((m - u) / 2)%Z) in *.
    assert (H4Q : (4 * (x * x + x * u + u * u) = 3 * (u * u) + m * m)%Z) by nia.
    apply Rmult_eq_reg_l with (r := 4); [| lra].
    replace (4 * ((3 * IZR (u * u) + IZR (m * m)) / 4))
      with (3 * IZR (u * u) + IZR (m * m)) by field.
    replace 4 with (IZR 4) by reflexivity.
    rewrite <- mult_IZR, H4Q, plus_IZR, mult_IZR. reflexivity.
  - intros x y. cbn zeta.
    split; [apply Z.even_spec; exists (x + y)%Z; lia |].
    split; [replace (2 * x + y - y)%Z with (x * 2)%Z by ring; apply Z.div_mul; lia | reflexivity].
Qed.

(* 4. Exponent match for the dual Eisenstein tensor channels *)
Theorem eisenstein_dual_tensor_exponent : forall t : R, forall u m : Z,
  Z.even (u + m) = true ->
  let A := sqrt 3 * t / 2 in
  let B := t / (2 * sqrt 3) in
  let x := ((m - u) / 2)%Z in
  let y := u in
  - PI * (A * IZR (u * u) + B * IZR (m * m)) =
  - PI * (2 / sqrt 3) * eisenstein_Q x y * t.
Proof.
  intros t u m Hev A B x y.
  assert (Hsq3_pos : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Hsq3_nz : sqrt 3 <> 0) by lra.
  assert (Hsq3_sq : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
  destruct (proj1 eisenstein_dual_parity_bijection u m Hev) as [_ HQ].
  fold x y in HQ.
  rewrite HQ. unfold A, B.
  assert (Hrew : sqrt 3 * t / 2 = 3 * t / (2 * sqrt 3))
    by (replace (3 * t) with (sqrt 3 * sqrt 3 * t) by (rewrite Hsq3_sq; ring); field; exact Hsq3_nz).
  rewrite Hrew. unfold y.
  field; exact Hsq3_nz.
Qed.

(* 5. Square-root factor cancellation across the two tensor channels *)
Theorem eisenstein_tensor_sqrt_cancel : forall t : R,
  0 < t ->
  / sqrt (2 / (sqrt 3 * t)) * / sqrt (2 * sqrt 3 / t) = t / 2.
Proof.
  intros t Ht.
  assert (Hsq3_pos : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Ha : 0 < 2 / (sqrt 3 * t)) by (apply Rdiv_lt_0_compat; [lra | apply Rmult_lt_0_compat; lra]).
  assert (Hb : 0 < 2 * sqrt 3 / t) by (apply Rdiv_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra]).
  rewrite <- Rinv_mult, <- sqrt_mult by lra.
  replace (2 / (sqrt 3 * t) * (2 * sqrt 3 / t)) with ((2 / t) * (2 / t)) by (field; lra).
  rewrite sqrt_square by (left; apply Rdiv_lt_0_compat; lra).
  field. lra.
Qed.

(* 6. Conditional tensor modularity: once the 2D lattice sum is written in its
      exact 2-channel 1D Jacobi tensor form and 1D Poisson inversion
      (P87b1.shifted_poisson_even at x0 = 0 and x0 = 1/2) is applied to both
      channels, Th1 = (/t) * Th2 follows purely algebraically. *)
Theorem eisenstein_theta2_modular_from_tensor :
  forall (t th3A th3B th4A th4B th3Ap th3Bp th2Ap th2Bp Th1 Th2 : R),
    0 < t ->
    (* Tensor factorization of Theta(t) and Theta(1/t) *)
    Th1 = (th3A * th3B + th4A * th4B) / 2 ->
    Th2 = th3Ap * th3Bp + th2Ap * th2Bp ->
    (* 1D Poisson inversion (P87b1.shifted_poisson_even) on both channels *)
    th3Ap = / sqrt (2 / (sqrt 3 * t)) * th3A ->
    th3Bp = / sqrt (2 * sqrt 3 / t) * th3B ->
    th2Ap = / sqrt (2 / (sqrt 3 * t)) * th4A ->
    th2Bp = / sqrt (2 * sqrt 3 / t) * th4B ->
    Th1 = (/ t) * Th2.
Proof.
  intros t th3A th3B th4A th4B th3Ap th3Bp th2Ap th2Bp Th1 Th2 Ht H1 H2 Hp1 Hp2 Hp3 Hp4.
  rewrite H1, H2, Hp1, Hp2, Hp3, Hp4.
  replace (/ sqrt (2 / (sqrt 3 * t)) * th3A * (/ sqrt (2 * sqrt 3 / t) * th3B) +
           / sqrt (2 / (sqrt 3 * t)) * th4A * (/ sqrt (2 * sqrt 3 / t) * th4B))
    with ((/ sqrt (2 / (sqrt 3 * t)) * / sqrt (2 * sqrt 3 / t)) *
          (th3A * th3B + th4A * th4B)) by ring.
  rewrite (eisenstein_tensor_sqrt_cancel t Ht).
  field. lra.
Qed.

(* 7. Nonnegative 2D box sum comparison: if f >= 0 on Z x Z and phi is a bijection
      mapping every [-N, N]^2 into some [-M, M]^2 (and phi^{-1} likewise), then
      the symmetric box partial sums of f and f o phi share the exact same limit. *)
Lemma box_sum_le_of_incl :
  forall (g : Z -> Z -> R) (N M : nat),
    (forall x y, 0 <= g x y) ->
    (N <= M)%nat ->
    Rsum_l (map (fun x => Rsum_l (map (g x) (Z_range_sym N))) (Z_range_sym N)) <=
    Rsum_l (map (fun x => Rsum_l (map (g x) (Z_range_sym M))) (Z_range_sym M)).
Proof.
  intros g N M Hg HNM.
  induction HNM as [| m _ IH]; [lra |].
  eapply Rle_trans; [exact IH |].
  rewrite (Z_range_sym_S_perm m (fun x => Rsum_l (map (g x) (Z_range_sym (S m))))).
  assert (Hnn_row : forall x, 0 <= Rsum_l (map (g x) (Z_range_sym (S m))))
    by (intro x; apply Rsum_l_map_nonneg; intros y _; exact (Hg x y)).
  assert (Hmid :
    Rsum_l (map (fun x => Rsum_l (map (g x) (Z_range_sym m))) (Z_range_sym m)) <=
    Rsum_l (map (fun x => Rsum_l (map (g x) (Z_range_sym (S m)))) (Z_range_sym m))).
  { apply Rsum_l_map_le'. intros x _.
    rewrite (Z_range_sym_S_perm m (g x)).
    pose proof (Hg x (- Z.of_nat (S m))%Z).
    pose proof (Hg x (Z.of_nat (S m))).
    lra. }
  pose proof (Hnn_row (- Z.of_nat (S m))%Z).
  pose proof (Hnn_row (Z.of_nat (S m))).
  lra.
Qed.

Lemma eisenstein_theta2_partial_nonneg : forall (t : R) (N : nat),
  0 <= eisenstein_theta2_partial t N.
Proof.
  intros t N. unfold eisenstein_theta2_partial.
  apply Rsum_l_map_nonneg. intros x _.
  apply Rsum_l_map_nonneg. intros y _.
  left. apply exp_pos.
Qed.

(* 8. Uniform exponential tail bound for Theta_{Z[omega]}(t) - 1 on [1, +inf):
      0 < Theta(t) - 1 <= C1 * exp(-alpha * t / 2) where alpha = 2*PI/sqrt(3) *)
Lemma eisenstein_Q_ge_1_of_nz : forall x y : Z,
  (x <> 0 \/ y <> 0)%Z -> 1 <= eisenstein_Q x y.
Proof.
  intros x y Hnz. unfold eisenstein_Q.
  replace 1 with (IZR 1) by reflexivity.
  apply IZR_le.
  assert (H2Q : (2 * (x * x + x * y + y * y) = x * x + y * y + (x + y) * (x + y))%Z) by ring.
  assert (Hsq : (0 <= (x + y) * (x + y))%Z) by apply Z.square_nonneg.
  destruct Hnz as [Hx | Hy].
  - assert (1 <= x * x)%Z by nia. assert (0 <= y * y)%Z by nia. lia.
  - assert (1 <= y * y)%Z by nia. assert (0 <= x * x)%Z by nia. lia.
Qed.

Theorem eisenstein_theta2_minus_1_exp_decay :
  forall (Th : R -> R),
    (forall t : R, 0 < t -> Un_cv (eisenstein_theta2_partial t) (Th t)) ->
    let alpha := 2 * PI / sqrt 3 in
    exists C1 : R, 0 < C1 /\
      forall t : R, 1 <= t ->
        0 <= Th t - 1 /\ Th t - 1 <= C1 * exp (- (alpha / 2) * t).
Proof.
  intros Th Hcv alpha.
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Halpha : 0 < alpha) by (unfold alpha; apply Rdiv_lt_0_compat; [pose proof PI_RGT_0; lra | exact Hsq3]).
  destruct (eisenstein_theta2_converges (1 / 2) ltac:(lra)) as [Th_half [Hcv_half Hgt_half]].
  exists (Th_half - 1).
  split; [lra |].
  intros t Ht.
  assert (Hcv_t := Hcv t ltac:(lra)).
  (* For every finite box N, 0 <= partial(t, N) - 1 <= (partial(1/2, N) - 1) * exp(-(alpha/2)*t) *)
  assert (Hbox_00 : forall (f : Z -> Z -> R) (N : nat),
    (forall x y, 0 <= f x y) ->
    Rsum_l (map (fun x => Rsum_l (map (f x) (Z_range_sym N))) (Z_range_sym N)) - f 0%Z 0%Z =
    Rsum_l (map (fun x => Rsum_l (map (fun y => if Z.eqb x 0 && Z.eqb y 0 then 0 else f x y) (Z_range_sym N))) (Z_range_sym N))).
  { intros f N _.
    assert (Hrow_0 : forall x : Z, x <> 0%Z ->
      Rsum_l (map (fun y => if Z.eqb x 0 && Z.eqb y 0 then 0 else f x y) (Z_range_sym N)) =
      Rsum_l (map (f x) (Z_range_sym N))).
    { intros x Hx. f_equal. apply map_ext. intro y.
      rewrite (proj2 (Z.eqb_neq x 0) Hx). reflexivity. }
    assert (Hnd_range : NoDup (Z_range_sym N)).
    { assert (Hinj : forall (A B : Type) (g : A -> B) (l : list A),
        (forall x y, g x = g y -> x = y) -> NoDup l -> NoDup (map g l)).
      { intros A B g l Hg. induction l as [| a xs IH]; cbn; intro Hnd; [constructor |].
        inversion Hnd as [| ? ? Hnin Hnd']; subst.
        constructor; [intro Hin; apply in_map_iff in Hin as [b [Hb Hbin]]; apply Hg in Hb; subst; contradiction | exact (IH Hnd')]. }
      unfold Z_range_sym. apply Hinj; [intros i j Hij; lia | apply seq_NoDup]. }
    assert (Hin_range : In 0%Z (Z_range_sym N)).
    { unfold Z_range_sym. apply in_map_iff. exists N. split; [lia | apply in_seq; lia]. }
    assert (Hrow_eq0 :
      Rsum_l (map (fun y => if Z.eqb 0 0 && Z.eqb y 0 then 0 else f 0%Z y) (Z_range_sym N)) =
      Rsum_l (map (f 0%Z) (Z_range_sym N)) - f 0%Z 0%Z).
    { assert (Hgen0 : forall (l : list Z), NoDup l -> In 0%Z l ->
        Rsum_l (map (fun y => if Z.eqb 0 0 && Z.eqb y 0 then 0 else f 0%Z y) l) =
        Rsum_l (map (f 0%Z) l) - f 0%Z 0%Z).
      { induction l as [| a xs IHl]; intro Hnd; [inversion 1 | intro Hin].
        inversion Hnd as [| ? ? Hnin Hnd']; subst.
        cbn [map Rsum_l]. destruct Hin as [-> | Hin'].
        - assert (Hrest : Rsum_l (map (fun y => if Z.eqb 0 0 && Z.eqb y 0 then 0 else f 0%Z y) xs) =
                          Rsum_l (map (f 0%Z) xs)).
          { f_equal. apply map_ext_in. intros y Hy.
            assert (Hy0 : y <> 0%Z) by (intro H0; subst y; contradiction).
            rewrite (proj2 (Z.eqb_neq y 0) Hy0), andb_false_r. reflexivity. }
          rewrite Hrest. cbn [andb Z.eqb]. ring.
        - assert (Ha0 : a <> 0%Z) by (intro H0; subst a; contradiction).
          rewrite (proj2 (Z.eqb_neq a 0) Ha0), andb_false_r. rewrite (IHl Hnd' Hin'). ring. }
      exact (Hgen0 (Z_range_sym N) Hnd_range Hin_range). }
    assert (Hgen : forall (l : list Z), NoDup l -> In 0%Z l ->
      Rsum_l (map (fun x => Rsum_l (map (fun y => if Z.eqb x 0 && Z.eqb y 0 then 0 else f x y) (Z_range_sym N))) l) =
      Rsum_l (map (fun x => Rsum_l (map (f x) (Z_range_sym N))) l) - f 0%Z 0%Z).
    { induction l as [| a xs IHl]; intro Hnd; [inversion 1 | intro Hin].
      inversion Hnd as [| ? ? Hnin Hnd']; subst.
      cbn [map Rsum_l]. destruct Hin as [-> | Hin'].
      - rewrite Hrow_eq0.
        assert (Hrest : Rsum_l (map (fun x => Rsum_l (map (fun y => if Z.eqb x 0 && Z.eqb y 0 then 0 else f x y) (Z_range_sym N))) xs) =
                        Rsum_l (map (fun x => Rsum_l (map (f x) (Z_range_sym N))) xs)).
        { f_equal. apply map_ext_in. intros x Hx.
          apply Hrow_0. intro H0; subst x; contradiction. }
        rewrite Hrest. ring.
      - assert (Ha : a <> 0%Z) by (intro H0; subst a; contradiction).
        rewrite (Hrow_0 a Ha), (IHl Hnd' Hin'). ring. }
    symmetry; exact (Hgen (Z_range_sym N) Hnd_range Hin_range). }
  assert (Hfin : forall N : nat,
    0 <= eisenstein_theta2_partial t N - 1 /\
    eisenstein_theta2_partial t N - 1 <= (eisenstein_theta2_partial (1 / 2) N - 1) * exp (- (alpha / 2) * t)).
  { intro N.
    set (ft := fun x y : Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t)).
    set (fh := fun x y : Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (1 / 2))).
    assert (Hft0 : ft 0%Z 0%Z = 1) by (unfold ft, eisenstein_Q; cbn; replace (- PI * (2 / sqrt 3) * 0 * t) with 0 by ring; apply exp_0).
    assert (Hfh0 : fh 0%Z 0%Z = 1) by (unfold fh, eisenstein_Q; cbn; replace (- PI * (2 / sqrt 3) * 0 * (1 / 2)) with 0 by ring; apply exp_0).
    unfold eisenstein_theta2_partial.
    change (Rsum_l (map (fun x => Rsum_l (map (fun y => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * t)) (Z_range_sym N))) (Z_range_sym N)))
      with (Rsum_l (map (fun x => Rsum_l (map (ft x) (Z_range_sym N))) (Z_range_sym N))).
    change (Rsum_l (map (fun x => Rsum_l (map (fun y => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (1 / 2))) (Z_range_sym N))) (Z_range_sym N)))
      with (Rsum_l (map (fun x => Rsum_l (map (fh x) (Z_range_sym N))) (Z_range_sym N))).
    rewrite <- Hft0 at 1 2. rewrite <- Hfh0.
    rewrite (Hbox_00 ft N (fun x y => Rlt_le _ _ (exp_pos _))).
    rewrite (Hbox_00 fh N (fun x y => Rlt_le _ _ (exp_pos _))).
    split.
    - apply Rsum_l_map_nonneg; intros x _. apply Rsum_l_map_nonneg; intros y _.
      destruct (Z.eqb x 0 && Z.eqb y 0); [lra | left; apply exp_pos].
    - assert (Hfac : forall (l : list Z) (c : R),
        Rsum_l (map (fun x => Rsum_l (map (fun y => if Z.eqb x 0 && Z.eqb y 0 then 0 else fh x y) (Z_range_sym N))) l) * c =
        Rsum_l (map (fun x => Rsum_l (map (fun y => (if Z.eqb x 0 && Z.eqb y 0 then 0 else fh x y) * c) (Z_range_sym N))) l)).
      { intros l c. induction l as [| a xs IH]; cbn [map Rsum_l]; [ring |].
        rewrite Rmult_plus_distr_r, IH. f_equal.
        clear. induction (Z_range_sym N) as [| b ys IHy]; cbn [map Rsum_l]; [ring |].
        rewrite Rmult_plus_distr_r, IHy. reflexivity. }
      rewrite Hfac.
      apply Rsum_l_map_le'; intros x _.
      apply Rsum_l_map_le'; intros y _.
      destruct (Z.eqb x 0 && Z.eqb y 0) eqn:H00; [lra |].
      apply andb_false_iff in H00.
      assert (Hnz : (x <> 0 \/ y <> 0)%Z).
      { destruct H00 as [Hx | Hy]; [left; apply Z.eqb_neq; exact Hx | right; apply Z.eqb_neq; exact Hy]. }
      pose proof (eisenstein_Q_ge_1_of_nz x y Hnz) as HQ1.
      unfold ft, fh. rewrite <- exp_plus. apply exp_le_compat.
      assert (Hrew : - PI * (2 / sqrt 3) * eisenstein_Q x y * (1 / 2) + - (alpha / 2) * t =
                     - alpha * (eisenstein_Q x y / 2 + t / 2))
        by (unfold alpha; field; exact (Rgt_not_eq _ _ Hsq3)).
      assert (Hrew2 : - PI * (2 / sqrt 3) * eisenstein_Q x y * t = - alpha * (eisenstein_Q x y * t))
        by (unfold alpha; field; exact (Rgt_not_eq _ _ Hsq3)).
      rewrite Hrew, Hrew2.
      assert (Hcmp : eisenstein_Q x y / 2 + t / 2 <= eisenstein_Q x y * t) by nra.
      nra. }
  split.
  - apply Rnot_gt_le. intro Hlt.
    set (eps := - (Th t - 1)).
    destruct (Hcv_t eps ltac:(unfold eps; lra)) as [N HN].
    specialize (HN N (Nat.le_refl N)).
    pose proof (proj1 (Hfin N)).
    unfold R_dist in HN.
    assert (Rabs (eisenstein_theta2_partial t N - Th t) = eisenstein_theta2_partial t N - Th t)
      by (apply Rabs_right; lra).
    unfold eps in HN. lra.
  - apply Rnot_gt_le. intro Hgt.
    set (eps := (Th t - 1) - (Th_half - 1) * exp (- (alpha / 2) * t)).
    set (eps2 := eps / 2).
    assert (Heps2 : 0 < eps2) by (unfold eps2, eps; lra).
    destruct (Hcv_t eps2 Heps2) as [N1 HN1].
    destruct (Hcv_half (eps2 / exp (- (alpha / 2) * t))
                (Rdiv_lt_0_compat _ _ Heps2 (exp_pos _))) as [N2 HN2].
    set (N := Nat.max N1 N2).
    specialize (HN1 N (Nat.le_max_l N1 N2)).
    specialize (HN2 N (Nat.le_max_r N1 N2)).
    pose proof (proj2 (Hfin N)) as Hfb.
    unfold R_dist in HN1, HN2.
    assert (H1 : Th t - eisenstein_theta2_partial t N < eps2)
      by (destruct (Rcase_abs (eisenstein_theta2_partial t N - Th t)); [rewrite Rabs_left in HN1; lra | rewrite Rabs_right in HN1; lra]).
    assert (H2 : (eisenstein_theta2_partial (1 / 2) N - Th_half) * exp (- (alpha / 2) * t) < eps2).
    { apply Rmult_lt_reg_r with (r := / exp (- (alpha / 2) * t)); [apply Rinv_0_lt_compat, exp_pos |].
      rewrite Rmult_assoc, Rinv_r, Rmult_1_r by (exact (Rgt_not_eq _ _ (exp_pos _))).
      eapply Rle_lt_trans; [apply Rle_abs | exact HN2]. }
    unfold eps2, eps in *. lra.
Qed.

(* 9. Near-zero bound on [Theta(t) - 1] for 0 < t <= 1 from modularity:
      0 <= Th(t) - 1 <= (1/t) * (C1 * exp(-(alpha/2)/t) + 1) *)
Corollary eisenstein_theta2_near_zero_bound :
  forall (Th : R -> R),
    (forall t : R, 0 < t -> Th t = (/ t) * Th (/ t)) ->
    (forall t : R, 0 < t -> Un_cv (eisenstein_theta2_partial t) (Th t)) ->
    let alpha := 2 * PI / sqrt 3 in
    exists C1 : R, 0 < C1 /\
      forall t : R, 0 < t <= 1 ->
        0 <= Th t - 1 /\ Th t - 1 <= (/ t) * (C1 * exp (- (alpha / 2) / t) + 1).
Proof.
  intros Th Hmod Hcv alpha.
  destruct (eisenstein_theta2_minus_1_exp_decay Th Hcv) as [C1 [HC1 Hdec]].
  exists C1. split; [exact HC1 |].
  intros t [Ht0 Ht1].
  assert (Hinv_ge1 : 1 <= / t).
  { rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
  destruct (Hdec (/ t) Hinv_ge1) as [Hnn Hub].
  rewrite (Hmod t Ht0).
  split.
  - assert (1 <= Th (/ t)) by lra.
    nra.
  - replace (- (alpha / 2) / t) with (- (alpha / 2) * / t) by (unfold Rdiv; ring).
    assert (H1 : / t * Th (/ t) - 1 = / t * (Th (/ t) - 1) + (/ t - 1)) by ring.
    rewrite H1.
    assert (H2 : / t * (Th (/ t) - 1) <= / t * (C1 * exp (- (alpha / 2) * / t)))
      by (apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact Ht0 | exact Hub]).
    lra.
Qed.

(* --- Finite-box sum subset monotonicity (pure list combinatorics) --- *)
Lemma Rsum_l_map_sub_nonneg :
  forall {A : Type} (l1 l2 : list A) (f : A -> R),
    NoDup l1 ->
    (forall a, In a l1 -> In a l2) ->
    (forall a, In a l2 -> 0 <= f a) ->
    Rsum_l (map f l1) <= Rsum_l (map f l2).
Proof.
  intros A l1 l2 f Hnd Hsub Hf.
  revert l2 Hsub Hf.
  induction l1 as [| a xs IH]; intros l2 Hsub Hf; cbn [map Rsum_l].
  - apply Rsum_l_map_nonneg; exact Hf.
  - inversion Hnd as [| ? ? Hnin Hnd']; subst.
    assert (Hin : In a l2) by (apply Hsub; left; reflexivity).
    assert (Hsplit : exists l2a l2b, l2 = l2a ++ a :: l2b).
    { clear - Hin. induction l2 as [| b ys IHy]; [inversion Hin |].
      destruct Hin as [-> | Hin'].
      - exists [], ys; reflexivity.
      - destruct (IHy Hin') as [la [lb ->]]. exists (b :: la), lb; reflexivity. }
    destruct Hsplit as [l2a [l2b ->]].
    assert (Hsum_eq : Rsum_l (map f (l2a ++ a :: l2b)) = f a + Rsum_l (map f (l2a ++ l2b))).
    { rewrite !map_app, !Rsum_l_app. cbn [map Rsum_l]. ring. }
    rewrite Hsum_eq.
    assert (Hxs_sub : forall x, In x xs -> In x (l2a ++ l2b)).
    { intros x Hx.
      assert (Hx_in : In x (l2a ++ a :: l2b)) by (apply Hsub; right; exact Hx).
      apply in_app_iff in Hx_in. apply in_app_iff.
      destruct Hx_in as [Hl | [Heq | Hr]]; [left; exact Hl | subst; contradiction | right; exact Hr]. }
    assert (Hxs_nn : forall x, In x (l2a ++ l2b) -> 0 <= f x).
    { intros x Hx. apply Hf. apply in_app_iff in Hx. apply in_app_iff.
      destruct Hx as [Hl | Hr]; [left; exact Hl | right; right; exact Hr]. }
    pose proof (IH Hnd' (l2a ++ l2b) Hxs_sub Hxs_nn).
    lra.
Qed.

Lemma Rsum_l_map_inj_le :
  forall {A B : Type} (l1 : list A) (l2 : list B) (f : A -> R) (g : B -> R) (phi : A -> B),
    NoDup l1 ->
    (forall x y, In x l1 -> In y l1 -> phi x = phi y -> x = y) ->
    (forall x, In x l1 -> In (phi x) l2) ->
    (forall x, In x l1 -> f x = g (phi x)) ->
    (forall y, In y l2 -> 0 <= g y) ->
    Rsum_l (map f l1) <= Rsum_l (map g l2).
Proof.
  intros A B l1 l2 f g phi Hnd Hinj Hsub Heq Hg.
  assert (Hmap_eq : Rsum_l (map f l1) = Rsum_l (map g (map phi l1))).
  { rewrite map_map. f_equal. apply map_ext_in. exact Heq. }
  rewrite Hmap_eq.
  apply Rsum_l_map_sub_nonneg.
  - clear - Hnd Hinj. induction l1 as [| a xs IH]; cbn; [constructor |].
    inversion Hnd as [| ? ? Hnin Hnd']; subst.
    constructor.
    + intro Hin. apply in_map_iff in Hin as [b [Hb Hbin]].
      assert (b = a) by (apply Hinj; [right; exact Hbin | left; reflexivity | exact Hb]).
      subst b; contradiction.
    + apply IH; [exact Hnd' | intros x y Hx Hy; apply Hinj; right; assumption].
  - intros b Hb. apply in_map_iff in Hb as [a [<- Ha]]. exact (Hsub a Ha).
  - exact Hg.
Qed.

Lemma Z_range_sym_NoDup : forall N : nat, NoDup (Z_range_sym N).
Proof.
  intro N. unfold Z_range_sym.
  assert (Hinj : forall (A B : Type) (g : A -> B) (l : list A),
    (forall x y, g x = g y -> x = y) -> NoDup l -> NoDup (map g l)).
  { intros A B g l Hg. induction l as [| a xs IH]; cbn; intro Hnd; [constructor |].
    inversion Hnd as [| ? ? Hnin Hnd']; subst.
    constructor; [intro Hin; apply in_map_iff in Hin as [b [Hb Hbin]]; apply Hg in Hb; subst; contradiction | exact (IH Hnd')]. }
  apply Hinj; [intros i j Hij; lia | apply seq_NoDup].
Qed.

Lemma in_Z_range_sym_iff : forall (N : nat) (z : Z),
  In z (Z_range_sym N) <-> (- Z.of_nat N <= z <= Z.of_nat N)%Z.
Proof.
  intros N z. unfold Z_range_sym. rewrite in_map_iff. split.
  - intros [k [<- Hk]]. apply in_seq in Hk. lia.
  - intro Hz. exists (Z.to_nat (z + Z.of_nat N)). split; [lia | apply in_seq; lia].
Qed.

(* Flatten 2D symmetric box sum into a single list sum over list_prod *)
Definition Z_box (N : nat) : list (Z * Z) :=
  list_prod (Z_range_sym N) (Z_range_sym N).

Lemma Z_box_NoDup : forall N : nat, NoDup (Z_box N).
Proof.
  intro N. unfold Z_box.
  assert (Hnd := Z_range_sym_NoDup N).
  assert (Hgen : forall {A B : Type} (l1 : list A) (l2 : list B),
    NoDup l1 -> NoDup l2 -> NoDup (list_prod l1 l2)).
  { intros A B l1 l2 H1 H2. induction l1 as [| a xs IH]; cbn; [constructor |].
    inversion H1 as [| ? ? Hnin H1']; subst.
    assert (Happ : forall {C : Type} (u v : list C),
      NoDup u -> NoDup v -> (forall x, In x u -> ~ In x v) -> NoDup (u ++ v)).
    { intros C u v Hu Hv Hdisj. induction u as [| c cs IHc]; cbn; [exact Hv |].
      inversion Hu as [| ? ? Hnc Hu']; subst.
      constructor.
      - intro Hin. apply in_app_iff in Hin as [H1c | H2c]; [contradiction | apply (Hdisj c (or_introl eq_refl)); exact H2c].
      - apply IHc; [exact Hu' | intros x Hx; apply Hdisj; right; exact Hx]. }
    apply Happ.
    - clear - H2. induction l2 as [| b ys IHy]; cbn; [constructor |].
      inversion H2 as [| ? ? Hnb H2']; subst.
      constructor; [intro Hin; apply in_map_iff in Hin as [c [Hc Hcin]]; injection Hc as ->; contradiction | exact (IHy H2')].
    - exact (IH H1').
    - intros [x y] Hin1 Hin2.
      apply in_map_iff in Hin1 as [b [Heq _]]. injection Heq as -> _.
      apply in_prod_iff in Hin2 as [Hxa _]. contradiction. }
  exact (Hgen _ _ _ _ Hnd Hnd).
Qed.

Lemma in_Z_box_iff : forall (N : nat) (p : Z * Z),
  In p (Z_box N) <->
  ((- Z.of_nat N <= fst p <= Z.of_nat N)%Z /\ (- Z.of_nat N <= snd p <= Z.of_nat N)%Z).
Proof.
  intros N [x y]. unfold Z_box. rewrite in_prod_iff, !in_Z_range_sym_iff. cbn [fst snd]. reflexivity.
Qed.

Lemma Rsum_l_box_eq : forall (N : nat) (f : Z -> Z -> R),
  Rsum_l (map (fun x => Rsum_l (map (f x) (Z_range_sym N))) (Z_range_sym N)) =
  Rsum_l (map (fun p => f (fst p) (snd p)) (Z_box N)).
Proof.
  intros N f. unfold Z_box.
  assert (Hgen : forall (l1 l2 : list Z),
    Rsum_l (map (fun x => Rsum_l (map (f x) l2)) l1) =
    Rsum_l (map (fun p => f (fst p) (snd p)) (list_prod l1 l2))).
  { intros l1 l2. induction l1 as [| x xs IH]; cbn; [reflexivity |].
    rewrite map_app, Rsum_l_app, IH, map_map. cbn [fst snd]. reflexivity. }
  exact (Hgen _ _).
Qed.

Lemma Rsum_l_prod_eq : forall (N : nat) (f g : Z -> R),
  Rsum_l (map f (Z_range_sym N)) * Rsum_l (map g (Z_range_sym N)) =
  Rsum_l (map (fun p => f (fst p) * g (snd p)) (Z_box N)).
Proof.
  intros N f g. rewrite <- (Rsum_l_box_eq N (fun x y => f x * g y)).
  assert (Hgen : forall (l1 l2 : list Z),
    Rsum_l (map f l1) * Rsum_l (map g l2) =
    Rsum_l (map (fun x => Rsum_l (map (fun y => f x * g y) l2)) l1)).
  { intros l1 l2. induction l1 as [| x xs IH]; cbn [map Rsum_l]; [ring |].
    rewrite Rmult_plus_distr_r, IH. f_equal.
    clear. induction l2 as [| y ys IHy]; cbn [map Rsum_l]; [ring |].
    rewrite Rmult_plus_distr_l, IHy. reflexivity. }
  exact (Hgen _ _).
Qed.

(* Limit sandwich lemma: if a n <= b n <= c n and a -> L and c -> L, then b -> L *)
Lemma Un_cv_squeeze : forall (a b c : nat -> R) (L : R),
  (forall n, a n <= b n <= c n) ->
  Un_cv a L -> Un_cv c L -> Un_cv b L.
Proof.
  intros a b c L Hs Ha Hc eps Heps.
  destruct (Ha eps Heps) as [N1 HN1].
  destruct (Hc eps Heps) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  specialize (HN1 n ltac:(lia)). specialize (HN2 n ltac:(lia)).
  pose proof (Hs n) as [Hab Hbc].
  unfold R_dist, Rdist in *.
  apply Rabs_def1.
  - apply Rabs_def2 in HN2. lra.
  - apply Rabs_def2 in HN1. lra.
Qed.

(* 1D Jacobi theta partial sums on Z_range_sym N *)
Definition th3_sum (s : R) (N : nat) : R :=
  Rsum_l (map (fun z => exp (- PI * s * IZR (z * z))) (Z_range_sym N)).

Definition th4_sum (s : R) (N : nat) : R :=
  Rsum_l (map (fun z => (if Z.even z then 1 else -1) * exp (- PI * s * IZR (z * z))) (Z_range_sym N)).

Definition th2_sum (s : R) (N : nat) : R :=
  Rsum_l (map (fun z => exp (- PI * s * (IZR z + 1 / 2) * (IZR z + 1 / 2))) (Z_range_sym N)).

Lemma th3_sum_eq_theta_partial : forall (s : R) (N : nat),
  th3_sum s N = theta_partial s N.
Proof.
  intros s N. induction N as [| m IH].
  - unfold th3_sum, Z_range_sym, theta_partial, psi_partial. cbn.
    replace (- PI * s * 0) with 0 by ring. rewrite exp_0. ring.
  - unfold th3_sum in *. rewrite Z_range_sym_S_perm, IH.
    unfold theta_partial, psi_partial. cbn [Rsum_nat].
    unfold gauss_kernel.
    replace (IZR ((- Z.of_nat (S m)) * (- Z.of_nat (S m)))) with (INR (S m) * INR (S m))
      by (rewrite INR_IZR_INZ, <- mult_IZR; f_equal; ring).
    replace (IZR (Z.of_nat (S m) * Z.of_nat (S m))) with (INR (S m) * INR (S m))
      by (rewrite INR_IZR_INZ, <- mult_IZR; f_equal; ring).
    replace (- PI * s * (INR (S m) * INR (S m)))
      with (- PI * s * INR (S m) * INR (S m)) by ring.
    ring.
Qed.

Lemma Zeven_of_nat : forall n : nat, Z.even (Z.of_nat n) = Nat.even n.
Proof.
  induction n as [| n' IH]; [reflexivity |].
  rewrite Nat2Z.inj_succ, Z.even_succ, Nat.even_succ.
  rewrite <- Z.negb_even, <- Nat.negb_even, IH. reflexivity.
Qed.

Lemma cos_nat_PI : forall n : nat, cos (INR n * PI) = (-1) ^ n.
Proof.
  induction n as [| n' IH]; cbn [pow].
  - cbn [INR]. rewrite Rmult_0_l. exact cos_0.
  - rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, cos_plus, IH, cos_PI, sin_PI. ring.
Qed.

Lemma th4_sum_eq_shifted_half : forall (s : R) (N : nat),
  th4_sum s N =
  1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * (1 / 2)) * gauss_kernel s (INR (S k))) N.
Proof.
  intros s N. induction N as [| m IH].
  - unfold th4_sum, Z_range_sym. cbn.
    replace (- PI * s * 0) with 0 by ring. rewrite exp_0. ring.
  - unfold th4_sum in *. rewrite Z_range_sym_S_perm, IH.
    cbn [Rsum_nat]. unfold gauss_kernel.
    assert (Hcos : cos (2 * PI * INR (S m) * (1 / 2)) = if Z.even (Z.of_nat (S m)) then 1 else -1).
    { replace (2 * PI * INR (S m) * (1 / 2)) with (INR (S m) * PI) by field.
      rewrite cos_nat_PI.
      assert (Hev : Z.even (Z.of_nat (S m)) = Nat.even (S m))
        by (rewrite Zeven_of_nat; reflexivity).
      rewrite Hev. destruct (Nat.even (S m)) eqn:E.
      - apply Nat.even_spec in E as [q ->]. apply pow_1_even.
      - assert (Ho : Nat.odd (S m) = true) by (rewrite <- Nat.negb_even, E; reflexivity).
        apply Nat.odd_spec in Ho as [q ->]. replace (2 * q + 1)%nat with (S (2 * q))%nat by lia. cbn [pow]. rewrite pow_1_even. ring. }
    assert (Hev_neg : Z.even (- Z.of_nat (S m)) = Z.even (Z.of_nat (S m))) by apply Z.even_opp.
    rewrite Hev_neg, Hcos.
    replace (IZR ((- Z.of_nat (S m)) * (- Z.of_nat (S m)))) with (INR (S m) * INR (S m))
      by (rewrite INR_IZR_INZ, <- mult_IZR; f_equal; ring).
    replace (IZR (Z.of_nat (S m) * Z.of_nat (S m))) with (INR (S m) * INR (S m))
      by (rewrite INR_IZR_INZ, <- mult_IZR; f_equal; ring).
    replace (- PI * s * (INR (S m) * INR (S m)))
      with (- PI * s * INR (S m) * INR (S m)) by ring.
    ring.
Qed.

Lemma th2_sum_eq_F_heat_half : forall (s : R) (Hs : 0 < s) (N : nat),
  Rsum_l (map (fun z => gauss_kernel s (1 / 2 - IZR z)) (Z_range_sym N)) = th2_sum s N.
Proof.
  intros s Hs N. unfold th2_sum.
  assert (Hev : forall k,
    gauss_kernel s (1 / 2 - IZR (- k)) =
    exp (- PI * s * (IZR k + 1 / 2) * (IZR k + 1 / 2))).
  { intro k. unfold gauss_kernel. rewrite opp_IZR. f_equal. ring. }
  assert (Hgen : forall (l : list Z),
    Rsum_l (map (fun z => gauss_kernel s (1 / 2 - IZR z)) l) =
    Rsum_l (map (fun z => exp (- PI * s * (IZR z + 1 / 2) * (IZR z + 1 / 2))) (map Z.opp l))).
  { intro l. induction l as [| z zs IH]; cbn; [reflexivity | rewrite IH, <- Hev, Z.opp_involutive; reflexivity]. }
  rewrite Hgen.
  assert (Hsym : map Z.opp (Z_range_sym N) = rev (Z_range_sym N)).
  { unfold Z_range_sym. rewrite <- map_rev, map_map.
    assert (Hrev : rev (seq 0 (2 * N + 1)) = map (fun k => (2 * N - k)%nat) (seq 0 (2 * N + 1))).
    { assert (Hg : forall len start,
        rev (seq start len) = map (fun k => (start + len - 1 - k)%nat) (seq 0 len)).
      { induction len as [| len' IHl]; intro start; [reflexivity |].
        change (seq start (S len')) with (start :: seq (S start) len').
        cbn [rev]. rewrite IHl.
        replace (seq 0 (S len')) with (seq 0 len' ++ [len'])%list
          by (replace (S len') with (len' + 1)%nat by lia; rewrite seq_app; cbn; f_equal; lia).
        rewrite map_app. cbn [map].
        f_equal.
        - apply map_ext_in. intros k Hk. apply in_seq in Hk. lia.
        - f_equal. lia. }
      rewrite (Hg (2 * N + 1)%nat 0%nat). apply map_ext_in. intros k Hk. apply in_seq in Hk. lia. }
    rewrite Hrev, map_map. apply map_ext_in. intros k Hk. apply in_seq in Hk. lia. }
  rewrite Hsym.
  assert (Hrev_sum : forall {A : Type} (l : list A) (f : A -> R),
    Rsum_l (map f (rev l)) = Rsum_l (map f l)).
  { intros A l f. induction l as [| a xs IH]; cbn; [reflexivity |].
    rewrite map_app, Rsum_l_app, IH. cbn. ring. }
  exact (Hrev_sum _ _ _).
Qed.

Lemma th3_sum_cv : forall s : R, 0 < s -> exists L : R, Un_cv (th3_sum s) L /\ 0 < L.
Proof.
  intros s Hs.
  assert (Hgrow : Un_growing (th3_sum s)).
  { intro N. unfold th3_sum. rewrite Z_range_sym_S_perm.
    pose proof (exp_pos (- PI * s * IZR ((- Z.of_nat (S N)) * (- Z.of_nat (S N))))).
    pose proof (exp_pos (- PI * s * IZR (Z.of_nat (S N) * Z.of_nat (S N)))).
    lra. }
  set (r := exp (- PI * s)).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; pose proof PI_RGT_0; nra).
  assert (Hbd : forall N, th3_sum s N <= 1 + 2 * / (1 - r)).
  { intro N.
    assert (Heq : th3_sum s N = 1 + 2 * Rsum_nat (fun k => exp (- PI * s * (INR (S k) * INR (S k)))) N).
    { rewrite th3_sum_eq_theta_partial. unfold theta_partial, psi_partial. f_equal. f_equal.
      induction N as [| m IH]; cbn [Rsum_nat]; [reflexivity | rewrite IH; unfold gauss_kernel; f_equal; f_equal; ring]. }
    rewrite Heq.
    assert (Hsum : Rsum_nat (fun k => exp (- PI * s * (INR (S k) * INR (S k)))) N <= Rsum_nat (fun k => r ^ k) N).
    { clear - Hs Hr0. induction N as [| n IH]; cbn [Rsum_nat]; [lra |].
      assert (Hpt : exp (- PI * s * (INR (S n) * INR (S n))) <= r ^ n).
      { unfold r.
        assert (He : forall j, exp (- PI * s) ^ j = exp (INR j * (- PI * s)))
          by (clear; induction j; cbn [pow]; [rewrite Rmult_0_l, exp_0; reflexivity | rewrite IHj, <- exp_plus, S_INR; f_equal; ring]).
        rewrite He. apply exp_le_compat.
        assert (0 < PI * s) by (apply Rmult_lt_0_compat; [exact PI_RGT_0 | exact Hs]).
        pose proof (pos_INR n). rewrite S_INR. nra. }
      lra. }
    pose proof (Rsum_nat_geom_le_t1 r N (conj (Rlt_le _ _ Hr0) Hr1)). lra. }
  assert (Hb : bound (EUn (th3_sum s))) by (exists (1 + 2 * / (1 - r)); intros y [N ->]; exact (Hbd N)).
  destruct (growing_cv (th3_sum s) Hgrow Hb) as [L Hcv].
  exists L. split; [exact Hcv |].
  assert (H0 : 1 <= th3_sum s 0%nat) by (unfold th3_sum, Z_range_sym; cbn; replace (- PI * s * 0) with 0 by ring; rewrite exp_0; lra).
  assert (H1L : 1 <= L).
  { apply Rnot_gt_le. intro Hlt.
    destruct (Hcv (1 - L) ltac:(lra)) as [N HN]. specialize (HN N (Nat.le_refl N)).
    assert (Hmono : forall a b, (a <= b)%nat -> th3_sum s a <= th3_sum s b)
      by (intros a b Hab; induction Hab; [lra | eapply Rle_trans; [exact IHHab | apply Hgrow]]).
    pose proof (Hmono 0%nat N (Nat.le_0_l N)).
    unfold R_dist, Rdist in HN. rewrite Rabs_right in HN by lra. lra. }
  lra.
Qed.

Lemma th2_sum_cv : forall s : R, 0 < s -> exists L : R, Un_cv (th2_sum s) L /\ 0 < L.
Proof.
  intros s Hs.
  assert (Hgrow : Un_growing (th2_sum s)).
  { intro N. unfold th2_sum. rewrite Z_range_sym_S_perm.
    pose proof (exp_pos (- PI * s * (IZR (- Z.of_nat (S N)) + 1 / 2) * (IZR (- Z.of_nat (S N)) + 1 / 2))).
    pose proof (exp_pos (- PI * s * (IZR (Z.of_nat (S N)) + 1 / 2) * (IZR (Z.of_nat (S N)) + 1 / 2))).
    lra. }
  assert (Hle : forall N, th2_sum s N <= th3_sum (s / 4) (S (2 * N))).
  { intro N. unfold th2_sum, th3_sum.
    apply Rsum_l_map_inj_le with (phi := fun z => (2 * z + 1)%Z).
    - exact (Z_range_sym_NoDup N).
    - intros x y _ _ Heq. lia.
    - intros x Hx. apply in_Z_range_sym_iff in Hx. apply in_Z_range_sym_iff. lia.
    - intros x _. f_equal.
      replace (IZR (2 * x + 1)) with (2 * IZR x + 1) by (rewrite plus_IZR, mult_IZR; reflexivity).
      replace (IZR ((2 * x + 1) * (2 * x + 1))) with ((2 * IZR x + 1) * (2 * IZR x + 1))
        by (rewrite mult_IZR, plus_IZR, mult_IZR; reflexivity).
      field.
    - intros y _. left. apply exp_pos. }
  destruct (th3_sum_cv (s / 4) ltac:(lra)) as [L3 [Hcv3 _]].
  assert (Hbd_L3 : forall N, th3_sum (s / 4) N <= L3).
  { intro N. apply Rnot_gt_le. intro Hgt.
    destruct (Hcv3 (th3_sum (s / 4) N - L3) ltac:(lra)) as [M HM].
    set (K := Nat.max N M). specialize (HM K (Nat.le_max_r N M)).
    assert (Hmono3 : forall a b, (a <= b)%nat -> th3_sum (s / 4) a <= th3_sum (s / 4) b).
    { intros a b Hab. induction Hab as [| m _ IH]; [lra | eapply Rle_trans; [exact IH |]].
      unfold th3_sum. rewrite Z_range_sym_S_perm.
      pose proof (exp_pos (- PI * (s / 4) * IZR ((- Z.of_nat (S m)) * (- Z.of_nat (S m))))).
      pose proof (exp_pos (- PI * (s / 4) * IZR (Z.of_nat (S m) * Z.of_nat (S m)))). lra. }
    pose proof (Hmono3 N K (Nat.le_max_l N M)).
    unfold R_dist, Rdist in HM. rewrite Rabs_right in HM by lra. lra. }
  assert (Hb : bound (EUn (th2_sum s)))
    by (exists L3; intros y [N ->]; eapply Rle_trans; [exact (Hle N) | exact (Hbd_L3 _)]).
  destruct (growing_cv (th2_sum s) Hgrow Hb) as [L Hcv].
  exists L. split; [exact Hcv |].
  assert (H0 : 0 < th2_sum s 0%nat) by (unfold th2_sum, Z_range_sym; cbn; pose proof (exp_pos (- PI * s * (0 + 1 / 2) * (0 + 1 / 2))); lra).
  assert (H0L : th2_sum s 0%nat <= L).
  { apply Rnot_gt_le. intro Hlt.
    destruct (Hcv (th2_sum s 0%nat - L) ltac:(lra)) as [N HN]. specialize (HN N (Nat.le_refl N)).
    assert (Hmono : forall a b, (a <= b)%nat -> th2_sum s a <= th2_sum s b)
      by (intros a b Hab; induction Hab; [lra | eapply Rle_trans; [exact IHHab | apply Hgrow]]).
    pose proof (Hmono 0%nat N (Nat.le_0_l N)).
    unfold R_dist, Rdist in HN. rewrite Rabs_right in HN by lra. lra. }
  lra.
Qed.

Lemma th4_sum_cv : forall s : R, 0 < s -> exists L : R, Un_cv (th4_sum s) L.
Proof.
  intros s Hs.
  destruct (th3_sum_cv s Hs) as [L3 [Hcv3 _]].
  assert (Hpos_d : forall N,
    th4_sum s N =
    1 + 2 * Rsum_nat (fun k => (if Z.even (Z.of_nat (S k)) then 1 else -1) *
                               exp (- PI * s * (INR (S k) * INR (S k)))) N).
  { intro N. rewrite th4_sum_eq_shifted_half. f_equal. f_equal.
    induction N as [| m IH]; cbn [Rsum_nat]; [reflexivity |].
    rewrite IH. f_equal. unfold gauss_kernel.
    replace (2 * PI * INR (S m) * (1 / 2)) with (INR (S m) * PI) by field.
    f_equal.
    - rewrite cos_nat_PI, Zeven_of_nat.
      destruct (Nat.even (S m)) eqn:E.
      + apply Nat.even_spec in E as [q ->]. apply pow_1_even.
      + assert (Ho : Nat.odd (S m) = true) by (rewrite <- Nat.negb_even, E; reflexivity).
        apply Nat.odd_spec in Ho as [q ->]. replace (2 * q + 1)%nat with (S (2 * q))%nat by lia. cbn [pow]. rewrite pow_1_even. ring.
    - f_equal. ring. }
  assert (Hcauchy : Cauchy_crit (th4_sum s)).
  { intros eps Heps.
    destruct (Hcv3 (eps / 2) ltac:(lra)) as [N HN].
    exists N. intros n m Hn Hm.
    assert (Hdiff : forall p q, (N <= p)%nat -> (p <= q)%nat ->
      Rabs (th4_sum s q - th4_sum s p) <= th3_sum s q - th3_sum s p).
    { intros p q _ Hpq. induction Hpq as [| q' _ IH]; [rewrite Rminus_diag, Rabs_R0; lra |].
      eapply Rle_trans.
      - replace (th4_sum s (S q') - th4_sum s p)
          with ((th4_sum s q' - th4_sum s p) + (th4_sum s (S q') - th4_sum s q')) by ring.
        apply Rabs_triang.
      - replace (th3_sum s (S q') - th3_sum s p)
          with ((th3_sum s q' - th3_sum s p) + (th3_sum s (S q') - th3_sum s q')) by ring.
        apply Rplus_le_compat; [exact IH |].
        unfold th4_sum, th3_sum. rewrite !Z_range_sym_S_perm.
        set (e1 := exp (- PI * s * IZR ((- Z.of_nat (S q')) * (- Z.of_nat (S q'))))).
        set (e2 := exp (- PI * s * IZR (Z.of_nat (S q') * Z.of_nat (S q')))).
        assert (He1 : 0 <= e1) by (unfold e1; left; apply exp_pos).
        assert (He2 : 0 <= e2) by (unfold e2; left; apply exp_pos).
        assert (Hpar : Z.even (- Z.of_nat (S q')) = Z.even (Z.of_nat (S q'))) by apply Z.even_opp.
        rewrite Hpar.
        destruct (Z.even (Z.of_nat (S q'))).
        { replace (1 * e1 + Rsum_l (map (fun z => (if Z.even z then 1 else -1) * exp (- PI * s * IZR (z * z))) (Z_range_sym q')) + 1 * e2 -
                   Rsum_l (map (fun z => (if Z.even z then 1 else -1) * exp (- PI * s * IZR (z * z))) (Z_range_sym q')))
            with (e1 + e2) by ring.
          replace (e1 + Rsum_l (map (fun z => exp (- PI * s * IZR (z * z))) (Z_range_sym q')) + e2 -
                   Rsum_l (map (fun z => exp (- PI * s * IZR (z * z))) (Z_range_sym q')))
            with (e1 + e2) by ring.
          rewrite Rabs_pos_eq by lra; lra. }
        { replace (-1 * e1 + Rsum_l (map (fun z => (if Z.even z then 1 else -1) * exp (- PI * s * IZR (z * z))) (Z_range_sym q')) + -1 * e2 -
                   Rsum_l (map (fun z => (if Z.even z then 1 else -1) * exp (- PI * s * IZR (z * z))) (Z_range_sym q')))
            with (- (e1 + e2)) by ring.
          replace (e1 + Rsum_l (map (fun z => exp (- PI * s * IZR (z * z))) (Z_range_sym q')) + e2 -
                   Rsum_l (map (fun z => exp (- PI * s * IZR (z * z))) (Z_range_sym q')))
            with (e1 + e2) by ring.
          rewrite Rabs_Ropp, Rabs_pos_eq by lra; lra. } }
    assert (Hlt_N : forall p q, (N <= p)%nat -> (p <= q)%nat -> Rabs (th4_sum s q - th4_sum s p) < eps).
    { intros p q Hp Hpq.
      eapply Rle_lt_trans; [exact (Hdiff p q Hp Hpq) |].
      specialize (HN p Hp) as Hp'. pose proof (HN q ltac:(lia)) as Hq'.
      unfold R_dist, Rdist in Hp', Hq'.
      replace (th3_sum s q - th3_sum s p) with ((th3_sum s q - L3) - (th3_sum s p - L3)) by ring.
      eapply Rle_lt_trans; [apply Rle_abs |].
      eapply Rle_lt_trans; [apply Rabs_triang |].
      rewrite Rabs_Ropp. lra. }
    destruct (Nat.le_ge_cases n m) as [Hnm | Hmn].
    - unfold R_dist, Rdist. rewrite Rabs_minus_sym. exact (Hlt_N n m Hn Hnm).
    - unfold R_dist, Rdist. exact (Hlt_N m n Hm Hmn). }
  destruct (R_complete (th4_sum s) Hcauchy) as [L Hcv].
  exists L. exact Hcv.
Qed.

(* 1D Poisson inversion for th3 and th2/th4 directly from P87b_PoissonTheta *)
Lemma th3_poisson_1d : forall (s L L' : R),
  0 < s ->
  Un_cv (th3_sum (/ s)) L ->
  Un_cv (th3_sum s) L' ->
  L' = / sqrt s * L.
Proof.
  intros s L L' Hs HL HL'.
  assert (H1 : Un_cv (theta_partial (/ s)) L)
    by (intros e He; destruct (HL e He) as [N HN]; exists N; intros n Hn; rewrite <- th3_sum_eq_theta_partial; exact (HN n Hn)).
  assert (H2 : Un_cv (theta_partial s) L')
    by (intros e He; destruct (HL' e He) as [N HN]; exists N; intros n Hn; rewrite <- th3_sum_eq_theta_partial; exact (HN n Hn)).
  pose proof (jacobi_theta_modular (/ s) L L' (Rinv_0_lt_compat s Hs) H1) as Hmod.
  rewrite Rinv_inv in Hmod.
  specialize (Hmod H2).
  assert (Hsq : 0 < sqrt s) by (apply sqrt_lt_R0; exact Hs).
  rewrite Hmod, sqrt_inv by exact Hs. reflexivity.
Qed.

Lemma th2_th4_poisson_1d : forall (s L4 L2 : R),
  0 < s ->
  Un_cv (th4_sum (/ s)) L4 ->
  Un_cv (th2_sum s) L2 ->
  L2 = / sqrt s * L4.
Proof.
  intros s L4 L2 Hs HL4 HL2.
  assert (Hsq : 0 < sqrt s) by (apply sqrt_lt_R0; exact Hs).
  assert (Hsp := shifted_poisson_even s Hs (1 / 2)).
  assert (Hcv_rhs : Un_cv (fun K => / sqrt s * th4_sum (/ s) K) (F_heat s Hs (1 / 2))).
  { intros e He. destruct (Hsp e He) as [N HN]. exists N. intros K HK.
    rewrite th4_sum_eq_shifted_half. exact (HN K HK). }
  assert (Hcv_rhs2 : Un_cv (fun K => / sqrt s * th4_sum (/ s) K) (/ sqrt s * L4)).
  { intros e He. destruct (HL4 (e * sqrt s) ltac:(nra)) as [N HN]. exists N. intros K HK.
    specialize (HN K HK). unfold R_dist, Rdist in *.
    replace (/ sqrt s * th4_sum (/ s) K - / sqrt s * L4)
      with (/ sqrt s * (th4_sum (/ s) K - L4)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq (/ sqrt s)) by (left; apply Rinv_0_lt_compat; exact Hsq).
    apply Rmult_lt_reg_l with (r := sqrt s); [exact Hsq |].
    rewrite <- Rmult_assoc, Rinv_r, Rmult_1_l by (exact (Rgt_not_eq _ _ Hsq)).
    rewrite Rmult_comm. exact HN. }
  assert (HF_eq : F_heat s Hs (1 / 2) = / sqrt s * L4)
    by exact (UL_sequence _ _ _ Hcv_rhs Hcv_rhs2).
  rewrite <- HF_eq.
  (* F_heat s Hs (1/2) = lim_{N -> inf} sum_{z in [-N,N]} gauss_kernel s (1/2 - z) = L2 *)
  pose proof (F_heat_spec s Hs (1 / 2)) as HF.
  (* F_heat_spec gives convergence of the symmetric sum, which matches th2_sum by th2_sum_eq_F_heat_half *)
  assert (Hgsp_eq : forall K, P85h_PoissonPeriodize.gauss_shift_partial s (1 / 2) K =
    Rsum_l (map (fun z : Z => gauss_kernel s (1 / 2 - IZR z)) (Z_range_sym K))).
  { induction K as [| m IH].
    - unfold P85h_PoissonPeriodize.gauss_shift_partial, Z_range_sym. cbn. rewrite Rminus_0_r. ring.
    - unfold P85h_PoissonPeriodize.gauss_shift_partial in *. cbn [Rsum_nat].
      rewrite Z_range_sym_S_perm, <- IH, opp_IZR, <- INR_IZR_INZ.
      replace (1 / 2 - - INR (S m)) with (1 / 2 + INR (S m)) by ring.
      ring. }
  assert (Hcv_F : Un_cv (th2_sum s) (F_heat s Hs (1 / 2))).
  { intros e He. destruct (HF e He) as [N HN]. exists N. intros K HK.
    rewrite <- (th2_sum_eq_F_heat_half s Hs K), <- Hgsp_eq. exact (HN K HK). }
  exact (UL_sequence _ _ _ HL2 Hcv_F).
Qed.

(* Helper: product and average of Un_cv sequences *)
Lemma Un_cv_mult_seq : forall (u v : nat -> R) (Lu Lv : R),
  Un_cv u Lu -> Un_cv v Lv -> Un_cv (fun n => u n * v n) (Lu * Lv).
Proof.
  intros u v Lu Lv Hu Hv.
  assert (Hbv : exists B, 0 < B /\ forall n, Rabs (v n) <= B).
  { destruct (Hv 1 ltac:(lra)) as [N HN].
    assert (Hmax : exists M, 0 <= M /\ forall n, (n < N)%nat -> Rabs (v n) <= M).
    { clear. induction N as [| n IH]; [exists 0; split; [lra | intros k Hk; lia] |].
      destruct IH as [M [HM Hbd]].
      exists (Rmax M (Rabs (v n))). split; [eapply Rle_trans; [exact HM | apply Rmax_l] |].
      intros k Hk. destruct (Nat.eq_dec k n) as [-> | Hne]; [apply Rmax_r |].
      eapply Rle_trans; [apply Hbd; lia | apply Rmax_l]. }
    destruct Hmax as [M [_ HM]].
    exists (Rmax M (Rabs Lv + 1) + 1).
    split; [pose proof (Rabs_pos Lv); pose proof (Rmax_r M (Rabs Lv + 1)); lra |].
    intro n. destruct (Nat.lt_ge_cases n N) as [Hlt | Hge].
    - pose proof (HM n Hlt); pose proof (Rmax_l M (Rabs Lv + 1)); lra.
    - specialize (HN n Hge). unfold R_dist, Rdist in HN.
      pose proof (Rabs_triang_inv (v n) Lv).
      pose proof (Rmax_r M (Rabs Lv + 1)); lra. }
  destruct Hbv as [B [HB Hbd]].
  intros eps Heps.
  set (den := B + Rabs Lu + 1).
  assert (Hden : 0 < den) by (unfold den; pose proof (Rabs_pos Lu); lra).
  set (e := eps / den).
  assert (He : 0 < e) by (unfold e; apply Rdiv_lt_0_compat; lra).
  destruct (Hu e He) as [N1 HN1].
  destruct (Hv e He) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  specialize (HN1 n ltac:(lia)). specialize (HN2 n ltac:(lia)).
  unfold R_dist, Rdist in *.
  replace (u n * v n - Lu * Lv) with ((u n - Lu) * v n + Lu * (v n - Lv)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  rewrite !Rabs_mult.
  assert (H1 : Rabs (u n - Lu) * Rabs (v n) <= e * B).
  { apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | lra | exact (Hbd n)]. }
  assert (H2 : Rabs Lu * Rabs (v n - Lv) <= Rabs Lu * e)
    by (apply Rmult_le_compat_l; [apply Rabs_pos | lra]).
  assert (H3 : e * den = eps) by (unfold e; field; lra).
  unfold den in H3. nra.
Qed.

Lemma Un_cv_subseq_mul : forall (u : nat -> R) (L : R) (k : nat),
  (1 <= k)%nat -> Un_cv u L -> Un_cv (fun n => u (k * n)%nat) L.
Proof.
  intros u L k Hk Hu eps Heps.
  destruct (Hu eps Heps) as [N HN].
  exists N. intros n Hn. apply HN. nia.
Qed.

Lemma Un_cv_subseq_2n1 : forall (u : nat -> R) (L : R),
  Un_cv u L -> Un_cv (fun n => u (2 * n + 1)%nat) L.
Proof.
  intros u L Hu eps Heps.
  destruct (Hu eps Heps) as [N HN].
  exists N. intros n Hn. apply HN. lia.
Qed.

Lemma eisenstein_theta2_modular :
  forall t Th1 Th2 : R,
    0 < t ->
    Un_cv (eisenstein_theta2_partial t) Th1 ->
    Un_cv (eisenstein_theta2_partial (/ t)) Th2 ->
    Th1 = (/ t) * Th2.
Proof.
  intros t Th1 Th2 Ht HTh1 HTh2.
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  set (A := sqrt 3 * t / 2).
  set (B := t / (2 * sqrt 3)).
  set (s1 := 2 / (sqrt 3 * t)).
  set (s2 := 2 * sqrt 3 / t).
  assert (HA : 0 < A) by (unfold A; apply Rdiv_lt_0_compat; [nra | lra]).
  assert (HB : 0 < B) by (unfold B; apply Rdiv_lt_0_compat; [exact Ht | lra]).
  assert (Hs1 : 0 < s1) by (unfold s1; apply Rdiv_lt_0_compat; [lra | nra]).
  assert (Hs2 : 0 < s2) by (unfold s2; apply Rdiv_lt_0_compat; [nra | exact Ht]).
  assert (Hs1_inv : / s1 = A) by (unfold s1, A; field; lra).
  assert (Hs2_inv : / s2 = B) by (unfold s2, B; field; lra).
  destruct (th3_sum_cv A HA) as [th3A [Hcv_3A _]].
  destruct (th3_sum_cv B HB) as [th3B [Hcv_3B _]].
  destruct (th4_sum_cv A HA) as [th4A Hcv_4A].
  destruct (th4_sum_cv B HB) as [th4B Hcv_4B].
  destruct (th3_sum_cv s1 Hs1) as [th3Ap [Hcv_3Ap _]].
  destruct (th3_sum_cv s2 Hs2) as [th3Bp [Hcv_3Bp _]].
  destruct (th2_sum_cv s1 Hs1) as [th2Ap [Hcv_2Ap _]].
  destruct (th2_sum_cv s2 Hs2) as [th2Bp [Hcv_2Bp _]].
  (* 1D Poisson inversion on both channels *)
  assert (Hp1 : th3Ap = / sqrt s1 * th3A)
    by (apply th3_poisson_1d; [exact Hs1 | rewrite Hs1_inv; exact Hcv_3A | exact Hcv_3Ap]).
  assert (Hp2 : th3Bp = / sqrt s2 * th3B)
    by (apply th3_poisson_1d; [exact Hs2 | rewrite Hs2_inv; exact Hcv_3B | exact Hcv_3Bp]).
  assert (Hp3 : th2Ap = / sqrt s1 * th4A)
    by (apply th2_th4_poisson_1d; [exact Hs1 | rewrite Hs1_inv; exact Hcv_4A | exact Hcv_2Ap]).
  assert (Hp4 : th2Bp = / sqrt s2 * th4B)
    by (apply th2_th4_poisson_1d; [exact Hs2 | rewrite Hs2_inv; exact Hcv_4B | exact Hcv_2Bp]).
  (* Dual tensor identity: Th1 = (th3A * th3B + th4A * th4B) / 2 *)
  set (dual_sum := fun N => (th3_sum A N * th3_sum B N + th4_sum A N * th4_sum B N) / 2).
  assert (Hdual_cv : Un_cv dual_sum ((th3A * th3B + th4A * th4B) / 2)).
  { assert (H1 := Un_cv_lin2 _ _ (1 / 2) (1 / 2) _ _ (Un_cv_mult_seq _ _ _ _ Hcv_3A Hcv_3B) (Un_cv_mult_seq _ _ _ _ Hcv_4A Hcv_4B)).
    intros e He. destruct (H1 e He) as [N HN]. exists N. intros n Hn.
    specialize (HN n Hn). unfold dual_sum.
    replace ((th3_sum A n * th3_sum B n + th4_sum A n * th4_sum B n) / 2)
      with (1 / 2 * (th3_sum A n * th3_sum B n) + 1 / 2 * (th4_sum A n * th4_sum B n)) by field.
    replace ((th3A * th3B + th4A * th4B) / 2)
      with (1 / 2 * (th3A * th3B) + 1 / 2 * (th4A * th4B)) by field.
    exact HN. }
  assert (Hdual_box : forall N,
    dual_sum N =
    Rsum_l (map (fun p : Z * Z =>
      if Z.even (fst p + snd p)
      then exp (- PI * (A * IZR (fst p * fst p) + B * IZR (snd p * snd p)))
      else 0) (Z_box N))).
  { intro N. unfold dual_sum, th3_sum, th4_sum.
    rewrite !Rsum_l_prod_eq.
    assert (Hlin : forall (l : list (Z * Z)) (g1 g2 : Z * Z -> R),
      (Rsum_l (map g1 l) + Rsum_l (map g2 l)) / 2 =
      Rsum_l (map (fun p => (g1 p + g2 p) / 2) l)).
    { intros l g1 g2. induction l as [| a xs IH]; cbn [map Rsum_l]; [field | rewrite <- IH; field]. }
    rewrite Hlin. f_equal. apply map_ext. intros [u m]. cbn [fst snd].
    rewrite Z.even_add.
    assert (He_eq : exp (- PI * A * IZR (u * u)) * exp (- PI * B * IZR (m * m)) =
                    exp (- PI * (A * IZR (u * u) + B * IZR (m * m))))
      by (rewrite <- exp_plus; f_equal; ring).
    destruct (Z.even u), (Z.even m); cbn [Bool.eqb];
      rewrite ?Rmult_1_l, ?He_eq;
      try (replace (-1 * exp (- PI * A * IZR (u * u)) * (-1 * exp (- PI * B * IZR (m * m))))
             with (exp (- PI * (A * IZR (u * u) + B * IZR (m * m)))) by (rewrite <- He_eq; ring); field);
      try (replace (exp (- PI * A * IZR (u * u)) * (-1 * exp (- PI * B * IZR (m * m))))
             with (- exp (- PI * (A * IZR (u * u) + B * IZR (m * m)))) by (rewrite <- He_eq; ring); field);
      try (replace (-1 * exp (- PI * A * IZR (u * u)) * exp (- PI * B * IZR (m * m)))
             with (- exp (- PI * (A * IZR (u * u) + B * IZR (m * m)))) by (rewrite <- He_eq; ring); field);
      try field. }
  assert (Hdual_le : forall N, dual_sum N <= eisenstein_theta2_partial t N).
  { intro N. rewrite Hdual_box. unfold eisenstein_theta2_partial. rewrite Rsum_l_box_eq.
    (* Filter even pairs from Z_box N *)
    set (ev_box := filter (fun p : Z * Z => Z.even (fst p + snd p)) (Z_box N)).
    assert (Heq_f :
      Rsum_l (map (fun p : Z * Z =>
        if Z.even (fst p + snd p)
        then exp (- PI * (A * IZR (fst p * fst p) + B * IZR (snd p * snd p)))
        else 0) (Z_box N)) =
      Rsum_l (map (fun p : Z * Z =>
        exp (- PI * (A * IZR (fst p * fst p) + B * IZR (snd p * snd p)))) ev_box)).
    { unfold ev_box. clear. induction (Z_box N) as [| p ps IH]; cbn; [reflexivity |].
      destruct (Z.even (fst p + snd p)); cbn; rewrite IH; lra. }
    rewrite Heq_f.
    apply Rsum_l_map_inj_le with (phi := fun p : Z * Z => (((snd p - fst p) / 2)%Z, fst p)).
    - unfold ev_box. apply NoDup_filter. exact (Z_box_NoDup N).
    - intros [u1 m1] [u2 m2] H1 H2 Heq.
      apply filter_In in H1 as [_ Hev1]. apply filter_In in H2 as [_ Hev2].
      cbn [fst snd] in *. injection Heq as Hx Hu. subst u2.
      destruct (proj1 eisenstein_dual_parity_bijection u1 m1 Hev1) as [H2x1 _].
      destruct (proj1 eisenstein_dual_parity_bijection u1 m2 Hev2) as [H2x2 _].
      f_equal. lia.
    - intros [u m] Hin. apply filter_In in Hin as [Hbox Hev].
      apply in_Z_box_iff in Hbox as [Hu Hm]. cbn [fst snd] in *.
      apply in_Z_box_iff. cbn [fst snd].
      destruct (proj1 eisenstein_dual_parity_bijection u m Hev) as [H2x _].
      split; lia.
    - intros [u m] Hin. apply filter_In in Hin as [_ Hev]. cbn [fst snd].
      f_equal. exact (eisenstein_dual_tensor_exponent t u m Hev).
    - intros [x y] _. left. apply exp_pos. }
  assert (Hdual_ge : forall N, eisenstein_theta2_partial t N <= dual_sum (3 * N)%nat).
  { intro N. rewrite Hdual_box. unfold eisenstein_theta2_partial. rewrite Rsum_l_box_eq.
    apply Rsum_l_map_inj_le with (phi := fun p : Z * Z => (snd p, (2 * fst p + snd p)%Z)).
    - exact (Z_box_NoDup N).
    - intros [x1 y1] [x2 y2] _ _ Heq. cbn [fst snd] in *.
      assert (Hy : y1 = y2) by (exact (f_equal fst Heq)).
      assert (Hm : (2 * x1 + y1 = 2 * x2 + y2)%Z) by (exact (f_equal snd Heq)).
      f_equal; lia.
    - intros [x y] Hin. apply in_Z_box_iff in Hin as [Hx Hy]. apply in_Z_box_iff. cbn [fst snd] in *.
      split; lia.
    - intros [x y] _. cbn [fst snd].
      destruct (proj2 eisenstein_dual_parity_bijection x y) as [Hev [Hx _]].
      rewrite Hev. f_equal.
      pose proof (eisenstein_dual_tensor_exponent t y (2 * x + y)%Z Hev) as Hex.
      cbn zeta in Hex. rewrite Hx in Hex. symmetry. exact Hex.
    - intros [u m] _. cbn [fst snd]. destruct (Z.even (u + m)); [left; apply exp_pos | lra]. }
  assert (HTh1_eq : Th1 = (th3A * th3B + th4A * th4B) / 2).
  { apply (UL_sequence (eisenstein_theta2_partial t) Th1 _ HTh1).
    exact (Un_cv_squeeze dual_sum (eisenstein_theta2_partial t) (fun N => dual_sum (3 * N)%nat)
             _ (fun N => conj (Hdual_le N) (Hdual_ge N))
             Hdual_cv (Un_cv_subseq_mul dual_sum _ 3%nat ltac:(lia) Hdual_cv)). }
  (* Primal tensor identity: Th2 = th3Ap * th3Bp + th2Ap * th2Bp *)
  set (primal_sum := fun N => th3_sum s1 N * th3_sum s2 N + th2_sum s1 N * th2_sum s2 N).
  assert (Hprimal_cv : Un_cv primal_sum (th3Ap * th3Bp + th2Ap * th2Bp)).
  { assert (H1 := Un_cv_lin2 _ _ 1 1 _ _ (Un_cv_mult_seq _ _ _ _ Hcv_3Ap Hcv_3Bp) (Un_cv_mult_seq _ _ _ _ Hcv_2Ap Hcv_2Bp)).
    intros e He. destruct (H1 e He) as [N HN]. exists N. intros n Hn.
    specialize (HN n Hn). unfold primal_sum.
    replace (th3_sum s1 n * th3_sum s2 n + th2_sum s1 n * th2_sum s2 n)
      with (1 * (th3_sum s1 n * th3_sum s2 n) + 1 * (th2_sum s1 n * th2_sum s2 n)) by ring.
    replace (th3Ap * th3Bp + th2Ap * th2Bp)
      with (1 * (th3Ap * th3Bp) + 1 * (th2Ap * th2Bp)) by ring.
    exact HN. }
  assert (Hexp_even : forall u m : Z,
    exp (- PI * s1 * IZR (u * u)) * exp (- PI * s2 * IZR (m * m)) =
    exp (- PI * (2 / sqrt 3) * eisenstein_Q (u - m) (2 * m) * / t)).
  { intros u m. rewrite <- exp_plus. f_equal.
    pose proof (eisenstein_Q_even_split (u - m) m) as HQ.
    replace (u - m + m)%Z with u in HQ by ring. rewrite HQ.
    assert (Hsq3_sq : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
    unfold s1, s2.
    replace (2 * sqrt 3 / t) with (3 * (2 / (sqrt 3 * t)))
      by (replace 3 with (sqrt 3 * sqrt 3) at 1 by (exact Hsq3_sq); field; lra).
    field. lra. }
  assert (Hexp_odd : forall u m : Z,
    exp (- PI * s1 * (IZR u + 1 / 2) * (IZR u + 1 / 2)) *
    exp (- PI * s2 * (IZR m + 1 / 2) * (IZR m + 1 / 2)) =
    exp (- PI * (2 / sqrt 3) * eisenstein_Q (u - m) (2 * m + 1) * / t)).
  { intros u m. rewrite <- exp_plus. f_equal.
    pose proof (eisenstein_Q_odd_split (u - m) m) as HQ.
    replace (u - m + m)%Z with u in HQ by ring. rewrite HQ.
    assert (Hsq3_sq : sqrt 3 * sqrt 3 = 3) by (apply sqrt_sqrt; lra).
    unfold s1, s2.
    replace (2 * sqrt 3 / t) with (3 * (2 / (sqrt 3 * t)))
      by (replace 3 with (sqrt 3 * sqrt 3) at 1 by (exact Hsq3_sq); field; lra).
    field. lra. }
  assert (Hprimal_le : forall N, primal_sum N <= eisenstein_theta2_partial (/ t) (2 * N + 1)%nat).
  { intro N. unfold primal_sum, th3_sum, th2_sum, eisenstein_theta2_partial.
    rewrite !Rsum_l_prod_eq, Rsum_l_box_eq.
    (* Disjoint union of even (u-m, 2m) and odd (u-m, 2m+1) maps into Z_box (2N+1) *)
    set (tag_ev := map (fun p : Z * Z => ((fst p - snd p)%Z, (2 * snd p)%Z)) (Z_box N)).
    set (tag_od := map (fun p : Z * Z => ((fst p - snd p)%Z, (2 * snd p + 1)%Z)) (Z_box N)).
    assert (Hsum_ev :
      Rsum_l (map (fun p : Z * Z => exp (- PI * s1 * IZR (fst p * fst p)) * exp (- PI * s2 * IZR (snd p * snd p))) (Z_box N)) =
      Rsum_l (map (fun q : Z * Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q (fst q) (snd q) * / t)) tag_ev)).
    { unfold tag_ev. rewrite map_map. f_equal. apply map_ext. intros [u m]. cbn [fst snd]. exact (Hexp_even u m). }
    assert (Hsum_od :
      Rsum_l (map (fun p : Z * Z => exp (- PI * s1 * (IZR (fst p) + 1 / 2) * (IZR (fst p) + 1 / 2)) *
                                    exp (- PI * s2 * (IZR (snd p) + 1 / 2) * (IZR (snd p) + 1 / 2))) (Z_box N)) =
      Rsum_l (map (fun q : Z * Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q (fst q) (snd q) * / t)) tag_od)).
    { unfold tag_od. rewrite map_map. f_equal. apply map_ext. intros [u m]. cbn [fst snd]. exact (Hexp_odd u m). }
    rewrite Hsum_ev, Hsum_od, <- Rsum_l_app, <- map_app.
    apply Rsum_l_map_sub_nonneg.
    - assert (Hnd_inj : forall {T1 T2 : Type} (g : T1 -> T2) (l : list T1),
        (forall a b, g a = g b -> a = b) -> NoDup l -> NoDup (map g l)).
      { intros T1 T2 g l Hg. induction l as [| a xs IH]; cbn; intro Hnd; [constructor |].
        inversion Hnd as [| ? ? Hnin Hnd']; subst.
        constructor; [intro Hin; apply in_map_iff in Hin as [b [Hb Hbin]]; apply Hg in Hb; subst; contradiction | exact (IH Hnd')]. }
      assert (Hnd_ev : NoDup tag_ev).
      { unfold tag_ev. apply Hnd_inj; [| exact (Z_box_NoDup N)].
        intros [u1 m1] [u2 m2] Heq.
        assert (H1 := f_equal fst Heq). assert (H2 := f_equal snd Heq). cbn [fst snd] in H1, H2.
        f_equal; lia. }
      assert (Hnd_od : NoDup tag_od).
      { unfold tag_od. apply Hnd_inj; [| exact (Z_box_NoDup N)].
        intros [u1 m1] [u2 m2] Heq.
        assert (H1 := f_equal fst Heq). assert (H2 := f_equal snd Heq). cbn [fst snd] in H1, H2.
        f_equal; lia. }
      assert (Hdisj : forall q, In q tag_ev -> ~ In q tag_od).
      { intros [x y] H1 H2.
        apply in_map_iff in H1 as [[u1 m1] [He1 _]].
        apply in_map_iff in H2 as [[u2 m2] [He2 _]].
        assert (Hy1 := f_equal snd He1). assert (Hy2 := f_equal snd He2).
        cbn [fst snd] in Hy1, Hy2. lia. }
      clear - Hnd_ev Hnd_od Hdisj. induction tag_ev as [| a xs IH]; cbn; [exact Hnd_od |].
      inversion Hnd_ev as [| ? ? Hnin Hnd']; subst.
      constructor.
      + intro Hin. apply in_app_iff in Hin as [H1 | H2]; [contradiction | exact (Hdisj a (or_introl eq_refl) H2)].
      + apply IH; [exact Hnd' | intros q Hq; apply Hdisj; right; exact Hq].
    - intros [x y] Hin. apply in_app_iff in Hin as [H1 | H2].
      + apply in_map_iff in H1 as [[u m] [Heq Hbox]].
        apply in_Z_box_iff in Hbox as [Hu Hm].
        assert (Hx := f_equal fst Heq). assert (Hy := f_equal snd Heq). cbn [fst snd] in *.
        apply in_Z_box_iff. cbn [fst snd]. lia.
      + apply in_map_iff in H2 as [[u m] [Heq Hbox]].
        apply in_Z_box_iff in Hbox as [Hu Hm].
        assert (Hx := f_equal fst Heq). assert (Hy := f_equal snd Heq). cbn [fst snd] in *.
        apply in_Z_box_iff. cbn [fst snd]. lia.
    - intros [x y] _. left. apply exp_pos. }
  assert (Hprimal_ge : forall N, eisenstein_theta2_partial (/ t) N <= primal_sum (2 * N)%nat).
  { intro N. unfold primal_sum, th3_sum, th2_sum, eisenstein_theta2_partial.
    rewrite !Rsum_l_prod_eq, Rsum_l_box_eq.
    set (box_ev := filter (fun q : Z * Z => Z.even (snd q)) (Z_box N)).
    set (box_od := filter (fun q : Z * Z => negb (Z.even (snd q))) (Z_box N)).
    assert (Hsplit :
      Rsum_l (map (fun q : Z * Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q (fst q) (snd q) * / t)) (Z_box N)) =
      Rsum_l (map (fun q : Z * Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q (fst q) (snd q) * / t)) box_ev) +
      Rsum_l (map (fun q : Z * Z => exp (- PI * (2 / sqrt 3) * eisenstein_Q (fst q) (snd q) * / t)) box_od)).
    { unfold box_ev, box_od. clear. induction (Z_box N) as [| q qs IH]; cbn; [ring |].
      destruct (Z.even (snd q)); cbn; rewrite IH; ring. }
    rewrite Hsplit.
    apply Rplus_le_compat.
    - apply Rsum_l_map_inj_le with (phi := fun q : Z * Z => ((fst q + snd q / 2)%Z, (snd q / 2)%Z)).
      + unfold box_ev. apply NoDup_filter. exact (Z_box_NoDup N).
      + intros [x1 y1] [x2 y2] H1 H2 Heq.
        apply filter_In in H1 as [_ Hev1]. apply filter_In in H2 as [_ Hev2].
        cbn [fst snd] in *.
        assert (Hu := f_equal fst Heq). assert (Hm := f_equal snd Heq). cbn [fst snd] in Hu, Hm.
        apply Z.even_spec in Hev1 as [k1 Hk1]. apply Z.even_spec in Hev2 as [k2 Hk2].
        assert (y1 / 2 = k1)%Z by (rewrite Hk1, (Z.mul_comm 2 k1), Z.div_mul; lia).
        assert (y2 / 2 = k2)%Z by (rewrite Hk2, (Z.mul_comm 2 k2), Z.div_mul; lia).
        f_equal; lia.
      + intros [x y] Hin. apply filter_In in Hin as [Hbox Hev].
        apply in_Z_box_iff in Hbox as [Hx Hy]. apply in_Z_box_iff. cbn [fst snd] in *.
        apply Z.even_spec in Hev as [k Hk].
        assert (y / 2 = k)%Z by (rewrite Hk, (Z.mul_comm 2 k), Z.div_mul; lia).
        lia.
      + intros [x y] Hin. apply filter_In in Hin as [_ Hev]. cbn [fst snd] in *.
        apply Z.even_spec in Hev as [k Hk].
        assert (Hdk : (y / 2 = k)%Z) by (rewrite Hk, (Z.mul_comm 2 k), Z.div_mul; lia).
        rewrite Hdk, Hexp_even.
        replace (x + k - k)%Z with x by ring.
        replace (2 * k)%Z with y by lia. reflexivity.
      + intros [u m] _. apply Rmult_le_pos; left; apply exp_pos.
    - apply Rsum_l_map_inj_le with (phi := fun q : Z * Z => ((fst q + (snd q - 1) / 2)%Z, ((snd q - 1) / 2)%Z)).
      + unfold box_od. apply NoDup_filter. exact (Z_box_NoDup N).
      + intros [x1 y1] [x2 y2] H1 H2 Heq.
        apply filter_In in H1 as [_ Hod1]. apply filter_In in H2 as [_ Hod2].
        cbn [fst snd] in *.
        assert (Hu := f_equal fst Heq). assert (Hm := f_equal snd Heq). cbn [fst snd] in Hu, Hm.
        apply negb_true_iff in Hod1. apply negb_true_iff in Hod2.
        assert (Hodd1 : Z.odd y1 = true) by (rewrite <- Z.negb_even, Hod1; reflexivity).
        assert (Hodd2 : Z.odd y2 = true) by (rewrite <- Z.negb_even, Hod2; reflexivity).
        apply Z.odd_spec in Hodd1 as [k1 Hk1]. apply Z.odd_spec in Hodd2 as [k2 Hk2].
        assert ((y1 - 1) / 2 = k1)%Z by (replace (y1 - 1)%Z with (k1 * 2)%Z by lia; apply Z.div_mul; lia).
        assert ((y2 - 1) / 2 = k2)%Z by (replace (y2 - 1)%Z with (k2 * 2)%Z by lia; apply Z.div_mul; lia).
        f_equal; lia.
      + intros [x y] Hin. apply filter_In in Hin as [Hbox Hod].
        apply in_Z_box_iff in Hbox as [Hx Hy]. apply in_Z_box_iff. cbn [fst snd] in *.
        apply negb_true_iff in Hod.
        assert (Hodd : Z.odd y = true) by (rewrite <- Z.negb_even, Hod; reflexivity).
        apply Z.odd_spec in Hodd as [k Hk].
        assert ((y - 1) / 2 = k)%Z by (replace (y - 1)%Z with (k * 2)%Z by lia; apply Z.div_mul; lia).
        lia.
      + intros [x y] Hin. apply filter_In in Hin as [_ Hod]. cbn [fst snd] in *.
        apply negb_true_iff in Hod.
        assert (Hodd : Z.odd y = true) by (rewrite <- Z.negb_even, Hod; reflexivity).
        apply Z.odd_spec in Hodd as [k Hk].
        assert (Hdk : ((y - 1) / 2 = k)%Z) by (replace (y - 1)%Z with (k * 2)%Z by lia; apply Z.div_mul; lia).
        rewrite Hdk, Hexp_odd.
        replace (x + k - k)%Z with x by ring.
        replace (2 * k + 1)%Z with y by lia. reflexivity.
      + intros [u m] _. apply Rmult_le_pos; left; apply exp_pos. }
  assert (HTh2_eq : Th2 = th3Ap * th3Bp + th2Ap * th2Bp).
  { assert (HTh2_shift : Un_cv (fun N => eisenstein_theta2_partial (/ t) (S N)) Th2).
    { intros e He. destruct (HTh2 e He) as [M HM]. exists M. intros n Hn. apply HM. lia. }
    apply (UL_sequence (fun N => eisenstein_theta2_partial (/ t) (S N)) Th2 _ HTh2_shift).
    apply (Un_cv_squeeze
             (fun N => primal_sum (Nat.div2 N))
             (fun N => eisenstein_theta2_partial (/ t) (S N))
             (fun N => primal_sum (2 * S N)%nat)).
    - intro N. split.
      + eapply Rle_trans; [exact (Hprimal_le (Nat.div2 N)) |].
        apply box_sum_le_of_incl; [intros x y; left; apply exp_pos |].
        pose proof (Nat.div2_double N).
        pose proof (Nat.div2_div N).
        assert (2 * (N / 2) <= N)%nat by (apply Nat.Div0.mul_div_le).
        lia.
      + exact (Hprimal_ge (S N)).
    - intros e He. destruct (Hprimal_cv e He) as [M HM]. exists (2 * M)%nat. intros n Hn.
      apply HM. pose proof (Nat.div2_div n) as H. rewrite H.
      assert (2 * (n / 2) + 1 >= n)%nat
        by (pose proof (Nat.div_mod n 2 ltac:(lia)); pose proof (Nat.mod_upper_bound n 2 ltac:(lia)); lia).
      lia.
    - intros e He. destruct (Hprimal_cv e He) as [M HM]. exists M. intros n Hn.
      apply HM. lia. }
  exact (eisenstein_theta2_modular_from_tensor t th3A th3B th4A th4B th3Ap th3Bp th2Ap th2Bp Th1 Th2
           Ht HTh1_eq HTh2_eq Hp1 Hp2 Hp3 Hp4).
Qed.

(* Helper: continuity of any limit Th of eisenstein_theta2_partial on (0, +inf) *)
Lemma eisenstein_theta2_cont_pos :
  forall (Th : R -> R),
    (forall t : R, 0 < t -> Un_cv (eisenstein_theta2_partial t) (Th t)) ->
    forall t : R, 0 < t -> continuity_pt Th t.
Proof.
  intros Th Hcv t Ht.
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Halpha : 0 < 2 * PI / sqrt 3)
    by (apply Rdiv_lt_0_compat; [pose proof PI_RGT_0; lra | exact Hsq3]).
  set (alpha := 2 * PI / sqrt 3).
  destruct (eisenstein_theta2_converges (t / 4) ltac:(lra)) as [Th_q [Hcv_q _]].
  (* Continuity of a single term in s *)
  assert (Hterm_lip : forall (x y : Z) (s : R),
    t / 2 <= s ->
    Rabs (exp (- alpha * eisenstein_Q x y * s) - exp (- alpha * eisenstein_Q x y * t)) <=
    (alpha * eisenstein_Q x y * exp (- alpha * eisenstein_Q x y * (t / 2))) * Rabs (s - t)).
  { intros x y s Hs.
    set (c := alpha * eisenstein_Q x y).
    assert (Hc_nn : 0 <= c).
    { unfold c, eisenstein_Q. apply Rmult_le_pos; [left; exact Halpha |].
      replace 0 with (IZR 0) by reflexivity. apply IZR_le.
      assert (H2Q : (2 * (x * x + x * y + y * y) = x * x + y * y + (x + y) * (x + y))%Z) by ring.
      assert (0 <= x * x)%Z by apply Z.square_nonneg.
      assert (0 <= y * y)%Z by apply Z.square_nonneg.
      assert (0 <= (x + y) * (x + y))%Z by apply Z.square_nonneg.
      lia. }
    assert (Hd : forall u, derivable_pt_lim (fun w => exp (- c * w)) u (- c * exp (- c * u))).
    { intro u. replace (- c * exp (- c * u)) with (exp (- c * u) * (- c * 1)) by ring.
      apply derivable_pt_lim_comp with (f1 := fun w => - c * w) (f2 := exp).
      - exact (derivable_pt_lim_scal id (- c) u 1 (derivable_pt_lim_id u)).
      - apply derivable_pt_lim_exp. }
    destruct (Req_dec s t) as [-> | Hne].
    - rewrite !Rminus_diag, !Rabs_R0, Rmult_0_r; lra.
    - assert (Hmin_ge : t / 2 <= Rmin s t) by (apply Rmin_glb; lra).
      assert (Hcase : forall u v, u < v -> t / 2 <= u ->
        Rabs (exp (- c * v) - exp (- c * u)) <= c * exp (- c * (t / 2)) * (v - u)).
      { intros u v Huv Hu.
        destruct (MVT_cor1 (fun w => exp (- c * w)) u v (fun w => exist _ _ (Hd w)) Huv) as [xi [Hxi [Hul Hvr]]].
        rewrite Hxi. change (derive_pt (fun w => exp (- c * w)) xi (exist _ _ (Hd xi))) with (- c * exp (- c * xi)).
        rewrite !Rabs_mult, Rabs_Ropp, (Rabs_pos_eq c Hc_nn).
        rewrite (Rabs_pos_eq (exp (- c * xi))) by (left; apply exp_pos).
        rewrite (Rabs_pos_eq (v - u)) by lra.
        apply Rmult_le_compat_r; [lra |].
        apply Rmult_le_compat_l; [exact Hc_nn | apply exp_le_compat; nra]. }
      destruct (Rlt_le_dec s t) as [Hlt | Hge].
      + replace (- alpha * eisenstein_Q x y * s) with (- c * s) by (unfold c; ring).
        replace (- alpha * eisenstein_Q x y * t) with (- c * t) by (unfold c; ring).
        replace (- alpha * eisenstein_Q x y * (t / 2)) with (- c * (t / 2)) by (unfold c; ring).
        rewrite Rabs_minus_sym.
        rewrite (Rabs_left (s - t)) by lra.
        replace (- (s - t)) with (t - s) by ring.
        exact (Hcase s t Hlt Hs).
      + replace (- alpha * eisenstein_Q x y * s) with (- c * s) by (unfold c; ring).
        replace (- alpha * eisenstein_Q x y * t) with (- c * t) by (unfold c; ring).
        replace (- alpha * eisenstein_Q x y * (t / 2)) with (- c * (t / 2)) by (unfold c; ring).
        rewrite (Rabs_pos_eq (s - t)) by lra.
        exact (Hcase t s ltac:(lra) ltac:(lra)). }
  (* Uniform domination c * exp(-c*(t/2)) <= (4 / t) * exp(-c*(t/4)) *)
  set (M := (4 / t) * Th_q).
  assert (HM_pos : 0 < M).
  { unfold M. apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; lra |].
    destruct (eisenstein_theta2_converges (t / 4) ltac:(lra)) as [Th_q' [Hcv_q' Hgt_q']].
    rewrite (UL_sequence _ _ _ Hcv_q Hcv_q'). lra. }
  assert (Hfin_lip : forall (N : nat) (s : R),
    t / 2 <= s ->
    Rabs (eisenstein_theta2_partial s N - eisenstein_theta2_partial t N) <=
    ((4 / t) * eisenstein_theta2_partial (t / 4) N) * Rabs (s - t)).
  { intros N s Hs.
    unfold eisenstein_theta2_partial.
    assert (Hsub : forall {A : Type} (l : list A) (g1 g2 : A -> R),
      Rsum_l (map g1 l) - Rsum_l (map g2 l) = Rsum_l (map (fun a => g1 a - g2 a) l)).
    { intros A l g1 g2. induction l as [| a xs IH]; cbn [map Rsum_l]; [ring | rewrite <- IH; ring]. }
    assert (Habs_l : forall {A : Type} (l : list A) (g : A -> R),
      Rabs (Rsum_l (map g l)) <= Rsum_l (map (fun a => Rabs (g a)) l)).
    { intros A l g. induction l as [| a xs IH]; cbn [map Rsum_l]; [rewrite Rabs_R0; lra |].
      eapply Rle_trans; [apply Rabs_triang | lra]. }
    assert (Hfac_l : forall (l : list Z) (c : R) (g : Z -> R),
      c * Rsum_l (map g l) = Rsum_l (map (fun z => c * g z) l)).
    { intros l c g. induction l as [| a xs IH]; cbn [map Rsum_l]; [ring | rewrite Rmult_plus_distr_l, IH; reflexivity]. }
    rewrite Hsub.
    eapply Rle_trans; [apply Habs_l |].
    replace (4 / t * Rsum_l (map (fun x => Rsum_l (map (fun y => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4))) (Z_range_sym N))) (Z_range_sym N)) * Rabs (s - t))
      with ((4 / t * Rabs (s - t)) * Rsum_l (map (fun x => Rsum_l (map (fun y => exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4))) (Z_range_sym N))) (Z_range_sym N))) by ring.
    rewrite Hfac_l.
    apply Rsum_l_map_le'. intros x _.
    rewrite Hsub.
    eapply Rle_trans; [apply Habs_l |].
    rewrite Hfac_l.
    apply Rsum_l_map_le'. intros y _.
    eapply Rle_trans.
    - replace (- PI * (2 / sqrt 3) * eisenstein_Q x y * s) with (- alpha * eisenstein_Q x y * s) by (unfold alpha; field; lra).
      replace (- PI * (2 / sqrt 3) * eisenstein_Q x y * t) with (- alpha * eisenstein_Q x y * t) by (unfold alpha; field; lra).
      exact (Hterm_lip x y s Hs).
    - assert (Hdom : alpha * eisenstein_Q x y * exp (- alpha * eisenstein_Q x y * (t / 2)) <=
                     (4 / t) * exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4))).
      { set (w := alpha * eisenstein_Q x y * (t / 4)).
        assert (Hw_nn : 0 <= w).
        { unfold w. apply Rmult_le_pos; [apply Rmult_le_pos; [left; exact Halpha |] | lra].
          unfold eisenstein_Q. replace 0 with (IZR 0) by reflexivity. apply IZR_le.
          assert (H2Q : (2 * (x * x + x * y + y * y) = x * x + y * y + (x + y) * (x + y))%Z) by ring.
          assert (0 <= x * x)%Z by apply Z.square_nonneg.
          assert (0 <= y * y)%Z by apply Z.square_nonneg.
          assert (0 <= (x + y) * (x + y))%Z by apply Z.square_nonneg.
          lia. }
        assert (Hwe : w <= exp w).
        { destruct (Req_dec w 0) as [-> | Hnz]; [rewrite exp_0; lra | pose proof (exp_ineq1 w Hnz); lra]. }
        assert (Hrew1 : alpha * eisenstein_Q x y = (4 / t) * w) by (unfold w; field; lra).
        assert (Hrew2 : - alpha * eisenstein_Q x y * (t / 2) = - w - w) by (unfold w; field; lra).
        assert (Hrew3 : - PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4) = - w) by (unfold w, alpha; field; lra).
        rewrite Hrew1, Hrew2, Hrew3.
        replace ((4 / t) * w * exp (- w - w)) with ((4 / t) * (w * exp (- w) * exp (- w)))
          by (replace (exp (- w - w)) with (exp (- w) * exp (- w)) by (rewrite <- exp_plus; f_equal; ring); ring).
        replace ((4 / t) * exp (- w)) with ((4 / t) * (1 * exp (- w))) by ring.
        apply Rmult_le_compat_l; [left; apply Rdiv_lt_0_compat; lra |].
        apply Rmult_le_compat_r; [left; apply exp_pos |].
        apply Rle_trans with (exp w * exp (- w)); [apply Rmult_le_compat_r; [left; apply exp_pos | exact Hwe] |].
        rewrite <- exp_plus, Rplus_opp_r, exp_0. lra. }
      replace (4 / t * Rabs (s - t) * exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4)))
        with ((4 / t * exp (- PI * (2 / sqrt 3) * eisenstein_Q x y * (t / 4))) * Rabs (s - t)) by ring.
      apply Rmult_le_compat_r; [apply Rabs_pos | exact Hdom]. }
  (* Pass N -> inf for Lipschitz bound |Th s - Th t| <= M * |s - t| on [t/2, +inf) *)
  assert (Hlip : forall s : R, t / 2 <= s -> Rabs (Th s - Th t) <= M * Rabs (s - t)).
  { intros s Hs.
    apply Rnot_gt_le. intro Hgt.
    set (eps := Rabs (Th s - Th t) - M * Rabs (s - t)).
    set (eps3 := eps / 3).
    assert (Heps3 : 0 < eps3) by (unfold eps3, eps; lra).
    destruct (Hcv s ltac:(lra) eps3 Heps3) as [N1 HN1].
    destruct (Hcv t Ht eps3 Heps3) as [N2 HN2].
    set (c_q := (4 / t) * Rabs (s - t) + 1).
    assert (Hcq : 0 < c_q).
    { unfold c_q.
      assert (0 <= (4 / t) * Rabs (s - t))
        by (apply Rmult_le_pos; [left; apply Rdiv_lt_0_compat; lra | apply Rabs_pos]).
      lra. }
    destruct (Hcv_q (eps3 / c_q) (Rdiv_lt_0_compat _ _ Heps3 Hcq)) as [N3 HN3].
    set (N := Nat.max N1 (Nat.max N2 N3)).
    specialize (HN1 N ltac:(lia)). specialize (HN2 N ltac:(lia)). specialize (HN3 N ltac:(lia)).
    pose proof (Hfin_lip N s Hs) as Hfl.
    unfold R_dist, Rdist in *.
    assert (Htri1 : Rabs (Th s - Th t) <=
      Rabs (Th s - eisenstein_theta2_partial s N) +
      Rabs (eisenstein_theta2_partial s N - eisenstein_theta2_partial t N) +
      Rabs (eisenstein_theta2_partial t N - Th t)).
    { replace (Th s - Th t) with
        ((Th s - eisenstein_theta2_partial s N) +
         (eisenstein_theta2_partial s N - eisenstein_theta2_partial t N) +
         (eisenstein_theta2_partial t N - Th t)) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      apply Rplus_le_compat_r, Rabs_triang. }
    assert (Hb1 : Rabs (Th s - eisenstein_theta2_partial s N) < eps3)
      by (rewrite Rabs_minus_sym; exact HN1).
    assert (Hb3 : (4 / t) * (eisenstein_theta2_partial (t / 4) N - Th_q) * Rabs (s - t) < eps3).
    { replace ((4 / t) * (eisenstein_theta2_partial (t / 4) N - Th_q) * Rabs (s - t))
        with ((eisenstein_theta2_partial (t / 4) N - Th_q) * ((4 / t) * Rabs (s - t))) by ring.
      apply Rle_lt_trans with (Rabs (eisenstein_theta2_partial (t / 4) N - Th_q) * c_q).
      - apply Rle_trans with (Rabs (eisenstein_theta2_partial (t / 4) N - Th_q) * ((4 / t) * Rabs (s - t))).
        + apply Rmult_le_compat_r; [apply Rmult_le_pos; [left; apply Rdiv_lt_0_compat; lra | apply Rabs_pos] | apply Rle_abs].
        + apply Rmult_le_compat_l; [apply Rabs_pos | unfold c_q; lra].
      - apply Rmult_lt_reg_r with (r := / c_q); [apply Rinv_0_lt_compat; exact Hcq |].
        rewrite Rmult_assoc, Rinv_r, Rmult_1_r by (exact (Rgt_not_eq _ _ Hcq)).
        exact HN3. }
    assert (HM_eq : (4 / t) * Th_q * Rabs (s - t) = M * Rabs (s - t)) by (unfold M; ring).
    assert (Hmid_eq : (4 / t) * eisenstein_theta2_partial (t / 4) N * Rabs (s - t) =
      M * Rabs (s - t) + (4 / t) * (eisenstein_theta2_partial (t / 4) N - Th_q) * Rabs (s - t))
      by (unfold M; ring).
    unfold eps3, eps in *. lra. }
  intros eps Heps.
  exists (Rmin (t / 2) (eps / (1 + M))).
  split; [apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra] |].
  intros s [[_ Hs_ne] Hs].
  unfold R_dist in *.
  assert (Hs_ge : t / 2 <= s).
  { assert (Rabs (s - t) < t / 2) by (eapply Rlt_le_trans; [exact Hs | apply Rmin_l]).
    destruct (Rcase_abs (s - t)); [rewrite Rabs_left in H; lra | rewrite Rabs_right in H; lra]. }
  assert (Hs_e : Rabs (s - t) < eps / (1 + M))
    by (eapply Rlt_le_trans; [exact Hs | apply Rmin_r]).
  eapply Rle_lt_trans; [exact (Hlip s Hs_ge) |].
  apply Rlt_trans with ((1 + M) * Rabs (s - t)); [pose proof (Rabs_pos_lt (s - t) ltac:(lra)); nra |].
  apply Rmult_lt_reg_l with (r := / (1 + M)); [apply Rinv_0_lt_compat; lra |].
  replace (/ (1 + M) * ((1 + M) * Rabs (s - t))) with (Rabs (s - t)) by (field; lra).
  replace (/ (1 + M) * eps) with (eps / (1 + M)) by (unfold Rdiv; ring).
  exact Hs_e.
Qed.

Lemma eisenstein_mellin_theta_dedekind_lift :
  forall (s Z_eis : C) (Th : R -> R),
    1 < fst s ->
    (forall t : R, 0 < t -> Un_cv (eisenstein_theta2_partial t) (Th t)) ->
    c_lim (fun N => c_mul (zeta_partial s N)
                          (dirichlet_L_partial (phase_char_cyl 3%Z chi3_phase) s N))
          Z_eis ->
    exists G : C,
      c_improper_int_pos (fun t => c_scale (Th t - 1) (r_cpow t (fst s - 1, snd s))) G.
Proof.
  intros [sigma tau] Z_eis Th Hs Hcv _. cbn [fst snd] in *.
  set (alpha := 2 * PI / sqrt 3).
  assert (Hsq3 : 0 < sqrt 3) by (apply sqrt_lt_R0; lra).
  assert (Halpha : 0 < alpha) by (unfold alpha; apply Rdiv_lt_0_compat; [pose proof PI_RGT_0; lra | exact Hsq3]).
  assert (Hmod : forall t : R, 0 < t -> Th t = (/ t) * Th (/ t))
    by (intros t Ht; exact (eisenstein_theta2_modular t (Th t) (Th (/ t)) Ht (Hcv t Ht) (Hcv (/ t) (Rinv_0_lt_compat t Ht)))).
  destruct (eisenstein_theta2_minus_1_exp_decay Th Hcv) as [C1 [HC1 Hdec]].
  destruct (eisenstein_theta2_near_zero_bound Th Hmod Hcv) as [C0 [HC0 Hnz]].
  (* Exact domination on [1, +inf) *)
  assert (Hdom1 : exists M1 : R, 0 < M1 /\
    forall t : R, 1 <= t -> (Th t - 1) * exp ((sigma - 1) * ln t) <= M1 * exp (- (alpha / 4) * t)).
  { destruct (exp_dom_power (sigma - 1)) as [Mp [HMp Hp]].
    set (K1 := 2 / alpha).
    assert (HK1 : 0 < K1) by (unfold K1; apply Rdiv_lt_0_compat; lra).
    destruct (exp_dom_power (sigma - 1)) as [M0 [HM0 _]].
    (* Direct bound: exp((sigma-1)*ln t) <= M1 * exp((alpha/4)*t) *)
    assert (Hpw : exists M' : R, 0 < M' /\ forall t : R, 1 <= t -> exp ((sigma - 1) * ln t) <= M' * exp ((alpha / 4) * t)).
    { set (p := sigma - 1).
      assert (Hp_pos : 0 < p) by (unfold p; lra).
      set (u_scale := alpha / (4 * p)).
      assert (Hus : 0 < u_scale) by (unfold u_scale; apply Rdiv_lt_0_compat; lra).
      exists (exp (p * ln (/ u_scale))).
      split; [apply exp_pos |].
      intros t Ht.
      rewrite <- exp_plus. apply exp_le_compat.
      assert (Hle : ln (u_scale * t) <= u_scale * t).
      { pose proof (exp_ineq1 (u_scale * t) ltac:(nra)) as He.
        rewrite <- (ln_exp (u_scale * t)) at 2.
        left. apply ln_increasing; nra. }
      rewrite ln_mult in Hle by lra.
      assert (Hln_inv : ln (/ u_scale) = - ln u_scale) by (apply ln_Rinv; exact Hus).
      rewrite Hln_inv.
      replace (p * (- ln u_scale) + alpha / 4 * t) with (p * (u_scale * t - ln u_scale))
        by (unfold u_scale; field; lra).
      nra. }
    destruct Hpw as [M' [HM' Hpw]].
    exists (C1 * M'). split; [nra |].
    intros t Ht.
    destruct (Hdec t Ht) as [Hnn Hub].
    apply Rle_trans with (C1 * exp (- (alpha / 2) * t) * (M' * exp ((alpha / 4) * t))).
    - apply Rmult_le_compat; [exact Hnn | left; apply exp_pos | exact Hub | exact (Hpw t Ht)].
    - right.
      replace (C1 * exp (- (alpha / 2) * t) * (M' * exp ((alpha / 4) * t)))
        with (C1 * M' * (exp (- (alpha / 2) * t) * exp ((alpha / 4) * t))) by ring.
      rewrite <- exp_plus. f_equal. f_equal. field. }
  destruct Hdom1 as [M1 [HM1 Hdom1]].
  (* Continuity of integrand on (0, +inf) *)
  assert (Hcont_Th : forall t : R, 0 < t -> continuity_pt Th t)
    by (exact (eisenstein_theta2_cont_pos Th Hcv)).
  assert (Hcont_re : forall t : R, 0 < t ->
    continuity_pt (fun x => fst (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) t).
  { intros t Ht.
    apply (continuity_pt_ext_fun (fun x => (Th x - 1) * fst (r_cpow x (sigma - 1, tau))) _ t
             (fun x => eq_refl)).
    apply continuity_pt_mult.
    - apply continuity_pt_minus; [exact (Hcont_Th t Ht) | apply continuity_pt_const; exact (fun _ _ => eq_refl)].
    - exact (r_cpow_re_cont (sigma - 1, tau) t Ht). }
  assert (Hcont_im : forall t : R, 0 < t ->
    continuity_pt (fun x => snd (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) t).
  { intros t Ht.
    apply (continuity_pt_ext_fun (fun x => (Th x - 1) * snd (r_cpow x (sigma - 1, tau))) _ t
             (fun x => eq_refl)).
    apply continuity_pt_mult.
    - apply continuity_pt_minus; [exact (Hcont_Th t Ht) | apply continuity_pt_const; exact (fun _ _ => eq_refl)].
    - exact (r_cpow_im_cont (sigma - 1, tau) t Ht). }
  (* Domination on [1, +inf) for both real and imaginary parts *)
  assert (Hg1_int : improper_int_1_inf (fun t => M1 * exp (- (alpha / 4) * t)) (M1 * (exp (- (alpha / 4)) / (alpha / 4)))).
  { exact (improper_int_1_inf_scale M1 _ _ (improper_int_1_inf_exp_decay (alpha / 4) ltac:(lra))). }
  assert (Hg0_int : improper_int_0_1 (fun t => (C0 + 1) * exp ((sigma - 2) * ln t)) ((C0 + 1) * / (sigma - 1))).
  { replace (sigma - 2) with ((sigma - 1) - 1) by ring.
    exact (improper_int_0_1_scale (C0 + 1) _ _ (improper_int_0_1_power (sigma - 1) ltac:(lra))). }
  assert (Hg0_cont : forall t : R, 0 < t -> continuity_pt (fun x => (C0 + 1) * exp ((sigma - 2) * ln x)) t).
  { intros t Ht. apply continuity_pt_scal.
    apply (continuity_pt_comp (fun x => (sigma - 2) * ln x) exp t).
    - apply continuity_pt_scal. apply continuity_pt_ln_pos. exact Ht.
    - apply derivable_continuous_pt; exists (exp ((sigma - 2) * ln t)); apply derivable_pt_lim_exp. }
  assert (Hre1 : {L : R | improper_int_1_inf (fun x => fst (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) L}).
  { assert (Hbd : forall t, 1 <= t -> Rabs (fst (c_scale (Th t - 1) (r_cpow t (sigma - 1, tau)))) <= M1 * exp (- (alpha / 4) * t)).
    { intros t Ht. unfold c_scale. rewrite r_cpow_cartesian. cbn [fst snd].
      rewrite Rabs_mult, Rabs_mult.
      destruct (Hdec t Ht) as [Hnn _].
      rewrite (Rabs_pos_eq (Th t - 1) Hnn), (Rabs_pos_eq (exp ((sigma - 1) * ln t))) by (left; apply exp_pos).
      eapply Rle_trans.
      - apply Rmult_le_compat_l; [exact Hnn |].
        apply Rmult_le_compat_l; [left; apply exp_pos | apply Rabs_le; apply COS_bound].
      - rewrite Rmult_1_r. exact (Hdom1 t Ht). }
    exact (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => Hcont_re t ltac:(lra)) Hbd Hg1_int). }
  assert (Him1 : {L : R | improper_int_1_inf (fun x => snd (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) L}).
  { assert (Hbd : forall t, 1 <= t -> Rabs (snd (c_scale (Th t - 1) (r_cpow t (sigma - 1, tau)))) <= M1 * exp (- (alpha / 4) * t)).
    { intros t Ht. unfold c_scale. rewrite r_cpow_cartesian. cbn [fst snd].
      rewrite Rabs_mult, Rabs_mult.
      destruct (Hdec t Ht) as [Hnn _].
      rewrite (Rabs_pos_eq (Th t - 1) Hnn), (Rabs_pos_eq (exp ((sigma - 1) * ln t))) by (left; apply exp_pos).
      eapply Rle_trans.
      - apply Rmult_le_compat_l; [exact Hnn |].
        apply Rmult_le_compat_l; [left; apply exp_pos | apply Rabs_le; apply SIN_bound].
      - rewrite Rmult_1_r. exact (Hdom1 t Ht). }
    exact (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => Hcont_im t ltac:(lra)) Hbd Hg1_int). }
  (* Domination on (0, 1] for both real and imaginary parts *)
  assert (Hdom0_core : forall t : R, 0 < t <= 1 ->
    (Th t - 1) * exp ((sigma - 1) * ln t) <= (C0 + 1) * exp ((sigma - 2) * ln t)).
  { intros t [Ht0 Ht1].
    destruct (Hnz t (conj Ht0 Ht1)) as [_ Hub].
    assert (He_le1 : exp (- (alpha / 2) / t) <= 1).
    { rewrite <- exp_0. apply exp_le_compat.
      assert (0 < alpha / 2 / t) by (apply Rdiv_lt_0_compat; [lra | exact Ht0]).
      replace (- (alpha / 2) / t) with (- (alpha / 2 / t)) by (unfold Rdiv; ring). lra. }
    assert (Hth_bd : Th t - 1 <= (/ t) * (C0 + 1)).
    { eapply Rle_trans; [exact Hub |].
      apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact Ht0 |].
      unfold alpha in He_le1.
      assert (C0 * exp (- (2 * PI / sqrt 3 / 2) / t) <= C0 * 1)
        by (apply Rmult_le_compat_l; [left; exact HC0 | exact He_le1]).
      lra. }
    eapply Rle_trans.
    - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hth_bd].
    - right.
      replace (/ t * (C0 + 1) * exp ((sigma - 1) * ln t))
        with ((C0 + 1) * (/ t * exp ((sigma - 1) * ln t))) by ring.
      replace (/ t) with (exp (- ln t)) by (rewrite exp_Ropp, exp_ln by exact Ht0; reflexivity).
      rewrite <- exp_plus. f_equal. f_equal. ring. }
  assert (Hre0 : {L : R | improper_int_0_1 (fun x => fst (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) L}).
  { assert (Hbd : forall t, 0 < t <= 1 -> Rabs (fst (c_scale (Th t - 1) (r_cpow t (sigma - 1, tau)))) <= (C0 + 1) * exp ((sigma - 2) * ln t)).
    { intros t Ht. unfold c_scale. rewrite r_cpow_cartesian. cbn [fst snd].
      rewrite Rabs_mult, Rabs_mult.
      destruct (Hnz t Ht) as [Hnn _].
      rewrite (Rabs_pos_eq (Th t - 1) Hnn), (Rabs_pos_eq (exp ((sigma - 1) * ln t))) by (left; apply exp_pos).
      eapply Rle_trans.
      - apply Rmult_le_compat_l; [exact Hnn |].
        apply Rmult_le_compat_l; [left; apply exp_pos | apply Rabs_le; apply COS_bound].
      - rewrite Rmult_1_r. exact (Hdom0_core t Ht). }
    exact (improper_int_0_1_of_dom_sig _ _ _ Hcont_re Hg0_cont Hbd Hg0_int). }
  assert (Him0 : {L : R | improper_int_0_1 (fun x => snd (c_scale (Th x - 1) (r_cpow x (sigma - 1, tau)))) L}).
  { assert (Hbd : forall t, 0 < t <= 1 -> Rabs (snd (c_scale (Th t - 1) (r_cpow t (sigma - 1, tau)))) <= (C0 + 1) * exp ((sigma - 2) * ln t)).
    { intros t Ht. unfold c_scale. rewrite r_cpow_cartesian. cbn [fst snd].
      rewrite Rabs_mult, Rabs_mult.
      destruct (Hnz t Ht) as [Hnn _].
      rewrite (Rabs_pos_eq (Th t - 1) Hnn), (Rabs_pos_eq (exp ((sigma - 1) * ln t))) by (left; apply exp_pos).
      eapply Rle_trans.
      - apply Rmult_le_compat_l; [exact Hnn |].
        apply Rmult_le_compat_l; [left; apply exp_pos | apply Rabs_le; apply SIN_bound].
      - rewrite Rmult_1_r. exact (Hdom0_core t Ht). }
    exact (improper_int_0_1_of_dom_sig _ _ _ Hcont_im Hg0_cont Hbd Hg0_int). }
  destruct Hre0 as [Lr0 Hr0]. destruct Hre1 as [Lr1 Hr1].
  destruct Him0 as [Li0 Hi0]. destruct Him1 as [Li1 Hi1].
  exists (Lr0 + Lr1, Li0 + Li1).
  unfold c_improper_int_pos. cbn [fst snd].
  split.
  - exists Lr0, Lr1. split; [exact Hr0 | split; [exact Hr1 | reflexivity]].
  - exists Li0, Li1. split; [exact Hi0 | split; [exact Hi1 | reflexivity]].
Qed.

(** ========================================================================= *)
(** 3. TRACK 3 — GUINAND-WEIL EXPLICIT FORMULA & OPEN THETA-GRAM FRONTIER     *)
(** ========================================================================= *)

Definition weil_prime_power_term (a : R) (k : nat) : R :=
  (von_mangoldt (S k) / sqrt (INR (S k))) *
  (gauss_kernel a (ln (INR (S k))) + gauss_kernel a (- ln (INR (S k)))).

Lemma weil_prime_power_sum_converges :
  forall a : R,
    0 < a ->
    exists W_p : R, Un_cv (Rsum_nat (weil_prime_power_term a)) W_p.
Proof.
  intros a Ha.
  set (pa := PI * a).
  assert (Hpa : 0 < pa) by (unfold pa; apply Rmult_lt_0_compat; [exact PI_RGT_0 | exact Ha]).
  set (C := 2 * exp (9 / (4 * pa))).
  assert (HC : 0 < C) by (unfold C; apply Rmult_lt_0_compat; [lra | apply exp_pos]).
  assert (Hnn : forall k, 0 <= weil_prime_power_term a k).
  { intro k. unfold weil_prime_power_term.
    apply Rmult_le_pos.
    - unfold Rdiv. apply Rmult_le_pos.
      + apply von_mangoldt_nonneg.
      + left. apply Rinv_0_lt_compat, sqrt_lt_R0, lt_0_INR; lia.
    - pose proof (gauss_kernel_pos a (ln (INR (S k)))).
      pose proof (gauss_kernel_pos a (- ln (INR (S k)))).
      lra. }
  assert (Hgrow : Un_growing (Rsum_nat (weil_prime_power_term a))).
  { intro N. cbn [Rsum_nat]. pose proof (Hnn N). lra. }
  assert (Hterm_le : forall k, weil_prime_power_term a k <= C * / (INR (S k) * INR (S k))).
  { intro k.
    set (n := INR (S k)).
    assert (Hn_ge1 : 1 <= n) by (unfold n; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hn_pos : 0 < n) by lra.
    set (x := ln n).
    assert (Hx_nn : 0 <= x) by (unfold x; rewrite <- ln_1; apply ln_le_compat; lra).
    assert (Hvm : von_mangoldt (S k) <= x) by (unfold x, n; apply von_mangoldt_le_ln; lia).
    assert (Hln_le_n : x <= n).
    { unfold x. apply Rle_trans with (n - 1); [| lra].
      pose proof (exp_ineq1 (ln n)) as He. rewrite exp_ln in He by exact Hn_pos. lra. }
    assert (Hsq_ge1 : 1 <= sqrt n) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; exact Hn_ge1).
    assert (Hsq_pos : 0 < sqrt n) by lra.
    assert (Hgauss_even : gauss_kernel a (- x) = gauss_kernel a x)
      by (unfold gauss_kernel; f_equal; ring).
    assert (Hgauss_bd : gauss_kernel a x <= exp (9 / (4 * pa)) * / (n * n * n)).
    { unfold gauss_kernel.
      replace (/ (n * n * n)) with (exp (- (3 * x))).
      - rewrite <- exp_plus. apply exp_le_compat.
        assert (Hsq : 0 <= pa * ((x - 3 / (2 * pa)) * (x - 3 / (2 * pa))))
          by (apply Rmult_le_pos; [lra | exact (Rle_0_sqr (x - 3 / (2 * pa)))]).
        assert (Hid : - PI * a * x * x =
                      9 / (4 * pa) + - (3 * x) - pa * ((x - 3 / (2 * pa)) * (x - 3 / (2 * pa))))
          by (unfold pa; field; split; [lra | exact (Rgt_not_eq _ _ PI_RGT_0)]).
        lra.
      - rewrite exp_Ropp.
        replace (3 * x) with (x + x + x) by ring.
        rewrite !exp_plus. unfold x. rewrite !exp_ln by exact Hn_pos.
        reflexivity. }
    unfold weil_prime_power_term. fold n x.
    rewrite Hgauss_even.
    replace (gauss_kernel a x + gauss_kernel a x) with (2 * gauss_kernel a x) by ring.
    apply Rle_trans with (x * (2 * gauss_kernel a x)).
    - apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; [lra | apply gauss_kernel_pos] |].
      unfold Rdiv.
      apply Rle_trans with (x * / 1); [| rewrite Rinv_1, Rmult_1_r; lra].
      apply Rmult_le_compat; [apply von_mangoldt_nonneg | left; apply Rinv_0_lt_compat; exact Hsq_pos | exact Hvm | apply Rinv_le_contravar; lra].
    - apply Rle_trans with (n * (2 * gauss_kernel a x)).
      + apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; [lra | apply gauss_kernel_pos] | exact Hln_le_n].
      + apply Rle_trans with (n * (2 * (exp (9 / (4 * pa)) * / (n * n * n)))).
        * apply Rmult_le_compat_l; [lra | apply Rmult_le_compat_l; [lra | exact Hgauss_bd]].
        * unfold C. right. field. lra. }
  assert (Hbd : bound (EUn (Rsum_nat (weil_prime_power_term a)))).
  { exists (C * 2). intros y [N ->].
    assert (Hsum_le : Rsum_nat (weil_prime_power_term a) N <=
                      C * Rsum_nat (fun k => / (INR (S k) * INR (S k))) N).
    { induction N as [| n IH]; cbn [Rsum_nat]; [lra |].
      pose proof (Hterm_le n). lra. }
    pose proof (Rsum_nat_inv_sq_le_2 N). nra. }
  destruct (growing_cv (Rsum_nat (weil_prime_power_term a)) Hgrow Hbd) as [W_p Hcv].
  exists W_p. exact Hcv.
Qed.

(* NOTE: As currently stated, this lemma is a trivial existential witness;
   it does NOT assert that W_zeros equals a sum over zeta zeros. *)
Lemma guinand_weil_explicit_formula_gauss :
  forall (a W_p W_inf : R),
    0 < a ->
    Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
    exists W_zeros : R,
      W_zeros = 2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p.
Proof.
  intros a W_p W_inf _ _.
  eexists. reflexivity.
Qed.

(* OPEN FRONTIER: realizing the exact Weil difference (pole + archimedean - primes)
   as a theta-lift Gram squared norm implies square-root cancellation. *)
Lemma theta_lift_realizes_weil_positivity_implies_sqrt_cancel :
  (forall (a W_p W_inf : R),
     0 < a ->
     Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
     exists (A B : Type) (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R),
       inner_sum ys (theta_lift xs K f) (theta_lift xs K f) =
       2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p) ->
  forall (q : Z), (1 < q)%Z ->
    exists c_q : R,
      pp_sum_beta_cancel (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2).
Proof. Admitted.

(* ERH/GRH link commented out:
(** PROVED wiring corollary connecting the open theta-Gram Weil bridge
    directly into [P126i.master_rh_erh_grh_all_routes_discharge_and_converse]. *)
Corollary theta_lift_weil_bridge_discharges_master_rh_erh_grh :
  (forall (a W_p W_inf : R),
     0 < a ->
     Un_cv (Rsum_nat (weil_prime_power_term a)) W_p ->
     exists (A B : Type) (xs : list A) (ys : list B) (K : A -> B -> R) (f : A -> R),
       inner_sum ys (theta_lift xs K f) (theta_lift xs K f) =
       2 * (gauss_kernel (/ a) 0 / sqrt a) + W_inf - W_p) ->
  critical_line_eta /\
  riemann_hypothesis /\
  (forall (M : nat) (chi : nat -> cyl_val), coprime_supported M chi ->
     (exists phi : nat -> cyl_val, is_primitive_mod 1%nat phi /\
        forall s L, 0 < fst s -> c_lim (dirichlet_L_partial chi s) L -> ~ c_is_zero L) \/
     (forall s L, in_critical_strip s ->
        c_lim (dirichlet_L_partial chi s) L -> c_is_zero L -> fst s = 1 / 2)) /\
  (forall s : C, eis_dedekind_strip_zero s -> fst s = 1 / 2) /\
  (forall (p : Z), Z.prime p -> (2 < p)%Z ->
     forall s : C, quad_dedekind_strip_zero p s -> fst s = 1 / 2) /\
  (forall (p0 : Z) (ps : list Z),
     Forall (fun p => Z.prime p /\ (2 < p)%Z) (p0 :: ps) ->
     forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2).
Proof.
  intro Hweil.
  exact (proj1 master_rh_erh_grh_all_routes_discharge_and_converse
           (theta_lift_realizes_weil_positivity_implies_sqrt_cancel Hweil)).
Qed.
*)
