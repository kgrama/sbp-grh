(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125e4_RamanujanCfDigitRecovery.v — Ramanujan / Kuttaka Continued-Fraction
 *   Digit Recovery Wired Into the [P125e] Unified Theta/Tensor Seesaw Stack.
 *
 *  Connects SBP's continued-fraction digit-peeling engine ([N13b], [P108l],
 *  [P108q1], [P108q2]) directly to [P125e1]–[P125e3] with ZERO duplication:
 *    1. Unconditional Euler-Wallis Gram [N33.Metric2]: for ANY non-degenerate
 *       generalized CF ([forall j >= 1, a j <> 0]), consecutive convergents
 *       [(p_k, q_k)] and [(p_{k+1}, q_{k+1})] form an unconditionally
 *       non-collapsed [N33.Metric2] with
 *         [m2_det = (Rprod_from1 a (S k))^2 > 0],
 *       stay non-collapsed at EVERY tensor power [n >= 1], support [P120g]
 *       Riemannian Fejer half-space projection, and (normalized) enter
 *       [RegStable], [PeterssonUpperCyl], and [RigidCollisionStructure] at a
 *       finite SBP theta/tensor power [n >= 1].
 *    2. Unconditional radix-[q] & Ramanujan [exp] CF digit-recovery lower
 *       bounds (reusing [N13b.gcf_q_pos_lower], [N13b.ramanujan_exp_cf_error],
 *       [P108l.erh_digit_telescoping_gain], and [P108q1.ram_exp_prod_lower]).
 *    3. Unconditional unbounded digit-recovery clash ([P108l.erh_telescoping_unbounded])
 *       and an honest conditional bridge into [P108q2.any_cf_step_error_decay_closes_beta_zero_free].
 *    4. Direct Ramanujan [exp] CF prime witness ([direct_ram_exp_cf_witness]):
 *       constructed unconditionally with exact equality [cf_scale * cf_step_err = |prime_rem_q|]
 *       and [m2_pos_def] / non-collapse at every tensor power, supplied
 *       unconditionally at [beta = 1] ([direct_ram_exp_cf_witness_unconditional_beta_1]),
 *       and proved strictly [<->] equivalent to [AnyNonCollapsedCF] / [pp_wedge_hyp]
 *       at [1/2 <= beta < 1] with an anti-cheat [~ riemann_hypothesis] converse
 *       ([direct_ram_exp_cf_witness_iff_wedge_and_anti_cheat]). Crossing from
 *       [beta = 1] to [beta < 1] remains open.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine
                        N13_SignedCFLine
                        N13a_KuttakaSolverLine
                        N13b_RamanujanCFLine
                        N26_ComplexPrimitiveLine
                        N33_TensorGeometryLine
                        P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P03g_RigidCollisionStructure
                        P85f1_ComplexSeriesCore
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108l_OpenAiErhNumberLineMap
                        P108q1_RamanujanCfStepCore
                        P108q2_CfGrhRhResolution
                        P116e_NSInstabilityAndForcedBridge
                        P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality
                        P120_UniversalSolverWitness
                        P120g_UniversalWitness_TensorGeometry
                        P125a_ThreeRegimeStabilityLaw
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d10_PrimeStackErh
                        P125e1_UnifiedSbpSeesawBase
                        P125e2_SbpThetaFacade
                        P125e3_SbpTensorFacade.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EULER-WALLIS CF KERNEL AS NON-COLLAPSED N33.Metric2 IN P125e           *)
(** ========================================================================= *)

Definition cf_dom : list bool := [false; true].

Definition cf_e0 (x : bool) : R := if x then 0 else 1.
Definition cf_e1 (x : bool) : R := if x then 1 else 0.

Definition cf_ew_kernel (a b : nat -> R) (k : nat) (x y : bool) : R :=
  match x, y with
  | false, false => gcf_p a b k
  | false, true  => gcf_q a b k
  | true,  false => gcf_p a b (S k)
  | true,  true  => gcf_q a b (S k)
  end.

Definition cf_e0_norm (a b : nat -> R) (k : nat) (x : bool) : R :=
  if x then 0
  else / sqrt (gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k).

Definition cf_e1_norm (a b : nat -> R) (k : nat) (x : bool) : R :=
  if x then / sqrt (gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k))
  else 0.

Local Lemma Rprod_from1_nonzero :
  forall (a : nat -> R) (k : nat),
    (forall j : nat, (1 <= j)%nat -> a j <> 0) ->
    Rprod_from1 a k <> 0.
Proof.
  intros a k Ha.
  induction k as [| k' IH]; cbn [Rprod_from1]; [lra |].
  apply Rmult_integral_contrapositive_currified; [exact IH | apply Ha; lia].
Qed.

Theorem cf_ew_gram_metric2_exact :
  forall (a b : nat -> R) (k : nat),
    let gm := seesaw_gram_metric2 cf_dom cf_dom (cf_ew_kernel a b k) cf_e0 cf_e1 in
    g11 gm = gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k /\
    g12 gm = gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k) /\
    g22 gm = gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k) /\
    m2_det gm = Rprod_from1 a (S k) * Rprod_from1 a (S k).
Proof.
  intros a b k gm.
  assert (H11 : g11 gm = gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k)
    by (unfold gm, seesaw_gram_metric2, cf_dom, het_lift, cf_ew_kernel, cf_e0; simpl; ring).
  assert (H12 : g12 gm = gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k))
    by (unfold gm, seesaw_gram_metric2, cf_dom, het_lift, cf_ew_kernel, cf_e0, cf_e1; simpl; ring).
  assert (H22 : g22 gm = gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k))
    by (unfold gm, seesaw_gram_metric2, cf_dom, het_lift, cf_ew_kernel, cf_e1; simpl; ring).
  split; [exact H11 | split; [exact H12 | split; [exact H22 |]]].
  unfold m2_det; rewrite H11, H12, H22.
  pose proof (gcf_det_identity a b k) as Hdet.
  assert (Hlag :
    (gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k) *
    (gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k)) -
    (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) *
    (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) =
    (gcf_p a b (S k) * gcf_q a b k - gcf_p a b k * gcf_q a b (S k)) *
    (gcf_p a b (S k) * gcf_q a b k - gcf_p a b k * gcf_q a b (S k))) by ring.
  rewrite Hlag, Hdet.
  assert (Hpow_sq : pow (- 1) k * pow (- 1) k = 1).
  { clear; induction k as [| k' IH]; cbn [pow]; [ring | nra]. }
  replace (pow (- 1) k * Rprod_from1 a (S k) * (pow (- 1) k * Rprod_from1 a (S k)))
    with ((pow (- 1) k * pow (- 1) k) * (Rprod_from1 a (S k) * Rprod_from1 a (S k))) by ring.
  rewrite Hpow_sq; ring.
Qed.

Theorem cf_ew_kernel_pos_def_and_all_powers_noncollapsed :
  forall (a b : nat -> R) (k : nat),
    (forall j : nat, (1 <= j)%nat -> a j <> 0) ->
    let gm := seesaw_gram_metric2 cf_dom cf_dom (cf_ew_kernel a b k) cf_e0 cf_e1 in
    m2_pos_def gm /\
    (forall n : nat, (1 <= n)%nat ->
       m2_pos_def (theta_power_metric2 n cf_dom cf_dom (cf_ew_kernel a b k) cf_e0 cf_e1) /\
       ~ tensor_is_collapsed (tensor_power n (cf_ew_kernel a b k))) /\
    (forall c_a c_b x x_star,
       (fst c_a <> 0 \/ snd c_a <> 0) ->
       m2_in_hs c_a c_b x_star ->
       let p  := m2_proj_halfspace gm c_a c_b x in
       let d1 := (fst p - fst x_star, snd p - snd x_star) in
       let d0 := (fst x - fst x_star, snd x - snd x_star) in
       m2_eval gm d1 d1 <=
         m2_eval gm d0 d0 - (m2_hs_defect c_a c_b x * m2_hs_defect c_a c_b x) /
                            m2_eval (m2_inv gm) c_a c_a).
Proof.
  intros a b k Ha gm.
  destruct (cf_ew_gram_metric2_exact a b k) as [H11 [H12 [H22 Hdet]]].
  fold gm in H11, H12, H22, Hdet.
  assert (Hrp_nz : Rprod_from1 a (S k) <> 0) by exact (Rprod_from1_nonzero a (S k) Ha).
  assert (Hdet_pos : 0 < m2_det gm) by (rewrite Hdet; nra).
  assert (Hg11_nn : 0 <= g11 gm) by (rewrite H11; nra).
  assert (Hg22_nn : 0 <= g22 gm) by (rewrite H22; nra).
  assert (Hg11_pos : 0 < g11 gm).
  { unfold m2_det in Hdet_pos; nra. }
  assert (Hpd : m2_pos_def gm) by exact (conj Hg11_pos Hdet_pos).
  split; [exact Hpd | split].
  - intros n Hn.
    destruct (m2_pos_def_iff_all_powers_pos_def cf_dom cf_dom (cf_ew_kernel a b k) cf_e0 cf_e1 n Hn)
      as [Hiff Hnc].
    exact (conj (proj1 Hiff Hpd) (Hnc Hpd)).
  - intros c_a c_b x x_star Hca Hstar.
    exact (m2_proj_halfspace_fejer_monotone gm c_a c_b x x_star Hpd Hca Hstar).
Qed.

Theorem cf_ew_balanced_enters_reg_stable_and_petersson :
  forall (a b : nat -> R) (k : nat)
         (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (h_main V delta rowDim m remainder err_lo err_hi : R)
         (nu lam1 C_S : R),
    (forall j : nat, (1 <= j)%nat -> a j <> 0) ->
    0 < m ->
    0 < nu -> 0 < lam1 -> 0 < C_S ->
    SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
    (V + 2 * delta) / rowDim <= h_main - m * remainder + err_hi ->
    exists n : nat,
      (1 <= n)%nat /\
      let gn := theta_power_metric2 n cf_dom cf_dom (cf_ew_kernel a b k)
                  (cf_e0_norm a b k) (cf_e1_norm a b k) in
      let U  := theta_power_usb cf_dom cf_dom (cf_ew_kernel a b k)
                  (cf_e0_norm a b k) (cf_e1_norm a b k) in
      let r  := (nu * lam1 / C_S) * (Rabs (usb_P U n) / usb_Q_den U n) in
      usb_stability_regime U n = RegStable /\
      r * r <= ns_fold_omega nu lam1 C_S /\
      ns_enstrophy_rhs nu lam1 C_S (r * r) <= 0 /\
      kuttaka_rebase_is_affine (usb_P U n) (usb_Q_den U n) = true /\
      PeterssonUpperCyl h_main V delta rowDim m remainder err_hi (g11 gn) (g12 gn) /\
      (exists RC : RigidCollisionStructure unit unit,
         rc_adm RC tt tt /\
         rc_obs RC tt tt = (V + 2 * delta) / rowDim /\
         rc_rigid_lower RC tt tt = h_main - err_lo /\
         rc_coupled_upper RC tt tt = h_main - m * remainder + err_hi) /\
      remainder <= (err_lo + err_hi) / m.
Proof.
  intros a b k Place pbase arch_norm pnorm
         h_main V delta rowDim m remainder err_lo err_hi nu lam1 C_S
         Ha Hm Hnu Hlam HCS HS Hshell.
  destruct (cf_ew_gram_metric2_exact a b k) as [H11 [H12 [H22 Hdet]]].
  destruct (cf_ew_kernel_pos_def_and_all_powers_noncollapsed a b k Ha) as [[Hg0_pos Hdet0_pos] _].
  set (s0 := gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k).
  set (s1 := gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k)).
  assert (Hs0_pos : 0 < s0) by (unfold s0; rewrite <- H11; exact Hg0_pos).
  assert (Hs1_pos : 0 < s1).
  { unfold s1; rewrite <- H22; unfold m2_det in Hdet0_pos; nra. }
  assert (Hsq0 : sqrt s0 * sqrt s0 = s0) by (apply sqrt_sqrt; lra).
  assert (Hsq1 : sqrt s1 * sqrt s1 = s1) by (apply sqrt_sqrt; lra).
  assert (Hsq0_pos : 0 < sqrt s0) by (apply sqrt_lt_R0; exact Hs0_pos).
  assert (Hsq1_pos : 0 < sqrt s1) by (apply sqrt_lt_R0; exact Hs1_pos).
  set (gn := theta_gram_metric2 cf_dom cf_dom (cf_ew_kernel a b k)
               (cf_e0_norm a b k) (cf_e1_norm a b k)).
  assert (Hn11 : g11 gn = 1).
  { unfold gn, theta_gram_metric2, seesaw_gram_metric2, cf_dom, het_lift,
           cf_ew_kernel, cf_e0_norm; cbn [g11 fst snd inner_sum]; fold s0.
    set (r0 := sqrt s0) in *.
    apply (Rmult_eq_reg_l (r0 * r0)); [| nra].
    rewrite Rmult_1_r.
    transitivity (gcf_p a b k * gcf_p a b k + gcf_q a b k * gcf_q a b k);
      [field; lra | symmetry; exact Hsq0]. }
  assert (Hn22 : g22 gn = 1).
  { unfold gn, theta_gram_metric2, seesaw_gram_metric2, cf_dom, het_lift,
           cf_ew_kernel, cf_e1_norm; cbn [g22 fst snd inner_sum]; fold s1.
    set (r1 := sqrt s1) in *.
    apply (Rmult_eq_reg_l (r1 * r1)); [| nra].
    rewrite Rmult_1_r.
    transitivity (gcf_p a b (S k) * gcf_p a b (S k) + gcf_q a b (S k) * gcf_q a b (S k));
      [field; lra | symmetry; exact Hsq1]. }
  assert (Hn12 : g12 gn = (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) /
                          (sqrt s0 * sqrt s1)).
  { unfold gn, theta_gram_metric2, seesaw_gram_metric2, cf_dom, het_lift,
           cf_ew_kernel, cf_e0_norm, cf_e1_norm; cbn [g12 fst snd inner_sum]; fold s0 s1.
    field; split; lra. }
  assert (Hbal : g11 gn = g22 gn) by (rewrite Hn11, Hn22; reflexivity).
  assert (Hdetn_pos : 0 < m2_det gn).
  { unfold m2_det; rewrite Hn11, Hn22, Hn12.
    assert (Hnum :
      (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) *
      (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) < s0 * s1).
    { unfold m2_det in Hdet0_pos; rewrite H11, H12, H22 in Hdet0_pos; unfold s0, s1; lra. }
    assert (Hden_sq : (sqrt s0 * sqrt s1) * (sqrt s0 * sqrt s1) = s0 * s1).
    { replace ((sqrt s0 * sqrt s1) * (sqrt s0 * sqrt s1))
        with ((sqrt s0 * sqrt s0) * (sqrt s1 * sqrt s1)) by ring.
      rewrite Hsq0, Hsq1; reflexivity. }
    assert (Hden_pos : 0 < s0 * s1) by (apply Rmult_lt_0_compat; assumption).
    assert (Hrew : 1 * 1 -
      ((gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) / (sqrt s0 * sqrt s1)) *
      ((gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) / (sqrt s0 * sqrt s1)) =
      (s0 * s1 -
       (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k)) *
       (gcf_p a b k * gcf_p a b (S k) + gcf_q a b k * gcf_q a b (S k))) / (s0 * s1)).
    { rewrite <- Hden_sq; field; split; lra. }
    rewrite Hrew; apply Rdiv_lt_0_compat; lra. }
  assert (Hpdn : m2_pos_def gn) by (split; [rewrite Hn11; lra | exact Hdetn_pos]).
  exact (theta_nondegenerate_enters_reg_stable_and_petersson
           cf_dom cf_dom (cf_ew_kernel a b k)
           (cf_e0_norm a b k) (cf_e1_norm a b k)
           Place pbase arch_norm pnorm
           h_main V delta rowDim m remainder err_lo err_hi nu lam1 C_S
           Hbal Hpdn Hm Hnu Hlam HCS HS Hshell).
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL RADIX-q & RAMANUJAN exp CF DIGIT-RECOVERY LOWER BOUNDS   *)
(**    (Reuses [N13b], [P108l], [P108q1])                                     *)
(** ========================================================================= *)

Theorem cf_radix_q_digit_recovery_lower :
  forall (a b : nat -> R) (q : R) (N : nat),
    1 < q ->
    (forall j : nat, (1 <= j)%nat -> 0 <= a j) ->
    (forall j : nat, (1 <= j)%nat -> q <= b j) ->
    pow q N <= Rprod_from1 b N /\
    Rprod_from1 b N <= gcf_q a b N /\
    0 < gcf_q a b N /\
    INR N * ln q <= ln (Rprod_from1 b N) /\
    INR N * ln q <= ln (gcf_q a b N).
Proof.
  intros a b q N Hq Ha Hb.
  assert (Hb_pos : forall j : nat, (1 <= j)%nat -> 0 < b j)
    by (intros j Hj; pose proof (Hb j Hj); lra).
  assert (Hprod_ge : forall k : nat, pow q k <= Rprod_from1 b k).
  { intro k; induction k as [| k' IH]; cbn [pow Rprod_from1]; [lra |].
    pose proof (Hb (S k') ltac:(lia)).
    pose proof (pow_le q k' ltac:(lra)).
    nra. }
  pose proof (gcf_q_pos_lower a b N Ha Hb_pos) as [Hq_lo Hq_pos].
  assert (Htel : ln (Rprod_from1 b 0%nat) + INR (N - 0%nat) * ln q <= ln (Rprod_from1 b N)).
  { apply (erh_digit_telescoping_gain (fun k => ln (Rprod_from1 b k)) 0%nat N (ln q)); [lia |].
    intros j _.
    cbn [Rprod_from1].
    assert (Hpj_pos : 0 < Rprod_from1 b j) by exact (Rprod_from1_pos b j Hb_pos).
    assert (Hbj_ge : q <= b (S j)) by exact (Hb (S j) ltac:(lia)).
    rewrite ln_mult by (try exact Hpj_pos; lra).
    assert (Hln_b : ln q <= ln (b (S j)))
      by (destruct Hbj_ge as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
    lra. }
  cbn [Rprod_from1] in Htel; rewrite ln_1, Rplus_0_l, Nat.sub_0_r in Htel.
  assert (Hrp_pos : 0 < Rprod_from1 b N) by exact (Rprod_from1_pos b N Hb_pos).
  assert (Hln_q : ln (Rprod_from1 b N) <= ln (gcf_q a b N))
    by (destruct Hq_lo as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
  exact (conj (Hprod_ge N) (conj Hq_lo (conj Hq_pos (conj Htel (Rle_trans _ _ _ Htel Hln_q))))).
Qed.

Theorem cf_radix_q_step_err_upper :
  forall (a b : nat -> R) (A q : R) (k : nat),
    0 < A ->
    1 < q ->
    (forall j : nat, (1 <= j)%nat -> 0 < a j <= A) ->
    (forall j : nat, (1 <= j)%nat -> q <= b j) ->
    cf_step_err a b k <= pow A (S k) / (pow q k * pow q (S k)).
Proof.
  intros a b A q k HA Hq Ha Hb.
  assert (Ha_pos : forall j : nat, (1 <= j)%nat -> 0 < a j)
    by (intros j Hj; exact (proj1 (Ha j Hj))).
  assert (Hb_pos : forall j : nat, (1 <= j)%nat -> 0 < b j)
    by (intros j Hj; pose proof (Hb j Hj); lra).
  eapply Rle_trans; [exact (ramanujan_exp_cf_error a b k Ha_pos Hb_pos) |].
  assert (Hpa_le : Rprod_from1 a (S k) <= pow A (S k)).
  { clear Hb Hb_pos.
    induction (S k) as [| m IH]; cbn [Rprod_from1 pow]; [lra |].
    pose proof (Ha (S m) ltac:(lia)) as [H1 H2].
    pose proof (Rprod_from1_pos a m Ha_pos).
    nra. }
  assert (Hpb_ge : forall m : nat, pow q m <= Rprod_from1 b m).
  { intro m; induction m as [| m' IH]; cbn [pow Rprod_from1]; [lra |].
    pose proof (Hb (S m') ltac:(lia)).
    pose proof (pow_le q m' ltac:(lra)); nra. }
  assert (Hpq0 : 0 < pow q k) by (apply pow_lt; lra).
  assert (Hpq1 : 0 < pow q (S k)) by (apply pow_lt; lra).
  assert (Hpb0 : 0 < Rprod_from1 b k) by exact (Rprod_from1_pos b k Hb_pos).
  assert (Hpb1 : 0 < Rprod_from1 b (S k)) by exact (Rprod_from1_pos b (S k) Hb_pos).
  pose proof (Hpb_ge k); pose proof (Hpb_ge (S k)).
  unfold Rdiv.
  apply Rmult_le_compat.
  - left; exact (Rprod_from1_pos a (S k) Ha_pos).
  - left; apply Rinv_0_lt_compat; nra.
  - exact Hpa_le.
  - apply Rinv_le_contravar; nra.
Qed.

Theorem ramanujan_exp_cf_superlinear_digit_recovery :
  forall (psi : R) (k : nat),
    psi <> 0 ->
    pow 4 k * INR (fact k) <= gcf_q (ram_exp_a psi) ram_exp_b k /\
    cf_step_err (ram_exp_a psi) ram_exp_b k <=
      pow (psi * psi) (S k) /
        ((pow 4 k * INR (fact k)) * (pow 4 (S k) * INR (fact (S k)))) /\
    m2_pos_def (seesaw_gram_metric2 cf_dom cf_dom
                  (cf_ew_kernel (ram_exp_a psi) ram_exp_b k) cf_e0 cf_e1) /\
    (forall n : nat, (1 <= n)%nat ->
       ~ tensor_is_collapsed (tensor_power n (cf_ew_kernel (ram_exp_a psi) ram_exp_b k))).
Proof.
  intros psi k Hpsi.
  assert (Ha_pos : forall j : nat, (1 <= j)%nat -> 0 < ram_exp_a psi j)
    by (intros j Hj; exact (ram_exp_a_pos psi j Hpsi Hj)).
  assert (Hb_pos : forall j : nat, (1 <= j)%nat -> 0 < ram_exp_b j)
    by exact ram_exp_b_pos.
  pose proof (ram_exp_prod_lower k) as Hpl0.
  pose proof (ram_exp_prod_lower (S k)) as Hpl1.
  pose proof (gcf_q_pos_lower (ram_exp_a psi) ram_exp_b k
                (fun j Hj => Rlt_le _ _ (Ha_pos j Hj)) Hb_pos) as [Hq_lo _].
  assert (Hq_super : pow 4 k * INR (fact k) <= gcf_q (ram_exp_a psi) ram_exp_b k)
    by exact (Rle_trans _ _ _ Hpl0 Hq_lo).
  assert (Hpa_eq : forall m : nat, Rprod_from1 (ram_exp_a psi) m = pow (psi * psi) m).
  { intro m; induction m as [| m' IH]; cbn [Rprod_from1 pow]; [reflexivity |].
    rewrite IH; unfold ram_exp_a; ring. }
  assert (Hfac_pos : forall m : nat, 0 < pow 4 m * INR (fact m)).
  { intro m; apply Rmult_lt_0_compat; [apply pow_lt; lra | apply lt_0_INR, lt_O_fact]. }
  assert (Herr : cf_step_err (ram_exp_a psi) ram_exp_b k <=
                 pow (psi * psi) (S k) /
                   ((pow 4 k * INR (fact k)) * (pow 4 (S k) * INR (fact (S k))))).
  { eapply Rle_trans; [exact (ramanujan_exp_cf_error (ram_exp_a psi) ram_exp_b k Ha_pos Hb_pos) |].
    rewrite Hpa_eq.
    unfold Rdiv; apply Rmult_le_compat_l; [apply pow_le; nra |].
    apply Rinv_le_contravar.
    - apply Rmult_lt_0_compat; apply Hfac_pos.
    - apply Rmult_le_compat; try (left; apply Hfac_pos); [exact Hpl0 | exact Hpl1]. }
  assert (Ha_nz : forall j : nat, (1 <= j)%nat -> ram_exp_a psi j <> 0)
    by (intros j Hj; pose proof (Ha_pos j Hj); lra).
  destruct (cf_ew_kernel_pos_def_and_all_powers_noncollapsed (ram_exp_a psi) ram_exp_b k Ha_nz)
    as [Hpd [Hpow _]].
  exact (conj Hq_super (conj Herr (conj Hpd (fun n Hn => proj2 (Hpow n Hn))))).
Qed.

(** ========================================================================= *)
(** 3. UNBOUNDED DIGIT-RECOVERY CLASH & CONDITIONAL ERH BRIDGE                *)
(**    (Reuses [P108l.erh_telescoping_unbounded] & [P108q2])                  *)
(** ========================================================================= *)

Theorem cf_digit_recovery_unbounded_clash :
  forall (a b : nat -> R) (q B : R),
    1 < q ->
    (forall j : nat, (1 <= j)%nat -> 0 <= a j) ->
    (forall j : nat, (1 <= j)%nat -> q <= b j) ->
    (forall N : nat, ln (gcf_q a b N) <= B) ->
    False.
Proof.
  intros a b q B Hq Ha Hb Hupper.
  assert (Hlnq_pos : 0 < ln q)
    by (rewrite <- ln_1; apply ln_increasing; lra).
  destruct (erh_telescoping_unbounded (fun k => INR k * ln q) 0%nat (ln q) B Hlnq_pos)
    as [N [_ Hgt]].
  - intros j _; rewrite S_INR; lra.
  - pose proof (proj2 (proj2 (proj2 (proj2 (cf_radix_q_digit_recovery_lower a b q N Hq Ha Hb))))) as Hlo.
    pose proof (Hupper N); lra.
Qed.

(** Honest conditional ERH bridge: combines [P108q2]'s CF step-error closure
    with unconditional [N33.Metric2] non-collapse of the Euler-Wallis kernel.
    Supplying [CfPrimeStepWitness] at [beta < 1] remains open. *)
Theorem cf_digit_recovery_erh_beta_bridge :
  forall (q : Z) (phi : Z -> R) (c_q beta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness q c_q X,
             (forall j : nat, (1 <= j)%nat -> cf_a q c_q X W j <> 0) /\
             cf_scale q c_q X W *
               cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
             C0 * exp ((beta - 1 + eps) * ln (INR X))) ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta) /\
    (forall X : nat, (1 <= X)%nat ->
       exists W : CfPrimeStepWitness q c_q X,
         m2_pos_def (seesaw_gram_metric2 cf_dom cf_dom
                       (cf_ew_kernel (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W))
                       cf_e0 cf_e1) /\
         (forall n : nat, (1 <= n)%nat ->
            ~ tensor_is_collapsed
                (tensor_power n
                   (cf_ew_kernel (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W))))).
Proof.
  intros q phi c_q beta Hq Hprim Hbeta Hcf.
  assert (Hcf_base : forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists W : CfPrimeStepWitness q c_q X,
          cf_scale q c_q X W *
            cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
          C0 * exp ((beta - 1 + eps) * ln (INR X))).
  { intros eps Heps; destruct (Hcf eps Heps) as [C0 [HC0 HX]].
    exists C0; split; [exact HC0 |].
    intros X HX1; destruct (HX X HX1) as [W [_ Hbd]]; exists W; exact Hbd. }
  destruct (any_cf_step_error_decay_closes_beta_zero_free q phi c_q beta Hq Hprim Hbeta Hcf_base)
    as [HL [Heta Hstrip]].
  split; [exact HL | split; [exact Heta | split; [exact Hstrip |]]].
  intros X HX1.
  destruct (Hcf 1 ltac:(lra)) as [C0 [_ HXc]].
  destruct (HXc X HX1) as [W [Hanz _]].
  destruct (cf_ew_kernel_pos_def_and_all_powers_noncollapsed
              (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) Hanz)
    as [Hpd [Hpow _]].
  exists W; split; [exact Hpd |].
  intros n Hn; exact (proj2 (Hpow n Hn)).
Qed.

(** ========================================================================= *)
(** 4. DIRECT RAMANUJAN exp CF PRIME WITNESS, beta = 1 SUPPLY & ERH BOUNDARY  *)
(** ========================================================================= *)

Lemma ram_exp_1_step0_err :
  cf_step_err (ram_exp_a 1) ram_exp_b 0%nat = 1 / 6.
Proof.
  unfold cf_step_err; cbn [gcf_p gcf_q]; unfold ram_exp_a, ram_exp_b; cbn [INR].
  replace ((4 * 1 + 2) * (4 * 0 + 2) + 1 * 1) with 13 by ring.
  replace (4 * 1 + 2) with 6 by ring.
  replace (4 * 0 + 2) with 2 by ring.
  replace (13 / 6 - 2 / 1) with (1 / 6) by field.
  rewrite Rabs_pos_eq by lra; reflexivity.
Qed.

Definition direct_ram_exp_cf_witness (q : Z) (c_q : R) (X : nat)
    : CfPrimeStepWitness q c_q X.
Proof.
  refine (ram_exp_cf_step_links_prime_rem q c_q X 1 0%nat
            (6 * Rabs (prime_rem_q q c_q X)) ltac:(lra) _ _).
  - pose proof (Rabs_pos (prime_rem_q q c_q X)); lra.
  - change (Rabs (ram_exp_C 1 1 - ram_exp_C 1 0))
      with (cf_step_err (ram_exp_a 1) ram_exp_b 0%nat).
    rewrite ram_exp_1_step0_err; lra.
Defined.

Theorem direct_ram_exp_cf_witness_exact_and_noncollapsed :
  forall (q : Z) (c_q : R) (X : nat),
    let W := direct_ram_exp_cf_witness q c_q X in
    cf_scale q c_q X W *
      cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) =
      Rabs (prime_rem_q q c_q X) /\
    (forall j : nat, (1 <= j)%nat -> cf_a q c_q X W j <> 0) /\
    m2_pos_def (seesaw_gram_metric2 cf_dom cf_dom
                  (cf_ew_kernel (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W))
                  cf_e0 cf_e1) /\
    (forall n : nat, (1 <= n)%nat ->
       ~ tensor_is_collapsed
           (tensor_power n
              (cf_ew_kernel (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)))).
Proof.
  intros q c_q X W.
  assert (Heq : cf_scale q c_q X W *
                  cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) =
                Rabs (prime_rem_q q c_q X)).
  { unfold W, direct_ram_exp_cf_witness, ram_exp_cf_step_links_prime_rem;
      cbn [cf_scale cf_a cf_b cf_K].
    rewrite ram_exp_1_step0_err; field. }
  assert (Hanz : forall j : nat, (1 <= j)%nat -> cf_a q c_q X W j <> 0).
  { intros j Hj; unfold W, direct_ram_exp_cf_witness, ram_exp_cf_step_links_prime_rem;
      cbn [cf_a]; pose proof (ram_exp_a_pos 1 j ltac:(lra) Hj); lra. }
  destruct (cf_ew_kernel_pos_def_and_all_powers_noncollapsed
              (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) Hanz)
    as [Hpd [Hpow _]].
  exact (conj Heq (conj Hanz (conj Hpd (fun n Hn => proj2 (Hpow n Hn))))).
Qed.

Theorem direct_ram_exp_cf_witness_unconditional_beta_1 :
  forall (q : Z) (c_q : R),
    (1 < q)%Z ->
    forall eps : R, 0 < eps ->
      exists C0 : R, 0 <= C0 /\
        forall X : nat, (1 <= X)%nat ->
          let W := direct_ram_exp_cf_witness q c_q X in
          cf_scale q c_q X W *
            cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
          C0 * exp ((1 - 1 + eps) * ln (INR X)).
Proof.
  intros q c_q Hq eps Heps.
  assert (Hphi_pos : 0 < INR (phi_totient (Z.to_nat q)))
    by exact (phi_totient_pos_of_gt1 q Hq).
  pose proof (pp_wedge_hyp_unconditional_at_beta_1
                (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q Hphi_pos) as Hw1.
  pose proof (proj1 (siegel_petersson_wedge_iff_decay
                       (fun X => pp_prime_rem_cyl 1%Z (Z.to_nat q) X
                                   (INR (phi_totient (Z.to_nat q))) c_q) 1) Hw1 eps Heps)
    as [C0 [HC0 Hbd]].
  exists C0; split; [exact HC0 |].
  intros X HX W; unfold W.
  rewrite (proj1 (direct_ram_exp_cf_witness_exact_and_noncollapsed q c_q X)).
  exact (Hbd X HX).
Qed.

(** Exact conservation / anti-cheat theorem: at any [1/2 <= beta < 1], decaying
    [direct_ram_exp_cf_witness], decaying ANY non-collapsed [CfPrimeStepWitness],
    and [pp_wedge_hyp] (ERH) are strictly [<->] equivalent; [~ riemann_hypothesis]
    refutes both at [beta = 1/2]. *)
Theorem direct_ram_exp_cf_witness_iff_wedge_and_anti_cheat :
  forall (q : Z) (phi : Z -> R) (c_q beta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    let DirectCF :=
      forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            let W := direct_ram_exp_cf_witness q c_q X in
            cf_scale q c_q X W *
              cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
            C0 * exp ((beta - 1 + eps) * ln (INR X)) in
    let AnyNonCollapsedCF :=
      forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists W : CfPrimeStepWitness q c_q X,
              (forall j : nat, (1 <= j)%nat -> cf_a q c_q X W j <> 0) /\
              cf_scale q c_q X W *
                cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) <=
              C0 * exp ((beta - 1 + eps) * ln (INR X)) in
    (DirectCF <-> AnyNonCollapsedCF) /\
    (DirectCF <-> pp_wedge_hyp q_n phi_q c_q beta) /\
    (DirectCF -> PrimeStackErhConsequences q phi beta) /\
    (beta = 1 / 2 -> ~ riemann_hypothesis -> ~ DirectCF /\ ~ AnyNonCollapsedCF).
Proof.
  intros q phi c_q beta Hq Hprim Hbeta q_n phi_q DirectCF AnyNonCollapsedCF.
  assert (Hda : DirectCF <-> AnyNonCollapsedCF).
  { split.
    - intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 |].
      intros X HX.
      exists (direct_ram_exp_cf_witness q c_q X).
      split.
      + exact (proj1 (proj2 (direct_ram_exp_cf_witness_exact_and_noncollapsed q c_q X))).
      + exact (Hbd X HX).
    - intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]].
      exists C0; split; [exact HC0 |].
      intros X HX; destruct (Hbd X HX) as [W [_ HW]]; cbv zeta.
      rewrite (proj1 (direct_ram_exp_cf_witness_exact_and_noncollapsed q c_q X)).
      exact (Rle_trans _ _ _ (cf_links_prime_rem q c_q X W) HW). }
  assert (Hdw : DirectCF <-> pp_wedge_hyp q_n phi_q c_q beta).
  { unfold pp_wedge_hyp.
    rewrite (siegel_petersson_wedge_iff_decay
               (fun X => pp_prime_rem_cyl 1%Z q_n X phi_q c_q) beta).
    split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]];
      exists C0; split; [exact HC0 | | exact HC0 |];
      intros X HX; pose proof (Hbd X HX) as Hx; cbv zeta in *.
    - rewrite (proj1 (direct_ram_exp_cf_witness_exact_and_noncollapsed q c_q X)) in Hx.
      exact Hx.
    - rewrite (proj1 (direct_ram_exp_cf_witness_exact_and_noncollapsed q c_q X)).
      exact Hx. }
  pose proof (proj1 (proj2 (proj2 (honest_vs_forced_boundary_contrast
                                     q phi c_q beta Hq Hprim Hbeta)))) as Hfbb_w.
  assert (Hfwd : DirectCF -> PrimeStackErhConsequences q phi beta).
  { intro Hd.
    exact (proj2 (proj2 (forced_beta_boundary_discharges_erh
                           q phi c_q beta (proj2 Hfbb_w (proj1 Hdw Hd))))). }
  split; [exact Hda | split; [exact Hdw | split; [exact Hfwd |]]].
  intro Hb_half; subst beta.
  intro Hnrh.
  assert (HnD : ~ DirectCF)
    by exact (prime_stack_erh_anti_cheat q phi DirectCF Hfwd Hnrh).
  split; [exact HnD | intro HA; exact (HnD (proj2 Hda HA))].
Qed.
