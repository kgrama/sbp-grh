(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108d1_GrhPolyhedronBounds.v — GRH Half-Space Polyhedron Feasibility,
 *   Unconditional 1/2+eps Bound, Heterodyne CF Bridge, and Two-Sided Chebyshev
 *   GRH Force Polyhedron (Part 1 of P108d)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Lra List Rseries SeqProp.
From SBP Require Import N05_ContinuousLine N06a_RimDeltaLine N12_QuadraticLine N13_SignedCFLine N15_VonMangoldtLine
                        N21_EisensteinLine N23_IdeleNormLine N24_ExplicitSpectralLine
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw
                        P02b_PrimePositionCylinder
                        P03d_PrimeKuttakaCF P03e_HalfSpacePolyhedron
                        P03f_ClosedSurfaceConsolidation
                        P85d_HeterodyneDifference P85e_EulerSieve P85f_ComplexDirichlet
                        P85n1_PrimeAbelCancel P85n_PrimeRemainderAbel
                        P87c_PsiEtaModular P87j_BoundaryNonVanishing
                        P87t_RamanujanCFError P87w_EulerLogDeriv
                        P87ab_PrimeRemainderLogDeriv P87ac_VonMangoldtHetCF
                        P87ad_HilbertPolyaSpectral P87ae_EulerRamanujanKuttaka
                        P87aj_LocalForceLinkage P87ak_PolyhedronCurvatureOscillation
                        P87al_Lorenz96PolyhedronPerturbation
                        P87am_DirichletRamanujanKuttaka
                        P108a_RiemannStripEta P108b_RiemannCylinderSpine
                        P108c_GrhGapContract.
From SBP Require P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder P87s_KuttakaModularInversion.
Import ListNotations.

Open Scope R_scope.

(** Polyhedron formulation of GRH on [P03e_HalfSpacePolyhedron]:
    the 4-half-space GRH polyhedron for [prime_remainder d q X phi_q c_q] is
    feasible IF AND ONLY IF [m * prime_remainder + diag <= C0 * X^eps], and
    every feasible point directly constructs a full [GrhGlobalGaps] witness
    yielding [prime_remainder d q X phi_q c_q <= C0 * X^(eps - 1/2)]. *)
Theorem grh_polyhedron_prime_remainder_iff :
  forall d q X phi_q c_q eps C0 m diag off_diag,
  (1 <= X)%nat -> 0 <= C0 -> exp (ln (INR X) / 2) <= m ->
  0 < diag -> Rabs off_diag <= diag / 2 ->
  ((exists h_main V_norm err_lo err_hi,
      in_polyhedron (grh_polyhedron_4 (C0 * exp (eps * ln (INR X))) m diag
                                      (prime_remainder d q X phi_q c_q))
                    [h_main; V_norm; err_lo; err_hi]) <->
   m * prime_remainder d q X phi_q c_q + diag <= C0 * exp (eps * ln (INR X))) /\
  (forall h_main V_norm err_lo err_hi,
     in_polyhedron (grh_polyhedron_4 (C0 * exp (eps * ln (INR X))) m diag
                                     (prime_remainder d q X phi_q c_q))
                   [h_main; V_norm; err_lo; err_hi] ->
     GrhGlobalGaps unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                   (INR X) eps C0 m h_main V_norm 0 1
                   (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag /\
     prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))).
Proof.
  intros d q X phi_q c_q eps C0 m diag off_diag HX HC0 Hm_sc Hdiag Hoff.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  assert (Hm_pos : 0 < m) by (pose proof (exp_pos (ln (INR X) / 2)); lra).
  split.
  - apply grh_polyhedron_4_feasible_iff.
  - intros h_main V_norm err_lo err_hi Hp.
    destruct (grh_polyhedron_4_to_cylinders
                (C0 * exp (eps * ln (INR X))) m diag off_diag
                (prime_remainder d q X phi_q c_q)
                h_main V_norm err_lo err_hi Hm_pos Hdiag Hoff Hp)
      as [HS [HP [Hbud _]]].
    assert (HG : GrhGlobalGaps unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                   (INR X) eps C0 m h_main V_norm 0 1
                   (prime_remainder d q X phi_q c_q) err_lo err_hi diag off_diag)
      by (apply mk_grh_global_gaps; assumption).
    split; [exact HG | eapply grh_gaps_imply_prime_remainder_decay; exact HG].
Qed.

(** Elementary harmonic upper bound: [sum_{n=1}^X (1 / n) <= 1 + ln X]. *)
Lemma harmonic_sum_le_1_plus_ln : forall X : nat,
  (1 <= X)%nat ->
  Rsum_l (map (fun n => / INR n) (seq 1 X)) <= 1 + ln (INR X).
Proof.
  intros X HX. induction X as [| k IH]; [lia |].
  destruct k as [| k'].
  - cbn [seq map Rsum_l INR]. rewrite Rinv_1, ln_1; lra.
  - rewrite seq_S, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + S k')%nat with (S (S k')) by lia.
    assert (Hk : (1 <= S k')%nat) by lia.
    pose proof (IH Hk) as Hih.
    assert (HkR : 0 < INR (S k')) by (apply lt_0_INR; lia).
    assert (HskR : 0 < INR (S (S k'))) by (apply lt_0_INR; lia).
    assert (Hstep : / INR (S (S k')) <= ln (INR (S (S k'))) - ln (INR (S k'))).
    { assert (H1 : 1 - INR (S k') / INR (S (S k')) = / INR (S (S k'))).
      { rewrite S_INR with (n := S k'); field; lra. }
      assert (Hexp : INR (S k') / INR (S (S k')) <= exp (- / INR (S (S k')))).
      { pose proof (exp_ge_one_plus (- / INR (S (S k')))) as He. lra. }
      assert (Hln : ln (INR (S k') / INR (S (S k'))) <= - / INR (S (S k'))).
      { rewrite <- (ln_exp (- / INR (S (S k')))).
        destruct Hexp as [Hlt | ->];
          [left; apply ln_increasing; [apply Rdiv_lt_0_compat; assumption | exact Hlt]
          | right; reflexivity]. }
      unfold Rdiv in Hln; rewrite ln_mult, ln_Rinv in Hln by (try exact HkR; try exact HskR; apply Rinv_0_lt_compat; exact HskR).
      lra. }
    lra.
Qed.

(** 1D rim partition of harmonic terms [/ INR n]: [n = 1] sits on the rim [+1]
    and every [n >= 2] sits strictly in [in_rim_open] ([1 > 1/n > -1 /\ 1/n <> 0]). *)
Theorem harmonic_term_rim_partition :
  on_rim (/ INR 1) /\
  (forall n : nat, (2 <= n)%nat -> in_rim_open (/ INR n)).
Proof.
  split.
  - cbn [INR]. rewrite Rinv_1. left; reflexivity.
  - intros n Hn.
    assert (HnR : 2 <= INR n)
      by (replace 2 with (INR 2) by (cbn [INR]; ring); apply le_INR; exact Hn).
    replace (/ INR n) with (1 / INR n) by (unfold Rdiv; ring).
    apply (proj2 (rim_normalize_open (INR n) 1 ltac:(lra))).
    rewrite Rabs_R1; lra.
Qed.

(** Unconditional [N15] + [P85n] upper bound on [prime_prog_sum d q X]:
    [prime_prog_sum d q X <= 2 * ln (INR X) * (1 + ln (INR X))] for all [X >= 1]. *)
Theorem prime_prog_sum_unconditional_bound : forall d q X,
  (1 <= X)%nat ->
  prime_prog_sum d q X <= 2 * ln (INR X) * (1 + ln (INR X)).
Proof.
  intros d q X HX. unfold prime_prog_sum.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  assert (HlnX : 0 <= ln (INR X)).
  { rewrite <- ln_1.
    assert (H1 : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
    destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Hterm : forall l,
    (forall n, In n l -> (1 <= n <= X)%nat) ->
    Rsum_l (map (prime_prog_term d q X) l) <=
    2 * ln (INR X) * Rsum_l (map (fun n => / INR n) l)).
  { intros l. induction l as [| a rest IH]; intros Hin; [cbn [map Rsum_l length INR]; lra |].
    cbn [map Rsum_l length].
    assert (Ha : (1 <= a <= X)%nat) by (apply Hin; left; reflexivity).
    assert (HaR : 0 < INR a) by (apply lt_0_INR; lia).
    assert (Hln_a : ln (INR a) <= ln (INR X)).
    { assert (Hle : INR a <= INR X) by (apply le_INR; lia).
      destruct Hle as [Hl | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hpt : prime_prog_term d q X a <= 2 * ln (INR X) * / INR a).
    { rewrite prime_prog_term_eq.
      pose proof (prime_prog_coeff_nonneg d q a) as Hc0.
      pose proof (prime_prog_coeff_le_2_vm d q a) as Hc2.
      pose proof (von_mangoldt_le_ln a (proj1 Ha)) as Hvm.
      assert (Hinv : / INR a - / INR X <= / INR a)
        by (pose proof (Rinv_0_lt_compat (INR X) HXR); lra).
      assert (H1 : prime_prog_coeff d q a * (/ INR a - / INR X) <= prime_prog_coeff d q a * / INR a)
        by (apply Rmult_le_compat_l; assumption).
      assert (H2 : prime_prog_coeff d q a * / INR a <= 2 * ln (INR X) * / INR a)
        by (apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HaR | lra]).
      lra. }
    pose proof (IH (fun n Hn => Hin n (or_intror Hn))) as Hrest.
    lra. }
  eapply Rle_trans; [apply Hterm; intros n Hn; apply in_seq in Hn; lia |].
  apply Rmult_le_compat_l; [lra | apply harmonic_sum_le_1_plus_ln; exact HX].
Qed.

(** Unconditional [forall X >= 1] non-emptiness of the Mertens-weighted
    (1/n-scaled) GRH polyhedron at budget [C0 * X^(1/2 + eps)] (coming from the
    trivial [O(ln^2 X)] bound on [prime_prog_sum] multiplied by [m = X^(1/2)]).
    See [chebyshev_grh_force_unconditional] and [chebyshev_grh_eps_conjecture]
    below for the unweighted Chebyshev [psi(X; q, 1)] two-sided [Rabs] scale
    with real Euler totient [euler_totient q] and non-zero Gaussian seesaw. *)
Theorem grh_polyhedron_unconditional_above_half :
  forall d q phi_q c_q eps,
  0 < phi_q -> 0 < eps ->
  exists C0, 0 <= C0 /\
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_polyhedron_4 (C0 * exp ((1 / 2 + eps) * ln (INR X)))
                          (exp (ln (INR X) / 2)) 1
                          (prime_remainder d q X phi_q c_q))
        [h_main; V_norm; err_lo; err_hi].
Proof.
  intros d q phi_q c_q eps Hphi Heps.
  set (C1 := 2 * (2 / eps) * (1 + 2 / eps) + Rabs c_q + 1).
  exists C1.
  assert (HC1 : 0 <= C1).
  { unfold C1, Rdiv.
    assert (Hinv : 0 < / eps) by (apply Rinv_0_lt_compat; exact Heps).
    pose proof (Rabs_pos c_q). nra. }
  split; [exact HC1 |].
  intros X HX.
  apply grh_polyhedron_4_feasible_iff.
  assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  destruct (ln_le_exp_div_p85n (eps / 2) (INR X) ltac:(lra) HXR) as [Hln0 Hln_le].
  assert (He1 : 1 <= exp ((eps / 2) * ln (INR X))).
  { rewrite <- exp_0. assert (H0 : 0 <= eps / 2 * ln (INR X)) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  assert (He2 : 1 <= exp (eps * ln (INR X))).
  { rewrite <- exp_0. assert (H0 : 0 <= eps * ln (INR X)) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  assert (Hexp_sq : exp ((eps / 2) * ln (INR X)) * exp ((eps / 2) * ln (INR X)) = exp (eps * ln (INR X))).
  { rewrite <- exp_plus. f_equal; field. }
  assert (Hln_sq : 2 * ln (INR X) * (1 + ln (INR X)) <= 2 * (2 / eps) * (1 + 2 / eps) * exp (eps * ln (INR X))).
  { assert (Hl1 : ln (INR X) <= (2 / eps) * exp ((eps / 2) * ln (INR X))).
    { replace ((2 / eps) * exp ((eps / 2) * ln (INR X)))
        with (exp ((eps / 2) * ln (INR X)) / (eps / 2)) by (field; lra).
      exact Hln_le. }
    assert (Hl2 : 1 + ln (INR X) <= (1 + 2 / eps) * exp ((eps / 2) * ln (INR X))) by nra.
    assert (Hprod : (2 * ln (INR X)) * (1 + ln (INR X)) <=
                    (2 * ((2 / eps) * exp ((eps / 2) * ln (INR X)))) *
                    ((1 + 2 / eps) * exp ((eps / 2) * ln (INR X)))).
    { apply Rmult_le_compat; [lra | lra | lra | exact Hl2]. }
    replace ((2 * ((2 / eps) * exp ((eps / 2) * ln (INR X)))) *
             ((1 + 2 / eps) * exp ((eps / 2) * ln (INR X))))
      with (2 * (2 / eps) * (1 + 2 / eps) *
            (exp ((eps / 2) * ln (INR X)) * exp ((eps / 2) * ln (INR X)))) in Hprod by ring.
    rewrite Hexp_sq in Hprod; exact Hprod. }
  assert (Hrem_bd : prime_remainder d q X phi_q c_q <= (C1 - 1) * exp (eps * ln (INR X))).
  { unfold prime_remainder.
    pose proof (prime_prog_sum_unconditional_bound d q X HX) as Hps.
    assert (Hln_div : 0 <= ln (INR X) / phi_q)
      by (unfold Rdiv; apply Rmult_le_pos; [exact Hln0 | left; apply Rinv_0_lt_compat; exact Hphi]).
    assert (Hcq : - c_q <= Rabs c_q) by (pose proof (Rle_abs (- c_q)); rewrite Rabs_Ropp in *; exact H).
    assert (Hcq_e : Rabs c_q <= Rabs c_q * exp (eps * ln (INR X))) by (pose proof (Rabs_pos c_q); nra).
    unfold C1. lra. }
  assert (Hsplit : exp ((1 / 2 + eps) * ln (INR X)) =
                   exp (ln (INR X) / 2) * exp (eps * ln (INR X))).
  { rewrite <- exp_plus. f_equal; field. }
  rewrite Hsplit.
  assert (Hm1 : 1 <= exp (ln (INR X) / 2)).
  { rewrite <- exp_0. assert (H0 : 0 <= ln (INR X) / 2) by lra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  assert (Hm_rem : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q <=
                   exp (ln (INR X) / 2) * ((C1 - 1) * exp (eps * ln (INR X))))
    by (apply Rmult_le_compat_l; [left; apply exp_pos | exact Hrem_bd]).
  assert (H1_le : 1 <= exp (ln (INR X) / 2) * exp (eps * ln (INR X))) by nra.
  nra.
Qed.

(** Fixed-quantifier GRH polyhedron statement at budget exponent [eps]:
    dropping [1/2] from [grh_polyhedron_unconditional_above_half]. *)
Definition grh_polyhedron_eps_conjecture (d : Z) (q : nat) (phi_q c_q eps : R) : Prop :=
  exists C0, 0 <= C0 /\
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_polyhedron_4
           (C0 * exp (eps * ln (INR X)))
           (exp (ln (INR X) / 2)) 1
           (prime_remainder d q X phi_q c_q))
        [h_main; V_norm; err_lo; err_hi].

(** Exact equivalence: [grh_polyhedron_eps_conjecture] holds IF AND ONLY IF
    [prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1/2) * ln (INR X))]
    uniformly for all [X >= 1]. *)
Theorem grh_polyhedron_eps_iff_prime_remainder_decay :
  forall d q phi_q c_q eps,
  0 <= eps ->
  (grh_polyhedron_eps_conjecture d q phi_q c_q eps <->
   exists C0, 0 <= C0 /\
   forall X, (1 <= X)%nat ->
     prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))).
Proof.
  intros d q phi_q c_q eps Heps. split.
  - intros [C0 [HC0 Hpoly]]. exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hpoly X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
    destruct (proj2 (grh_polyhedron_prime_remainder_iff d q X phi_q c_q eps C0
                       (exp (ln (INR X) / 2)) 1 0 HX HC0 (Rle_refl _) ltac:(lra)
                       ltac:(rewrite Rabs_R0; lra))
                h_main V_norm err_lo err_hi Hp) as [_ Hdec].
    exact Hdec.
  - intros [C0 [HC0 Hdec]]. exists (C0 + 1); split; [lra |].
    intros X HX.
    apply grh_polyhedron_4_feasible_iff.
    assert (HXR : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
    assert (Hln0 : 0 <= ln (INR X)).
    { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Heps_ge1 : 1 <= exp (eps * ln (INR X))).
    { rewrite <- exp_0. assert (H0 : 0 <= eps * ln (INR X)) by nra.
      destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
    pose proof (Hdec X HX) as Hdx.
    assert (Hmul : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q <=
                   exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
      by (apply Rmult_le_compat_l; [left; apply exp_pos | exact Hdx]).
    replace (exp (ln (INR X) / 2) * (C0 * exp ((eps - 1 / 2) * ln (INR X))))
      with (C0 * (exp (ln (INR X) / 2) * exp ((eps - 1 / 2) * ln (INR X)))) in Hmul by ring.
    rewrite <- exp_plus in Hmul.
    replace (ln (INR X) / 2 + (eps - 1 / 2) * ln (INR X)) with (eps * ln (INR X)) in Hmul by field.
    lra.
Qed.

(** Composition of [P87ac_VonMangoldtHetCF] on [P108_Riemann]:
    whenever [prime_prog_sum d q X > ln (INR X) / phi_q + c_q > 0],
    [prime_remainder] splits via [P85d] heterodyne phase [psi > 0] with
    [het_diff_u psi in (0, 1)] and non-railing Ramanujan [exp] CF
    denominators [gcf_q <> 0] at every depth [k]. *)
Theorem riemann_prime_remainder_het_cf_bridge :
  forall d q X phi_q c_q k,
  let x := prime_prog_sum d q X in
  let y := ln (INR X) / phi_q + c_q in
  0 < y -> y < x ->
  let psi := ln x - ln y in
  0 < psi /\
  ln (prime_remainder d q X phi_q c_q) = ln x + corr_diff psi /\
  0 < het_diff_u psi /\ het_diff_u psi < 1 /\
  gcf_q (ram_exp_a psi) ram_exp_b k <> 0.
Proof.
  intros d q X phi_q c_q k x y Hy Hxy psi.
  destruct (prime_remainder_heterodyne_phase_exact d q X phi_q c_q Hy Hxy)
    as [Hpsi [Heq [Hu0 Hu1]]].
  fold x y psi in Hpsi, Heq, Hu0, Hu1.
  destruct (het_exp_cf_never_rails psi k ltac:(lra)) as [_ [_ [Hnz _]]].
  repeat split; assumption.
Qed.

(** CF-phase bridge directly into the [P03e] GRH polyhedron budget:
    since [prime_remainder = x * (1 - exp (- psi)) <= x * psi], any
    heterodyne phase bound [m * x * psi + diag <= C0 * X^eps] directly
    witnesses feasibility of [grh_polyhedron_4], constructs [GrhGlobalGaps],
    and yields [prime_remainder <= C0 * X^(eps - 1/2)] with non-railing
    Ramanujan CF denominators [gcf_q <> 0]. *)
Theorem het_cf_phase_witnesses_polyhedron_budget :
  forall d q X phi_q c_q eps C0 m diag off_diag k,
  (1 <= X)%nat -> 0 <= C0 -> exp (ln (INR X) / 2) <= m ->
  0 < diag -> Rabs off_diag <= diag / 2 ->
  let x := prime_prog_sum d q X in
  let y := ln (INR X) / phi_q + c_q in
  0 < y -> y < x ->
  let psi := ln x - ln y in
  m * x * psi + diag <= C0 * exp (eps * ln (INR X)) ->
  gcf_q (ram_exp_a psi) ram_exp_b k <> 0 /\
  (exists h_main V_norm err_lo err_hi,
     in_polyhedron
       (grh_polyhedron_4 (C0 * exp (eps * ln (INR X))) m diag
                         (prime_remainder d q X phi_q c_q))
       [h_main; V_norm; err_lo; err_hi]) /\
  prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)).
Proof.
  intros d q X phi_q c_q eps C0 m diag off_diag k
         HX HC0 Hm_sc Hdiag Hoff x y Hy Hxy psi Hbud.
  assert (Hx : 0 < x) by lra.
  assert (Hm_pos : 0 < m) by (pose proof (exp_pos (ln (INR X) / 2)); lra).
  destruct (riemann_prime_remainder_het_cf_bridge d q X phi_q c_q k Hy Hxy)
    as [Hpsi [Hln_eq [_ [_ Hnz]]]].
  fold x y psi in Hpsi, Hln_eq, Hnz.
  assert (Hrem_le : prime_remainder d q X phi_q c_q <= x * psi).
  { assert (Hrem_pos : 0 < prime_remainder d q X phi_q c_q)
      by (unfold prime_remainder; fold x; unfold y in Hxy; lra).
    assert (Hexp_eq : prime_remainder d q X phi_q c_q = x * (1 - exp (- psi))).
    { rewrite <- (exp_ln (prime_remainder d q X phi_q c_q) Hrem_pos), Hln_eq.
      unfold corr_diff.
      assert (He1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
      rewrite exp_plus, exp_ln, exp_ln by lra. reflexivity. }
    rewrite Hexp_eq.
    pose proof (exp_ineq1_le (- psi)) as Hineq.
    nra. }
  assert (Hfeas : m * prime_remainder d q X phi_q c_q + diag <= C0 * exp (eps * ln (INR X)))
    by nra.
  destruct (grh_polyhedron_prime_remainder_iff d q X phi_q c_q eps C0 m diag off_diag
              HX HC0 Hm_sc Hdiag Hoff) as [Hiff Hto_grh].
  assert (Hex : exists h_main V_norm err_lo err_hi,
    in_polyhedron
      (grh_polyhedron_4 (C0 * exp (eps * ln (INR X))) m diag
                        (prime_remainder d q X phi_q c_q))
      [h_main; V_norm; err_lo; err_hi])
    by (apply (proj2 Hiff); exact Hfeas).
  destruct Hex as [h_main [V_norm [err_lo [err_hi Hp]]]].
  destruct (Hto_grh h_main V_norm err_lo err_hi Hp) as [_ Hdec].
  split; [exact Hnz | split; [exists h_main, V_norm, err_lo, err_hi; exact Hp | exact Hdec]].
Qed.

(** Cancelled-first polyhedron budget theorem:
    uses [P85n_PrimeRemainderAbel.prime_remainder_cancel_split] BEFORE taking
    any pointwise bound — splitting [prime_remainder] into the main progression
    residual [(prime_main_sum q X - ln X / phi_q - c_q)] and the oscillatory
    [qleg]-twisted sum [- prime_twist_sum d q X] (represented exactly via
    [prime_twist_sum_exact_abel]). *)
Theorem grh_polyhedron_of_cancelled_sums :
  forall d q X phi_q c_q eps C0 m diag off_diag B_main B_twist,
  (1 <= X)%nat -> 0 <= C0 -> exp (ln (INR X) / 2) <= m ->
  0 < diag -> Rabs off_diag <= diag / 2 ->
  prime_main_sum q X - ln (INR X) / phi_q - c_q <= B_main ->
  - Rsum_l (map (fun k => (/ INR k - / INR (S k)) * prime_twist_cum d q k) (seq 1 (X - 1))) <= B_twist ->
  m * (B_main + B_twist) + diag <= C0 * exp (eps * ln (INR X)) ->
  (exists h_main V_norm err_lo err_hi,
     in_polyhedron
       (grh_polyhedron_4 (C0 * exp (eps * ln (INR X))) m diag
                         (prime_remainder d q X phi_q c_q))
       [h_main; V_norm; err_lo; err_hi]) /\
  prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X)).
Proof.
  intros d q X phi_q c_q eps C0 m diag off_diag B_main B_twist
         HX HC0 Hm_sc Hdiag Hoff Hmain Htwist Hbud.
  assert (Hm_pos : 0 < m) by (pose proof (exp_pos (ln (INR X) / 2)); lra).
  rewrite <- (prime_twist_sum_exact_abel d q X HX) in Htwist.
  assert (Hrem : prime_remainder d q X phi_q c_q <= B_main + B_twist).
  { rewrite prime_remainder_cancel_split. lra. }
  assert (Hfeas : m * prime_remainder d q X phi_q c_q + diag <= C0 * exp (eps * ln (INR X)))
    by nra.
  destruct (grh_polyhedron_prime_remainder_iff d q X phi_q c_q eps C0 m diag off_diag
              HX HC0 Hm_sc Hdiag Hoff) as [Hiff Hto_grh].
  destruct (proj2 Hiff Hfeas) as [h_main [V_norm [err_lo [err_hi Hp]]]].
  destruct (Hto_grh h_main V_norm err_lo err_hi Hp) as [_ Hdec].
  split; [exists h_main, V_norm, err_lo, err_hi; exact Hp | exact Hdec].
Qed.

(** Direct composition of [P87ad_HilbertPolyaSpectral] into [P108d]:
    any Hilbert-Polya spectral trace bound on [prime_remainder] shrinks
    [P03e.grh_polyhedron_4] from [1/2 + eps] down to [grh_polyhedron_eps_conjecture]. *)
Theorem grh_polyhedron_eps_of_hilbert_polya_spectral :
  forall d q phi_q c_q eps C0,
  0 <= eps -> 0 <= C0 ->
  (forall X, (1 <= X)%nat ->
     prime_remainder d q X phi_q c_q <= C0 * exp ((eps - 1 / 2) * ln (INR X))) ->
  grh_polyhedron_eps_conjecture d q phi_q c_q eps.
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hspec.
  exists (C0 + 1). split; [lra |].
  exact (hilbert_polya_shrinks_grh_polyhedron d q phi_q c_q eps C0 Heps HC0 Hspec).
Qed.

(** Single-point GRH reduction via the [N04_GrayLine] 1-bit MSB mirror:
    collapses the entire GRH polyhedron conjecture for all [0 <= eps] down
    to the single atomic predicate [grh_gray_spectral_pinpoint]. *)
Theorem grh_polyhedron_eps_of_gray_pinpoint :
  forall d q phi_q c_q eps,
  0 <= eps ->
  grh_gray_spectral_pinpoint d q phi_q c_q ->
  grh_polyhedron_eps_conjecture d q phi_q c_q eps.
Proof.
  intros d q phi_q c_q eps Heps Hpin.
  exact (grh_polyhedron_of_gray_spectral_pinpoint d q phi_q c_q eps Heps Hpin).
Qed.

(** Poincare S^3 Ricci-flow pinpoint reduction: putting Poincare S^3 +
    discrete Ricci-flow contraction directly on the GRH pinpoint discharges
    [grh_polyhedron_eps_conjecture] for EVERY [0 <= eps], strictly subsuming
    [grh_gray_spectral_pinpoint] as the [R0 = 0] fixed point. *)
Theorem grh_polyhedron_eps_of_poincare_pinpoint :
  forall d q phi_q c_q eps,
  0 <= eps ->
  grh_poincare_gray_pinpoint d q phi_q c_q ->
  grh_polyhedron_eps_conjecture d q phi_q c_q eps.
Proof.
  intros d q phi_q c_q eps Heps Hpin.
  exact (grh_polyhedron_of_poincare_gray_pinpoint d q phi_q c_q eps Heps Hpin).
Qed.

(** Direct wiring of [P87ae_EulerRamanujanKuttaka] into [P108_Riemann]:
    for every [1 < sg], constructs [Z = zeta(sg, 0) <> 0] and packages:
      1. convergence of [exp (log_euler_partial (primes_up_to P) sg) -> fst Z],
      2. non-railing Ramanujan [exp] CF Euler-Wallis transfer chain on the
         global log-Euler sum with exact [P87t] error bound for all [P >= 2],
      3. prime-line Kuttaka 2x2 determinant & Euler polynomial (with each
         [kuttaka_mat] equal to the [a = 1] specialization of [ew_step_mat]). *)
Theorem riemann_euler_ramanujan_kuttaka_bridge : forall sg,
  1 < sg ->
  exists Z : C,
    c_lim (zeta_partial (sg, 0)) Z /\
    ~ c_is_zero Z /\
    Un_cv (fun P => exp (log_euler_partial (primes_up_to P) sg)) (fst Z) /\
    (forall P k, (2 <= P)%nat ->
      let L := log_euler_partial (primes_up_to P) sg in
      0 < L /\
      Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L) ram_exp_b k) /\
      rm22 (ew_chain (ram_exp_a L) ram_exp_b k) <> 0 /\
      Rabs (rm12 (ew_chain (ram_exp_a L) ram_exp_b (S k)) /
            rm22 (ew_chain (ram_exp_a L) ram_exp_b (S k)) -
            rm12 (ew_chain (ram_exp_a L) ram_exp_b k) /
            rm22 (ew_chain (ram_exp_a L) ram_exp_b k)) <=
        Rprod_from1 (ram_exp_a L) (S k) /
          (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k))) /\
    (forall P z,
      mat2_det (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) =
        ((- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)))%Z /\
      mat2_euler_poly (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) z =
        (1 - mat2_trace (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) * z +
         (- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)) * z * z)%Z).
Proof.
  intros sg Hsg.
  destruct (riemann_euler_product_re_gt_1 (sg, 0) ltac:(cbn [fst]; exact Hsg))
    as [Z [HZ [Hnz _]]].
  destruct (euler_product_ramanujan_kuttaka_bridge sg Z Hsg HZ) as [Hcv [Hcf Hkut]].
  exists Z. split; [exact HZ | split; [exact Hnz | split; [exact Hcv | split; [exact Hcf | exact Hkut]]]].
Qed.

(** Critical-strip continuation of the Ramanujan-CF & Kuttaka Euler bridge on
    [P108_Riemann]: for EVERY complex [s = (sg, t)] in [0 < sg < 1], constructs
    [E = eta(s)] and [Z = zeta(s)] via [P108a.zeta_in_strip_exists] and equips
    them with the mirrored prime-2 Ramanujan Cayley envelope, non-railing
    [ew_chain] CFs, complex finite Euler product envelope, Kuttaka 2x2 transfer
    product, and critical-line ([sg = 1/2]) self-duality. *)
Theorem riemann_strip_euler_ramanujan_kuttaka : forall sg t,
  in_critical_strip (sg, t) ->
  let sg' := u_not_sign sg in
  let u2 := het_diff_u (euler_phase 2 sg') in
  let L2 := ln ((1 + u2) / (1 - u2)) in
  exists E Z : C,
    c_lim (eta_partial (sg, t)) E /\
    c_mul (eta_factor (sg, t)) Z = E /\
    (c_is_zero Z <-> eta_zero (sg, t)) /\
    c_abs Z <= c_abs E * exp (- euler_phase 2 sg') * ((1 + u2) / (1 - u2)) /\
    0 < L2 /\
    (forall k,
      Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L2) ram_exp_b k) /\
      rm22 (ew_chain (ram_exp_a L2) ram_exp_b k) <> 0) /\
    (forall P k, (2 <= P)%nat ->
      let L := log_euler_partial (primes_up_to P) sg in
      0 < c_abs (euler_partial (primes_up_to P) (sg, t)) /\
      c_abs (euler_partial (primes_up_to P) (sg, t)) <= exp L /\
      0 < L /\
      Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L) ram_exp_b k) /\
      rm22 (ew_chain (ram_exp_a L) ram_exp_b k) <> 0) /\
    (sg = u_sign_mirror -> sg' = sg).
Proof.
  intros sg t Hs sg' u2 L2.
  destruct (zeta_in_strip_exists (sg, t) Hs) as [E [Z [HE [Hmul Hziff]]]].
  destruct (critical_strip_zeta_ramanujan_kuttaka_bridge sg t E Z Hs Hmul)
    as [Hbd [HL2 [Hcf2 [Hfin [_ Hself]]]]].
  exists E, Z.
  split; [exact HE | split; [exact Hmul | split; [exact Hziff |
  split; [exact Hbd | split; [exact HL2 | split; [exact Hcf2 | split; [| exact Hself]]]]]]].
  intros P k HP L.
  destruct (Hfin P k HP) as [H1 [H2 [H3 [H4 [H5 _]]]]].
  repeat split; assumption.
Qed.

(** Downstream wiring of [P03f_ClosedSurfaceConsolidation] onto [P108_Riemann]:
    pairs the unified critical-strip partial bounds with the closed [S^2]
    cylinder/prime-spiral closure and the closed `[0, +inf]`/`H_bar`
    seesaw-Siegel-Petersson collision bridge. *)
Theorem riemann_closed_surface_consolidated :
  (* 1. Compact S^2 / S^1 x S^2 cylinder closure *)
  (forall v : cyl_sphere_val,
     let '(X, Y, Z) := cs_to_S2 v in X * X + Y * Y + Z * Z = 1) /\
  (* 2. Base-free prime-position spiral on S^2 *)
  (pp_to_S2 1%nat = (1, 0, 0) /\
   (forall p, (2 <= p)%nat ->
      let '(_, _, Z) := pp_to_S2 p in 0 < Z /\ Z < 1)) /\
  (* 3. Closed critical strip [0, 1] envelope & boundary mirror product *)
  (forall lnB sg t k,
     lnB <> 0 -> in_unit_closed sg ->
     let p := dcyl_point lnB sg t k in
     let q := dcyl_point lnB (u_not_sign sg) t k in
     let mp := sqrt (fst p * fst p + snd p * snd p) in
     let mq := sqrt (fst q * fst q + snd q * snd q) in
     / INR (S k) <= mp /\ mp <= 1 /\ mp * mq = / INR (S k)) /\
  (* 4. Closed Kuttaka cusp reduction on H_bar *)
  (forall p q, q <> 0%Z -> uhp_mod_orbit (uhp_cusp p q) uhp_inf).
Proof.
  destruct s2_unified_cylinder_closure as [Hs2 [_ [_ [Hpp _]]]].
  destruct closed_strip_and_circle_mirror_trichotomy as [_ [Hstrip _]].
  destruct seesaw_siegel_petersson_closed_time_bridge as [_ [_ [_ [Hcusp _]]]].
  split; [exact Hs2 | split; [exact Hpp | split; [exact Hstrip | exact Hcusp]]].
Qed.

(** ========================================================================= *)
(** 9. LOAD-BEARING TWO-SIDED UNWEIGHTED CHEBYSHEV GRH FORCE POLYHEDRON       *)
(**    (Real Euler totient phi(q), two-sided Rabs, non-zero Gaussian seesaw,  *)
(**     and two-sided Rabs force-polyhedron equivalence)                     *)
(** ========================================================================= *)

Definition euler_totient (q : nat) : nat :=
  length (filter (fun a => Nat.eqb (Nat.gcd a q) 1) (seq 1 q)).

Lemma euler_totient_pos : forall q : nat,
  (1 <= q)%nat -> (1 <= euler_totient q)%nat.
Proof.
  intros q Hq. unfold euler_totient.
  assert (Hin : In 1%nat (filter (fun a => Nat.eqb (Nat.gcd a q) 1) (seq 1 q))).
  { apply filter_In. split.
    - apply in_seq; lia.
    - destruct q; reflexivity. }
  destruct (filter (fun a => Nat.eqb (Nat.gcd a q) 1) (seq 1 q)) as [| h tl];
    [inversion Hin | simpl; lia].
Qed.

(** Unweighted Chebyshev progression sum:
      [psi_prog(d, q, X) = sum_{1 <= n <= X, n == 1 (mod q)} Lambda(n) * (1 - chi_d(n))] *)
Definition chebyshev_prog_sum (d : Z) (q X : nat) : R :=
  Rsum_l (map (prime_prog_coeff d q) (seq 1 X)).

(** Unweighted Chebyshev remainder with real Euler totient [euler_totient q]:
      [R_psi(d, q, X) = psi_prog(d, q, X) - X / phi(q)] *)
Definition chebyshev_prog_remainder (d : Z) (q X : nat) : R :=
  chebyshev_prog_sum d q X - INR X / INR (euler_totient q).

Lemma chebyshev_prog_sum_bounds : forall d q X,
  (1 <= X)%nat ->
  0 <= chebyshev_prog_sum d q X /\
  chebyshev_prog_sum d q X <= 2 * INR X * ln (INR X).
Proof.
  intros d q X HX. unfold chebyshev_prog_sum.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  assert (HlnX : 0 <= ln (INR X)).
  { rewrite <- ln_1.
    assert (H1 : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
    destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (Haux : forall l,
    (forall n, In n l -> (1 <= n <= X)%nat) ->
    0 <= Rsum_l (map (prime_prog_coeff d q) l) /\
    Rsum_l (map (prime_prog_coeff d q) l) <= INR (length l) * (2 * ln (INR X))).
  { intros l. induction l as [| a rest IH]; intros Hin; [cbn [map Rsum_l length INR]; lra |].
    cbn [map Rsum_l length].
    assert (Ha : (1 <= a <= X)%nat) by (apply Hin; left; reflexivity).
    assert (HaR : 0 < INR a) by (apply lt_0_INR; lia).
    assert (Hln_a : ln (INR a) <= ln (INR X)).
    { assert (Hle : INR a <= INR X) by (apply le_INR; lia).
      destruct Hle as [Hl | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    pose proof (prime_prog_coeff_nonneg d q a) as Hc0.
    pose proof (prime_prog_coeff_le_2_vm d q a) as Hc2.
    pose proof (von_mangoldt_le_ln a (proj1 Ha)) as Hvm.
    destruct (IH (fun n Hn => Hin n (or_intror Hn))) as [Hr0 Hr1].
    rewrite S_INR. split; lra. }
  destruct (Haux (seq 1 X) (fun n Hn => ltac:(apply in_seq in Hn; lia))) as [H0 H1].
  rewrite length_seq in H1. split; [exact H0 | lra].
Qed.

(** Honest unconditional trivial bound on the unweighted Chebyshev remainder:
      [|psi_prog(d, q, X) - X / phi(q)| <= (2 * ln X + 1) * X]. *)
Theorem chebyshev_prog_remainder_trivial_bound : forall d q X,
  (1 <= q)%nat -> (1 <= X)%nat ->
  Rabs (chebyshev_prog_remainder d q X) <= (2 * ln (INR X) + 1) * INR X.
Proof.
  intros d q X Hq HX. unfold chebyshev_prog_remainder.
  destruct (chebyshev_prog_sum_bounds d q X HX) as [Hsum0 Hsum_hi].
  pose proof (euler_totient_pos q Hq) as Hphi1.
  assert (HphiR : 1 <= INR (euler_totient q))
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hphi1).
  assert (HXR : 0 <= INR X) by apply pos_INR.
  assert (Hmain0 : 0 <= INR X / INR (euler_totient q)).
  { unfold Rdiv; apply Rmult_le_pos; [exact HXR | left; apply Rinv_0_lt_compat; lra]. }
  assert (Hmain_le : INR X / INR (euler_totient q) <= INR X).
  { apply (Rmult_le_reg_r (INR (euler_totient q))); [lra |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra. nra. }
  assert (HlnX : 0 <= ln (INR X)).
  { rewrite <- ln_1.
    assert (H1 : 1 <= INR X) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
    destruct H1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  unfold Rabs; destruct (Rcase_abs (chebyshev_prog_sum d q X - INR X / INR (euler_totient q)));
    nra.
Qed.

(** Honest unweighted Chebyshev two-sided GRH conjecture at scale [X^(1/2 + eps)]
    for modulus [q >= 2] and character [chi_d] non-principal on [1 mod q]:
      [|psi_prog(d, q, X) - X / phi(q)| <= C0 * X^(1/2 + eps)]. *)
Definition chebyshev_grh_eps_conjecture (d : Z) (q : nat) (eps : R) : Prop :=
  (2 <= q)%nat ->
  (exists n : nat, (n mod q = 1)%nat /\ qleg d (Z.of_nat n) = (- 1)%Z) ->
  exists C0, 0 <= C0 /\
  forall X, (1 <= X)%nat ->
    exists h_main V_norm err_lo err_hi,
      in_polyhedron
        (grh_force_polyhedron_2sided
           (C0 * exp ((1 / 2 + eps) * ln (INR X)) + 1)
           1 1 (chebyshev_prog_remainder d q X))
        [h_main; V_norm; err_lo; err_hi].

Theorem chebyshev_grh_eps_iff : forall d q eps,
  (2 <= q)%nat ->
  (exists n : nat, (n mod q = 1)%nat /\ qleg d (Z.of_nat n) = (- 1)%Z) ->
  (chebyshev_grh_eps_conjecture d q eps <->
   exists C0, 0 <= C0 /\
   forall X, (1 <= X)%nat ->
     Rabs (chebyshev_prog_remainder d q X) <=
     C0 * exp ((1 / 2 + eps) * ln (INR X))).
Proof.
  intros d q eps Hq Hnonprin. split.
  - intro Hconj. destruct (Hconj Hq Hnonprin) as [C0 [HC0 Hpoly]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    pose proof (proj1 (grh_force_polyhedron_2sided_feasible_iff
                         (C0 * exp ((1 / 2 + eps) * ln (INR X)) + 1)
                         1 1 (chebyshev_prog_remainder d q X) ltac:(lra))
                      (Hpoly X HX)) as Hle.
    lra.
  - intros [C0 [HC0 Hbd]] _ _. exists C0; split; [exact HC0 |].
    intros X HX.
    apply (proj2 (grh_force_polyhedron_2sided_feasible_iff
                    (C0 * exp ((1 / 2 + eps) * ln (INR X)) + 1)
                    1 1 (chebyshev_prog_remainder d q X) ltac:(lra))).
    pose proof (Hbd X HX); lra.
Qed.

