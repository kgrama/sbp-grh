(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d6_HetAbsorptionUniversalSolver.v — Universal 4-Piece SBP Solver for
 *   the Single Remaining Heterodyne Absorption Inequality.
 *
 *  Wraps the single remaining criterion [two_unequal_het_absorbs_beta] from
 *  [P125d4c_HeterodyneAbsorptionBridge] directly into a
 *  [P120_UniversalSolverWitness.UniversalSolverBase] ([het_absorption_usb]):
 *    1. Unconditional carrier [het_absorption_usb] with global projective
 *       bound [|kuttaka_rebase_val| <= 1] ([het_absorption_usb_projective_bounded]).
 *    2. Exact [<->] equivalence [het_absorption_usb_daw_iff] between
 *       [DomainAffineWitness (het_absorption_usb ...)] (for all [eps > 0])
 *       and [two_unequal_het_absorbs_beta].
 *    3. Universal-solver closures [usb_het_absorption_closes_quasi_erh] and
 *       [usb_het_absorption_closes_full_erh_and_hp] (6-way ERH + 4-way
 *       Hilbert-Polya circle).
 *    4. Exact converse [not_rh_forces_het_absorption_usb_unstable]: [~ RH]
 *       forces [het_absorption_usb] into [RegUnstable]
 *       ([kuttaka_rebase_is_affine = false]) infinitely often and refutes
 *       both [DomainAffineWitness] and [two_unequal_het_absorbs_beta].
 *
 *  Scope note: [het_absorption_usb], its projective bounds, its exact [<->]
 *  equivalence with [two_unequal_het_absorbs_beta], and the [~ RH] converse
 *  are proved unconditionally. Quasi-ERH, full ERH, and the Hilbert-Polya
 *  circle remain conditional on [DomainAffineWitness (het_absorption_usb ...)];
 *  this module does NOT prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Classical.
From SBP Require Import N05_ContinuousLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P85d_HeterodyneDifference P85s_HeterodyneSum
                        P85n1_PrimeAbelCancel P85f1_ComplexSeriesCore
                        P87ad1_GraySpectralPinpoint
                        P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
                        P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108q1_RamanujanCfStepCore
                        P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P116d_MillenniumStructuralClosure P116f_NDNavierStokesKuttakaCF
                        P120_UniversalSolverWitness P125a_ThreeRegimeStabilityLaw
                        P125d1_MovingBaseCore P125d4b_PrimeCylinderConstraints
                        P125d4c_HeterodyneAbsorptionBridge
                        P125d5_MovingBaseUniversalWitness.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. het_absorption_usb CARRIER & UNCONDITIONAL PROJECTIVE BOUND            *)
(** ========================================================================= *)

Lemma sum_terms_nonneg : forall (psi : R) (n : nat),
  0 <= sum_terms psi n.
Proof.
  intros psi n. induction n as [| k IH]; [cbn [sum_terms]; lra |].
  cbn [sum_terms]; unfold corr_sum.
  assert (Hterm : 0 < ln (1 + exp (- (INR (Nat.pow 2 k) * psi)))).
  { rewrite <- ln_1.
    apply ln_increasing; [lra |].
    pose proof (exp_pos (- (INR (Nat.pow 2 k) * psi))); lra. }
  lra.
Qed.

Lemma het_abs_den_pos :
  forall (q : Z) (c_q C_a : R) (n_sched : nat -> nat) (X : nat),
    0 < sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a + 1.
Proof.
  intros q c_q C_a n_sched X.
  pose proof (sum_terms_nonneg (het_prime_phase q c_q X) (n_sched X)).
  pose proof (Rmax_l 0 C_a).
  lra.
Qed.

Definition het_absorption_usb
    (q : Z) (c_q beta eps C_a : R) (n_sched : nat -> nat) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun X => cyl_finite (sum_terms (het_prime_phase q c_q X) (n_sched X))
                         (het_prime_phase q c_q X))
    (fun X => Rmax 0 ((1 - beta - eps) * ln (INR X)))
    (fun X => sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a + 1)
    (fun X H =>
       match H with
       | conj _ H0 => Rgt_not_eq _ _ (het_abs_den_pos q c_q C_a n_sched X) H0
       end).

Theorem het_absorption_usb_projective_bounded :
  forall (q : Z) (c_q beta eps C_a : R) (n_sched : nat -> nat),
    let U := het_absorption_usb q c_q beta eps C_a n_sched in
    (forall X : nat, Rabs (kuttaka_rebase_val (usb_P U X) (usb_Q_den U X)) <= 1) /\
    (forall idx : R -> nat,
       ~ ns_blowup_dual_pinpoint
           (fun t => Rabs (kuttaka_rebase_val (usb_P U (idx t)) (usb_Q_den U (idx t))))).
Proof.
  intros q c_q beta eps C_a n_sched U.
  destruct (usb_projective_always_bounded U) as [H1 [_ H3]].
  exact (conj H1 H3).
Qed.

(** ========================================================================= *)
(** 2. EXACT <-> EQUIVALENCE WITH two_unequal_het_absorbs_beta                *)
(** ========================================================================= *)

Theorem het_absorption_usb_daw_iff :
  forall (q : Z) (c_q beta : R) (X_pos : nat) (n_sched : nat -> nat),
    (1 <= X_pos)%nat ->
    (forall X : nat, (X_pos <= X)%nat ->
       let x := prime_prog_sum 1%Z (Z.to_nat q) X in
       let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
       x = y \/ (0 < x /\ 0 < y /\ x <> y)) ->
    ((forall eps : R, 0 < eps ->
        exists C_a : R, 0 <= C_a /\
          DomainAffineWitness
            (het_absorption_usb q c_q beta eps C_a n_sched)
            (fun X => (X_pos <= X)%nat))
     <->
     two_unequal_het_absorbs_beta q c_q beta X_pos n_sched).
Proof.
  intros q c_q beta X_pos n_sched HXpos Hsplit.
  split.
  - intros Hall.
    split; [exact HXpos | split; [exact Hsplit |]].
    intros eps Heps.
    destruct (Hall eps Heps) as [C_a [HC_a W]].
    exists (C_a + 1); split; [lra |].
    intros X HX.
    pose proof (daw_affine _ _ W X HX) as Haff.
    cbn [usb_P usb_Q_den het_absorption_usb mk_std_usb] in Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    assert (HP_nn : 0 <= Rmax 0 ((1 - beta - eps) * ln (INR X))) by apply Rmax_l.
    pose proof (het_abs_den_pos q c_q C_a n_sched X) as HQ_pos.
    assert (HQ_nn : 0 <= sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a + 1) by lra.
    rewrite (Rabs_pos_eq _ HP_nn) in Haff.
    rewrite (Rabs_pos_eq _ HQ_nn) in Haff.
    destruct (Rle_lt_dec (Rmax 0 ((1 - beta - eps) * ln (INR X)))
                         (sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a + 1))
      as [Hle | Hgt]; [| discriminate].
    rewrite (Rmax_right 0 C_a HC_a) in Hle.
    pose proof (Rmax_r 0 ((1 - beta - eps) * ln (INR X))).
    lra.
  - intros [_ [_ Hst]] eps Heps.
    destruct (Hst eps Heps) as [C_a [HC_a Hbd]].
    exists C_a; split; [exact HC_a |].
    apply daw_of_le.
    intros X HX.
    cbn [usb_P usb_Q_den het_absorption_usb mk_std_usb].
    pose proof (het_abs_den_pos q c_q C_a n_sched X) as HQ_pos.
    pose proof (sum_terms_nonneg (het_prime_phase q c_q X) (n_sched X)) as Hst_nn.
    pose proof (Rmax_l 0 C_a) as Hm0.
    pose proof (Rmax_r 0 C_a) as HmC.
    pose proof (Hbd X HX) as Hb.
    repeat split.
    + apply Rmax_l.
    + exact HQ_pos.
    + apply Rmax_lub; lra.
Qed.

(** ========================================================================= *)
(** 3. UNIVERSAL SOLVER CLOSURES (QUASI-ERH, FULL ERH, HILBERT-POLYA)         *)
(** ========================================================================= *)

Theorem usb_het_absorption_closes_quasi_erh :
  forall (q : Z) (phi : Z -> R) (c_q beta : R) (X_pos : nat) (n_sched : nat -> nat),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (1 <= X_pos)%nat ->
    (forall X : nat, (X_pos <= X)%nat ->
       let x := prime_prog_sum 1%Z (Z.to_nat q) X in
       let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
       x = y \/ (0 < x /\ 0 < y /\ x <> y)) ->
    (forall eps : R, 0 < eps ->
       exists C_a : R, 0 <= C_a /\
         DomainAffineWitness
           (het_absorption_usb q c_q beta eps C_a n_sched)
           (fun X => (X_pos <= X)%nat)) ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros q phi c_q beta X_pos n_sched Hq Hprim Hbeta HXpos Hsplit Hall.
  apply (two_unequal_het_absorption_closes_quasi_erh q phi c_q beta X_pos n_sched
           Hq Hprim Hbeta).
  exact (proj1 (het_absorption_usb_daw_iff q c_q beta X_pos n_sched HXpos Hsplit) Hall).
Qed.

Theorem usb_het_absorption_closes_full_erh_and_hp :
  (forall q : Z, (1 < q)%Z ->
     exists (c_q : R) (X_pos : nat) (n_sched : nat -> nat),
       (1 <= X_pos)%nat /\
       (forall X : nat, (X_pos <= X)%nat ->
          let x := prime_prog_sum 1%Z (Z.to_nat q) X in
          let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
          x = y \/ (0 < x /\ 0 < y /\ x <> y)) /\
       (forall eps : R, 0 < eps ->
          exists C_a : R, 0 <= C_a /\
            DomainAffineWitness
              (het_absorption_usb q c_q (1 / 2) eps C_a n_sched)
              (fun X => (X_pos <= X)%nat))) ->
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
     forall s : C, abelian_dedekind_strip_zero (quad_char_list (p0 :: ps)) s -> fst s = 1 / 2) /\
  (forall (W_op : Z) (gs : list Z) (alpha : R),
     (1 <= W_op)%Z -> gs <> [] ->
     forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intro Hall.
  apply usb_two_unequal_het_absorption_closes_full_erh_and_hp.
  intros q Hq.
  destruct (Hall q Hq) as [c_q [X_pos [n_sched [HXpos [Hsplit Hw]]]]].
  exists c_q, X_pos, n_sched.
  exact (proj1 (het_absorption_usb_daw_iff q c_q (1 / 2) X_pos n_sched HXpos Hsplit) Hw).
Qed.

(** ========================================================================= *)
(** 4. CONVERSE: ~RH FORCES het_absorption_usb INTO RegUnstable               *)
(** ========================================================================= *)

Theorem not_rh_forces_het_absorption_usb_unstable :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    let eps_crit := (theta - 1 / 2) / 2 in
    0 < eps_crit /\
    forall (q : Z) (phi : Z -> R) (c_q C_a : R) (X_pos : nat) (n_sched : nat -> nat),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      0 <= C_a ->
      (1 <= X_pos)%nat ->
      (forall X : nat, (X_pos <= X)%nat ->
         let x := prime_prog_sum 1%Z (Z.to_nat q) X in
         let y := ln (INR X) / INR (phi_totient (Z.to_nat q)) + c_q in
         x = y \/ (0 < x /\ 0 < y /\ x <> y)) ->
      let U_het := het_absorption_usb q c_q (1 / 2) eps_crit C_a n_sched in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (X_pos <= X)%nat /\
         usb_stability_regime U_het X = RegUnstable /\
         kuttaka_rebase_is_affine (usb_P U_het X) (usb_Q_den U_het X) = false /\
         Rabs (kuttaka_rebase_val (usb_P U_het X) (usb_Q_den U_het X)) <= 1) /\
      ~ DomainAffineWitness U_het (fun X => (X_pos <= X)%nat) /\
      ~ two_unequal_het_absorbs_beta q c_q (1 / 2) X_pos n_sched.
Proof.
  intro Hnrh.
  destruct (not_rh_forces_universal_prime_oscillation Hnrh) as [theta [Hth Hosc]].
  exists theta; split; [exact Hth |].
  set (eps_crit := (theta - 1 / 2) / 2).
  assert (Heps_crit : 0 < eps_crit) by (unfold eps_crit; lra).
  split; [exact Heps_crit |].
  intros q phi c_q C_a X_pos n_sched Hq Hprim HC_a HXpos Hsplit U_het.
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  set (eps_a := eps_crit / 2).
  assert (Heps_a : 0 < eps_a) by (unfold eps_a; lra).
  set (C := 4 * ln 2 + Rabs c_q + 1).
  assert (HC_ge1 : 1 <= C) by (unfold C; pose proof (Rabs_pos c_q); lra).
  assert (Hconverse_for_Ca : forall C_a' : R, 0 <= C_a' ->
    let U' := het_absorption_usb q c_q (1 / 2) eps_crit C_a' n_sched in
    (forall X0 : nat, exists X : nat,
       (X0 <= X)%nat /\ (X_pos <= X)%nat /\
       usb_Q_den U' X < usb_P U' X) /\
    ~ DomainAffineWitness U' (fun X => (X_pos <= X)%nat)).
  { intros C_a' HC_a' U'.
    assert (Hinf : forall X0 : nat, exists X : nat,
      (X0 <= X)%nat /\ (X_pos <= X)%nat /\ usb_Q_den U' X < usb_P U' X).
    { intro X0.
      apply Classical_Prop.NNPP; intro Hneg.
      assert (Hle : forall X : nat, (X0 <= X)%nat -> (X_pos <= X)%nat ->
        usb_P U' X <= usb_Q_den U' X).
      { intros X HX0 HXp. apply Rnot_lt_le; intro Hlt.
        exact (Hneg (ex_intro _ X (conj HX0 (conj HXp Hlt)))). }
      assert (H2e_pos : 0 < 2 / eps_a) by (apply Rdiv_lt_0_compat; lra).
      set (C1 := (2 / eps_a + C) * exp (C_a' + 1)).
      assert (HC1_pos : 0 < C1)
        by (unfold C1; apply Rmult_lt_0_compat; [lra | apply exp_pos]).
      destruct (Hosc q phi c_q Hq Hprim C1 ltac:(lra) (Nat.max 1%nat (Nat.max X0 X_pos)))
        as [X [HX Hgt]].
      assert (HX1 : (1 <= X)%nat) by lia.
      assert (HX0 : (X0 <= X)%nat) by lia.
      assert (HXp : (X_pos <= X)%nat) by lia.
      pose proof (ln_INR_nonneg X HX1) as HlnX.
      pose proof (Hle X HX0 HXp) as Hpq.
      cbn [usb_P usb_Q_den U' het_absorption_usb mk_std_usb] in Hpq.
      rewrite (Rmax_right 0 C_a' HC_a') in Hpq.
      pose proof (Rmax_r 0 ((1 - 1 / 2 - eps_crit) * ln (INR X))) as Hr.
      assert (Hsum_ge : (1 / 2 - eps_crit) * ln (INR X) - (C_a' + 1) <=
                        sum_terms (het_prime_phase q c_q X) (n_sched X)) by lra.
      pose proof (prime_cylinder_het_sum_terms_envelope 1 q c_q X (n_sched X)
                    ltac:(lra) Hq HX1) as [Heq0 Henv].
      rewrite pp_inv_rho_eq_ln in Henv by lra.
      destruct (Hsplit X HXp) as [Hxy | [Hx_pos [Hy_pos Hneq]]].
      - change (C1 * exp ((theta - 1) * ln (INR X)) < Rabs (prime_rem_q q c_q X)) in Hgt.
        rewrite (Heq0 Hxy) in Hgt.
        pose proof (exp_pos ((theta - 1) * ln (INR X))); nra.
      - change (C1 * exp ((theta - 1) * ln (INR X)) < Rabs (prime_rem_q q c_q X)) in Hgt.
        pose proof (Henv Hx_pos Hy_pos Hneq) as Hbd.
        assert (Hlin_exp : 2 * ln (INR X) + C <= (2 / eps_a + C) * exp (eps_a * ln (INR X))).
        { pose proof (exp_ineq1_le (eps_a * ln (INR X))) as Hexp.
          apply Rle_trans with ((2 / eps_a + C) * (1 + eps_a * ln (INR X))); [| nra].
          replace ((2 / eps_a + C) * (1 + eps_a * ln (INR X)))
            with (2 * ln (INR X) + C + 2 / eps_a + C * eps_a * ln (INR X)) by (field; lra).
          assert (Hceu : 0 <= C * eps_a * ln (INR X))
            by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact HlnX]).
          lra. }
        assert (Hexp_sum : exp (- sum_terms (het_prime_phase q c_q X) (n_sched X)) <=
                           exp (C_a' + 1) * exp (- (1 / 2 - eps_crit) * ln (INR X))).
        { rewrite <- exp_plus.
          assert (Hle_e : - sum_terms (het_prime_phase q c_q X) (n_sched X) <=
                          (C_a' + 1) + - (1 / 2 - eps_crit) * ln (INR X)) by lra.
          destruct Hle_e as [Hlt | Heq];
            [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
        assert (Hupper : Rabs (prime_rem_q q c_q X) <= C1 * exp ((theta - 1) * ln (INR X))).
        { apply Rle_trans with ((2 * ln (INR X) + C) * exp (- sum_terms (het_prime_phase q c_q X) (n_sched X)));
            [eapply Rle_trans; [exact Hbd | apply Rmult_le_compat_r; [left; apply exp_pos | unfold C; lra]] |].
          apply Rle_trans with (((2 / eps_a + C) * exp (eps_a * ln (INR X))) *
                                (exp (C_a' + 1) * exp (- (1 / 2 - eps_crit) * ln (INR X)))).
          - apply Rmult_le_compat; try (apply Rmult_le_pos; [lra | left; apply exp_pos]).
            + lra.
            + left; apply exp_pos.
            + exact Hlin_exp.
            + exact Hexp_sum.
          - replace (((2 / eps_a + C) * exp (eps_a * ln (INR X))) *
                     (exp (C_a' + 1) * exp (- (1 / 2 - eps_crit) * ln (INR X))))
              with (C1 * (exp (eps_a * ln (INR X)) * exp (- (1 / 2 - eps_crit) * ln (INR X))))
              by (unfold C1; ring).
            rewrite <- exp_plus.
            apply Rmult_le_compat_l; [lra |].
            assert (Hex_le : eps_a * ln (INR X) + - (1 / 2 - eps_crit) * ln (INR X) <=
                             (theta - 1) * ln (INR X)) by (unfold eps_a, eps_crit; nra).
            destruct Hex_le as [Hlt | Heq];
              [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
        lra. }
    split; [exact Hinf |].
    intro W.
    destruct (Hinf X_pos) as [X [_ [HXp Hgt]]].
    pose proof (daw_affine _ _ W X HXp) as Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    cbn [usb_P usb_Q_den U' het_absorption_usb mk_std_usb] in Haff, Hgt.
    assert (HP_nn : 0 <= Rmax 0 ((1 - 1 / 2 - eps_crit) * ln (INR X))) by apply Rmax_l.
    pose proof (het_abs_den_pos q c_q C_a' n_sched X) as HQ_pos.
    assert (HQ_nn : 0 <= sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a' + 1) by lra.
    rewrite (Rabs_pos_eq _ HP_nn) in Haff.
    rewrite (Rabs_pos_eq _ HQ_nn) in Haff.
    destruct (Rle_lt_dec (Rmax 0 ((1 - 1 / 2 - eps_crit) * ln (INR X)))
                         (sum_terms (het_prime_phase q c_q X) (n_sched X) + Rmax 0 C_a' + 1))
      as [Hbad | _]; [lra | discriminate]. }
  destruct (Hconverse_for_Ca C_a HC_a) as [Hinf Hno_daw].
  split.
  - intro X0.
    destruct (Hinf X0) as [X [HX0 [HXp Hgt]]].
    change (usb_Q_den U_het X < usb_P U_het X) in Hgt.
    exists X; repeat split; try assumption.
    + assert (HP_nn : 0 <= usb_P U_het X)
        by (unfold U_het; cbn [usb_P het_absorption_usb mk_std_usb]; apply Rmax_l).
      assert (HQ_pos : 0 < usb_Q_den U_het X)
        by (unfold U_het; cbn [usb_Q_den het_absorption_usb mk_std_usb]; apply het_abs_den_pos).
      unfold usb_stability_regime.
      rewrite (Rabs_pos_eq (usb_P U_het X) HP_nn).
      destruct (Rle_lt_dec (usb_P U_het X) (2 / 3 * usb_Q_den U_het X)) as [Hbad | _]; [lra |].
      destruct (Rle_lt_dec (usb_P U_het X) (usb_Q_den U_het X)) as [Hbad | _]; [lra | reflexivity].
    + assert (HP_nn : 0 <= usb_P U_het X)
        by (unfold U_het; cbn [usb_P het_absorption_usb mk_std_usb]; apply Rmax_l).
      assert (HQ_pos : 0 < usb_Q_den U_het X)
        by (unfold U_het; cbn [usb_Q_den het_absorption_usb mk_std_usb]; apply het_abs_den_pos).
      unfold kuttaka_rebase_is_affine.
      rewrite (Rabs_pos_eq (usb_P U_het X) HP_nn).
      rewrite (Rabs_pos_eq (usb_Q_den U_het X) ltac:(lra)).
      destruct (Rle_lt_dec (usb_P U_het X) (usb_Q_den U_het X)) as [Hbad | _]; [lra | reflexivity].
    + exact (proj1 (usb_projective_always_bounded U_het) X).
  - split; [exact Hno_daw |].
    intro Habs.
    pose proof (proj2 (het_absorption_usb_daw_iff q c_q (1 / 2) X_pos n_sched HXpos Hsplit) Habs) as Hall.
    destruct (Hall eps_crit Heps_crit) as [C_a' [HC_a' W']].
    exact (proj2 (Hconverse_for_Ca C_a' HC_a') W').
Qed.
