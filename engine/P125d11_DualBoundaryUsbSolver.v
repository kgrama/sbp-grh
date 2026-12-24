(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d11_DualBoundaryUsbSolver.v — Feeding Both Honest ([beta = 1]) and
 *   Dishonest Forced ([beta < 1]) Boundaries Into [P120_UniversalSolverWitness].
 *
 *  Scope (explicit, audit-clean, mathematically honest):
 *    1. Unconditional solver inputs ([both_boundaries_supply_unconditional_usb_witnesses]):
 *       builds concrete [P120.UniversalSolverBase] carriers for both boundaries
 *       from [P125d10_PrimeStackErh]:
 *         - [honest_boundary_usb]: unconditionally admits a
 *           [DomainAffineWitness] for every [eps > 0] (from [P125d8] at [beta = 1]);
 *         - [forced_boundary_usb]: unconditionally admits a
 *           [DomainAffineWitness] for every [beta] and [eps > 0] when driven by
 *           the dishonest forcing [F_cheat := pp_prime_rem_cyl].
 *    2. Unconditional XOR separation ([dual_boundary_usb_xor_separation]):
 *       for all [beta < 1], [0 < C0 <= C1], and [X >= 2], the forced envelope
 *       is strictly smaller than the honest envelope, so the forward carrier
 *       [dual_boundary_fwd_usb] admits a [DomainAffineWitness] while its mirror
 *       [dual_boundary_mir_usb] is refuted and enters [RegUnstable].
 *    3. Dual-boundary solver dispatch, closure & anti-cheat converse:
 *       - [dual_boundary_usb_extracts_forcing_envelope]: extracts explicit
 *         remainder and forcing bounds via [P120.usb_affine_witness_le];
 *       - [dual_boundary_usb_solver_erh_iff_forcing_affine]: proves that given
 *         both boundary [DomainAffineWitness] inputs, [forcing_cancel_usb]
 *         having a [DomainAffineWitness] is strictly [<->] equivalent to
 *         [ForcedBetaBoundary] / [pp_wedge_hyp], discharges the full ERH/RH
 *         stack when affine, and proves the anti-cheat converse at [beta = 1/2]:
 *         [~ riemann_hypothesis] refutes [DomainAffineWitness] on
 *         [forcing_cancel_usb] for EVERY forcing [F] passing [forced_boundary_usb].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00J_PolarMirrorCylinder P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02c_PrimeStack
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P85f1_ComplexSeriesCore P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108n_HilbertPolyaCircleClosure
                        P116f_NDNavierStokesKuttakaCF
                        P116i_NsPhaseTransitionCriticality
                        P120_UniversalSolverWitness
                        P125a_ThreeRegimeStabilityLaw
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d10_PrimeStackErh.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNIVERSAL SOLVER CARRIERS FOR BOTH BOUNDARIES                          *)
(** ========================================================================= *)

Definition prime_cyl_embed (X : nat) : cyl_val :=
  cyl_finite (ln (INR X)) 0.

Definition honest_boundary_usb
    (q_n : nat) (phi_q c_q eps C1 : R) : UniversalSolverBase :=
  mk_std_usb nat
    prime_cyl_embed
    (fun X => Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q))
    (fun X => pos_guard (C1 * exp (eps * ln (INR X))))
    (pos_guard_nondeg nat
       (fun X => Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q))
       (fun X => C1 * exp (eps * ln (INR X)))).

Definition forced_boundary_usb
    (q_n : nat) (phi_q c_q beta eps C0 : R) (F : nat -> R) : UniversalSolverBase :=
  mk_std_usb nat
    prime_cyl_embed
    (fun X => Rabs (pp_forced_rem_cyl 1%Z q_n X phi_q c_q F))
    (fun X => pos_guard (C0 * exp ((beta - 1 + eps) * ln (INR X))))
    (pos_guard_nondeg nat
       (fun X => Rabs (pp_forced_rem_cyl 1%Z q_n X phi_q c_q F))
       (fun X => C0 * exp ((beta - 1 + eps) * ln (INR X)))).

Definition dual_boundary_fwd_usb (beta eps C0 C1 : R) : UniversalSolverBase :=
  mk_std_usb nat
    prime_cyl_embed
    (fun X => C0 * exp ((beta - 1 + eps) * ln (INR X)))
    (fun X => pos_guard (C1 * exp (eps * ln (INR X))))
    (pos_guard_nondeg nat
       (fun X => C0 * exp ((beta - 1 + eps) * ln (INR X)))
       (fun X => C1 * exp (eps * ln (INR X)))).

Definition dual_boundary_mir_usb (beta eps C0 C1 : R) : UniversalSolverBase :=
  mk_std_usb nat
    prime_cyl_embed
    (fun X => C1 * exp (eps * ln (INR X)))
    (fun X => pos_guard (C0 * exp ((beta - 1 + eps) * ln (INR X))))
    (pos_guard_nondeg nat
       (fun X => C1 * exp (eps * ln (INR X)))
       (fun X => C0 * exp ((beta - 1 + eps) * ln (INR X)))).

Definition forcing_cancel_usb (beta eps CF : R) (F : nat -> R) : UniversalSolverBase :=
  mk_std_usb nat
    prime_cyl_embed
    (fun X => Rabs (F X))
    (fun X => pos_guard (CF * exp ((beta - 1 + eps) * ln (INR X))))
    (pos_guard_nondeg nat
       (fun X => Rabs (F X))
       (fun X => CF * exp ((beta - 1 + eps) * ln (INR X)))).

Theorem both_boundaries_supply_unconditional_usb_witnesses :
  forall (q_n : nat) (phi_q c_q beta eps C0 : R),
    0 < phi_q ->
    0 < eps ->
    0 < C0 ->
    (exists C1 : R, 0 < C1 /\
       DomainAffineWitness (honest_boundary_usb q_n phi_q c_q eps C1)
                           (fun X => (1 <= X)%nat)) /\
    DomainAffineWitness
      (forced_boundary_usb q_n phi_q c_q beta eps C0
         (fun X => pp_prime_rem_cyl 1%Z q_n X phi_q c_q))
      (fun X => (1 <= X)%nat).
Proof.
  intros q_n phi_q c_q beta eps C0 Hphi Heps HC0.
  split.
  - pose proof (pp_wedge_hyp_unconditional_at_beta_1 q_n phi_q c_q Hphi) as Hw1.
    pose proof (proj1 (pp_wedge_implies_pp_sum_beta_cancel q_n phi_q c_q 1 Hw1)) as Hc1.
    destruct (Hc1 eps Heps) as [C0_h [HC0_h Hbd]].
    exists (C0_h + 1); split; [lra |].
    apply daw_of_le; intros X HX.
    cbn [usb_P usb_Q_den honest_boundary_usb mk_std_usb].
    set (L := ln (INR X)).
    assert (Hpos_d : 0 < (C0_h + 1) * exp (eps * L))
      by (apply Rmult_lt_0_compat; [lra | apply exp_pos]).
    rewrite (pos_guard_eq _ Hpos_d).
    pose proof (Hbd X HX) as Hx; fold L in Hx.
    replace (1 - 1 + eps) with eps in Hx by ring.
    pose proof (exp_pos (eps * L)).
    repeat split; try (apply Rabs_pos); try lra; nra.
  - apply daw_of_le; intros X _.
    cbn [usb_P usb_Q_den forced_boundary_usb mk_std_usb].
    set (L := ln (INR X)).
    assert (Hpos_d : 0 < C0 * exp ((beta - 1 + eps) * L))
      by (apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
    rewrite (pos_guard_eq _ Hpos_d).
    rewrite (proj1 (dishonest_external_forcing_hits_any_beta q_n phi_q c_q beta) X),
            Rabs_R0.
    lra.
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL XOR SEPARATION BETWEEN THE TWO BOUNDARY ENVELOPES        *)
(** ========================================================================= *)

Theorem dual_boundary_usb_xor_separation :
  forall (beta eps C0 C1 : R),
    beta < 1 ->
    0 < C0 ->
    C0 <= C1 ->
    let U_fwd := dual_boundary_fwd_usb beta eps C0 C1 in
    let U_mir := dual_boundary_mir_usb beta eps C0 C1 in
    DomainAffineWitness U_fwd (fun X => (2 <= X)%nat) /\
    ~ DomainAffineWitness U_mir (fun X => (2 <= X)%nat) /\
    (forall X : nat, (2 <= X)%nat ->
       C0 * exp ((beta - 1 + eps) * ln (INR X)) <
         C1 * exp (eps * ln (INR X)) /\
       usb_stability_regime U_mir X = RegUnstable).
Proof.
  intros beta eps C0 C1 Hbeta HC0 HC01 U_fwd U_mir.
  assert (Hstrict : forall X : nat, (2 <= X)%nat ->
    C0 * exp ((beta - 1 + eps) * ln (INR X)) <
    C1 * exp (eps * ln (INR X))).
  { intros X HX.
    set (L := ln (INR X)).
    assert (HL_pos : 0 < L).
    { unfold L; rewrite <- ln_1.
      apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; exact (lt_INR 1 X ltac:(lia))]. }
    assert (Hexp_lt : exp ((beta - 1) * L) < 1).
    { rewrite <- exp_0 at 2; apply exp_increasing.
      clear - Hbeta HL_pos; nra. }
    assert (Hsplit : exp ((beta - 1 + eps) * L) = exp ((beta - 1) * L) * exp (eps * L))
      by (rewrite <- exp_plus; f_equal; ring).
    rewrite Hsplit.
    pose proof (exp_pos (eps * L)) as Hep.
    pose proof (exp_pos ((beta - 1) * L)) as Hbp.
    apply Rlt_le_trans with (C0 * exp (eps * L)).
    - replace (C0 * (exp ((beta - 1) * L) * exp (eps * L)))
        with (exp ((beta - 1) * L) * (C0 * exp (eps * L))) by ring.
      replace (C0 * exp (eps * L)) with (1 * (C0 * exp (eps * L))) at 2 by ring.
      apply Rmult_lt_compat_r; [apply Rmult_lt_0_compat; lra | exact Hexp_lt].
    - apply Rmult_le_compat_r; [lra | exact HC01]. }
  assert (Hpos_f : forall X : nat, 0 < C0 * exp ((beta - 1 + eps) * ln (INR X)))
    by (intro X; apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
  assert (Hpos_h : forall X : nat, 0 < C1 * exp (eps * ln (INR X)))
    by (intro X; apply Rmult_lt_0_compat; [lra | apply exp_pos]).
  assert (Hfwd : DomainAffineWitness U_fwd (fun X => (2 <= X)%nat)).
  { apply daw_of_le; intros X HX.
    cbn [usb_P usb_Q_den U_fwd dual_boundary_fwd_usb mk_std_usb].
    rewrite (pos_guard_eq _ (Hpos_h X)).
    pose proof (Hstrict X HX); pose proof (Hpos_f X); pose proof (Hpos_h X); lra. }
  assert (Hreg_m : forall X : nat, (2 <= X)%nat -> usb_stability_regime U_mir X = RegUnstable).
  { intros X HX.
    unfold usb_stability_regime; cbn [usb_P usb_Q_den U_mir dual_boundary_mir_usb mk_std_usb].
    rewrite (pos_guard_eq _ (Hpos_f X)).
    rewrite (Rabs_pos_eq _ ltac:(left; exact (Hpos_h X))).
    pose proof (Hstrict X HX); pose proof (Hpos_f X).
    destruct (Rle_lt_dec (C1 * exp (eps * ln (INR X)))
                         ((2 / 3) * (C0 * exp ((beta - 1 + eps) * ln (INR X)))));
      [lra |].
    destruct (Rle_lt_dec (C1 * exp (eps * ln (INR X)))
                         (C0 * exp ((beta - 1 + eps) * ln (INR X))));
      [lra | reflexivity]. }
  assert (Hnmir : ~ DomainAffineWitness U_mir (fun X => (2 <= X)%nat)).
  { intro Wm.
    pose proof (daw_affine U_mir (fun X => (2 <= X)%nat) Wm 2%nat (Nat.le_refl 2)) as Haff.
    cbn [usb_P usb_Q_den U_mir dual_boundary_mir_usb mk_std_usb] in Haff.
    rewrite (pos_guard_eq _ (Hpos_f 2%nat)) in Haff.
    unfold kuttaka_rebase_is_affine in Haff.
    rewrite (Rabs_pos_eq _ ltac:(left; exact (Hpos_h 2%nat))),
            (Rabs_pos_eq _ ltac:(left; exact (Hpos_f 2%nat))) in Haff.
    pose proof (Hstrict 2%nat (Nat.le_refl 2)).
    destruct (Rle_lt_dec (C1 * exp (eps * ln (INR 2%nat)))
                         (C0 * exp ((beta - 1 + eps) * ln (INR 2%nat))));
      [lra | discriminate]. }
  split; [exact Hfwd | split; [exact Hnmir |]].
  intros X HX; exact (conj (Hstrict X HX) (Hreg_m X HX)).
Qed.

(** ========================================================================= *)
(** 3. DUAL-BOUNDARY SOLVER DISPATCH, EXACT CLOSURE & ANTI-CHEAT CONVERSE     *)
(** ========================================================================= *)

Theorem dual_boundary_usb_extracts_forcing_envelope :
  forall (q_n : nat) (phi_q c_q beta eps C0 C1 : R) (F : nat -> R),
    0 < C0 ->
    0 < C1 ->
    DomainAffineWitness (honest_boundary_usb q_n phi_q c_q eps C1)
                        (fun X => (1 <= X)%nat) ->
    DomainAffineWitness (forced_boundary_usb q_n phi_q c_q beta eps C0 F)
                        (fun X => (1 <= X)%nat) ->
    forall X : nat, (1 <= X)%nat ->
      Rabs (pp_prime_rem_cyl 1%Z q_n X phi_q c_q) <=
        C1 * exp (eps * ln (INR X)) /\
      Rabs (pp_forced_rem_cyl 1%Z q_n X phi_q c_q F) <=
        C0 * exp ((beta - 1 + eps) * ln (INR X)) /\
      Rabs (F X) <=
        C1 * exp (eps * ln (INR X)) +
        C0 * exp ((beta - 1 + eps) * ln (INR X)).
Proof.
  intros q_n phi_q c_q beta eps C0 C1 F HC0 HC1 Wh Wf X HX.
  destruct (usb_affine_witness_le _ _ Wh X HX) as [_ [H1 _]].
  destruct (usb_affine_witness_le _ _ Wf X HX) as [_ [H2 _]].
  cbn [usb_P usb_Q_den honest_boundary_usb forced_boundary_usb mk_std_usb] in H1, H2.
  assert (Hp1 : 0 < C1 * exp (eps * ln (INR X)))
    by (apply Rmult_lt_0_compat; [exact HC1 | apply exp_pos]).
  assert (Hp2 : 0 < C0 * exp ((beta - 1 + eps) * ln (INR X)))
    by (apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
  rewrite (pos_guard_eq _ Hp1) in H1.
  rewrite (pos_guard_eq _ Hp2) in H2.
  split; [exact H1 | split; [exact H2 |]].
  unfold pp_forced_rem_cyl in H2.
  set (rem := pp_prime_rem_cyl 1%Z q_n X phi_q c_q) in *.
  replace (F X) with (rem + - (rem - F X)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp; lra.
Qed.

Theorem dual_boundary_usb_solver_erh_iff_forcing_affine :
  forall (q : Z) (phi : Z -> R) (c_q beta : R) (F : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* Both boundary solver inputs *)
    (forall eps : R, 0 < eps ->
       exists C1 : R, 0 < C1 /\
         DomainAffineWitness (honest_boundary_usb q_n phi_q c_q eps C1)
                             (fun X => (1 <= X)%nat)) ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 < C0 /\
         DomainAffineWitness (forced_boundary_usb q_n phi_q c_q beta eps C0 F)
                             (fun X => (1 <= X)%nat)) ->
    let ForcingAffine :=
      forall eps : R, 0 < eps ->
        exists CF : R, 0 < CF /\
          DomainAffineWitness (forcing_cancel_usb beta eps CF F)
                              (fun X => (1 <= X)%nat) in
    (* 1. Exact solver equivalence *)
    (ForcingAffine <-> ForcedBetaBoundary q phi c_q beta) /\
    (ForcingAffine <-> pp_wedge_hyp q_n phi_q c_q beta) /\
    (* 2. Forward ERH / RH discharge when forcing_cancel_usb is affine *)
    (ForcingAffine -> PrimeStackErhConsequences q phi beta) /\
    (* 3. Anti-cheat converse: ~ RH breaks forcing_cancel_usb for ANY forcing F *)
    (beta = 1 / 2 -> ~ riemann_hypothesis -> ~ ForcingAffine).
Proof.
  intros q phi c_q beta F Hq Hprim Hbeta q_n phi_q Hhon Hfor ForcingAffine.
  assert (Hfw : pp_forced_wedge_hyp q_n phi_q c_q beta F).
  { apply (proj2 (siegel_petersson_wedge_iff_decay
                    (fun X => pp_forced_rem_cyl 1%Z q_n X phi_q c_q F) beta)).
    intros eps Heps.
    destruct (Hfor eps Heps) as [C0 [HC0 Wf]].
    exists C0; split; [lra |].
    intros X HX.
    destruct (usb_affine_witness_le _ _ Wf X HX) as [_ [H2 _]].
    cbn [usb_P usb_Q_den forced_boundary_usb mk_std_usb] in H2.
    set (L := ln (INR X)) in *.
    assert (Hp2 : 0 < C0 * exp ((beta - 1 + eps) * L))
      by (apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
    rewrite (pos_guard_eq _ Hp2) in H2; exact H2. }
  assert (HFA_iff_F : ForcingAffine <->
    (forall eps : R, 0 < eps ->
       exists CF : R, 0 <= CF /\
         forall X : nat, (1 <= X)%nat ->
           Rabs (F X) <= CF * exp ((beta - 1 + eps) * ln (INR X)))).
  { split.
    - intros HFA eps Heps.
      destruct (HFA eps Heps) as [CF [HCF Wc]].
      exists CF; split; [lra |].
      intros X HX.
      destruct (usb_affine_witness_le _ _ Wc X HX) as [_ [Hc _]].
      cbn [usb_P usb_Q_den forcing_cancel_usb mk_std_usb] in Hc.
      assert (Hp : 0 < CF * exp ((beta - 1 + eps) * ln (INR X)))
        by (apply Rmult_lt_0_compat; [exact HCF | apply exp_pos]).
      rewrite (pos_guard_eq _ Hp) in Hc; exact Hc.
    - intros HF eps Heps.
      destruct (HF eps Heps) as [CF [HCF Hbd]].
      exists (CF + 1); split; [lra |].
      apply daw_of_le; intros X HX.
      cbn [usb_P usb_Q_den forcing_cancel_usb mk_std_usb].
      set (L := ln (INR X)).
      assert (Hp : 0 < (CF + 1) * exp ((beta - 1 + eps) * L))
        by (apply Rmult_lt_0_compat; [lra | apply exp_pos]).
      rewrite (pos_guard_eq _ Hp).
      pose proof (Hbd X HX) as Hx; fold L in Hx.
      pose proof (exp_pos ((beta - 1 + eps) * L)).
      repeat split; try (apply Rabs_pos); try lra; nra. }
  pose proof (forcing_conservation_law q_n phi_q c_q beta F Hfw) as Hcons.
  pose proof (proj1 (proj2 (proj2 (honest_vs_forced_boundary_contrast
                                     q phi c_q beta Hq Hprim Hbeta)))) as Hfbb_w.
  assert (HFA_w : ForcingAffine <-> pp_wedge_hyp q_n phi_q c_q beta) by tauto.
  assert (HFA_fbb : ForcingAffine <-> ForcedBetaBoundary q phi c_q beta) by tauto.
  assert (Hfwd : ForcingAffine -> PrimeStackErhConsequences q phi beta).
  { intro HFA.
    exact (proj2 (proj2 (forced_beta_boundary_discharges_erh q phi c_q beta (proj1 HFA_fbb HFA)))). }
  split; [exact HFA_fbb | split; [exact HFA_w | split; [exact Hfwd |]]].
  intro Hb_half; subst beta.
  exact (prime_stack_erh_anti_cheat q phi ForcingAffine Hfwd).
Qed.
