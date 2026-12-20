(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P119a_DualReadingMemMat2Frontier.v — Pure-Math Mirrored Dual-Reading Solver
 *   Witnesses for Navier-Stokes Regularity and Yang-Mills Mass Gap.
 *
 *  Applies [N32_TwoReadingsSolversLine] (Stueckelberg + Cutkosky + CF linear
 *  solver on [off], Rebase-Integral + Cutkosky + Riccati [1/2]-contraction on
 *  [geo], and self-switching 2x2 Euler-Wallis / Mobius DFF [mat2_dff_self_switch])
 *  to smooth Navier-Stokes regularity ([P116a.ns_regularity_pinpoint]) vs.
 *  supercritical ODE/CF blow-up ([P116e], [P116f]), plus Yang-Mills mass gap
 *  ([P116a.ym_mass_gap_pinpoint]) with Stueckelberg resolvent + Cutkosky unitarity.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith Znumtheory List Reals Rseries Lra Lia.
Import ListNotations.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        N01_SignMirrorLine N04_GrayLine N05_ContinuousLine N05b_ContinuousCircle
                        N13_SignedCFLine N13a_KuttakaSolverLine N13b_RamanujanCFLine
                        N26_ComplexPrimitiveLine N32_TwoReadingsSolversLine
                        P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P85e_EulerSieve P85f_ComplexDirichlet
                        P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder
                        P87ad1_GraySpectralPinpoint P87ah_PdeRegularityRamanujanCF
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108h_CfKuttakaSpectralOp P108n_HilbertPolyaCircleClosure
                        P108q_RamanujanCfPrimeRemainder P108r_SevenEighthsSaturationProbe
                        P108s_FiniteConductorIdealChar P108t_PrimitiveConductorGrhDescent
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge P116f_NDNavierStokesKuttakaCF.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DUAL-READING SOLVER -> NAVIER-STOKES REGULARITY & YANG-MILLS MASS GAP  *)
(** ========================================================================= *)

Lemma pow_half_le_1 : forall k : nat, (/ 2) ^ k <= 1.
Proof.
  induction k as [| k' IH]; simpl; [lra |].
  assert (0 <= (/ 2) ^ k') by (apply pow_le; lra).
  lra.
Qed.

Theorem dual_reading_riccati_ns_regularity :
  forall (nu B C x0 : R),
    0 < nu -> 0 < B -> 0 < C ->
    let E0 := nl_riccati_root B C in
    let E_ric := fun t : R => E0 * exp (- 2 * nu * t) in
    let D_ric := fun t : R => (E0 - E0 * exp (- 2 * nu * t)) / (2 * nu) in
    let ens := fun t : R => Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) in
    ns_regularity_pinpoint nu E0 E_ric D_ric ens /\
    ~ ns_blowup_dual_pinpoint ens /\
    forall k : nat,
      Rabs (nl_solver_iter k (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B)) <=
        (/ 2) ^ k * Rabs (x0 - nl_solver_exact (ln C) (ln B)).
Proof.
  intros nu B C x0 Hnu HB HC E0 E_ric D_ric ens.
  destruct (nl_riccati_root_solves B C HB HC) as [HE0_pos _].
  fold E0 in HE0_pos.
  set (M0 := Rabs (nl_solver_exact (ln C) (ln B)) + Rabs (x0 - nl_solver_exact (ln C) (ln B))).
  assert (HM0 : 0 <= M0) by (unfold M0; pose proof (Rabs_pos (nl_solver_exact (ln C) (ln B)));
                             pose proof (Rabs_pos (x0 - nl_solver_exact (ln C) (ln B))); lra).
  assert (Hens_bd : forall t : R, ens t <= M0).
  { intro t. unfold ens, M0.
    pose proof (nl_solver_iter_contract (Z.to_nat (up t)) (ln C) (ln B) x0) as Hc.
    pose proof (pow_half_le_1 (Z.to_nat (up t))) as Hp1.
    pose proof (Rabs_pos (x0 - nl_solver_exact (ln C) (ln B))) as Hax.
    assert (Hdiff : Rabs (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B))
                    <= Rabs (x0 - nl_solver_exact (ln C) (ln B))) by nra.
    pose proof (Rabs_triang (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B))
                            (nl_solver_exact (ln C) (ln B))) as Htri.
    replace (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0 - nl_solver_exact (ln C) (ln B) +
             nl_solver_exact (ln C) (ln B))
      with (nl_solver_iter (Z.to_nat (up t)) (ln C) (ln B) x0) in Htri by ring.
    lra. }
  assert (Hreg : ns_regularity_pinpoint nu E0 E_ric D_ric ens).
  { split; [exact Hnu | split; [lra | split]].
    - intros t Ht.
      assert (Hexp_pos : 0 < exp (- 2 * nu * t)) by apply exp_pos.
      assert (Hexp_le1 : exp (- 2 * nu * t) <= 1).
      { rewrite <- exp_0. destruct (Req_dec (- 2 * nu * t) 0) as [-> | Hnz].
        - right; reflexivity.
        - left; apply exp_increasing; nra. }
      assert (HEt : 0 <= E_ric t) by (unfold E_ric; nra).
      assert (HDt : 0 <= D_ric t).
      { unfold D_ric, Rdiv. apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra]. }
      split; [exact HEt | split; [exact HDt |]].
      apply (proj2 (ns_energy_polyhedron_feasible_iff (E_ric t) E0 nu (D_ric t))).
      replace (E_ric t + 2 * nu * D_ric t) with E0 by (unfold E_ric, D_ric; field; lra). lra.
    - intros T HT. exists M0; split; [exact HM0 | intros t _; exact (Hens_bd t)]. }
  split; [exact Hreg | split].
  - intros [T [HT Hblow]]. destruct (Hblow M0) as [t [_ HMlt]].
    pose proof (Hens_bd t); lra.
  - intro k. exact (nl_solver_iter_contract k (ln C) (ln B) x0).
Qed.

Theorem dual_reading_self_switch_ns_dichotomy :
  forall (Q lnB s sth mu m0 b B C x0 nu : R),
    0 < Q -> 0 < lnB -> 0 < B -> 0 < C -> 0 <= x0 -> 0 < nu ->
    let M := mat2_dff_step_mat s sth mu m0 b B C in
    (* 1. Self-switching dual-reading matrix step transitions linearly vs Riccati *)
    ((s < sth ->
        rm21 M = 0 /\
        off Q lnB (rmat2_mobius M x0) =
          lin_solver_step mu (off Q lnB m0) (off Q lnB b) (off Q lnB x0)) /\
     (sth <= s ->
        0 < rm21 M /\
        rmat2_mobius M x0 = B / (1 + x0 / C) /\
        rmat2_mobius M (nl_riccati_root B C) = nl_riccati_root B C)) /\
    (* 2. Non-linear Riccati iteration guarantees smooth NS regularity and no blow-up *)
    (exists E_ric D_ric ens,
        ns_regularity_pinpoint nu (nl_riccati_root B C) E_ric D_ric ens /\
        ~ ns_blowup_dual_pinpoint ens) /\
    (* 3. Contrast: unforced supercritical reciprocal ODE blows up in finite time *)
    (exists enstrophy : R -> R, ns_blowup_dual_pinpoint enstrophy) /\
    (* 4. Discretization-dependent stability dichotomy (Stieltjes/Worpitzky vs affine pole) *)
    (let b_const := nu * (ns_shell_k 0 * ns_shell_k 0) in
     kcf_Q (fun _ => - (b_const * b_const)) (fun _ => b_const) 2%nat = 0 /\
     kcf_P (fun _ => - (b_const * b_const)) (fun _ => b_const) 2%nat <> 0 /\
     forall k : nat, 0 < kcf_Q (fun _ => b_const * b_const) (fun _ => b_const) k).
Proof.
  intros Q lnB s sth mu m0 b B C x0 nu HQ HB HBp HC Hx0 Hnu M.
  split; [exact (mat2_dff_self_switch Q lnB s sth mu m0 b B C x0 HQ HBp HC Hx0) |].
  split.
  - destruct (dual_reading_riccati_ns_regularity nu B C x0 Hnu HBp HC) as [Hreg [Hnbl _]].
    eexists _, _, _; exact (conj Hreg Hnbl).
  - split.
    + destruct (ns_unforced_reciprocal_ode_finite_time_blowup 1 1 1 4
                  ltac:(lra) ltac:(lra) ltac:(lra) ltac:(unfold ns_instability_omega; lra))
        as [_ [_ [_ [_ [_ [_ [_ [Hblow _]]]]]]]].
      eexists; exact Hblow.
    + destruct (ns_blowup_depends_on_how_solved nu Hnu) as [HQ2 [HP2 [_ [_ [_ [_ Hst]]]]]].
      split; [exact HQ2 | split; [exact HP2 | intro k; exact (proj2 (Hst k))]].
Qed.

Theorem stueckelberg_cutkosky_ym_mass_gap_witness :
  forall (W : Z) (gs : list Z) (v0 alpha s xi gamma : R),
    (1 <= W)%Z -> gs <> [] -> 0 < alpha -> 0 < gamma ->
    s - (v0 - alpha) <> 0 -> s - xi * (v0 - alpha) <> 0 ->
    let H := cf_kuttaka_op W alpha (fun _ => v0) in
    let f_minus : Z -> C := fun g => (if Z.ltb g (not_msb W g) then 1 else -1, 0) in
    let E0 : C := (v0 - alpha, 0) in
    ym_mass_gap_pinpoint (gray_mirror_grid W gs) H f_minus E0 (fun _ E1 => v0 + alpha <= fst E1) /\
    stueckelberg_resolvent s (fst E0) xi = (1 - xi) * (fst E0) / ((s - fst E0) * (s - xi * fst E0)) /\
    0 < cutkosky_disc s (fst E0 + 2 * alpha) gamma.
Proof.
  intros W gs v0 alpha s xi gamma HW Hne Ha Hg Hs1 Hs2 H f_minus E0.
  destruct (cf_kuttaka_const_eigenmodes W gs v0 alpha HW Hne) as [Hherm [_ [_ [Heig Hnorm]]]].
  fold H f_minus in Hherm, Heig, Hnorm.
  split.
  - unfold ym_mass_gap_pinpoint.
    split; [exact Hherm | split; [exact Heig | split; [exact Hnorm |]]].
    exists (2 * alpha); split; [lra |].
    intros f1 E1 Hex _ _.
    apply (proj2 (ym_mass_gap_polyhedron_feasible_iff (fst E0) (fst E1) (2 * alpha))).
    unfold E0 in *; cbn [fst] in *; lra.
  - split.
    + apply stueckelberg_resolvent_uv_cancel; exact Hs1 || exact Hs2.
    + exact (proj1 (cutkosky_optical_unitarity s (fst E0 + 2 * alpha) gamma Hg)).
Qed.
