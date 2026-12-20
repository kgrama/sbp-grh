(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* ============================================================================
 * P108q3_CfHeterodyneWitnesses.v — Master CF Bridge & Heterodyne /
 *   Von Mangoldt Continued Fraction Witnesses for prime_remainder
 *
 * ZERO admits. ZERO custom axioms (only Stdlib.Logic.Classical).
 * ZERO Parameters. ZERO vm_compute.
 *
 * Factored out of [P108q_RamanujanCfPrimeRemainder]; re-exports
 * [P108q2_CfGrhRhResolution] and proves:
 *   Section 4: Master theorem [ramanujan_cf_prime_remainder_grh_rh_master].
 *   Section 5: Heterodyne & Von Mangoldt CF witnesses for [prime_remainder]
 *     (all signs).
 * ============================================================================ *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import
  N01_SignMirrorLine N05_ContinuousLine N13a_KuttakaSolverLine
  N13b_RamanujanCFLine N13c_RamanujanExpPadeLine N13e_DTupleKuttakaLine
  N15_VonMangoldtLine N26_ComplexPrimitiveLine N28b_AtanhCFLimit N29_CurveLine
  P00R_CylinderEquivalence P03e_HalfSpacePolyhedron P03g_RigidCollisionStructure
  P85d_HeterodyneDifference P85f_ComplexDirichlet P85f1_ComplexSeriesCore
  P85n_PrimeRemainderAbel P87ac_VonMangoldtHetCF P87ad1_GraySpectralPinpoint
  P87ae2_StripWeilCollarCF P87am3_DirichletPolylogBounds
  P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
  P87k_DirichletCylinderL P87o_QuadraticDirichletCylinder P87t_RamanujanCFError
  P108a1_EtaStripRealMirror P108a_RiemannStripEta P108d1_GrhPolyhedronBounds
  P108d2_GrhChebyshevThreeCF P108e_GrhLayerContracts P108g_ErhComparisonBridge
  P108h_CfKuttakaSpectralOp P108j_OpenAiAnalyticPort P108n_HilbertPolyaCircleClosure
  P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier.
From SBP Require Export P108q2_CfGrhRhResolution.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 4: Master Ramanujan-CF / Prime-Remainder / GRH / RH Bridge
 * ============================================================================ *)

Theorem ramanujan_cf_prime_remainder_grh_rh_master :
  (* 1. Unconditional Ramanujan exp/coth/ln CF Un_cv & step-error convergence *)
  ((forall s : R, 0 < s ->
      Un_cv (ram_exp_C s) (s * ((exp s + 1) / (exp s - 1))) /\
      Un_cv (fun k => Rabs (ram_exp_C s (S k) - ram_exp_C s k)) 0 /\
      Un_cv (ram_exp_mobius s) (exp s) /\
      Un_cv (fun k => Rabs (ram_exp_mobius s (S k) - ram_exp_mobius s k)) 0) /\
   (forall u : R, Rabs u <= 1 ->
      exists L : R, 0 <= L /\
        Un_cv (fun k => gcf_p (ram_ln_a u) ram_ln_b k / gcf_q (ram_ln_a u) ram_ln_b k) L /\
        Un_cv (cf_step_err (ram_ln_a u) ram_ln_b) 0)) /\
  (* 2. Exact K=0 CF witness realizing Rabs (prime_rem_q q c_q X) *)
  (forall (q : Z) (c_q : R) (X : nat),
     (1 <= X)%nat ->
     exists W : CfPrimeStepWitness q c_q X,
       cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W) =
       Rabs (prime_rem_q q c_q X)) /\
  (* 3. CF-step-error upper frontier IFF ErhPrimeGainUpperFrontier + GRH/RH/HP *)
  (forall (q : Z) (phi : Z -> R) (c_q : R) (W_op : Z) (gs : list Z) (alpha : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> (1 <= W_op)%Z -> gs <> [] ->
     (ErhPrimeGainUpperFrontier q c_q <->
       ((~ critical_line_eta) ->
         exists B : R, forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness q c_q X,
             exp ((1 / 2) * ln (INR X)) *
             (cf_scale q c_q X W *
              cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <= B)) /\
     ((~ critical_line_eta ->
        exists B : R, forall X : nat, (1 <= X)%nat ->
          exists W : CfPrimeStepWitness q c_q X,
            exp ((1 / 2) * ln (INR X)) *
            (cf_scale q c_q X W *
             cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <= B) ->
      ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
      inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
        nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
      critical_line_eta /\
      riemann_hypothesis)).
Proof.
  split; [exact ramanujan_cfs_step_errors_converge_to_zero |].
  split.
  - intros q c_q X HX.
    destruct (prime_rem_to_exact_cf_step_witness q c_q X HX)
      as [W [Ha [Hb [HK [_ [Herr _]]]]]].
    exists W; rewrite Ha, Hb, HK; exact Herr.
  - intros q phi c_q W_op gs alpha Hq Hprim HW Hgs.
    split; [exact (cf_step_error_bounded_iff_prime_erh_gain_frontier q c_q) |].
    intro Hcf.
    assert (Hfront : ErhPrimeGainUpperFrontier q c_q)
      by exact (proj2 (cf_step_error_bounded_iff_prime_erh_gain_frontier q c_q) Hcf).
    destruct (erh_prime_gain_frontier_closes_oai_full_comparison_rh_and_hp
                q phi c_q W_op gs alpha Hq Hprim HW Hgs Hfront)
      as [Hcmp [Hoai [Hcl [Hrh _]]]].
    exact (conj Hcmp (conj Hoai (conj Hcl Hrh))).
Qed.

(* ============================================================================
 * Section 5: Heterodyne & Von Mangoldt CF Witnesses for prime_remainder
 * ============================================================================ *)

Theorem prime_remainder_heterodyne_ram_exp_cf_cv :
  forall (d : Z) (q X : nat) (phi_q c_q : R),
    let x := prime_prog_sum d q X in
    let y := ln (INR X) / phi_q + c_q in
    0 < y ->
    y < x ->
    let psi := ln x - ln y in
    0 < psi /\
    Un_cv (fun k : nat => y * (ram_exp_mobius psi k - 1))
          (prime_remainder d q X phi_q c_q) /\
    (forall k : nat,
       ram_exp_C psi k - psi <> 0 ->
       ram_exp_C psi (S k) - psi <> 0 ->
       Rabs (y * (ram_exp_mobius psi (S k) - 1) -
             y * (ram_exp_mobius psi k - 1)) =
       y * ((2 * psi * Rabs (ram_exp_C psi (S k) - ram_exp_C psi k)) /
            (Rabs (ram_exp_C psi (S k) - psi) * Rabs (ram_exp_C psi k - psi)))).
Proof.
  intros d q X phi_q c_q x y Hy Hxy psi.
  destruct (prime_remainder_heterodyne_phase_exact d q X phi_q c_q Hy Hxy)
    as [Hpsi _].
  fold x y psi in Hpsi.
  assert (Hx : 0 < x) by lra.
  assert (Hrem_eq : y * (exp psi - 1) = prime_remainder d q X phi_q c_q).
  { unfold psi, prime_remainder; fold x.
    replace (ln x - ln y) with (ln x + - ln y) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
    replace (y * (x * / y - 1)) with (x - y) by (field; lra).
    unfold y; ring. }
  split; [exact Hpsi | split].
  - rewrite <- Hrem_eq.
    apply (CV_mult (fun _ : nat => y) (fun k => ram_exp_mobius psi k - 1)
                   y (exp psi - 1) (Un_cv_const y)).
    apply (CV_minus (ram_exp_mobius psi) (fun _ : nat => 1) (exp psi) 1
                    (ram_exp_mobius_cv_exp psi) (Un_cv_const 1)).
  - intros k Hk HSk.
    replace (y * (ram_exp_mobius psi (S k) - 1) - y * (ram_exp_mobius psi k - 1))
      with (y * (ram_exp_mobius psi (S k) - ram_exp_mobius psi k)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq y ltac:(lra)).
    rewrite (ram_exp_mobius_step_identity psi k Hk HSk).
    rewrite (Rabs_pos_eq psi ltac:(lra)).
    reflexivity.
Qed.

Lemma un_cv_abs :
  forall (u : nat -> R) (L : R),
    Un_cv u L -> Un_cv (fun k => Rabs (u k)) (Rabs L).
Proof.
  intros u L Hu eps Heps.
  destruct (Hu eps Heps) as [N HN].
  exists N; intros k Hk.
  pose proof (HN k Hk) as Hd.
  unfold R_dist in *.
  assert (Htri : Rabs (Rabs (u k) - Rabs L) <= Rabs (u k - L)).
  { apply Rabs_le; split.
    - assert (H1 : Rabs L <= Rabs (u k - L) + Rabs (u k)).
      { replace L with (- (u k - L) + u k) at 1 by ring.
        eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
      lra.
    - assert (H2 : Rabs (u k) <= Rabs (u k - L) + Rabs L).
      { replace (u k) with ((u k - L) + L) at 1 by ring.
        apply Rabs_triang. }
      lra. }
  lra.
Qed.

Theorem prime_remainder_heterodyne_ram_exp_cf_cv_two_sided :
  forall (d : Z) (q X : nat) (phi_q c_q : R),
    let x := prime_prog_sum d q X in
    let y := ln (INR X) / phi_q + c_q in
    0 < x ->
    0 < y ->
    let psi := ln x - ln y in
    let psi_abs := Rabs psi in
    0 <= psi_abs /\
    y * (exp psi - 1) = prime_remainder d q X phi_q c_q /\
    Rmin x y * (exp psi_abs - 1) = Rabs (prime_remainder d q X phi_q c_q) /\
    Un_cv (fun k : nat => y * (ram_exp_mobius psi k - 1))
          (prime_remainder d q X phi_q c_q) /\
    Un_cv (fun k : nat => Rabs (y * (ram_exp_mobius psi k - 1)))
          (Rabs (prime_remainder d q X phi_q c_q)) /\
    Un_cv (fun k : nat => Rmin x y * (ram_exp_mobius psi_abs k - 1))
          (Rabs (prime_remainder d q X phi_q c_q)) /\
    (forall k : nat,
       ram_exp_C psi k - psi <> 0 ->
       ram_exp_C psi (S k) - psi <> 0 ->
       Rabs (y * (ram_exp_mobius psi (S k) - 1) -
             y * (ram_exp_mobius psi k - 1)) =
       y * ((2 * psi_abs * Rabs (ram_exp_C psi (S k) - ram_exp_C psi k)) /
            (Rabs (ram_exp_C psi (S k) - psi) * Rabs (ram_exp_C psi k - psi)))) /\
    (x <> y ->
       0 < psi_abs /\
       0 < het_sum_u psi_abs /\ het_sum_u psi_abs < 1 / 3 /\
       0 < het_diff_u psi_abs /\ het_diff_u psi_abs < 1 /\
       forall k : nat,
         Rabs (ram_exp_C psi_abs (S k) - ram_exp_C psi_abs k) <=
         pow (psi_abs * psi_abs) (S k) /
         (pow 4 (2 * k + 1) * INR (fact k) * INR (fact (S k)))).
Proof.
  intros d q X phi_q c_q x y Hx Hy psi psi_abs.
  assert (Hrem_signed : y * (exp psi - 1) = prime_remainder d q X phi_q c_q).
  { unfold psi, prime_remainder; fold x.
    replace (ln x - ln y) with (ln x + - ln y) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
    replace (y * (x * / y - 1)) with (x - y) by (field; lra).
    unfold y; ring. }
  assert (Hrem_abs : Rmin x y * (exp psi_abs - 1) = Rabs (prime_remainder d q X phi_q c_q)).
  { unfold prime_remainder; fold x.
    replace (x - ln (INR X) / phi_q - c_q) with (x - y) by (unfold y; ring).
    destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
    - assert (Hpsi_neg : psi < 0) by (unfold psi; pose proof (ln_increasing x y Hx Hlt); lra).
      unfold psi_abs; rewrite (Rabs_left psi Hpsi_neg), (Rmin_left x y ltac:(lra)), (Rabs_left (x - y) ltac:(lra)).
      unfold psi; replace (- (ln x - ln y)) with (ln y + - ln x) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
      field; lra.
    - unfold psi_abs, psi; rewrite Heq.
      replace (ln y - ln y) with 0 by ring.
      rewrite Rabs_R0, exp_0.
      replace (y - y) with 0 by ring; rewrite Rabs_R0; ring.
    - assert (Hpsi_pos : 0 < psi) by (unfold psi; pose proof (ln_increasing y x Hy Hgt); lra).
      unfold psi_abs; rewrite (Rabs_pos_eq psi ltac:(lra)), (Rmin_right x y ltac:(lra)), (Rabs_pos_eq (x - y) ltac:(lra)).
      unfold psi; replace (ln x - ln y) with (ln x + - ln y) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln, exp_ln by assumption.
      field; lra. }
  assert (Hcv_signed :
    Un_cv (fun k : nat => y * (ram_exp_mobius psi k - 1))
          (prime_remainder d q X phi_q c_q)).
  { rewrite <- Hrem_signed.
    apply (CV_mult (fun _ : nat => y) (fun k => ram_exp_mobius psi k - 1)
                   y (exp psi - 1) (Un_cv_const y)).
    apply (CV_minus (ram_exp_mobius psi) (fun _ : nat => 1) (exp psi) 1
                    (ram_exp_mobius_cv_exp psi) (Un_cv_const 1)). }
  assert (Hcv_abs :
    Un_cv (fun k : nat => Rabs (y * (ram_exp_mobius psi k - 1)))
          (Rabs (prime_remainder d q X phi_q c_q)))
    by exact (un_cv_abs _ _ Hcv_signed).
  assert (Hcv_min :
    Un_cv (fun k : nat => Rmin x y * (ram_exp_mobius psi_abs k - 1))
          (Rabs (prime_remainder d q X phi_q c_q))).
  { rewrite <- Hrem_abs.
    apply (CV_mult (fun _ : nat => Rmin x y) (fun k => ram_exp_mobius psi_abs k - 1)
                   (Rmin x y) (exp psi_abs - 1) (Un_cv_const (Rmin x y))).
    apply (CV_minus (ram_exp_mobius psi_abs) (fun _ : nat => 1) (exp psi_abs) 1
                    (ram_exp_mobius_cv_exp psi_abs) (Un_cv_const 1)). }
  split; [unfold psi_abs; apply Rabs_pos |].
  split; [exact Hrem_signed |].
  split; [exact Hrem_abs |].
  split; [exact Hcv_signed |].
  split; [exact Hcv_abs |].
  split; [exact Hcv_min |].
  split.
  - intros k Hk HSk.
    replace (y * (ram_exp_mobius psi (S k) - 1) - y * (ram_exp_mobius psi k - 1))
      with (y * (ram_exp_mobius psi (S k) - ram_exp_mobius psi k)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq y ltac:(lra)).
    rewrite (ram_exp_mobius_step_identity psi k Hk HSk).
    reflexivity.
  - intro Hne.
    assert (Hpsi_nz : psi <> 0).
    { intro Hz. apply Hne.
      assert (Hexp_eq : exp (ln x) = exp (ln y)).
      { unfold psi in Hz. replace (ln x) with (ln y) by lra. reflexivity. }
      rewrite !exp_ln in Hexp_eq by assumption; exact Hexp_eq. }
    assert (Hpos_abs : 0 < psi_abs) by (unfold psi_abs; apply Rabs_pos_lt; exact Hpsi_nz).
    destruct (het_cayley_in_unit_open psi_abs Hpos_abs) as [Hs0 [Hs1 [Hd0 Hd1]]].
    split; [exact Hpos_abs | split; [exact Hs0 | split; [exact Hs1 | split; [exact Hd0 | split; [exact Hd1 |]]]]].
    intro k; exact (ram_exp_cf_step_factorial_bound psi_abs k Hpos_abs).
Qed.

Theorem het_sum_and_diff_cf_step_witness :
  forall (q : Z) (c_q : R) (X : nat) (psi : R) (K : nat) (S_sum S_diff : R),
    0 < psi ->
    0 <= S_sum ->
    0 <= S_diff ->
    Rabs (prime_rem_q q c_q X) <= S_sum * cf_step_err (ram_ln_a (het_sum_u psi)) ram_ln_b K ->
    Rabs (prime_rem_q q c_q X) <= S_diff * cf_step_err (ram_ln_a (het_diff_u psi)) ram_ln_b K ->
    exists (W_sum W_diff : CfPrimeStepWitness q c_q X),
      cf_a q c_q X W_sum = ram_ln_a (het_sum_u psi) /\
      cf_a q c_q X W_diff = ram_ln_a (het_diff_u psi) /\
      (exists L1 : R, 0 <= L1 /\
         Un_cv (fun k => gcf_p (ram_ln_a (het_sum_u psi)) ram_ln_b k /
                         gcf_q (ram_ln_a (het_sum_u psi)) ram_ln_b k) L1) /\
      (exists L2 : R, 0 <= L2 /\
         Un_cv (fun k => gcf_p (ram_ln_a (het_diff_u psi)) ram_ln_b k /
                         gcf_q (ram_ln_a (het_diff_u psi)) ram_ln_b k) L2).
Proof.
  intros q c_q X psi K S_sum S_diff Hpsi Hss Hsd Hls Hld.
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hs0 [Hs1 [Hd0 Hd1]]].
  assert (Habs_s : Rabs (het_sum_u psi) <= 1) by (rewrite Rabs_pos_eq; lra).
  assert (Habs_d : Rabs (het_diff_u psi) <= 1) by (rewrite Rabs_pos_eq; lra).
  exists (ram_ln_cf_step_links_prime_rem q c_q X (het_sum_u psi) K S_sum Habs_s Hss Hls),
         (ram_ln_cf_step_links_prime_rem q c_q X (het_diff_u psi) K S_diff Habs_d Hsd Hld).
  split; [reflexivity | split; [reflexivity |]].
  split; [exact (ramanujan_ln_cf_converges (het_sum_u psi) Habs_s) |].
  exact (ramanujan_ln_cf_converges (het_diff_u psi) Habs_d).
Qed.

Theorem vm_prime_power_cf_step_witness :
  forall (q : Z) (c_q : R) (X p : nat) (K : nat) (S_p : R),
    (2 <= p)%nat ->
    0 <= S_p ->
    Rabs (prime_rem_q q c_q X) <= S_p * cf_step_err (ram_ln_a (vm_cf_u p)) ram_ln_b K ->
    exists W_p : CfPrimeStepWitness q c_q X,
      cf_a q c_q X W_p = ram_ln_a (vm_cf_u p) /\
      (exists L_p : R, 0 <= L_p /\
         Un_cv (fun k => gcf_p (ram_ln_a (vm_cf_u p)) ram_ln_b k /
                         gcf_q (ram_ln_a (vm_cf_u p)) ram_ln_b k) L_p).
Proof.
  intros q c_q X p K S_p Hp HSp Hlink.
  destruct (vm_cf_u_range p Hp) as [Hu0 Hu1].
  assert (Habs_u : Rabs (vm_cf_u p) <= 1) by (rewrite Rabs_pos_eq; lra).
  exists (ram_ln_cf_step_links_prime_rem q c_q X (vm_cf_u p) K S_p Habs_u HSp Hlink).
  split; [reflexivity | exact (ramanujan_ln_cf_converges (vm_cf_u p) Habs_u)].
Qed.
