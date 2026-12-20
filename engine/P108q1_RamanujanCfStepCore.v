(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* ============================================================================
 * P108q1_RamanujanCfStepCore.v — Generalized CF Step Error, Ramanujan CF
 *   Convergence & CfPrimeStepWitness Linkage Core
 *
 * ZERO admits. ZERO custom axioms (only Stdlib.Logic.Classical).
 * ZERO Parameters. ZERO vm_compute.
 *
 * Factored out of [P108q_RamanujanCfPrimeRemainder]:
 *   Section 1: Generalized CF step error [cf_step_err], exact Euler-Wallis
 *     determinant formula [gcf_step_err_exact], unconditional [Un_cv]
 *     convergence and factorial step-error decay for Ramanujan's [exp]/[coth]
 *     CF ([lat_C], [ram_exp_mobius]) and [ln] CF ([ram_ln_a]/[ram_ln_b]).
 *   Section 2: Direct link [CfPrimeStepWitness] between ANY generalized CF step
 *     error and [prime_remainder], exact K=0 realization, canonical
 *     Ramanujan [exp]/[ln] CF linkages, and [P03g] rigid-collision packaging.
 * ============================================================================ *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import
  N01_SignMirrorLine
  N05_ContinuousLine
  N13a_KuttakaSolverLine
  N13b_RamanujanCFLine
  N13c_RamanujanExpPadeLine
  N13e_DTupleKuttakaLine
  N15_VonMangoldtLine
  N26_ComplexPrimitiveLine
  N28b_AtanhCFLimit
  N29_CurveLine
  P00R_CylinderEquivalence
  P03e_HalfSpacePolyhedron
  P03g_RigidCollisionStructure
  P85d_HeterodyneDifference
  P85f_ComplexDirichlet
  P85f1_ComplexSeriesCore
  P85n_PrimeRemainderAbel
  P87ac_VonMangoldtHetCF
  P87ad1_GraySpectralPinpoint
  P87ae2_StripWeilCollarCF
  P87am3_DirichletPolylogBounds
  P87an1_ComplexPrimitiveCylCore
  P87ap_LandauRightHalfZeroFree
  P87k_DirichletCylinderL
  P87o_QuadraticDirichletCylinder
  P87t_RamanujanCFError
  P108a1_EtaStripRealMirror
  P108a_RiemannStripEta
  P108d1_GrhPolyhedronBounds
  P108d2_GrhChebyshevThreeCF
  P108e_GrhLayerContracts
  P108g_ErhComparisonBridge
  P108h_CfKuttakaSpectralOp
  P108j_OpenAiAnalyticPort
  P108n_HilbertPolyaCircleClosure
  P108o_ZeroToPrimeOscillation
  P108p_ErhUnifiedFrontier.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Generalized CF Step Error & Ramanujan exp/coth/ln Convergence
 * ============================================================================ *)

Definition cf_step_err (a b : nat -> R) (k : nat) : R :=
  Rabs (gcf_p a b (S k) / gcf_q a b (S k) - gcf_p a b k / gcf_q a b k).

Lemma abs_div_eq :
  forall x y : R, y <> 0 -> Rabs (x / y) = Rabs x / Rabs y.
Proof.
  intros x y Hy.
  assert (Hay : Rabs y <> 0) by (apply Rabs_no_R0; exact Hy).
  apply (Rmult_eq_reg_l (Rabs y)); [| exact Hay].
  rewrite <- Rabs_mult.
  replace (y * (x / y)) with x by (field; exact Hy).
  field; exact Hay.
Qed.

Theorem gcf_step_err_exact :
  forall (a b : nat -> R) (k : nat),
    gcf_q a b k <> 0 ->
    gcf_q a b (S k) <> 0 ->
    cf_step_err a b k =
      Rabs (Rprod_from1 a (S k)) / (Rabs (gcf_q a b k) * Rabs (gcf_q a b (S k))).
Proof.
  intros a b k Hq0 Hq1.
  unfold cf_step_err.
  rewrite (gcf_step_diff a b k Hq0 Hq1).
  rewrite abs_div_eq by nra.
  assert (Hpow : Rabs (pow (- 1) k) = 1).
  { clear. induction k as [| k' IH]; cbn [pow]; [apply Rabs_R1 |].
    rewrite Rabs_mult, IH.
    replace (Rabs (- 1)) with 1 by (unfold Rabs; destruct Rcase_abs; lra); ring. }
  rewrite Rabs_mult, Hpow, Rmult_1_l, Rabs_mult.
  reflexivity.
Qed.

Lemma ram_exp_prod_lower :
  forall k : nat,
    pow 4 k * INR (fact k) <= Rprod_from1 (fun j : nat => 4 * INR j + 2) k.
Proof.
  induction k as [| k' IH].
  - cbn [pow fact Rprod_from1 INR]; lra.
  - change (fact (S k')) with (S k' * fact k')%nat.
    rewrite mult_INR.
    cbn [pow Rprod_from1].
    replace (4 * pow 4 k' * (INR (S k') * INR (fact k')))
      with ((pow 4 k' * INR (fact k')) * (4 * INR (S k'))) by ring.
    apply Rmult_le_compat.
    + apply Rmult_le_pos; [apply pow_le; lra | apply pos_INR].
    + pose proof (pos_INR (S k')); lra.
    + exact IH.
    + lra.
Qed.

Definition ram_exp_C (s : R) (k : nat) : R :=
  gcf_p (ram_exp_a s) ram_exp_b k / gcf_q (ram_exp_a s) ram_exp_b k.

Lemma ram_exp_mobius_C :
  forall (s : R) (k : nat),
    ram_exp_mobius s k = (ram_exp_C s k + s) / (ram_exp_C s k - s).
Proof.
  intros s k; unfold ram_exp_mobius, ram_exp_C, ram_exp_a, ram_exp_b; reflexivity.
Qed.

Lemma ram_ratio_id :
  forall (Cval s : R), s <> 0 -> Cval - s <> 0 ->
    ((Cval + s) / (Cval - s) + 1) * / ((Cval + s) / (Cval - s) - 1) = Cval / s.
Proof.
  intros Cval s Hs Hc.
  replace ((Cval + s) / (Cval - s) - 1) with (2 * s / (Cval - s)) by (field; exact Hc).
  replace ((Cval + s) / (Cval - s) + 1) with (2 * Cval / (Cval - s)) by (field; exact Hc).
  field; split; assumption.
Qed.

Lemma ram_exp_cf_ratio_eventual :
  forall (s : R) (k : nat),
    s <> 0 -> 1 < ram_exp_mobius s k ->
    ram_exp_C s k / s = (ram_exp_mobius s k + 1) * / (ram_exp_mobius s k - 1).
Proof.
  intros s k Hs Hm.
  pose proof (ram_exp_mobius_C s k) as Hmk.
  assert (Hcs : ram_exp_C s k - s <> 0).
  { intro Hz. rewrite Hmk, Hz in Hm. unfold Rdiv in Hm; rewrite Rinv_0, Rmult_0_r in Hm; lra. }
  rewrite Hmk; symmetry; apply ram_ratio_id; assumption.
Qed.

Theorem ram_exp_coth_cv :
  forall s : R,
    0 < s ->
    Un_cv (fun k => ram_exp_C s k / s) ((exp s + 1) / (exp s - 1)).
Proof.
  intro s; intro Hs.
  pose proof (exp_increasing 0 s Hs) as HE; rewrite exp_0 in HE.
  pose proof (ram_exp_mobius_cv_exp s) as Hm.
  assert (Hx : Un_cv (fun k => ram_exp_mobius s k - 1) (exp s - 1))
    by exact (CV_minus _ _ _ _ Hm (Un_cv_const 1)).
  assert (Hinv : Un_cv (fun k => / (ram_exp_mobius s k - 1)) (/ (exp s - 1)))
    by exact (inv_cv_pos (fun k => ram_exp_mobius s k - 1) (exp s - 1) ltac:(lra) Hx).
  assert (Hh : Un_cv (fun k => (ram_exp_mobius s k + 1) * / (ram_exp_mobius s k - 1))
                     ((exp s + 1) * / (exp s - 1)))
    by exact (CV_mult _ _ _ _ (CV_plus _ _ _ _ Hm (Un_cv_const 1)) Hinv).
  intros eps Heps.
  destruct (Hh eps Heps) as [N1 HN1].
  destruct (Hm (exp s - 1) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2); intros k Hk.
  pose proof (HN1 k ltac:(lia)) as H1; unfold R_dist in H1; cbv beta in H1.
  pose proof (HN2 k ltac:(lia)) as H2; unfold R_dist in H2; cbv beta in H2.
  destruct (Rabs_def2 _ _ H2) as [_ Hb].
  assert (Hm1 : 1 < ram_exp_mobius s k) by lra.
  unfold R_dist; rewrite (ram_exp_cf_ratio_eventual s k ltac:(lra) Hm1); unfold Rdiv in *; exact H1.
Qed.

Theorem ram_exp_inner_cf_converges :
  forall s : R,
    0 < s ->
    Un_cv (ram_exp_C s) (s * ((exp s + 1) / (exp s - 1))).
Proof.
  intros s Hs.
  pose proof (ram_exp_coth_cv s Hs) as Hcv.
  pose proof (CV_mult (fun _ : nat => s) (fun k => ram_exp_C s k / s)
                      s ((exp s + 1) / (exp s - 1))
                      (Un_cv_const s) Hcv) as Hmul.
  intros eps Heps.
  destruct (Hmul eps Heps) as [N HN].
  exists N; intros k Hk.
  replace (ram_exp_C s k) with (s * (ram_exp_C s k / s)) by (field; lra).
  exact (HN k Hk).
Qed.

Lemma ram_rprod_const : forall (c : R) (k : nat), Rprod_from1 (fun _ : nat => c) k = pow c k.
Proof.
  intros c k; induction k as [| k' IH]; cbn [Rprod_from1 pow]; [reflexivity | rewrite IH; ring].
Qed.

Theorem ram_exp_cf_step_factorial_bound :
  forall (s : R) (k : nat),
    0 < s ->
    Rabs (ram_exp_C s (S k) - ram_exp_C s k) <=
      pow (s * s) (S k) / (pow 4 (2 * k + 1) * INR (fact k) * INR (fact (S k))).
Proof.
  intros s k Hs.
  pose proof (ramanujan_exp_cf_error (ram_exp_a s) ram_exp_b k
                (fun j Hj => ram_exp_a_pos s j ltac:(lra) Hj)
                (fun j Hj => ram_exp_b_pos j Hj)) as Hstep.
  unfold ram_exp_C, ram_exp_a, ram_exp_b in *; rewrite ram_rprod_const in Hstep.
  eapply Rle_trans; [exact Hstep |].
  pose proof (ram_exp_prod_lower k) as Hp0.
  pose proof (ram_exp_prod_lower (S k)) as Hp1.
  assert (H4k : 0 < pow 4 k) by (apply pow_lt; lra).
  assert (H4Sk : 0 < pow 4 (S k)) by (apply pow_lt; lra).
  assert (Hfk : 0 < INR (fact k)) by (apply lt_0_INR, lt_O_fact).
  assert (HfSk : 0 < INR (fact (S k))) by (apply lt_0_INR, lt_O_fact).
  assert (Hpow_id : pow 4 (2 * k + 1) = pow 4 k * pow 4 (S k)).
  { replace (2 * k + 1)%nat with (k + S k)%nat by lia. apply pow_add. }
  assert (H4_2k1 : 0 < pow 4 (2 * k + 1)) by (apply pow_lt; lra).
  assert (Hden_low :
            0 < pow 4 (2 * k + 1) * INR (fact k) * INR (fact (S k)) /\
            pow 4 (2 * k + 1) * INR (fact k) * INR (fact (S k)) <=
            Rprod_from1 (fun j : nat => 4 * INR j + 2) k *
            Rprod_from1 (fun j : nat => 4 * INR j + 2) (S k)).
  { split.
    - apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact H4_2k1 | exact Hfk] | exact HfSk].
    - rewrite Hpow_id.
    replace (pow 4 k * pow 4 (S k) * INR (fact k) * INR (fact (S k)))
      with ((pow 4 k * INR (fact k)) * (pow 4 (S k) * INR (fact (S k)))) by ring.
    apply Rmult_le_compat; nra. }
  assert (Hnum_nn : 0 <= pow (s * s) (S k)) by (apply pow_le; nra).
  unfold Rdiv; apply Rmult_le_compat_l; [exact Hnum_nn |].
  apply Rinv_le_contravar; [exact (proj1 Hden_low) | exact (proj2 Hden_low)].
Qed.

Theorem ram_exp_mobius_step_identity :
  forall (s : R) (k : nat),
    ram_exp_C s k - s <> 0 ->
    ram_exp_C s (S k) - s <> 0 ->
    Rabs (ram_exp_mobius s (S k) - ram_exp_mobius s k) =
      (2 * Rabs s * Rabs (ram_exp_C s (S k) - ram_exp_C s k)) /
      (Rabs (ram_exp_C s (S k) - s) * Rabs (ram_exp_C s k - s)).
Proof.
  intros s k Hk HSk.
  rewrite !ram_exp_mobius_C.
  replace ((ram_exp_C s (S k) + s) / (ram_exp_C s (S k) - s) -
           (ram_exp_C s k + s) / (ram_exp_C s k - s))
    with ((- 2 * s * (ram_exp_C s (S k) - ram_exp_C s k)) /
          ((ram_exp_C s (S k) - s) * (ram_exp_C s k - s)))
    by (field; split; assumption).
  rewrite abs_div_eq by nra.
  rewrite !Rabs_mult.
  replace (Rabs (- 2)) with 2 by (unfold Rabs; destruct Rcase_abs; lra).
  ring_simplify; reflexivity.
Qed.

Theorem cf_step_err_tends_to_zero_of_cv :
  forall (u : nat -> R) (L : R),
    Un_cv u L ->
    Un_cv (fun k : nat => Rabs (u (S k) - u k)) 0.
Proof.
  intros u L Hu eps Heps.
  destruct (Hu (eps / 2) ltac:(lra)) as [N HN].
  exists N; intros k Hk.
  unfold R_dist; rewrite Rminus_0_r, Rabs_Rabsolu.
  pose proof (HN k Hk) as H0.
  pose proof (HN (S k) ltac:(lia)) as H1.
  unfold R_dist in H0, H1.
  replace (u (S k) - u k) with ((u (S k) - L) + (L - u k)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  rewrite <- (Rabs_Ropp (L - u k)).
  replace (- (L - u k)) with (u k - L) by ring.
  lra.
Qed.

Theorem ramanujan_cfs_step_errors_converge_to_zero :
  (forall s : R, 0 < s ->
     Un_cv (ram_exp_C s) (s * ((exp s + 1) / (exp s - 1))) /\
     Un_cv (fun k => Rabs (ram_exp_C s (S k) - ram_exp_C s k)) 0 /\
     Un_cv (ram_exp_mobius s) (exp s) /\
     Un_cv (fun k => Rabs (ram_exp_mobius s (S k) - ram_exp_mobius s k)) 0) /\
  (forall u : R, Rabs u <= 1 ->
     exists L : R, 0 <= L /\
       Un_cv (fun k => gcf_p (ram_ln_a u) ram_ln_b k / gcf_q (ram_ln_a u) ram_ln_b k) L /\
       Un_cv (cf_step_err (ram_ln_a u) ram_ln_b) 0).
Proof.
  split.
  - intros s Hs.
    pose proof (ram_exp_inner_cf_converges s Hs) as Hlat.
    pose proof (ram_exp_mobius_cv_exp s) as Hmob.
    repeat split.
    + exact Hlat.
    + exact (cf_step_err_tends_to_zero_of_cv _ _ Hlat).
    + exact Hmob.
    + exact (cf_step_err_tends_to_zero_of_cv _ _ Hmob).
  - intros u Hu.
    destruct (ramanujan_ln_cf_converges u Hu) as [L [HL Hcv]].
    exists L; split; [exact HL | split; [exact Hcv |]].
    exact (cf_step_err_tends_to_zero_of_cv _ _ Hcv).
Qed.

(* ============================================================================
 * Section 2: Direct Link Between Any CF Step Error and prime_remainder
 * ============================================================================ *)

Definition prime_rem_q (q : Z) (c_q : R) (X : nat) : R :=
  prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q.

Record CfPrimeStepWitness (q : Z) (c_q : R) (X : nat) : Type := mk_cf_prime_step {
  cf_a : nat -> R;
  cf_b : nat -> R;
  cf_K : nat;
  cf_scale : R;
  cf_q0_nz : gcf_q cf_a cf_b cf_K <> 0;
  cf_q1_nz : gcf_q cf_a cf_b (S cf_K) <> 0;
  cf_scale_nn : 0 <= cf_scale;
  cf_links_prime_rem :
    Rabs (prime_rem_q q c_q X) <= cf_scale * cf_step_err cf_a cf_b cf_K
}.

Theorem cf_step_witness_exact_det_bound :
  forall (q : Z) (c_q : R) (X : nat) (W : CfPrimeStepWitness q c_q X),
    Rabs (prime_rem_q q c_q X) <=
      cf_scale q c_q X W *
      (Rabs (Rprod_from1 (cf_a q c_q X W) (S (cf_K q c_q X W))) /
       (Rabs (gcf_q (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) *
        Rabs (gcf_q (cf_a q c_q X W) (cf_b q c_q X W) (S (cf_K q c_q X W))))).
Proof.
  intros q c_q X W.
  rewrite <- (gcf_step_err_exact (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)
                (cf_q0_nz q c_q X W) (cf_q1_nz q c_q X W)).
  exact (cf_links_prime_rem q c_q X W).
Qed.

Definition prime_rem_exact_cf_a (q : Z) (c_q : R) (X : nat) (_ : nat) : R :=
  Rabs (prime_rem_q q c_q X) * exp (ln (INR X) / 2).

Definition prime_rem_exact_cf_b (X : nat) (j : nat) : R :=
  match j with
  | O => 0
  | _ => exp (ln (INR X) / 2)
  end.

Lemma prime_rem_to_exact_cf_step_witness :
  forall (q : Z) (c_q : R) (X : nat),
    (1 <= X)%nat ->
    let a := prime_rem_exact_cf_a q c_q X in
    let b := prime_rem_exact_cf_b X in
    exists W : CfPrimeStepWitness q c_q X,
      cf_a q c_q X W = a /\
      cf_b q c_q X W = b /\
      cf_K q c_q X W = 0%nat /\
      cf_scale q c_q X W = 1 /\
      cf_step_err a b 0%nat = Rabs (prime_rem_q q c_q X) /\
      exp (ln (INR X) / 2) * cf_step_err a b 0%nat = prime_erh_gain q c_q X.
Proof.
  intros q c_q X HX a b.
  set (m := exp (ln (INR X) / 2)).
  assert (Hm_pos : 0 < m) by (unfold m; apply exp_pos).
  assert (Hq0 : gcf_q a b 0%nat <> 0) by (cbn [gcf_q]; lra).
  assert (Hq1 : gcf_q a b 1%nat <> 0) by (cbn [gcf_q]; unfold b, prime_rem_exact_cf_b; fold m; lra).
  assert (Herr : cf_step_err a b 0%nat = Rabs (prime_rem_q q c_q X)).
  { unfold cf_step_err; cbn [gcf_p gcf_q];
      unfold a, b, prime_rem_exact_cf_a, prime_rem_exact_cf_b; fold m.
    replace ((m * 0 + Rabs (prime_rem_q q c_q X) * m) / m - 0 / 1)
      with (Rabs (prime_rem_q q c_q X)) by (field; lra).
    apply Rabs_pos_eq, Rabs_pos. }
  assert (Hlink : Rabs (prime_rem_q q c_q X) <= 1 * cf_step_err a b 0%nat)
    by (rewrite Herr; lra).
  exists (mk_cf_prime_step q c_q X a b 0%nat 1 Hq0 Hq1 ltac:(lra) Hlink).
  repeat split; [exact Herr |].
  rewrite Herr. unfold prime_erh_gain, prime_rem_q, m.
  replace (1 / 2 * ln (INR X)) with (ln (INR X) / 2) by field.
  apply Rmult_comm.
Qed.

Definition ram_exp_cf_step_links_prime_rem
    (q : Z) (c_q : R) (X : nat) (s : R) (K : nat) (S_x : R)
    (Hs : 0 < s) (HS : 0 <= S_x)
    (Hlink : Rabs (prime_rem_q q c_q X) <= S_x * Rabs (ram_exp_C s (S K) - ram_exp_C s K))
  : CfPrimeStepWitness q c_q X.
Proof.
  refine (mk_cf_prime_step q c_q X
            (ram_exp_a s) ram_exp_b K S_x _ _ HS _).
  - pose proof (gcf_q_pos_lower (ram_exp_a s) ram_exp_b K
                  (fun j Hj => Rlt_le _ _ (ram_exp_a_pos s j ltac:(lra) Hj))
                  (fun j Hj => ram_exp_b_pos j Hj))
      as [_ Hpos]; lra.
  - pose proof (gcf_q_pos_lower (ram_exp_a s) ram_exp_b (S K)
                  (fun j Hj => Rlt_le _ _ (ram_exp_a_pos s j ltac:(lra) Hj))
                  (fun j Hj => ram_exp_b_pos j Hj))
      as [_ Hpos]; lra.
  - unfold cf_step_err, ram_exp_C in *; exact Hlink.
Defined.

Definition ram_ln_cf_step_links_prime_rem
    (q : Z) (c_q : R) (X : nat) (u : R) (K : nat) (S_x : R)
    (Hu : Rabs u <= 1) (HS : 0 <= S_x)
    (Hlink : Rabs (prime_rem_q q c_q X) <= S_x * cf_step_err (ram_ln_a u) ram_ln_b K)
  : CfPrimeStepWitness q c_q X.
Proof.
  refine (mk_cf_prime_step q c_q X (ram_ln_a u) ram_ln_b K S_x _ _ HS Hlink).
  - destruct (ramanujan_ln_q_pos u K Hu) as [Hq0 _]; unfold ram_ln_a, ram_ln_b in *; lra.
  - destruct (ramanujan_ln_q_pos u (S K) Hu) as [Hq1 _]; unfold ram_ln_a, ram_ln_b in *; lra.
Defined.

Definition cf_step_prime_rigid_collision
    (q : Z) (c_q : R)
    (W_fam : forall X : nat, (1 <= X)%nat -> CfPrimeStepWitness q c_q X)
    (lower_fn : unit -> nat -> R)
    (Hlow : forall X (HX : (1 <= X)%nat), lower_fn tt X <= Rabs (prime_rem_q q c_q X))
  : RigidCollisionStructure unit nat.
Proof.
  refine (mk_rigid_collision unit nat
            (fun _ X => Rabs (prime_rem_q q c_q X))
            lower_fn
            (fun _ X =>
               match le_lt_dec 1 X with
               | left HX =>
                   let W := W_fam X HX in
                   cf_scale q c_q X W * cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)
               | right _ => 0
               end)
            (fun _ X => (1 <= X)%nat) _ _).
  - intros [] X HX; exact (Hlow X HX).
  - intros [] X HX. destruct (le_lt_dec 1 X) as [HX' | Hbad]; [| lia].
    exact (cf_links_prime_rem q c_q X (W_fam X HX')).
Defined.
