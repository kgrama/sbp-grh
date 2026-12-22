(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d7_PrimeLarIntercept.v — Direct Intersection of the Prime Line
 *   and the Least-Absolute-Remainder (LAR) Signed CF / Kuttaka Line.
 *
 *  Directly intercepts the SBP prime-position line ([P02b_PrimePositionCylinder],
 *  [P125d4_PrimeLineInterceptFilter], [P125d4b_PrimeCylinderConstraints]) with
 *  the signed Least-Absolute-Remainder (LAR) Kuttaka line ([N13_SignedCFLine],
 *  [P03d_PrimeKuttakaCF], [P116f_NDNavierStokesKuttakaCF],
 *  [P120_UniversalSolverWitness]):
 *    1. Continuous signed LAR line on [R] ([real_lar_q], [real_lar_rem],
 *       [real_lar_step], [real_lar_iter]): real counterpart of [N13_SignedCFLine]
 *       with exact Euclidean split, half-width remainder bound
 *       [2 * |r| <= |s|], [s -> -s] orientation mirror, unit zero, ratio error
 *       [<= 1/2], absolute quotient sandwich, and exponential halving
 *       [2^k * |r_k| <= |b|].
 *    2. Prime-line ∩ LAR-line intercept ([prime_lar_q], [prime_lar_rem],
 *       [prime_lar_chain]): exact continuous moving-base intercept laws, unit
 *       mirror at [X = 1], and discrete pairwise [P03d] / [N13] Kuttaka CF
 *       packaging on [primes_up_to M].
 *    3. Exact bidirectional equivalence:
 *         [prime_lar_q_escapes_all]
 *           <-> [prime_line_escapes_all_intercepts]
 *           <-> [sublog_base_drift]
 *           <-> sub-power two-sided base corridor around [B = 1].
 *    4. Unconditional Prime-Cylinder Mertens Wall ([prime_cylinder_mertens_lar_wall]):
 *       proves unconditional clearance for every [K < 2 * D / Qr - 1/2] and an
 *       unconditional outer ceiling [|prime_rho| < 2 * D / Qr] and
 *       [|prime_lar_q| < 2 * D / Qr + 1/2] on the canonical Mertens trajectory
 *       [beta_pc].
 *    5. Conditional Quasi-ERH, full ERH + Hilbert-Polya circle closures, and
 *       exact [~ riemann_hypothesis] converse trapping [|prime_lar_q|] below
 *       [L_crit + 1/2] infinitely often.
 *    6. [P120] Universal Solver carrier [prime_lar_usb] on the prime-LAR integer
 *       quotient with global projective boundedness [|kuttaka_rebase_val| <= 1],
 *       exact [DomainAffineWitness] equivalence (using [INR K + 1] and
 *       [IZR (Z.abs q) + 1]), and [~ RH -> RegUnstable] converse.
 *
 *  Scope note: [prime_cylinder_mertens_lar_wall] proves the exact unconditional
 *  outer wall at [2 * D / Qr + 1/2]. Quasi-ERH, full ERH, and the Hilbert-Polya
 *  circle remain conditional on [prime_lar_q_escapes_all] (equivalently
 *  [sublog_base_drift]); this module does NOT prove RH or ERH unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N06_RebaseLine
                        N13_SignedCFLine N26_ComplexPrimitiveLine
                        P00F_TwoReadings P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P02b_PrimePositionCylinder
                        P03d_PrimeKuttakaCF
                        P85f1_ComplexSeriesCore P87ad1_GraySpectralPinpoint
                        P87an1_ComplexPrimitiveCylCore P87ap_LandauRightHalfZeroFree
                        P87k_DirichletCylinderL
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108j_OpenAiAnalyticPort P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier
                        P108s1_FiniteConductorCore
                        P108u_EisensteinDedekindZetaErh P108v_QuadraticAbelianErh
                        P108w_PrimeBlowupFilterErh
                        P116d_MillenniumStructuralClosure
                        P116f_NDNavierStokesKuttakaCF
                        P120_UniversalSolverWitness
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures
                        P125d3_MovingBaseConverse P125d4_PrimeLineInterceptFilter
                        P125d4b_PrimeCylinderConstraints
                        P125d5_MovingBaseUniversalWitness.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONTINUOUS SIGNED LAR LINE ON R (COUNTERPART OF N13_SignedCFLine)      *)
(** ========================================================================= *)

Definition real_lar_q (x s : R) : Z :=
  if Rlt_le_dec 0 s
  then (up (x / s + / 2) - 1)%Z
  else (- (up (x / (- s) + / 2) - 1))%Z.

Definition real_lar_rem (x s : R) : R :=
  x - IZR (real_lar_q x s) * s.

Definition real_lar_step (p : R * R) : R * R :=
  let (a, b) := p in
  if Rlt_le_dec 0 (Rabs b) then (b, real_lar_rem a b) else (a, 0).

Fixpoint real_lar_iter (k : nat) (a b : R) : R * R :=
  match k with
  | O => (a, b)
  | S k' => real_lar_step (real_lar_iter k' a b)
  end.

Theorem real_lar_eq : forall x s : R,
  x = IZR (real_lar_q x s) * s + real_lar_rem x s.
Proof.
  intros x s; unfold real_lar_rem; ring.
Qed.

Lemma real_lar_pos_bounds : forall x s : R,
  0 < s -> - (s / 2) <= real_lar_rem x s /\ real_lar_rem x s < s / 2.
Proof.
  intros x s Hs.
  unfold real_lar_rem, real_lar_q.
  destruct (Rlt_le_dec 0 s) as [_ | Hle]; [| lra].
  pose proof (archimed (x / s + / 2)) as [Hgt Hle1].
  rewrite minus_IZR; cbn [IZR].
  assert (Hlo : x / s - / 2 < IZR (up (x / s + / 2)) - 1) by lra.
  assert (Hhi : IZR (up (x / s + / 2)) - 1 <= x / s + / 2) by lra.
  assert (Hmul_lo : (x / s - / 2) * s < (IZR (up (x / s + / 2)) - 1) * s)
    by (apply Rmult_lt_compat_r; [exact Hs | exact Hlo]).
  assert (Hmul_hi : (IZR (up (x / s + / 2)) - 1) * s <= (x / s + / 2) * s)
    by (apply Rmult_le_compat_r; [lra | exact Hhi]).
  replace ((x / s - / 2) * s) with (x - s / 2) in Hmul_lo by (field; lra).
  replace ((x / s + / 2) * s) with (x + s / 2) in Hmul_hi by (field; lra).
  lra.
Qed.

Theorem real_lar_abs_half : forall x s : R,
  s <> 0 -> 2 * Rabs (real_lar_rem x s) <= Rabs s.
Proof.
  intros x s Hs.
  destruct (Rtotal_order s 0) as [Hneg | [Hz | Hpos]]; [| contradiction |].
  - set (s' := - s).
    assert (Hs' : 0 < s') by (unfold s'; lra).
    assert (Hrem_eq : real_lar_rem x s = real_lar_rem x s').
    { unfold real_lar_rem, real_lar_q, s'.
      destruct (Rlt_le_dec 0 s) as [Hlt | _]; [lra |].
      destruct (Rlt_le_dec 0 (- s)) as [_ | Hle]; [| lra].
      rewrite opp_IZR. ring. }
    rewrite Hrem_eq.
    pose proof (real_lar_pos_bounds x s' Hs') as [Hlo Hhi].
    rewrite (Rabs_left s Hneg).
    change (- s) with s'.
    assert (Habs : Rabs (real_lar_rem x s') <= s' / 2)
      by (apply Rabs_le; lra).
    lra.
  - pose proof (real_lar_pos_bounds x s Hpos) as [Hlo Hhi].
    rewrite (Rabs_pos_eq s ltac:(lra)).
    assert (Habs : Rabs (real_lar_rem x s) <= s / 2)
      by (apply Rabs_le; lra).
    lra.
Qed.

Theorem real_lar_neg_mirror : forall x s : R,
  s <> 0 ->
  real_lar_q x (- s) = (- real_lar_q x s)%Z /\
  real_lar_rem x (- s) = real_lar_rem x s.
Proof.
  intros x s Hs.
  assert (Hq : real_lar_q x (- s) = (- real_lar_q x s)%Z).
  { unfold real_lar_q.
    destruct (Rtotal_order s 0) as [Hneg | [Hz | Hpos]]; [| contradiction |].
    - destruct (Rlt_le_dec 0 (- s)) as [_ | Hle]; [| lra].
      destruct (Rlt_le_dec 0 s) as [Hlt | _]; [lra |].
      rewrite Z.opp_involutive. reflexivity.
    - destruct (Rlt_le_dec 0 (- s)) as [Hlt | _]; [lra |].
      destruct (Rlt_le_dec 0 s) as [_ | Hle]; [| lra].
      replace (- - s) with s by ring. reflexivity. }
  split; [exact Hq |].
  unfold real_lar_rem. rewrite Hq, opp_IZR. ring.
Qed.

Theorem real_lar_zero_l : forall s : R,
  s <> 0 -> real_lar_q 0 s = 0%Z /\ real_lar_rem 0 s = 0.
Proof.
  intros s Hs.
  assert (Hup : up (/ 2) = 1%Z).
  { pose proof (archimed (/ 2)) as [Hgt Hle].
    assert (H0 : (0 < up (/ 2))%Z) by (apply lt_IZR; cbn [IZR]; lra).
    assert (H2 : (up (/ 2) < 2)%Z) by (apply lt_IZR; cbn [IZR]; lra).
    lia. }
  assert (Hq : real_lar_q 0 s = 0%Z).
  { unfold real_lar_q.
    destruct (Rlt_le_dec 0 s) as [Hpos | Hle].
    - replace (0 / s + / 2) with (/ 2) by (unfold Rdiv; ring).
      rewrite Hup. lia.
    - replace (0 / (- s) + / 2) with (/ 2) by (unfold Rdiv; ring).
      rewrite Hup. lia. }
  split; [exact Hq |].
  unfold real_lar_rem. rewrite Hq; cbn [IZR]; ring.
Qed.

Theorem real_lar_ratio_bound : forall x s : R,
  s <> 0 -> Rabs (x / s - IZR (real_lar_q x s)) <= / 2.
Proof.
  intros x s Hs.
  assert (Has : 0 < Rabs s) by (apply Rabs_pos_lt; exact Hs).
  assert (Heq : x / s - IZR (real_lar_q x s) = real_lar_rem x s / s)
    by (unfold real_lar_rem; field; exact Hs).
  rewrite Heq.
  assert (Hdiv : Rabs (real_lar_rem x s / s) = Rabs (real_lar_rem x s) / Rabs s).
  { unfold Rdiv. rewrite Rabs_mult.
    f_equal. apply Rabs_inv. }
  rewrite Hdiv.
  pose proof (real_lar_abs_half x s Hs) as Hhalf.
  apply (Rmult_le_reg_r (Rabs s)); [exact Has |].
  unfold Rdiv. rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  lra.
Qed.

Theorem real_lar_abs_sandwich : forall x s : R,
  s <> 0 ->
  IZR (Z.abs (real_lar_q x s)) - / 2 <= Rabs (x / s) /\
  Rabs (x / s) <= IZR (Z.abs (real_lar_q x s)) + / 2.
Proof.
  intros x s Hs.
  pose proof (real_lar_ratio_bound x s Hs) as Hbd.
  rewrite abs_IZR.
  split.
  - pose proof (Rabs_triang_inv (IZR (real_lar_q x s)) (x / s)) as Htri.
    rewrite Rabs_minus_sym in Htri.
    lra.
  - replace (x / s) with (IZR (real_lar_q x s) + (x / s - IZR (real_lar_q x s))) at 1 by ring.
    pose proof (Rabs_triang (IZR (real_lar_q x s)) (x / s - IZR (real_lar_q x s))) as Htri.
    lra.
Qed.

Theorem real_lar_halving : forall (k : nat) (a b : R),
  pow 2 k * Rabs (snd (real_lar_iter k a b)) <= Rabs b.
Proof.
  induction k as [| k' IH]; intros a b.
  - cbn [real_lar_iter pow snd]; lra.
  - cbn [real_lar_iter pow].
    pose proof (IH a b) as Hprev.
    destruct (real_lar_iter k' a b) as [u v]; cbn [snd] in *.
    unfold real_lar_step.
    destruct (Rlt_le_dec 0 (Rabs v)) as [Hv_pos | Hv_le]; cbn [snd].
    + assert (Hv_nz : v <> 0) by (intro Hz; subst v; rewrite Rabs_R0 in Hv_pos; lra).
      pose proof (real_lar_abs_half u v Hv_nz) as Hhalf.
      assert (Hpow : 0 <= pow 2 k') by (apply pow_le; lra).
      replace (2 * pow 2 k' * Rabs (real_lar_rem u v))
        with (pow 2 k' * (2 * Rabs (real_lar_rem u v))) by ring.
      apply Rle_trans with (pow 2 k' * Rabs v).
      * apply Rmult_le_compat_l; [exact Hpow | exact Hhalf].
      * exact Hprev.
    + rewrite Rabs_R0, Rmult_0_r. apply Rabs_pos.
Qed.

(** ========================================================================= *)
(** 2. PRIME-LINE ∩ LAR-LINE INTERCEPT (CONTINUOUS + DISCRETE P03d / N13)     *)
(** ========================================================================= *)

Definition prime_lar_q (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : Z :=
  real_lar_q (ln (INR X)) (moving_base_lnB lnB0 Qb lnBb Mb beta_c X).

Definition prime_lar_rem (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R :=
  real_lar_rem (ln (INR X)) (moving_base_lnB lnB0 Qb lnBb Mb beta_c X).

Definition prime_lar_chain (k : nat) (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat) : R * R :=
  real_lar_iter k (ln (INR X)) (moving_base_lnB lnB0 Qb lnBb Mb beta_c X).

Lemma moving_base_lnB_neg :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    moving_base_lnB (- lnB0) Qb lnBb Mb beta_c X =
      - moving_base_lnB lnB0 Qb lnBb Mb beta_c X.
Proof.
  intros lnB0 Qb lnBb Mb beta_c X.
  unfold moving_base_lnB; ring.
Qed.

Theorem prime_lar_intercept_laws :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) (X : nat),
    lnB0 <> 0 ->
    (1 <= X)%nat ->
    let s := moving_base_lnB lnB0 Qb lnBb Mb beta_c X in
    ln (INR X) = IZR (prime_lar_q lnB0 Qb lnBb Mb beta_c X) * s +
                 prime_lar_rem lnB0 Qb lnBb Mb beta_c X /\
    2 * Rabs (prime_lar_rem lnB0 Qb lnBb Mb beta_c X) <= Rabs s /\
    moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X =
      IZR (prime_lar_q lnB0 Qb lnBb Mb beta_c X) +
      prime_lar_rem lnB0 Qb lnBb Mb beta_c X / s /\
    Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_c X -
          IZR (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) <= / 2 /\
    prime_lar_q (- lnB0) Qb lnBb Mb beta_c X =
      (- prime_lar_q lnB0 Qb lnBb Mb beta_c X)%Z /\
    prime_lar_rem (- lnB0) Qb lnBb Mb beta_c X =
      prime_lar_rem lnB0 Qb lnBb Mb beta_c X /\
    Z.abs (prime_lar_q (- lnB0) Qb lnBb Mb beta_c X) =
      Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X) /\
    (forall k : nat,
       pow 2 k * Rabs (snd (prime_lar_chain k lnB0 Qb lnBb Mb beta_c X)) <= Rabs s).
Proof.
  intros lnB0 Qb lnBb Mb beta_c X HlnB0 _ s.
  assert (Hs : s <> 0) by (apply moving_base_lnB_neq_0; exact HlnB0).
  destruct (real_lar_neg_mirror (ln (INR X)) s Hs) as [Hneg_q Hneg_r].
  repeat split.
  - apply real_lar_eq.
  - apply real_lar_abs_half; exact Hs.
  - unfold moving_base_prime_rho, pp_rho, pp_cyl, prime_lar_q, prime_lar_rem; cbn [bv_rho].
    fold s. unfold real_lar_rem. field; exact Hs.
  - unfold moving_base_prime_rho, pp_rho, pp_cyl, prime_lar_q; cbn [bv_rho].
    fold s. apply real_lar_ratio_bound; exact Hs.
  - unfold prime_lar_q. rewrite moving_base_lnB_neg. fold s. exact Hneg_q.
  - unfold prime_lar_rem. rewrite moving_base_lnB_neg. fold s. exact Hneg_r.
  - unfold prime_lar_q. rewrite moving_base_lnB_neg. fold s. rewrite Hneg_q, Z.abs_opp. reflexivity.
  - intro k. unfold prime_lar_chain. fold s. apply real_lar_halving.
Qed.

Theorem prime_lar_unit_mirror :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    prime_lar_q lnB0 Qb lnBb Mb beta_c 1%nat = 0%Z /\
    prime_lar_rem lnB0 Qb lnBb Mb beta_c 1%nat = 0.
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0.
  unfold prime_lar_q, prime_lar_rem.
  replace (INR 1) with 1 by (cbn [INR]; reflexivity).
  rewrite ln_1.
  apply real_lar_zero_l.
  apply moving_base_lnB_neq_0; exact HlnB0.
Qed.

Theorem prime_lar_discrete_pair_intercept :
  forall (M k p q : nat),
    In p (primes_up_to M) ->
    In q (primes_up_to M) ->
    p <> q ->
    let st := kuttaka_ext_iter k (Z.of_nat p) (Z.of_nat q) in
    (Z.gcd (fst (kuttaka_iter k (Z.of_nat p) (Z.of_nat q)))
           (snd (kuttaka_iter k (Z.of_nat p) (Z.of_nat q))) = 1)%Z /\
    (2 ^ Z.of_nat k * Z.abs (snd (kuttaka_iter k (Z.of_nat p) (Z.of_nat q))) <= Z.of_nat q)%Z /\
    (ke_a st = m11 (ke_M st) * Z.of_nat p + m12 (ke_M st) * Z.of_nat q)%Z /\
    (ke_b st = m21 (ke_M st) * Z.of_nat p + m22 (ke_M st) * Z.of_nat q)%Z /\
    (mat2_det (ke_M st) = (- 1) ^ Z.of_nat (ke_flips st))%Z /\
    (mat2_det (prime_line_kuttaka_prod (primes_up_to M)) =
       (- 1) ^ Z.of_nat (length (primes_up_to M)))%Z.
Proof.
  intros M k p q Hp_in Hq_in Hne st.
  assert (Hp : Z.prime (Z.of_nat p)).
  { destruct (primes_up_to_all_prime M p Hp_in) as [_ [Hpb _]].
    exact (is_prime_b_Zprime p Hpb). }
  assert (Hq : Z.prime (Z.of_nat q)).
  { destruct (primes_up_to_all_prime M q Hq_in) as [_ [Hqb _]].
    exact (is_prime_b_Zprime q Hqb). }
  destruct (prime_pair_kuttaka_cf k p q Hp Hq Hne) as [Hgcd [Hhalf [Ha [Hb Hdet]]]].
  repeat split.
  - exact Hgcd.
  - exact Hhalf.
  - exact Ha.
  - exact Hb.
  - exact Hdet.
  - exact (primes_up_to_kuttaka_det M).
Qed.

(** ========================================================================= *)
(** 3. EXACT EQUIVALENCE: PRIME-LAR ESCAPE <-> INTERCEPT <-> DRIFT <-> BASE   *)
(** ========================================================================= *)

Definition prime_lar_q_above (lnB0 Qb lnBb Mb : R) (K : nat) (beta_c : nat -> R) : Prop :=
  exists X0 : nat, (2 <= X0)%nat /\
    forall X : nat, (X0 <= X)%nat ->
      (Z.of_nat K <= Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X))%Z.

Definition prime_lar_q_escapes_all (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R) : Prop :=
  forall K : nat, prime_lar_q_above lnB0 Qb lnBb Mb K beta_c.

Theorem prime_lar_q_above_implies_prime_line_outside :
  forall (lnB0 Qb lnBb Mb : R) (K : nat) (beta_c : nat -> R),
    lnB0 <> 0 ->
    (1 <= K)%nat ->
    prime_lar_q_above lnB0 Qb lnBb Mb K beta_c ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb (INR K - / 2) beta_c.
Proof.
  intros lnB0 Qb lnBb Mb K beta_c HlnB0 _ [X0 [HX0 Hge]].
  exists X0; split; [exact HX0 |].
  intros X HX.
  assert (Hs : moving_base_lnB lnB0 Qb lnBb Mb beta_c X <> 0)
    by (apply moving_base_lnB_neq_0; exact HlnB0).
  pose proof (proj1 (real_lar_abs_sandwich (ln (INR X))
                       (moving_base_lnB lnB0 Qb lnBb Mb beta_c X) Hs)) as Hsand.
  pose proof (IZR_le _ _ (Hge X HX)) as HKle.
  rewrite <- INR_IZR_INZ in HKle.
  change (INR K - / 2 <= Rabs (ln (INR X) / moving_base_lnB lnB0 Qb lnBb Mb beta_c X)).
  unfold prime_lar_q in HKle.
  lra.
Qed.

Theorem prime_line_outside_implies_prime_lar_q_above :
  forall (lnB0 Qb lnBb Mb L : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    0 < L ->
    prime_line_outside_intercept lnB0 Qb lnBb Mb L beta_c ->
    forall K : nat, INR K <= L - / 2 ->
      prime_lar_q_above lnB0 Qb lnBb Mb K beta_c.
Proof.
  intros lnB0 Qb lnBb Mb L beta_c HlnB0 _ [X0 [HX0 Hge]] K HK.
  exists X0; split; [exact HX0 |].
  intros X HX.
  assert (Hs : moving_base_lnB lnB0 Qb lnBb Mb beta_c X <> 0)
    by (apply moving_base_lnB_neq_0; exact HlnB0).
  pose proof (proj2 (real_lar_abs_sandwich (ln (INR X))
                       (moving_base_lnB lnB0 Qb lnBb Mb beta_c X) Hs)) as Hsand.
  pose proof (Hge X HX) as Hrho.
  change (L <= Rabs (ln (INR X) / moving_base_lnB lnB0 Qb lnBb Mb beta_c X)) in Hrho.
  apply le_IZR.
  rewrite <- INR_IZR_INZ.
  unfold prime_lar_q.
  lra.
Qed.

Theorem prime_lar_q_escapes_iff_prime_line_escapes :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    (prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c <->
     prime_line_escapes_all_intercepts lnB0 Qb lnBb Mb beta_c).
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0; split.
  - intros Hesc L HL.
    set (u := up (L + / 2)).
    pose proof (archimed (L + / 2)) as [Hu_gt _].
    fold u in Hu_gt.
    assert (Hu_pos_R : 0 < IZR u) by lra.
    assert (Hu_pos : (0 < u)%Z) by (apply lt_IZR; cbn [IZR]; exact Hu_pos_R).
    set (K := Z.to_nat u).
    assert (HK1 : (1 <= K)%nat) by (unfold K; lia).
    assert (HK_ge : L <= INR K - / 2).
    { unfold K. rewrite INR_IZR_INZ, Z2Nat.id by lia. lra. }
    destruct (prime_lar_q_above_implies_prime_line_outside
                lnB0 Qb lnBb Mb K beta_c HlnB0 HK1 (Hesc K)) as [X0 [HX0 Hbd]].
    exists X0; split; [exact HX0 |].
    intros X HX. eapply Rle_trans; [exact HK_ge | exact (Hbd X HX)].
  - intros Hesc K.
    assert (HL : 0 < INR K + 1) by (pose proof (pos_INR K); lra).
    apply (prime_line_outside_implies_prime_lar_q_above
             lnB0 Qb lnBb Mb (INR K + 1) beta_c HlnB0 HL (Hesc (INR K + 1) HL) K).
    lra.
Qed.

Theorem prime_lar_q_escapes_iff_sublog_and_corridor :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    lnB0 <> 0 ->
    (prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c <->
     sublog_base_drift Qb lnBb Mb beta_c) /\
    (prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c <->
     (forall delta : R, 0 < delta ->
        exists X0 : nat, (2 <= X0)%nat /\
          forall X : nat, (X0 <= X)%nat ->
            exp (- (delta * ln (INR X))) <= sbp_eff_base_shrink lnB0 Qb lnBb Mb beta_c X /\
            sbp_eff_base_grow lnB0 Qb lnBb Mb beta_c X <= exp (delta * ln (INR X)))).
Proof.
  intros lnB0 Qb lnBb Mb beta_c HlnB0.
  pose proof (prime_lar_q_escapes_iff_prime_line_escapes lnB0 Qb lnBb Mb beta_c HlnB0) as H1.
  pose proof (prime_line_escapes_all_intercepts_iff_sublog_drift lnB0 Qb lnBb Mb beta_c HlnB0) as H2.
  pose proof (sbp_subpower_base_corridor_iff_escape lnB0 Qb lnBb Mb beta_c HlnB0) as H3.
  split; tauto.
Qed.

(** ========================================================================= *)
(** 4. UNCONDITIONAL PRIME-CYLINDER MERTENS WALL ON THE PRIME-LAR INTERCEPT   *)
(** ========================================================================= *)

Theorem prime_cylinder_mertens_lar_wall :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (q : Z) (c_q : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D -> (1 < q)%Z ->
    let rho_pc  := prime_cyl_mertens_rho lnB0 Mr D in
    let beta_pc := prime_cyl_mertens_beta Qr lnB0 Qb lnBb Mb D c_q in
    value_dial_bounded Mr D rho_pc /\
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_pc beta_pc /\
    (forall K : nat, INR K < 2 * D / Qr - / 2 ->
       prime_lar_q_above lnB0 Qb lnBb Mb K beta_pc) /\
    (forall X : nat, (2 <= X)%nat ->
       Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_pc X) < 2 * D / Qr /\
       IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_pc X)) < 2 * D / Qr + / 2).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq rho_pc beta_pc.
  destruct (prime_cylinder_constrains_both_moving_base_witnesses
              Qr lnB0 Qb lnBb Mr Mb D q c_q HQr HlnB0 HQb HlnBb HD Hq)
    as [Hval [Hgain [_ Hout]]].
  split; [exact Hval | split; [exact Hgain | split]].
  - intros K HK.
    set (L := INR K + / 2).
    assert (HL_pos : 0 < L) by (unfold L; pose proof (pos_INR K); lra).
    assert (HL_lt : L < 2 * D / Qr) by (unfold L; lra).
    apply (prime_line_outside_implies_prime_lar_q_above
             lnB0 Qb lnBb Mb L beta_pc HlnB0 HL_pos (Hout L (conj HL_pos HL_lt)) K).
    unfold L; lra.
  - intros X HX2.
    pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
    pose proof (ln_INR_pos X HX2) as HlnX.
    assert (Harg_ge1 : 1 <= 2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1).
    { assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
      pose proof (Rabs_pos c_q); lra. }
    assert (Hln_arg_nn : 0 <= ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1)).
    { rewrite <- ln_1.
      destruct Harg_ge1 as [Hlt | Heq];
        [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
    assert (Halpha_gt : (Qr / (2 * Rabs lnB0 * D)) * ln (INR X) <
                        prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { unfold prime_cyl_mertens_alpha.
      rewrite pp_inv_rho_eq_ln by exact HlnB0.
      assert (HKinv_pos : 0 < Qr / (Rabs lnB0 * D)) by (apply Rdiv_lt_0_compat; nra).
      assert (Hterm_nn : 0 <= Qr / (Rabs lnB0 * D) * ln (2 * ln (INR X) + 4 * ln 2 + Rabs c_q + 1))
        by (apply Rmult_le_pos; [lra | exact Hln_arg_nn]).
      rewrite Rmult_plus_distr_l.
      replace (Qr / (Rabs lnB0 * D) * (1 / 2 * ln (INR X)))
        with (Qr / (2 * Rabs lnB0 * D) * ln (INR X)) by (field; lra).
      lra. }
    assert (Halpha_pos : 0 < prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { assert (Hlow : 0 < (Qr / (2 * Rabs lnB0 * D)) * ln (INR X))
        by (apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact HlnX]).
      lra. }
    assert (Hcalpha_eq : calpha Qb lnBb Mb (beta_pc X) =
                         prime_cyl_mertens_alpha Qr lnB0 D c_q X).
    { unfold calpha, geo, beta_pc, prime_cyl_mertens_beta.
      replace (lnBb * (Mb + Qb / lnBb * ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X) - Mb) / Qb)
        with (ln (prime_cyl_mertens_alpha Qr lnB0 D c_q X)) by (field; lra).
      apply exp_ln; exact Halpha_pos. }
    assert (Hden_pos : 0 < Rabs lnB0 * calpha Qb lnBb Mb (beta_pc X))
      by (rewrite Hcalpha_eq; nra).
    assert (Hrho_lt : Rabs (moving_base_prime_rho lnB0 Qb lnBb Mb beta_pc X) < 2 * D / Qr).
    { rewrite moving_base_prime_rho_abs by (try exact HlnB0; lia).
      apply (Rmult_lt_reg_r (Rabs lnB0 * calpha Qb lnBb Mb (beta_pc X))); [exact Hden_pos |].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      rewrite Hcalpha_eq.
      apply Rle_lt_trans with ((2 * D * / Qr) * (Rabs lnB0 * ((Qr / (2 * Rabs lnB0 * D)) * ln (INR X)))).
      - right; field; lra.
      - assert (Hfac_pos : 0 < 2 * D * / Qr) by (apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; exact HQr]).
        apply Rmult_lt_compat_l; [exact Hfac_pos |].
        apply Rmult_lt_compat_l; [exact Habs | exact Halpha_gt]. }
    split; [exact Hrho_lt |].
    assert (Hs : moving_base_lnB lnB0 Qb lnBb Mb beta_pc X <> 0)
      by (apply moving_base_lnB_neq_0; exact HlnB0).
    pose proof (proj1 (real_lar_abs_sandwich (ln (INR X))
                         (moving_base_lnB lnB0 Qb lnBb Mb beta_pc X) Hs)) as Hsand.
    change (Rabs (ln (INR X) / moving_base_lnB lnB0 Qb lnBb Mb beta_pc X) < 2 * D / Qr) in Hrho_lt.
    unfold prime_lar_q.
    lra.
Qed.

(** ========================================================================= *)
(** 5. CONDITIONAL QUASI-ERH, FULL ERH + HILBERT-POLYA & ~RH CONVERSE         *)
(** ========================================================================= *)

Theorem prime_lar_intercept_closes_quasi_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R) (K : nat)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> (1 <= K)%nat ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    prime_lar_q_above lnB0 Qb lnBb Mb K beta_c ->
    D / (Qr * (INR K - / 2)) < 1 / 2 ->
    let beta := 1 / 2 + D / (Qr * (INR K - / 2)) in
    (forall s L0, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L0 -> ~ c_is_zero L0) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D K q phi c_q rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HK1 Hval Hgain Habove Hgap beta.
  assert (HL : 0 < INR K - / 2).
  { assert (H1 : 1 <= INR K) by (change 1 with (INR 1); apply le_INR; exact HK1). lra. }
  apply (prime_line_intercept_closes_quasi_erh
           Qr lnB0 Qb lnBb Mr Mb D (INR K - / 2) q phi c_q rho_c beta_c
           Hq Hprim HQr HlnB0 HQb HL Hval Hgain).
  - exact (prime_lar_q_above_implies_prime_line_outside lnB0 Qb lnBb Mb K beta_c HlnB0 HK1 Habove).
  - exact Hgap.
Qed.

Theorem prime_lar_escape_closes_rh_grh_and_hp :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R)
         (q : Z) (phi : Z -> R) (c_q : R) (rho_c beta_c : nat -> R)
         (W_op : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W_op)%Z -> gs <> [] ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    value_dial_bounded Mr D rho_c ->
    prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
    prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c ->
    ErhPrimeGainUpperFrontier q c_q /\
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison (~ critical_line_eta) unit unit unit
      nat (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) -> s <> (1, 0) -> ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s L, 0 < fst s < 1 / 2 -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, 1 / 2 < fst s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s L, in_critical_strip s -> c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
       c_is_zero L -> fst s = 1 / 2) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W_op gs) (cf_kuttaka_op W_op alpha V_op) /\
         (forall g, cf_kuttaka_op W_op alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W_op gs) f f) /\
         snd lam = 0 /\ s = (u_sign_mirror, fst lam)).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D q phi c_q rho_c beta_c W_op gs alpha
         Hq Hprim HW Hgs HQr HlnB0 HQb Hval Hgain Hesc.
  apply (prime_line_escape_closes_rh_grh_and_hp
           Qr lnB0 Qb lnBb Mr Mb D q phi c_q rho_c beta_c W_op gs alpha
           Hq Hprim HW Hgs HQr HlnB0 HQb Hval Hgain).
  exact (proj1 (prime_lar_q_escapes_iff_prime_line_escapes lnB0 Qb lnBb Mb beta_c HlnB0) Hesc).
Qed.

Theorem prime_lar_escape_closes_full_erh :
  forall (Qr lnB0 Qb lnBb Mr Mb D : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb ->
    (forall q : Z, (1 < q)%Z ->
       exists (c_q : R) (rho_c beta_c : nat -> R),
         value_dial_bounded Mr D rho_c /\
         prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c /\
         prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c) ->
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
  intros Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb Hall.
  apply (prime_line_escape_closes_full_erh Qr lnB0 Qb lnBb Mr Mb D HQr HlnB0 HQb).
  intros q Hq.
  destruct (Hall q Hq) as [c_q [rho_c [beta_c [Hval [Hgain Hesc]]]]].
  exists c_q, rho_c, beta_c.
  refine (conj Hval (conj Hgain _)).
  exact (proj1 (prime_lar_q_escapes_iff_prime_line_escapes lnB0 Qb lnBb Mb beta_c HlnB0) Hesc).
Qed.

Theorem not_rh_forces_prime_lar_q_trapped :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    forall (q : Z) (phi : Z -> R) (c_q Qr lnB0 Qb lnBb Mr Mb D : R)
           (rho_c beta_c : nat -> R),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      0 < Qr -> lnB0 <> 0 -> 0 < Qb -> 0 < D ->
      value_dial_bounded Mr D rho_c ->
      prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
      let L_crit := D / (Qr * (theta - 1 / 2)) in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (2 <= X)%nat /\
         IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) < L_crit + / 2) /\
      ~ prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c.
Proof.
  intro Hnrh.
  destruct (not_rh_forces_prime_line_intercept_collision Hnrh) as [theta [Hth Hcoll]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HD Hval Hgain L_crit.
  destruct (Hcoll q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
              Hq Hprim HQr HlnB0 HQb HD Hval Hgain) as [Hinf [_ [Hnesc _]]].
  split.
  - intro X0.
    destruct (Hinf X0) as [X [HX [HX2 Hlt]]].
    exists X; repeat split; try assumption.
    assert (Hs : moving_base_lnB lnB0 Qb lnBb Mb beta_c X <> 0)
      by (apply moving_base_lnB_neq_0; exact HlnB0).
    pose proof (proj1 (real_lar_abs_sandwich (ln (INR X))
                         (moving_base_lnB lnB0 Qb lnBb Mb beta_c X) Hs)) as Hsand.
    change (Rabs (ln (INR X) / moving_base_lnB lnB0 Qb lnBb Mb beta_c X) < L_crit) in Hlt.
    unfold prime_lar_q; lra.
  - intro Hesc. apply Hnesc.
    exact (proj1 (prime_lar_q_escapes_iff_prime_line_escapes lnB0 Qb lnBb Mb beta_c HlnB0) Hesc).
Qed.

(** ========================================================================= *)
(** 6. P120 UNIVERSAL SOLVER CARRIER ON THE PRIME-LAR INTEGER QUOTIENT        *)
(** ========================================================================= *)

Lemma prime_lar_usb_nondeg :
  forall (lnB0 Qb lnBb Mb : R) (K : nat) (beta_c : nat -> R) (X : nat),
    ~ (INR K + 1 = 0 /\ IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1 = 0).
Proof.
  intros lnB0 Qb lnBb Mb K beta_c X [HK _].
  pose proof (pos_INR K); lra.
Qed.

Definition prime_lar_usb (lnB0 Qb lnBb Mb : R) (K : nat) (beta_c : nat -> R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (moving_base_complex_cyl 1 lnB0 Qb lnBb 0 Mb (fun _ => 0) beta_c (fun _ => 0))
    (fun _ => INR K + 1)
    (fun X => IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1)
    (prime_lar_usb_nondeg lnB0 Qb lnBb Mb K beta_c).

Theorem prime_lar_usb_projective_bounded :
  forall (lnB0 Qb lnBb Mb : R) (K : nat) (beta_c : nat -> R) (X : nat),
    let U := prime_lar_usb lnB0 Qb lnBb Mb K beta_c in
    Rabs (kuttaka_rebase_val (usb_P U X) (usb_Q_den U X)) <= 1.
Proof.
  intros lnB0 Qb lnBb Mb K beta_c X U.
  exact (proj1 (kuttaka_rebase_globally_bounded (usb_P U X) (usb_Q_den U X) (usb_nondeg U X))).
Qed.

Theorem prime_lar_usb_daw_iff :
  forall (lnB0 Qb lnBb Mb : R) (K X0 : nat) (beta_c : nat -> R),
    DomainAffineWitness (prime_lar_usb lnB0 Qb lnBb Mb K beta_c) (fun X => (X0 <= X)%nat) <->
    (forall X : nat, (X0 <= X)%nat ->
       (Z.of_nat K <= Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X))%Z).
Proof.
  intros lnB0 Qb lnBb Mb K X0 beta_c; split.
  - intros [_ Haff] X HX.
    pose proof (Haff X HX) as Htf.
    cbn [prime_lar_usb mk_std_usb usb_P usb_Q_den] in Htf.
    unfold kuttaka_rebase_is_affine in Htf.
    assert (HP_nn : 0 <= INR K + 1) by (pose proof (pos_INR K); lra).
    assert (HQ_nn : 0 <= IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1)
      by (pose proof (IZR_le 0 _ (Z.abs_nonneg (prime_lar_q lnB0 Qb lnBb Mb beta_c X))); lra).
    rewrite (Rabs_pos_eq _ HP_nn), (Rabs_pos_eq _ HQ_nn) in Htf.
    destruct (Rle_lt_dec (INR K + 1) (IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1))
      as [Hle | _]; [| discriminate].
    apply le_IZR. rewrite <- INR_IZR_INZ. lra.
  - intro Hge.
    apply daw_of_le.
    intros X HX.
    cbn [prime_lar_usb mk_std_usb usb_P usb_Q_den].
    assert (HP_nn : 0 <= INR K + 1) by (pose proof (pos_INR K); lra).
    assert (HQ_pos : 0 < IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1)
      by (pose proof (IZR_le 0 _ (Z.abs_nonneg (prime_lar_q lnB0 Qb lnBb Mb beta_c X))); lra).
    pose proof (IZR_le _ _ (Hge X HX)) as Hle.
    rewrite <- INR_IZR_INZ in Hle.
    repeat split; lra.
Qed.

Theorem prime_lar_usb_all_daw_iff :
  forall (lnB0 Qb lnBb Mb : R) (beta_c : nat -> R),
    (forall K : nat, exists X0 : nat, (2 <= X0)%nat /\
       DomainAffineWitness (prime_lar_usb lnB0 Qb lnBb Mb K beta_c) (fun X => (X0 <= X)%nat)) <->
    prime_lar_q_escapes_all lnB0 Qb lnBb Mb beta_c.
Proof.
  intros lnB0 Qb lnBb Mb beta_c; split; intros H K;
    destruct (H K) as [X0 [HX0 HX]]; exists X0; split; try exact HX0.
  - exact (proj1 (prime_lar_usb_daw_iff lnB0 Qb lnBb Mb K X0 beta_c) HX).
  - exact (proj2 (prime_lar_usb_daw_iff lnB0 Qb lnBb Mb K X0 beta_c) HX).
Qed.

Theorem not_rh_forces_prime_lar_usb_unstable :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    forall (q : Z) (phi : Z -> R) (c_q Qr lnB0 Qb lnBb Mr Mb D : R)
           (rho_c beta_c : nat -> R),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      0 < Qr -> lnB0 <> 0 -> 0 < Qb -> 0 < D ->
      value_dial_bounded Mr D rho_c ->
      prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_c beta_c ->
      let L_crit := D / (Qr * (theta - 1 / 2)) in
      let K_crit := Z.to_nat (up (L_crit + / 2)) in
      let U := prime_lar_usb lnB0 Qb lnBb Mb K_crit beta_c in
      (forall X0 : nat, exists X : nat,
         (X0 <= X)%nat /\ (2 <= X)%nat /\
         Rabs (kuttaka_rebase_val (usb_P U X) (usb_Q_den U X)) <= 1 /\
         kuttaka_rebase_is_affine (usb_P U X) (usb_Q_den U X) = false) /\
      (forall X0 : nat,
         ~ DomainAffineWitness U (fun X => (X0 <= X)%nat)).
Proof.
  intro Hnrh.
  destruct (not_rh_forces_prime_lar_q_trapped Hnrh) as [theta [Hth Htrap]].
  exists theta; split; [exact Hth |].
  intros q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
         Hq Hprim HQr HlnB0 HQb HD Hval Hgain L_crit K_crit U.
  destruct (Htrap q phi c_q Qr lnB0 Qb lnBb Mr Mb D rho_c beta_c
              Hq Hprim HQr HlnB0 HQb HD Hval Hgain) as [Hinf _].
  assert (HLc_pos : 0 < L_crit) by (unfold L_crit; apply Rdiv_lt_0_compat; nra).
  pose proof (archimed (L_crit + / 2)) as [Hu_gt _].
  assert (Hu_pos : (0 < up (L_crit + / 2))%Z) by (apply lt_IZR; cbn [IZR]; lra).
  assert (HK_gt : L_crit + / 2 < INR K_crit).
  { unfold K_crit. rewrite INR_IZR_INZ, Z2Nat.id by lia. exact Hu_gt. }
  assert (Hunst : forall X0 : nat, exists X : nat,
    (X0 <= X)%nat /\ (2 <= X)%nat /\
    Rabs (kuttaka_rebase_val (usb_P U X) (usb_Q_den U X)) <= 1 /\
    kuttaka_rebase_is_affine (usb_P U X) (usb_Q_den U X) = false).
  { intro X0.
    destruct (Hinf X0) as [X [HX [HX2 Hlt]]].
    exists X; repeat split; try assumption.
    - exact (prime_lar_usb_projective_bounded lnB0 Qb lnBb Mb K_crit beta_c X).
    - unfold U; cbn [prime_lar_usb mk_std_usb usb_P usb_Q_den].
      unfold kuttaka_rebase_is_affine.
      assert (HP_nn : 0 <= INR K_crit + 1) by (pose proof (pos_INR K_crit); lra).
      assert (HQ_nn : 0 <= IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1)
        by (pose proof (IZR_le 0 _ (Z.abs_nonneg (prime_lar_q lnB0 Qb lnBb Mb beta_c X))); lra).
      rewrite (Rabs_pos_eq _ HP_nn), (Rabs_pos_eq _ HQ_nn).
      destruct (Rle_lt_dec (INR K_crit + 1)
                           (IZR (Z.abs (prime_lar_q lnB0 Qb lnBb Mb beta_c X)) + 1))
        as [Hle | _]; [unfold L_crit in HK_gt; lra | reflexivity]. }
  split; [exact Hunst |].
  intros X0 [_ Haff].
  destruct (Hunst X0) as [X [HX [_ [_ Hfalse]]]].
  pose proof (Haff X HX) as Htrue.
  rewrite Hfalse in Htrue; discriminate.
Qed.
