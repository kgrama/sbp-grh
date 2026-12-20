(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108r_SevenEighthsSaturationProbe.v — Port of OpenAI DirichletL
 *   7/8 Simultaneous Energy Saturation, Buffered Binning, Compensated
 *   Geometry, and Common-Probe Exponent Margin to SBP Coq.
 *
 *  Ports the core algebraic/analytic machinery from:
 *    - `DirichletL/Parameters.lean` (`compensated_geometry`, `exists_height_cutoff`,
 *      `exists_tail_order`, `cumulative_frequency_bound`)
 *    - `DirichletL/Supremum.lean` (`continuationMargin`, `max_normalized_signal_exponents`,
 *      `seven_eighths_of_uniform_margin`)
 *    - `DirichletL/Detector.lean` (`exists_small_increment`, `exists_grid_rounding`,
 *      `exists_buffered_bin`, `simultaneous_saturation`, `inverse_length_of_saturation`,
 *      `complex_simultaneous_saturation`)
 *    - `DirichletL/Hecke/CommonProbe.lean` (the `-11/16` / `3/16` probe exponent budget)
 *  and bridges them unconditionally to SBP's [P108p], [P108q], and [P113b] pipeline
 *  (zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute]).
 *
 *  Verified with Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rpower Rseries Classical.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N13e_DTupleKuttakaLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore
                        P85n1_PrimeAbelCancel P87an1_ComplexPrimitiveCylCore P87k_DirichletCylinderL
                        P87ap_LandauRightHalfZeroFree
                        P87aq3_WeakFEPairTheta
                        P108a_RiemannStripEta P108g_ErhComparisonBridge
                        P108o_ZeroToPrimeOscillation P108p_ErhUnifiedFrontier
                        P108q_RamanujanCfPrimeRemainder
                        P113b_KuttakaRebaseDiophantine.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Section 1: Compensated 7/8 Geometry, Cutoff Budgets & Continuation Margin
 *            (DirichletL/Parameters.lean & DirichletL/Supremum.lean)
 * ============================================================================ *)

Theorem oai_compensated_geometry : forall d : R,
  0 <= d -> d <= 1 / 6 ->
  1 / 2 <= 5 / 6 - 2 * d /\
  3 / 16 <= 17 / 48 - d /\
  5 / 16 <= 23 / 48 - d /\
  1 / 12 <= 23 / 48 - d - 11 * (1 / 8) / 6 /\
  (17 / 48) / 2 + (1 / 8) / 12 = 3 / 16.
Proof.
  intros d Hd0 Hd1. repeat split; lra.
Qed.

Theorem oai_exists_height_cutoff : forall dmin allowance A : R,
  0 < dmin -> 0 < allowance -> 0 <= A ->
  exists tau : R,
    0 < tau /\ tau < dmin / 100 /\ A * tau < dmin * allowance / 100.
Proof.
  intros dmin allowance A Hd Ha HA.
  assert (Hden : 0 < 200 * (1 + A)) by lra.
  set (tau := Rmin (dmin / 200) (dmin * allowance / (200 * (1 + A)))).
  assert (Htau_pos : 0 < tau).
  { unfold tau. apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; [nra | exact Hden]]. }
  assert (H1 : tau <= dmin / 200) by (unfold tau; apply Rmin_l).
  assert (H2 : tau <= dmin * allowance / (200 * (1 + A))) by (unfold tau; apply Rmin_r).
  assert (H2' : tau * (200 * (1 + A)) <= dmin * allowance).
  { apply Rmult_le_reg_r with (/ (200 * (1 + A))); [apply Rinv_0_lt_compat; exact Hden |].
    replace (tau * (200 * (1 + A)) * / (200 * (1 + A))) with tau by (field; lra).
    exact H2. }
  exists tau. repeat split; [exact Htau_pos | lra |].
  assert (Hp : 0 < dmin * allowance) by nra.
  nra.
Qed.

Theorem oai_exists_tail_order : forall tau B saving : R,
  0 < tau -> exists N : nat, B - tau * INR N < - saving.
Proof.
  intros tau B saving Htau.
  set (K := Z.to_nat (Z.max 0 (up ((B + saving) / tau) + 1))).
  assert (HK : (B + saving) / tau < INR K).
  { unfold K. rewrite INR_IZR_INZ, Z2Nat.id by lia.
    destruct (archimed ((B + saving) / tau)) as [Hup _].
    assert (Hle : IZR (up ((B + saving) / tau)) <
                  IZR (Z.max 0 (up ((B + saving) / tau) + 1))) by (apply IZR_lt; lia).
    lra. }
  exists K.
  assert (Hmul : B + saving < tau * INR K).
  { apply Rmult_lt_reg_r with (/ tau); [apply Rinv_0_lt_compat; exact Htau |].
    replace (tau * INR K * / tau) with (INR K) by (field; lra).
    replace ((B + saving) * / tau) with ((B + saving) / tau) by reflexivity.
    exact HK. }
  lra.
Qed.

Lemma fold_right_abs_le : forall (xs : list R) (C : R),
  Forall (fun x => Rabs x <= C) xs ->
  Rabs (fold_right Rplus 0 xs) <= INR (length xs) * C.
Proof.
  induction xs as [| x xs' IH]; intros C Hfa; cbn [fold_right length].
  - rewrite Rabs_R0. cbn [INR]. lra.
  - inversion Hfa as [| ? ? Hx Hrest]; subst.
    rewrite S_INR.
    pose proof (IH C Hrest) as Hrec.
    eapply Rle_trans; [apply Rabs_triang |].
    nra.
Qed.

Theorem oai_cumulative_frequency_bound : forall (xs : list R) (T : R),
  0 <= T ->
  Forall (fun x => Rabs x <= T / (4 * INR (length xs))) xs ->
  Rabs (fold_right Rplus 0 xs) <= T / 4.
Proof.
  intros xs T HT Hfreq.
  destruct xs as [| x xs'].
  - cbn [fold_right]. rewrite Rabs_R0. lra.
  - assert (Hlen : 0 < INR (length (x :: xs'))) by (apply lt_0_INR; cbn [length]; lia).
    pose proof (fold_right_abs_le (x :: xs') (T / (4 * INR (length (x :: xs')))) Hfreq) as Hbd.
    eapply Rle_trans; [exact Hbd |].
    right. field. lra.
Qed.

Definition continuation_margin (beta omega sigma : R) : R :=
  Rmin (beta - 7 / 8 - omega) sigma.

Lemma continuation_margin_pos : forall beta omega sigma : R,
  omega < beta - 7 / 8 -> 0 < sigma -> 0 < continuation_margin beta omega sigma.
Proof.
  intros beta omega sigma Hw Hs. unfold continuation_margin. apply Rmin_pos; lra.
Qed.

Lemma continuation_margin_le_gap : forall beta omega sigma : R,
  continuation_margin beta omega sigma <= beta - 7 / 8 - omega.
Proof.
  intros beta omega sigma. unfold continuation_margin. apply Rmin_l.
Qed.

Lemma continuation_margin_le_sigma : forall beta omega sigma : R,
  continuation_margin beta omega sigma <= sigma.
Proof.
  intros beta omega sigma. unfold continuation_margin. apply Rmin_r.
Qed.

Lemma continuation_boundary_gt : forall beta omega sigma : R,
  0 < omega -> 7 / 8 < beta - continuation_margin beta omega sigma.
Proof.
  intros beta omega sigma Hw.
  pose proof (continuation_margin_le_gap beta omega sigma). lra.
Qed.

Theorem max_signal_exponents : forall beta omega sigma c : R,
  Rmax (7 / 8 + c + omega) (beta + c - sigma) =
  beta + c - continuation_margin beta omega sigma.
Proof.
  intros beta omega sigma c.
  unfold continuation_margin.
  destruct (Rle_lt_dec (beta - 7 / 8 - omega) sigma) as [Hle | Hgt].
  - rewrite Rmin_left by exact Hle.
    rewrite Rmax_left by lra. lra.
  - rewrite Rmin_right by lra.
    rewrite Rmax_right by lra. lra.
Qed.

Theorem max_normalized_signal_exponents : forall beta omega sigma : R,
  Rmax (3 / 16 + omega) (beta - 11 / 16 - sigma) =
  beta - 11 / 16 - continuation_margin beta omega sigma.
Proof.
  intros beta omega sigma.
  replace (3 / 16 + omega) with (7 / 8 + - (11 / 16) + omega) by lra.
  replace (beta - 11 / 16 - sigma) with (beta + - (11 / 16) - sigma) by lra.
  replace (beta - 11 / 16 - continuation_margin beta omega sigma)
    with (beta + - (11 / 16) - continuation_margin beta omega sigma) by lra.
  apply max_signal_exponents.
Qed.

(* ============================================================================
 * Section 2: Dyadic Bin Selection & Simultaneous Energy Saturation
 *            (DirichletL/Detector.lean)
 * ============================================================================ *)

Lemma telescope_gt_sum : forall (M : nat -> R) (n : nat) (e : R),
  (0 < n)%nat ->
  (forall i : nat, (i < n)%nat -> e < M (S i) - M i) ->
  INR n * e < M n - M 0%nat.
Proof.
  intros M n e Hn Hstep.
  induction n as [| k IH]; [lia |].
  destruct k as [| k'].
  - cbn [INR]. rewrite Rmult_1_l. apply Hstep; lia.
  - assert (Hprev : INR (S k') * e < M (S k') - M 0%nat).
    { apply IH; [lia | intros i Hi; apply Hstep; lia]. }
    assert (Hlast : e < M (S (S k')) - M (S k')) by (apply Hstep; lia).
    rewrite S_INR. lra.
Qed.

Theorem oai_exists_small_increment : forall (M : nat -> R) (n : nat) (lo hi e : R),
  (0 < n)%nat ->
  lo <= M 0%nat ->
  M n <= hi ->
  hi - lo <= INR n * e ->
  exists i : nat, (i < n)%nat /\ M (S i) - M i <= e.
Proof.
  intros M n lo hi e Hn Hlo Hhi Hw.
  apply NNPP. intro Hno.
  assert (Hinc : forall i : nat, (i < n)%nat -> e < M (S i) - M i).
  { intros i Hi.
    destruct (Rle_lt_dec (M (S i) - M i) e) as [Hle | Hgt]; [| exact Hgt].
    exfalso. apply Hno. exists i. exact (conj Hi Hle). }
  pose proof (telescope_gt_sum M n e Hn Hinc) as Hgt.
  lra.
Qed.

Lemma oai_buffered_bin_of_rounding : forall x y a e : R,
  a <= x /\ x < a + e ->
  y - x <= e ->
  a <= x /\ x < a + e /\ y < a + 2 * e.
Proof.
  intros x y a e [H1 H2] Hstep. lra.
Qed.

Theorem oai_exists_grid_rounding : forall base x e : R,
  0 < e -> base <= x ->
  exists k : nat, base + e * INR k <= x /\ x < base + e * INR k + e.
Proof.
  intros base x e He Hbx.
  set (z := (up ((x - base) / e) - 1)%Z).
  assert (Hz_bounds : IZR z <= (x - base) / e < IZR z + 1).
  { unfold z. rewrite minus_IZR. cbn [IZR].
    destruct (archimed ((x - base) / e)) as [H1 H2]. lra. }
  assert (Hz_nn : (0 <= z)%Z).
  { assert (Hdiv_nn : 0 <= (x - base) / e).
    { unfold Rdiv. apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; exact He]. }
    assert (Hz1 : IZR 0 < IZR (z + 1)) by (rewrite plus_IZR; cbn [IZR]; lra).
    apply lt_IZR in Hz1. lia. }
  set (k := Z.to_nat z).
  assert (HkR : INR k = IZR z) by (unfold k; rewrite INR_IZR_INZ, Z2Nat.id; [reflexivity | exact Hz_nn]).
  exists k. rewrite HkR.
  split.
  - assert (Hle : e * IZR z <= x - base).
    { apply Rmult_le_reg_r with (/ e); [apply Rinv_0_lt_compat; exact He |].
      replace (e * IZR z * / e) with (IZR z) by (field; lra).
      exact (proj1 Hz_bounds). }
    lra.
  - assert (Hlt : x - base < e * (IZR z + 1)).
    { apply Rmult_lt_reg_r with (/ e); [apply Rinv_0_lt_compat; exact He |].
      replace (e * (IZR z + 1) * / e) with (IZR z + 1) by (field; lra).
      exact (proj2 Hz_bounds). }
    lra.
Qed.

Theorem oai_exists_buffered_bin : forall (M : nat -> R) (n : nat) (e : R),
  (0 < n)%nat ->
  0 < e ->
  (forall j : nat, (j <= n)%nat -> 51 / 100 <= M j <= 1) ->
  49 / 100 <= INR n * e ->
  exists (i k : nat),
    (i < n)%nat /\
    let a := 51 / 100 + e * INR k in
    a <= 1 /\ a <= M i /\ M i < a + e /\ M (S i) < a + 2 * e.
Proof.
  intros M n e Hn He Hbd Hw.
  destruct (oai_exists_small_increment M n (51 / 100) 1 e Hn
              (proj1 (Hbd 0%nat ltac:(lia))) (proj2 (Hbd n ltac:(lia))) ltac:(lra))
    as [i [Hi Hstep]].
  destruct (oai_exists_grid_rounding (51 / 100) (M i) e He (proj1 (Hbd i ltac:(lia))))
    as [k [Hklo Hkhi]].
  exists i, k. split; [exact Hi |].
  split; [pose proof (proj2 (Hbd i ltac:(lia))); lra |].
  exact (oai_buffered_bin_of_rounding (M i) (M (S i)) (51 / 100 + e * INR k) e
           (conj Hklo Hkhi) Hstep).
Qed.

Lemma Rpower_le_mono_exp : forall x a b : R,
  1 < x -> a <= b -> Rpower x a <= Rpower x b.
Proof.
  intros x a b Hx Hab.
  unfold Rpower.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  destruct (Req_dec a b) as [-> | Hne]; [lra | left; apply exp_increasing; nra].
Qed.

Lemma Rpower_exp_le_reg : forall x a b : R,
  1 < x -> Rpower x a <= Rpower x b -> a <= b.
Proof.
  intros x a b Hx Hle.
  destruct (Rle_lt_dec a b) as [H | Hgt]; [exact H |].
  exfalso.
  assert (Hln : 0 < ln x) by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold Rpower in Hle.
  assert (Hlt : exp (b * ln x) < exp (a * ln x)) by (apply exp_increasing; nra).
  lra.
Qed.

Theorem oai_simultaneous_saturation : forall U delta r m eps A B : R,
  1 < U ->
  1 / 50 <= delta ->
  0 <= eps ->
  0 <= A ->
  0 <= B ->
  Rpower U (delta * (r + m) - eps) <= A * B ->
  A <= Rpower U (delta * r + eps) ->
  B <= Rpower U (delta * Rmin m (1 - m) + eps) ->
  m <= 1 / 2 + 75 * eps /\
  Rpower U (delta * r - 2 * eps) <= A /\
  Rpower U (delta * m - 2 * eps) <= B.
Proof.
  intros U delta r m eps A B HU Hd Heps HA HB Hprod HupA HupB.
  assert (HBcoarse : B <= Rpower U (delta * m + eps)).
  { eapply Rle_trans; [exact HupB |].
    apply Rpower_le_mono_exp; [exact HU |].
    pose proof (Rmin_l m (1 - m)). nra. }
  assert (Hpupper : A * B <= Rpower U ((delta * r + eps) + (delta * Rmin m (1 - m) + eps))).
  { rewrite Rpower_add_exp.
    apply Rmult_le_compat; [exact HA | exact HB | exact HupA | exact HupB]. }
  assert (Hexp : delta * (r + m) - eps <= (delta * r + eps) + (delta * Rmin m (1 - m) + eps)).
  { apply (Rpower_exp_le_reg U); [exact HU | eapply Rle_trans; [exact Hprod | exact Hpupper]]. }
  assert (Hm_bd : m <= 1 / 2 + 75 * eps).
  { destruct (Rle_lt_dec m (1 / 2)) as [Hhalf | Hgt]; [lra |].
    rewrite Rmin_right in Hexp by lra.
    assert (Hm0 : 0 <= m - 1 / 2) by lra.
    assert (Hmul : (1 / 50) * (m - 1 / 2) <= delta * (m - 1 / 2)) by nra.
    nra. }
  assert (HlowA : Rpower U (delta * r - 2 * eps) <= A).
  { assert (Hmul : Rpower U (delta * r - 2 * eps) * Rpower U (delta * m + eps) <=
                   A * Rpower U (delta * m + eps)).
    { rewrite <- Rpower_add_exp.
      replace ((delta * r - 2 * eps) + (delta * m + eps))
        with (delta * (r + m) - eps) by ring.
      eapply Rle_trans; [exact Hprod |].
      apply Rmult_le_compat_l; [exact HA | exact HBcoarse]. }
    pose proof (Rpower_pos_local U (delta * m + eps)) as Hpos.
    eapply Rmult_le_reg_r; [exact Hpos | exact Hmul]. }
  assert (HlowB : Rpower U (delta * m - 2 * eps) <= B).
  { assert (Hmul : Rpower U (delta * m - 2 * eps) * Rpower U (delta * r + eps) <=
                   B * Rpower U (delta * r + eps)).
    { rewrite <- Rpower_add_exp.
      replace ((delta * m - 2 * eps) + (delta * r + eps))
        with (delta * (r + m) - eps) by ring.
      eapply Rle_trans; [exact Hprod |].
      rewrite Rmult_comm.
      apply Rmult_le_compat_l; [exact HB | exact HupA]. }
    pose proof (Rpower_pos_local U (delta * r + eps)) as Hpos.
    eapply Rmult_le_reg_r; [exact Hpos | exact Hmul]. }
  exact (conj Hm_bd (conj HlowA HlowB)).
Qed.

Theorem oai_inverse_length_of_saturation : forall r m t eps kappa : R,
  t - kappa <= r + m ->
  m <= 1 / 2 + 75 * eps ->
  t - 1 / 2 - 75 * eps - kappa <= r.
Proof.
  intros r m t eps kappa H1 H2. lra.
Qed.

Theorem oai_complex_simultaneous_saturation : forall (U delta r m eps : R) (M S : C),
  1 < U ->
  1 / 50 <= delta ->
  0 <= eps ->
  Rpower U (delta * (r + m) - eps) <= c_norm2 (c_mul M S) ->
  c_norm2 M <= Rpower U (delta * r + eps) ->
  c_norm2 S <= Rpower U (delta * Rmin m (1 - m) + eps) ->
  m <= 1 / 2 + 75 * eps /\
  Rpower U (delta * r - 2 * eps) <= c_norm2 M /\
  Rpower U (delta * m - 2 * eps) <= c_norm2 S.
Proof.
  intros U delta r m eps M S HU Hd Heps Hprod HupM HupS.
  rewrite c_norm2_mul in Hprod.
  apply (oai_simultaneous_saturation U delta r m eps (c_norm2 M) (c_norm2 S)
           HU Hd Heps (c_norm2_nonneg M) (c_norm2_nonneg S) Hprod HupM HupS).
Qed.

(* ============================================================================
 * Section 3: Abstract 7/8 Margin Contraction & Shifted Probe (-11/16, 3/16)
 *            Bridge to SBP Quasi-RH, Siegel Gap & Multi-Base Rebase
 * ============================================================================ *)

Theorem oai_seven_eighths_of_uniform_margin :
  forall (S : R -> Prop) (beta : R),
    S (1 / 2) ->
    (forall x : R, S x -> x <= beta) ->
    (forall eps : R, 0 < eps -> exists x : R, S x /\ beta - eps < x) ->
    (7 / 8 < beta ->
       exists omega sigma : R,
         0 < omega /\ omega < beta - 7 / 8 /\ 0 < sigma /\
         forall x : R, S x -> x <= beta - continuation_margin beta omega sigma) ->
    beta <= 7 / 8.
Proof.
  intros S beta HS0 Hup Hsup Hbound.
  destruct (Rle_lt_dec beta (7 / 8)) as [Hle | Hgt]; [exact Hle |].
  exfalso.
  destruct (Hbound Hgt) as [omega [sigma [Hw0 [Hw [Hs Hmargin]]]]].
  pose proof (continuation_margin_pos beta omega sigma Hw Hs) as Heps.
  destruct (Hsup (continuation_margin beta omega sigma) Heps) as [x [HSx Hlt]].
  pose proof (Hmargin x HSx) as Hle.
  lra.
Qed.

(** OpenAI's [-11/16]-shifted Chebyshev probe budget at threshold [7/8 + (-11/16) = 3/16]:
      [(1 - 11/16) = 5/16], so [exp ((5/16) * ln X) * |prime_remainder ...| <= C0 * exp ((3/16 + eps) * ln X)]
    is literally [|prime_remainder ...| <= C0 * exp ((- (1/8) + eps) * ln X)], closing
    Dirichlet [L]-nonvanishing, [eta]-nonvanishing on [Re s > 7/8], symmetric strip
    confinement [1/8 <= Re s <= 7/8], and the [(1/8) * ln 3] Siegel gap. *)
Theorem oai_common_probe_budget_closes_quasi_rh_and_siegel :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exp ((5 / 16) * ln (INR X)) *
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
           C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
    (forall s L, 7 / 8 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
    (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
    ((3 <= q)%Z ->
     forall (beta : R) (L : C),
       0 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) (beta, 0)) L ->
       c_is_zero L ->
       (1 / 8) * ln 3 <= (1 - beta) * ln (IZR q)).
Proof.
  intros q phi c_q Hq Hprim Hprobe.
  assert (Hrem : forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
        C0 * exp ((- (1 / 8) + eps) * ln (INR X))).
  { intros eps Heps.
    destruct (Hprobe eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    pose proof (Hbd X HX) as Hx.
    assert (Hpos5 : 0 < exp ((5 / 16) * ln (INR X))) by apply exp_pos.
    apply Rmult_le_reg_l with (exp ((5 / 16) * ln (INR X))); [exact Hpos5 |].
    eapply Rle_trans; [exact Hx |].
    right.
    replace (exp ((5 / 16) * ln (INR X)) * (C0 * exp ((- (1 / 8) + eps) * ln (INR X))))
      with (C0 * (exp ((5 / 16) * ln (INR X)) * exp ((- (1 / 8) + eps) * ln (INR X)))) by ring.
    rewrite <- exp_plus.
    f_equal. f_equal. field. }
  destruct (prime_remainder_7_8_decay_closes_quasi_rh_strip q phi c_q Hq Hprim Hrem)
    as [Hdir [Heta Hconf]].
  split; [exact Hdir | split; [exact Heta | split; [exact Hconf |]]].
  intros Hq3 beta L Hb0 Hb1 Hlim Hz.
  assert (Hble : beta <= 7 / 8).
  { destruct (Rle_lt_dec beta (7 / 8)) as [Hle | Hgt]; [exact Hle |].
    exfalso. exact (Hdir (beta, 0) L ltac:(cbn [fst]; exact Hgt) Hlim Hz). }
  assert (Hln3 : 0 < ln 3) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hln_le : ln 3 <= ln (IZR q)).
  { apply ln_le_compat; [lra | replace 3 with (IZR 3) by (cbn [IZR]; lra); apply IZR_le; exact Hq3]. }
  nra.
Qed.

(** CF-step-error form at the shifted [5/16] / [3/16] probe threshold. *)
Theorem oai_common_probe_cf_step_closes_quasi_rh_and_siegel :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 <= C0 /\
         forall X : nat, (1 <= X)%nat ->
           exists W : CfPrimeStepWitness q c_q X,
             exp ((5 / 16) * ln (INR X)) *
             (cf_scale q c_q X W *
              cf_step_err (cf_a q c_q X W) (cf_b q c_q X W) (cf_K q c_q X W)) <=
             C0 * exp ((3 / 16 + eps) * ln (INR X))) ->
    (forall s L, 7 / 8 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
    (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8) /\
    ((3 <= q)%Z ->
     forall (beta : R) (L : C),
       0 < beta -> beta < 1 ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) (beta, 0)) L ->
       c_is_zero L ->
       (1 / 8) * ln 3 <= (1 - beta) * ln (IZR q)).
Proof.
  intros q phi c_q Hq Hprim Hcf.
  apply (cf_step_7_8_decay_closes_quasi_rh_and_siegel_bound q phi c_q Hq Hprim).
  intros eps Heps.
  destruct (Hcf eps Heps) as [C0 [HC0 Hbd]].
  exists C0; split; [exact HC0 |].
  intros X HX.
  destruct (Hbd X HX) as [W HW].
  exists W.
  assert (Hpos5 : 0 < exp ((5 / 16) * ln (INR X))) by apply exp_pos.
  apply Rmult_le_reg_l with (exp ((5 / 16) * ln (INR X))); [exact Hpos5 |].
  eapply Rle_trans; [exact HW |].
  right.
  replace (exp ((5 / 16) * ln (INR X)) * (C0 * exp ((- (1 / 8) + eps) * ln (INR X))))
    with (C0 * (exp ((5 / 16) * ln (INR X)) * exp ((- (1 / 8) + eps) * ln (INR X)))) by ring.
  rewrite <- exp_plus. f_equal. f_equal. field.
Qed.

(** Composition with [P113b.dkuttaka_nonlinear_rebase_chain_master]:
    under any [k]-step [N13e] signed Kuttaka rebase of positive probe bases [b],
    both the multiplicative product and the linear form in logarithms governing
    dyadic/probe scale exponents remain invariant while [2^k |c_k| <= |c_0|]. *)
Corollary oai_probe_bases_nonlinear_kuttaka_rebase_invar :
  forall (k : nat) (b : dtuple_R) (e : dtuple),
    dtR_pos b ->
    length (dtr_mid b) = length (dt_mid e) ->
    let st := dkuttaka_ext_iter k e in
    let b' := dkuttaka_rebase_chain (dke_chain st) b in
    dt_mprod b' (dke_t st) = dt_mprod b e /\
    dt_log_form b' (dke_t st) = dt_log_form b e /\
    (2 ^ Z.of_nat k * Z.abs (dt_c (dke_t st)) <= Z.abs (dt_c e))%Z.
Proof.
  intros k b e Hpos Hlen st b'.
  destruct (dkuttaka_nonlinear_rebase_chain_master k b e Hpos Hlen)
    as [_ [_ [Hmprod [Hlog [Hhalv _]]]]].
  exact (conj Hmprod (conj Hlog Hhalv)).
Qed.
