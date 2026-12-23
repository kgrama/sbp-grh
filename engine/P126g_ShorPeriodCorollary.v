(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126g_ShorPeriodCorollary.v — Shor's Period-to-Secret Corollary,
 *   Continuous-Line Real Recovery, and Honest R-vs-F_p Lift Obstruction.
 *
 *  Formalizes both halves of the Shor / continuous-line comparison on top of
 *  [P126_GlvEllipticCurve], [P126b_TwoReadingsField], [P126f_PrimeStackGlvIntercept],
 *  and [N30_EllipticLine]:
 *    1. Shor's factoring order-splitting lemma ([shor_order_splits_N]), the
 *       [mod r] offset-read period wrap ([shor_offset_read_period_wrap]), and
 *       the concrete [N = 15, a = 7, m = 2] instance ([shor_15_order_splitting]).
 *    2. Shor's 2D ECDLP period-vector recovery ([shor_2d_period_recovers_secret_k],
 *       [shor_2d_period_from_ec_kernel]), instantiated on [E53] ([n = 17, k = 13],
 *       [(u, v) = (4, 1)] = column 1 of [e53_V]).
 *    3. Continuous-line 1-division scalar recovery on [R]
 *       ([continuous_line_log_recovers_k]).
 *    4. Honest mathematical boundary: concrete [E53] [R]-vs-[F_53] lifting
 *       obstruction ([e53_real_vs_fp_lift_obstruction]) showing that lifting
 *       [(6, 13)] to [E(R)] breaks both the curve equation and the tangent
 *       slope / doubling x-coordinate mod 53.
 *
 *  Scope note: steps (1)-(2) are fast classical post-processing once a period
 *  [r] or kernel vector [(u, v)] is supplied (quantum QFT in Shor's algorithm);
 *  step (3) is exact only on the continuous curve [E(R)]. Classical period-finding
 *  on [E(F_p)] remains open/hard.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00G_ReadingDomains
                        N09a_PrimeSieveLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N19_ResidueModLine N30_EllipticLine
                        P126_GlvEllipticCurve P126f_PrimeStackGlvIntercept.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. SHOR'S FACTORING ORDER-SPLITTING & [mod r] OFFSET-READ PERIOD WRAP     *)
(** ========================================================================= *)

Theorem shor_order_splits_N :
  forall (N a m : Z),
    1 < N ->
    0 < m ->
    res_eq N (a ^ (2 * m)) 1 ->
    ~ res_eq N (a ^ m) 1 ->
    ~ res_eq N (a ^ m) (- 1) ->
    let g1 := Z.gcd (a ^ m - 1) N in
    let g2 := Z.gcd (a ^ m + 1) N in
    (g1 | N) /\ 1 < g1 < N /\ (g2 | N) /\ 1 < g2 < N.
Proof.
  intros N a m HN Hm Hpow Hn1 Hnm1 g1 g2.
  set (x := a ^ m) in *.
  assert (Hdiv_prod : (N | (x - 1) * (x + 1))).
  { apply res_eq_iff_divide in Hpow; [| lia].
    replace (a ^ (2 * m) - 1) with ((x - 1) * (x + 1)) in Hpow.
    - exact Hpow.
    - unfold x.
      replace (2 * m) with (m + m) by ring.
      rewrite Z.pow_add_r by lia.
      ring. }
  assert (Hg1N : (g1 | N)) by apply Z.gcd_divide_r.
  assert (Hg2N : (g2 | N)) by apply Z.gcd_divide_r.
  assert (Hg1_nn : 0 <= g1) by apply Z.gcd_nonneg.
  assert (Hg2_nn : 0 <= g2) by apply Z.gcd_nonneg.
  assert (Hg1_le : g1 <= N) by (apply Z.divide_pos_le; [lia | exact Hg1N]).
  assert (Hg2_le : g2 <= N) by (apply Z.divide_pos_le; [lia | exact Hg2N]).
  assert (Hg1_pos : 0 < g1).
  { destruct (Z.eq_dec g1 0) as [H0 | Hnz]; [| lia].
    rewrite H0 in Hg1N. apply Z.divide_0_l in Hg1N. lia. }
  assert (Hg2_pos : 0 < g2).
  { destruct (Z.eq_dec g2 0) as [H0 | Hnz]; [| lia].
    rewrite H0 in Hg2N. apply Z.divide_0_l in Hg2N. lia. }
  assert (Hg1_gt1 : 1 < g1).
  { destruct (Z.eq_dec g1 1) as [H1 | Hne]; [| lia].
    exfalso; apply Hnm1.
    apply res_eq_iff_divide; [lia |].
    replace (x - - 1) with (x + 1) by ring.
    apply (Z.gauss N (x - 1) (x + 1) Hdiv_prod).
    rewrite Z.gcd_comm. exact H1. }
  assert (Hg2_gt1 : 1 < g2).
  { destruct (Z.eq_dec g2 1) as [H1 | Hne]; [| lia].
    exfalso; apply Hn1.
    apply res_eq_iff_divide; [lia |].
    apply (Z.gauss N (x + 1) (x - 1)).
    - rewrite Z.mul_comm. exact Hdiv_prod.
    - rewrite Z.gcd_comm. exact H1. }
  assert (Hg1_ltN : g1 < N).
  { destruct (Z.eq_dec g1 N) as [Heq | Hne]; [| lia].
    exfalso; apply Hn1.
    apply res_eq_iff_divide; [lia |].
    rewrite <- Heq. apply Z.gcd_divide_l. }
  assert (Hg2_ltN : g2 < N).
  { destruct (Z.eq_dec g2 N) as [Heq | Hne]; [| lia].
    exfalso; apply Hnm1.
    apply res_eq_iff_divide; [lia |].
    replace (x - - 1) with (x + 1) by ring.
    rewrite <- Heq. apply Z.gcd_divide_l. }
  exact (conj Hg1N (conj (conj Hg1_gt1 Hg1_ltN) (conj Hg2N (conj Hg2_gt1 Hg2_ltN)))).
Qed.

Lemma res_eq_pow_nat_one :
  forall (N b : Z) (k : nat),
    1 < N ->
    res_eq N b 1 ->
    res_eq N (b ^ Z.of_nat k) 1.
Proof.
  intros N b k HN Hb.
  induction k as [| k IH].
  - cbn [Z.of_nat Z.pow]. apply res_eq_refl.
  - replace (Z.of_nat (S k)) with (1 + Z.of_nat k) by lia.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    eapply res_eq_trans.
    + exact (res_mul_compat N b 1 (b ^ Z.of_nat k) 1 ltac:(lia) Hb IH).
    + replace (1 * 1) with 1 by ring. apply res_eq_refl.
Qed.

Theorem shor_offset_read_period_wrap :
  forall (N a r x : Z),
    1 < N ->
    0 < r ->
    res_eq N (a ^ r) 1 ->
    0 <= x ->
    res_eq N (a ^ (sbp_mod_g_offset_read r x)) (a ^ x) /\
    sbp_mod_g_offset_read r (line_integrate x (Z.to_nat r)) =
      sbp_mod_g_offset_read r x.
Proof.
  intros N a r x HN Hr Hord Hx.
  split.
  - unfold sbp_mod_g_offset_read, rd_ang_mod.
    pose proof (Z.div_mod x r ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound x r Hr) as [Hmod_lo _].
    assert (Hq_nn : 0 <= x / r) by (apply Z.div_pos; lia).
    set (q := x / r) in *.
    set (rem := x mod r) in *.
    assert (Hpow_eq : a ^ x = (a ^ r) ^ q * a ^ rem).
    { transitivity (a ^ (r * q + rem)); [f_equal; exact Hdm |].
      rewrite Z.pow_add_r by (nia || lia).
      rewrite Z.pow_mul_r by lia.
      reflexivity. }
    assert (Hq_one : res_eq N ((a ^ r) ^ q) 1).
    { rewrite <- (Z2Nat.id q Hq_nn).
      exact (res_eq_pow_nat_one N (a ^ r) (Z.to_nat q) HN Hord). }
    apply res_eq_sym.
    rewrite Hpow_eq.
    eapply res_eq_trans.
    + exact (res_mul_compat N ((a ^ r) ^ q) 1 (a ^ rem) (a ^ rem)
               ltac:(lia) Hq_one (res_eq_refl N _)).
    + rewrite Z.mul_1_l. apply res_eq_refl.
  - unfold sbp_mod_g_offset_read, rd_ang_mod, line_integrate.
    rewrite Z2Nat.id by lia.
    replace (x + r) with (x + 1 * r) by ring.
    exact (Z_mod_plus_full x 1 r).
Qed.

Theorem shor_15_order_splitting :
  let g1 := Z.gcd (7 ^ 2 - 1) 15 in
  let g2 := Z.gcd (7 ^ 2 + 1) 15 in
  g1 = 3 /\ g2 = 5 /\
  (g1 | 15) /\ 1 < g1 < 15 /\ (g2 | 15) /\ 1 < g2 < 15.
Proof.
  cbv zeta.
  assert (Hsplit :
    (Z.gcd (7 ^ 2 - 1) 15 | 15) /\ 1 < Z.gcd (7 ^ 2 - 1) 15 < 15 /\
    (Z.gcd (7 ^ 2 + 1) 15 | 15) /\ 1 < Z.gcd (7 ^ 2 + 1) 15 < 15).
  { apply (shor_order_splits_N 15 7 2 ltac:(lia) ltac:(lia)).
    - unfold res_eq, res_red. reflexivity.
    - unfold res_eq, res_red. cbn. lia.
    - unfold res_eq, res_red. cbn. lia. }
  split; [reflexivity |].
  split; [reflexivity | exact Hsplit].
Qed.

(** ========================================================================= *)
(** 2. SHOR'S 2D ECDLP PERIOD-VECTOR RECOVERY                                 *)
(** ========================================================================= *)

Theorem shor_2d_period_recovers_secret_k :
  forall (n k u v : Z),
    Z.prime n ->
    glv_in_ker n k (u, v) ->
    v mod n <> 0 ->
    res_eq n (- u * kuttaka_mod_inv n v) k /\
    sbp_mod_g_offset_read n (- u * kuttaka_mod_inv n v) =
      sbp_mod_g_offset_read n k.
Proof.
  intros n k u v Hprime Hker Hv_nz.
  assert (Hn_ge2 : 2 <= n) by exact (Z.prime_ge_2 n Hprime).
  assert (Hn_pos : 0 < n) by lia.
  unfold glv_in_ker in Hker; cbn [fst snd] in Hker.
  destruct Hker as [q Hq].
  assert (Hvk : res_eq n (- u) (v * k)).
  { apply res_eq_iff_divide; [exact Hn_pos | exists (- q); lia]. }
  assert (Hinv : res_eq n (v * kuttaka_mod_inv n v) 1)
    by exact (kuttaka_mod_inv_res_eq n v Hprime Hv_nz).
  assert (Hres : res_eq n (- u * kuttaka_mod_inv n v) k).
  { eapply res_eq_trans.
    - exact (res_mul_compat n (- u) (v * k)
               (kuttaka_mod_inv n v) (kuttaka_mod_inv n v)
               Hn_pos Hvk (res_eq_refl n _)).
    - replace (v * k * kuttaka_mod_inv n v)
        with (k * (v * kuttaka_mod_inv n v)) by ring.
      eapply res_eq_trans.
      + exact (res_mul_compat n k k
                 (v * kuttaka_mod_inv n v) 1
                 Hn_pos (res_eq_refl n _) Hinv).
      + rewrite Z.mul_1_r. apply res_eq_refl. }
  split; [exact Hres |].
  unfold sbp_mod_g_offset_read, rd_ang_mod.
  exact Hres.
Qed.

Theorem shor_2d_period_from_ec_kernel :
  forall {G : Type} (grp : AbelianCurveGroup G) (n k u v : Z) (P Q : G),
    0 < n ->
    acg_zmul grp n P = acg_zero G grp ->
    Q = acg_zmul grp k P ->
    glv_in_ker n k (u, v) ->
    acg_add G grp (acg_zmul grp u P) (acg_zmul grp v Q) = acg_zero G grp.
Proof.
  intros G grp n k u v P Q Hn Hord HQ Hker.
  unfold glv_in_ker in Hker; cbn [fst snd] in Hker.
  rewrite HQ, <- acg_zmul_mul, <- acg_zmul_add.
  assert (Hres0 : res_eq n (u + v * k) 0).
  { apply res_eq_iff_divide; [exact Hn |].
    replace (u + v * k - 0) with (u + v * k) by ring.
    exact Hker. }
  rewrite (acg_zmul_mod grp n (u + v * k) 0 P Hn Hord Hres0).
  reflexivity.
Qed.

Lemma Zprime_17 : Z.prime 17.
Proof. exact (proj1 (is_prime_natb_iff_Zprime 17%nat) eq_refl). Qed.

Theorem e53_shor_period_recovers_secret :
  glv_in_ker 17 13 (m11 e53_V, m21 e53_V) /\
  sbp_mod_g_offset_read 17 (- 4 * kuttaka_mod_inv 17 1) = 13.
Proof.
  assert (Hker : glv_in_ker 17 13 (4, 1)).
  { unfold glv_in_ker; cbn [fst snd]. exists 1; ring. }
  split.
  - unfold e53_V; cbn [m11 m21]. exact Hker.
  - destruct (shor_2d_period_recovers_secret_k 17 13 4 1 Zprime_17 Hker
                ltac:(rewrite Z.mod_small by lia; lia)) as [_ Hread].
    cbn [Z.opp] in Hread.
    rewrite Hread.
    unfold sbp_mod_g_offset_read, rd_ang_mod.
    exact (Z.mod_small 13 17 ltac:(lia)).
Qed.

(** ========================================================================= *)
(** 3. CONTINUOUS-LINE 1-DIVISION SCALAR RECOVERY ON [R]                      *)
(** ========================================================================= *)

Theorem continuous_line_log_recovers_k :
  forall (u_P u_Q Omega : R) (k m : Z),
    (u_P <> 0)%R ->
    u_Q = (IZR k * u_P + IZR m * Omega)%R ->
    ((u_Q - IZR m * Omega) / u_P = IZR k)%R /\
    (m = 0 -> (u_Q / u_P = IZR k)%R).
Proof.
  intros u_P u_Q Omega k m HuP HuQ.
  split.
  - rewrite HuQ. field. exact HuP.
  - intro Hm. subst m. rewrite HuQ; cbn [IZR]. field. exact HuP.
Qed.

(** ========================================================================= *)
(** 4. HONEST CONCRETE [E53] [R]-VS-[F_53] LIFTING OBSTRUCTION                *)
(** ========================================================================= *)

Definition e53_real : EllipticCurveR.
Proof.
  refine (mk_ec 1%R 0%R _).
  lra.
Defined.

Theorem e53_real_vs_fp_lift_obstruction :
  ec_j_inv e53_real = 1728%R /\
  res_eq 53 (13 * 13) (6 * 6 * 6 + 6) /\
  ~ ec_on_curve e53_real (ECAff (IZR 6) (IZR 13)) /\
  (IZR 13 * IZR 13 <> IZR 6 * IZR 6 * IZR 6 + IZR 6)%R /\
  (res_eq 53 (26 * 47) 109 /\ res_eq 53 (47 * 47 - 12) 24) /\
  (((109 / 26) * (109 / 26) - 12 <> 24)%R).
Proof.
  split.
  - unfold ec_j_inv, ec_disc, e53_real; cbn [ec_A ec_B]. lra.
  - split.
    + apply res_eq_iff_divide; [lia | exists (- 1); ring].
    + split.
      * unfold ec_on_curve, e53_real; cbn [ec_A ec_B]. lra.
      * split.
        -- lra.
        -- split.
           ++ split; apply res_eq_iff_divide; [lia | exists 21; ring | lia | exists 41; ring].
           ++ lra.
Qed.
