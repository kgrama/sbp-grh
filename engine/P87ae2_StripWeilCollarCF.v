(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ae2_StripWeilCollarCF.v — Two-Sided Ramanujan CF Bracket, 3-4-1
 *   Phase Positivity, Idele-Spectral Weil Bridge, Outer Mobius Un_cv & Polylog
 *   Zero-Free Collar CF (Sections 5–9 of P87ae)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine
                        N13_SignedCFLine
                        N23_IdeleNormLine
                        N24_ExplicitSpectralLine
                        P00R_CylinderEquivalence
                        P02b_PrimePositionCylinder
                        P03d_PrimeKuttakaCF
                        P03f_ClosedSurfaceConsolidation
                        P85d_HeterodyneDifference
                        P85e_EulerSieve
                        P85f_ComplexDirichlet
                        P87c_PsiEtaModular
                        P87h_EulerPhasePositivity
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ae1_EulerWallisKuttaka.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. TWO-SIDED RAMANUJAN CF BRACKET (het_sum_u LOWER / het_diff_u UPPER)    *)
(** ========================================================================= *)

(** Local two-sided Ramanujan Cayley bracket for every prime `p` and every
    complex `(sg, t)` with `0 < sg`:
      `(1 - w_p) / (1 + w_p) <= |euler_factor p (sg, t)| <= (1 + u_p) / (1 - u_p)`
    where `w_p = het_sum_u (sg * ln p) in (0, 1/3)` and
          `u_p = het_diff_u (sg * ln p) in (0, 1)`. *)
Theorem euler_factor_strip_two_sided_bound : forall p sg t,
  is_prime_natb p = true -> 0 < sg ->
  let psi := euler_phase p sg in
  let w := het_sum_u psi in
  let u := het_diff_u psi in
  0 < w /\ w < 1 / 3 /\
  0 < u /\ u < 1 /\
  (1 - w) / (1 + w) <= c_abs (euler_factor p (sg, t)) /\
  c_abs (euler_factor p (sg, t)) <= (1 + u) / (1 - u).
Proof.
  intros p sg t Hp Hsg psi w u.
  pose proof (euler_phase_pos p sg Hp Hsg) as Hpsi.
  fold psi in Hpsi.
  destruct (het_cayley_in_unit_open psi Hpsi) as [Hw0 [Hw1 [Hu0 Hu1]]].
  fold w u in Hw0, Hw1, Hu0, Hu1.
  destruct (euler_factor_strip_modulus_bound p sg t Hp Hsg)
    as [Hden_nz [_ [Hef_pos Hef_hi]]].
  fold psi u in Hef_hi.
  assert (He_pos : 0 < exp (- psi)) by apply exp_pos.
  assert (Habs_p : c_abs (nat_cpow_neg p (sg, t)) = exp (- psi)).
  { rewrite nat_cpow_neg_abs; cbn [fst]. unfold psi, euler_phase; f_equal; ring. }
  assert (Habs_one : c_abs c_one = 1).
  { unfold c_abs, c_norm2, c_one; cbn [fst snd].
    replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1. }
  assert (Hden_hi : c_abs (c_sub c_one (nat_cpow_neg p (sg, t))) <= 1 + exp (- psi)).
  { replace (c_sub c_one (nat_cpow_neg p (sg, t)))
      with (c_add c_one (c_sub c_zero (nat_cpow_neg p (sg, t))))
      by (destruct (nat_cpow_neg p (sg, t)) as [a b];
          unfold c_add, c_sub, c_one, c_zero; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang |].
    replace (c_abs (c_sub c_zero (nat_cpow_neg p (sg, t))))
      with (c_abs (nat_cpow_neg p (sg, t)))
      by (destruct (nat_cpow_neg p (sg, t)) as [a b];
          unfold c_abs, c_norm2, c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    rewrite Habs_one, Habs_p. lra. }
  assert (Hden_pos : 0 < c_abs (c_sub c_one (nat_cpow_neg p (sg, t)))).
  { pose proof (c_abs_nonneg (c_sub c_one (nat_cpow_neg p (sg, t)))) as Hnn.
    destruct Hnn as [Hp0 | Heq]; [exact Hp0 |].
    exfalso. apply Hden_nz.
    apply (proj2 (proj2 (c_is_zero_iff_norm _))). symmetry; exact Heq. }
  assert (Hsum_cay : / (1 + exp (- psi)) = (1 - w) / (1 + w)).
  { unfold w, het_sum_u. field; lra. }
  assert (Hlo : (1 - w) / (1 + w) <= c_abs (euler_factor p (sg, t))).
  { unfold euler_factor. rewrite c_abs_inv_eq by exact Hden_nz.
    rewrite <- Hsum_cay. apply Rinv_le_contravar; assumption. }
  repeat split; assumption.
Qed.

(** Sum of the Cayley-Ramanujan lower-envelope log factors over `ps`. *)
Definition log_euler_lower (ps : list nat) (sg : R) : R :=
  fold_right
    (fun p acc =>
       let w := het_sum_u (euler_phase p sg) in
       ln ((1 + w) / (1 - w)) + acc)
    0 ps.

Theorem euler_partial_strip_two_sided_bracket : forall ps sg t,
  PrimeDescList ps -> 0 < sg ->
  0 <= log_euler_lower ps sg /\
  exp (- log_euler_lower ps sg) <= c_abs (euler_partial ps (sg, t)) /\
  c_abs (euler_partial ps (sg, t)) <= exp (log_euler_partial ps sg).
Proof.
  intros ps sg t Hps Hsg.
  assert (Hlo : 0 <= log_euler_lower ps sg /\
                exp (- log_euler_lower ps sg) <= c_abs (euler_partial ps (sg, t))).
  { induction Hps as [| p rest Hp _ _ IH].
    - cbn [euler_partial log_euler_lower fold_right].
      replace (- 0) with 0 by ring. rewrite exp_0.
      unfold c_abs, c_norm2, c_one; cbn [fst snd].
      replace (1 * 1 + 0 * 0) with 1 by ring. rewrite sqrt_1. lra.
    - destruct IH as [Hrest_nn Hrest_lo].
      destruct (euler_factor_strip_two_sided_bound p sg t Hp Hsg)
        as [Hw0 [Hw1 [_ [_ [Hp_lo _]]]]].
      change (euler_partial (p :: rest) (sg, t))
        with (c_mul (euler_factor p (sg, t)) (euler_partial rest (sg, t))).
      change (log_euler_lower (p :: rest) sg)
        with (ln ((1 + het_sum_u (euler_phase p sg)) / (1 - het_sum_u (euler_phase p sg)))
              + log_euler_lower rest sg).
      set (w := het_sum_u (euler_phase p sg)) in *.
      assert (Hln_pos : 0 < ln ((1 + w) / (1 - w))).
      { rewrite <- ln_1. apply ln_increasing; [lra |].
        apply (Rmult_lt_reg_r (1 - w)); [lra |].
        replace ((1 + w) / (1 - w) * (1 - w)) with (1 + w) by (field; lra). lra. }
      split; [lra |].
      rewrite c_abs_mul.
      replace (- (ln ((1 + w) / (1 - w)) + log_euler_lower rest sg))
        with (- ln ((1 + w) / (1 - w)) + - log_euler_lower rest sg) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln by (apply Rdiv_lt_0_compat; lra).
      replace (/ ((1 + w) / (1 - w))) with ((1 - w) / (1 + w)) by (field; lra).
      apply Rmult_le_compat; try lra.
      + left; apply Rdiv_lt_0_compat; lra.
      + left; apply exp_pos. }
  destruct (euler_partial_strip_envelope ps sg t Hps Hsg) as [_ [_ Hhi]].
  destruct Hlo as [Hnn Hlow].
  repeat split; assumption.
Qed.

Lemma log_euler_lower_pos_ge_2 : forall P sg,
  (2 <= P)%nat -> 0 < sg ->
  0 < log_euler_lower (primes_up_to P) sg.
Proof.
  intros P sg HP Hsg.
  assert (Haux : forall ps, PrimeDescList ps -> (exists p, In p ps) ->
    0 < log_euler_lower ps sg).
  { intros ps Hps. induction Hps as [| p rest Hp _ Hrest IH]; intros [q Hq].
    - contradiction.
    - change (log_euler_lower (p :: rest) sg)
        with (ln ((1 + het_sum_u (euler_phase p sg)) / (1 - het_sum_u (euler_phase p sg)))
              + log_euler_lower rest sg).
      pose proof (euler_phase_pos p sg Hp Hsg) as Hpsi.
      destruct (het_cayley_in_unit_open _ Hpsi) as [Hw0 [Hw1 _]].
      destruct (euler_partial_strip_two_sided_bracket rest sg 0 Hrest Hsg) as [Hrest_nn _].
      set (w := het_sum_u (euler_phase p sg)) in *.
      assert (Hln_pos : 0 < ln ((1 + w) / (1 - w))).
      { rewrite <- ln_1. apply ln_increasing; [lra |].
        apply (Rmult_lt_reg_r (1 - w)); [lra |].
        replace ((1 + w) / (1 - w) * (1 - w)) with (1 + w) by (field; lra). lra. }
      lra. }
  apply Haux; [apply primes_up_to_PrimeDescList |].
  exists 2%nat. apply In_primes_up_to. split; [reflexivity | exact HP].
Qed.

(** Full two-sided Ramanujan CF bracket for every `0 < sg`, `t : R`, `P >= 2`,
    and CF depth `k`: both the lower (`het_sum_u`) and upper (`het_diff_u`)
    envelopes are strictly positive and drive non-railing Ramanujan `exp` CF
    Euler-Wallis transfer chains with exact `P87t` error bounds. *)
Theorem euler_partial_two_sided_ramanujan_cf : forall sg t P k,
  0 < sg -> (2 <= P)%nat ->
  let L_lo := log_euler_lower (primes_up_to P) sg in
  let L_hi := log_euler_partial (primes_up_to P) sg in
  0 < L_lo /\ 0 < L_hi /\
  exp (- L_lo) <= c_abs (euler_partial (primes_up_to P) (sg, t)) /\
  c_abs (euler_partial (primes_up_to P) (sg, t)) <= exp L_hi /\
  (* Lower-envelope Ramanujan exp CF never rails + exact P87t error bound *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) <> 0 /\
  Rabs (rm12 (ew_chain (ram_exp_a L_lo) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a L_lo) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a L_lo) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)) /\
  (* Upper-envelope Ramanujan exp CF never rails + exact P87t error bound *)
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) <> 0 /\
  Rabs (rm12 (ew_chain (ram_exp_a L_hi) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a L_hi) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)).
Proof.
  intros sg t P k Hsg HP L_lo L_hi.
  pose proof (log_euler_lower_pos_ge_2 P sg HP Hsg) as Hlo_pos.
  pose proof (log_euler_partial_pos_ge_2 P sg HP Hsg) as Hhi_pos.
  fold L_lo in Hlo_pos. fold L_hi in Hhi_pos.
  destruct (euler_partial_strip_two_sided_bracket (primes_up_to P) sg t
              (primes_up_to_PrimeDescList P) Hsg) as [_ [Hlo Hhi]].
  fold L_lo in Hlo. fold L_hi in Hhi.
  destruct (ew_chain_cols_exact (ram_exp_a L_lo) ram_exp_b k) as [Hlp [Hlq _]].
  destruct (ew_chain_cols_exact (ram_exp_a L_lo) ram_exp_b (S k)) as [Hlp1 [Hlq1 _]].
  destruct (het_exp_cf_never_rails L_lo k ltac:(lra)) as [_ [Hlqle [Hlqnz Hlerr]]].
  destruct (ew_chain_cols_exact (ram_exp_a L_hi) ram_exp_b k) as [Hhp [Hhq _]].
  destruct (ew_chain_cols_exact (ram_exp_a L_hi) ram_exp_b (S k)) as [Hhp1 [Hhq1 _]].
  destruct (het_exp_cf_never_rails L_hi k ltac:(lra)) as [_ [Hhqle [Hhqnz Hherr]]].
  repeat split;
    try assumption;
    try (rewrite Hlq; assumption);
    try (rewrite Hhq; assumption).
  - rewrite Hlp1, Hlq1, Hlp, Hlq; exact Hlerr.
  - rewrite Hhp1, Hhq1, Hhp, Hhq; exact Hherr.
Qed.

(** ========================================================================= *)
(** 6. CRITICAL-STRIP 3-4-1 PHASE POSITIVITY ON FINITE EULER PRODUCTS         *)
(** ========================================================================= *)

(** Extends `P87h.euler_factor_341_ge_1` from `1 < sg` to ALL `0 < sg`
    (covering the entire open critical strip `0 < sg < 1`), keeping the
    exact prime phases `cos (theta * ln p)` via `P87h.poly_341_le_1`. *)
Theorem euler_factor_341_ge_1_re_pos : forall p sg theta,
  (2 <= p)%nat -> 0 < sg ->
  1 <= pow (c_abs (euler_factor p (sg, 0))) 3 *
       pow (c_abs (euler_factor p (sg, theta))) 4 *
       c_abs (euler_factor p (sg, 2 * theta)).
Proof.
  intros p sg theta Hp Hsg.
  set (r := exp (- sg * ln (INR p))).
  set (phi := - theta * ln (INR p)).
  assert (HpR : 2 <= INR p) by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hp).
  assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; nra).
  assert (Hnorm_eq : forall a,
    c_norm2 (c_sub c_one (nat_cpow_neg p (sg, a))) =
    1 - 2 * r * cos (- a * ln (INR p)) + r * r).
  { intros a. unfold c_norm2, c_sub, c_one, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR p)) (- a * ln (INR p))) as [Hre Him].
    rewrite Hre, Him. fold r.
    pose proof (sin2_cos2 (- a * ln (INR p))) as Hsc; unfold Rsqr in Hsc.
    replace ((1 - r * cos (- a * ln (INR p))) * (1 - r * cos (- a * ln (INR p))) +
             (0 - r * sin (- a * ln (INR p))) * (0 - r * sin (- a * ln (INR p))))
      with (1 - 2 * r * cos (- a * ln (INR p)) +
            r * r * (sin (- a * ln (INR p)) * sin (- a * ln (INR p)) +
                     cos (- a * ln (INR p)) * cos (- a * ln (INR p)))) by ring.
    rewrite Hsc; ring. }
  assert (Hinv_abs : forall a,
    c_abs (euler_factor p (sg, a)) = / sqrt (1 - 2 * r * cos (- a * ln (INR p)) + r * r)).
  { intros a. unfold euler_factor, c_abs, c_inv, c_norm2; cbn [fst snd].
    set (d := c_norm2 (c_sub c_one (nat_cpow_neg p (sg, a)))).
    assert (Hd_eq : d = 1 - 2 * r * cos (- a * ln (INR p)) + r * r) by apply Hnorm_eq.
    assert (Hd_pos : 0 < d) by (rewrite Hd_eq; apply quad_denom_pos; lra).
    destruct (c_sub c_one (nat_cpow_neg p (sg, a))) as [u v] eqn:Ez; cbn [fst snd].
    assert (Huv : u * u + v * v = d) by (unfold d, c_norm2; cbn [fst snd]; reflexivity).
    assert (Harg : u / (u * u + v * v) * (u / (u * u + v * v)) +
                   - v / (u * u + v * v) * (- v / (u * u + v * v)) = / d).
    { rewrite Huv. replace (u / d * (u / d) + - v / d * (- v / d))
        with ((u * u + v * v) / (d * d)) by (field; lra).
      rewrite Huv; field; lra. }
    rewrite Harg, sqrt_inv by exact Hd_pos. rewrite Hd_eq. reflexivity. }
  rewrite !Hinv_abs.
  replace (- 0 * ln (INR p)) with 0 by ring.
  rewrite cos_0.
  replace (1 - 2 * r * 1 + r * r) with ((1 - r) * (1 - r)) by ring.
  replace (- (2 * theta) * ln (INR p)) with (2 * phi) by (unfold phi; ring).
  fold phi.
  pose proof (poly_341_le_1 r phi ltac:(lra)) as Hpoly.
  assert (Hs0 : 0 < sqrt ((1 - r) * (1 - r))) by (apply sqrt_lt_R0; nra).
  assert (Hs1 : 0 < sqrt (1 - 2 * r * cos phi + r * r)) by (apply sqrt_lt_R0; apply quad_denom_pos; lra).
  assert (Hs2 : 0 < sqrt (1 - 2 * r * cos (2 * phi) + r * r)) by (apply sqrt_lt_R0; apply quad_denom_pos; lra).
  set (s0 := sqrt ((1 - r) * (1 - r))).
  set (s1 := sqrt (1 - 2 * r * cos phi + r * r)).
  set (s2 := sqrt (1 - 2 * r * cos (2 * phi) + r * r)).
  fold s0 in Hs0; fold s1 in Hs1; fold s2 in Hs2.
  assert (Hsq : (pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2) <= 1).
  { replace ((pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2))
      with (pow (s0 * s0) 3 * pow (s1 * s1) 4 * (s2 * s2)) by (simpl; ring).
    unfold s0, s1, s2; rewrite !sqrt_sqrt; [exact Hpoly | | |].
    - left; apply quad_denom_pos; lra.
    - left; apply quad_denom_pos; lra.
    - nra. }
  assert (Hp_pos : 0 < pow s0 3 * pow s1 4 * s2).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; apply pow_lt; assumption | exact Hs2]. }
  assert (Hprod_le1 : pow s0 3 * pow s1 4 * s2 <= 1) by nra.
  assert (Hinv_eq :
    pow (/ s0) 3 * pow (/ s1) 4 * / s2 = / (pow s0 3 * pow s1 4 * s2)).
  { simpl. field. repeat split; lra. }
  rewrite Hinv_eq.
  apply (Rmult_le_reg_r (pow s0 3 * pow s1 4 * s2)); [exact Hp_pos |].
  rewrite Rinv_l by lra. lra.
Qed.

Theorem euler_partial_341_ge_1_re_pos : forall ps sg theta,
  Forall (fun p => (2 <= p)%nat) ps -> 0 < sg ->
  1 <= pow (c_abs (euler_partial ps (sg, 0))) 3 *
       pow (c_abs (euler_partial ps (sg, theta))) 4 *
       c_abs (euler_partial ps (sg, 2 * theta)).
Proof.
  intros ps sg theta Hall Hsg.
  induction Hall as [| p ps' Hp Hall' IH]; cbn [euler_partial fold_right].
  - unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring. rewrite sqrt_1; lra.
  - rewrite !c_abs_mul.
    pose proof (euler_factor_341_ge_1_re_pos p sg theta Hp Hsg) as Hf.
    replace (pow (c_abs (euler_factor p (sg, 0)) * c_abs (euler_partial ps' (sg, 0))) 3 *
             pow (c_abs (euler_factor p (sg, theta)) * c_abs (euler_partial ps' (sg, theta))) 4 *
             (c_abs (euler_factor p (sg, 2 * theta)) * c_abs (euler_partial ps' (sg, 2 * theta))))
      with ((pow (c_abs (euler_factor p (sg, 0))) 3 *
             pow (c_abs (euler_factor p (sg, theta))) 4 *
             c_abs (euler_factor p (sg, 2 * theta))) *
            (pow (c_abs (euler_partial ps' (sg, 0))) 3 *
             pow (c_abs (euler_partial ps' (sg, theta))) 4 *
             c_abs (euler_partial ps' (sg, 2 * theta)))) by (simpl; ring).
    fold (euler_partial ps' (sg, 0)) (euler_partial ps' (sg, theta)) (euler_partial ps' (sg, 2 * theta)) in *.
    nra.
Qed.

(** Wired into the Ramanujan Cayley-log Euler product across ALL `0 < sg`
    (including the entire critical strip `0 < sg < 1`):
    the 3-4-1 phase-positive product stays uniformly `>= 1` for EVERY cutoff
    `P >= 2`, with the zero-phase factor equal to `exp (log_euler_partial)`
    and non-railing Ramanujan `exp` CF `ew_chain`. *)
Theorem euler_partial_strip_341_ramanujan_cf : forall sg theta P k,
  0 < sg -> (2 <= P)%nat ->
  let ps := primes_up_to P in
  let L_hi := log_euler_partial ps sg in
  1 <= pow (exp L_hi) 3 *
       pow (c_abs (euler_partial ps (sg, theta))) 4 *
       c_abs (euler_partial ps (sg, 2 * theta)) /\
  0 < L_hi /\
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) <> 0.
Proof.
  intros sg theta P k Hsg HP ps L_hi.
  pose proof (euler_partial_341_ge_1_re_pos ps sg theta (primes_up_to_ge_2 P) Hsg) as H341.
  destruct (euler_partial_real_eq_exp_cayley ps sg (primes_up_to_PrimeDescList P) Hsg)
    as [Him [Hre_pos [Hexp _]]].
  assert (Habs0 : c_abs (euler_partial ps (sg, 0)) = exp L_hi).
  { unfold c_abs, c_norm2. fold L_hi in Hexp. rewrite Him, Hexp.
    replace (exp L_hi * exp L_hi + 0 * 0) with (exp L_hi * exp L_hi) by ring.
    apply sqrt_square; left; apply exp_pos. }
  rewrite Habs0 in H341.
  pose proof (log_euler_partial_pos_ge_2 P sg HP Hsg) as HLpos.
  fold ps L_hi in HLpos.
  destruct (ew_chain_cols_exact (ram_exp_a L_hi) ram_exp_b k) as [_ [Hq _]].
  destruct (het_exp_cf_never_rails L_hi k ltac:(lra)) as [_ [Hqle [Hqnz _]]].
  repeat split; [exact H341 | exact HLpos | rewrite Hq; exact Hqle | rewrite Hq; exact Hqnz].
Qed.

(** ========================================================================= *)
(** 7. N23 / N24 / P03f IDELE-NORM, EXPLICIT-FORMULA & S^2 PRIME-SPIRAL BRIDGE *)
(** ========================================================================= *)

(** Connects the two-sided Ramanujan CF bracket and critical-strip 3-4-1 phase
    positivity directly to:
    - [N23_IdeleNormLine]: principal idele collapse onto [0] / [1] and
      two-sided exponential idele-norm sandwich;
    - [N24_ExplicitSpectralLine]: even reflection symmetry and L-infinity
      weight-sum bound of [weil_prime_sum];
    - [P03f_ClosedSurfaceConsolidation]: the [pp_to_S2] prime-position spiral
      placing every prime [p in primes_up_to P] strictly in the northern
      hemisphere [0 < Z < 1] of [S^2]. *)
Theorem euler_ramanujan_idele_spectral_bridge : forall sg theta P k,
  0 < sg -> (2 <= P)%nat ->
  let ps := primes_up_to P in
  let L_lo := log_euler_lower ps sg in
  let L_hi := log_euler_partial ps sg in
  (0 < L_lo /\ 0 < L_hi /\
   exp (- L_lo) <= c_abs (euler_partial ps (sg, theta)) /\
   c_abs (euler_partial ps (sg, theta)) <= exp L_hi /\
   Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) /\
   rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) <> 0 /\
   Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /\
   rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) <> 0) /\
  (1 <= pow (exp L_hi) 3 *
        pow (c_abs (euler_partial ps (sg, theta))) 4 *
        c_abs (euler_partial ps (sg, 2 * theta))) /\
  (forall xs : list (nat * Z),
     idele_log_norm (idele_principal xs) = 0 /\
     idele_norm (idele_principal xs) = 1) /\
  (forall a : finite_idele,
     exp (- idele_total_norm a) <= idele_norm a <= exp (idele_total_norm a)) /\
  (forall (f : R -> R) (X : nat),
     weil_prime_sum (fun x => f (- x)) X = weil_prime_sum f X) /\
  (forall (f : R -> R) (M : R) (X : nat),
     0 <= M ->
     (forall x, Rabs (f x) <= M) ->
     Rabs (weil_prime_sum f X) <= 2 * M * weil_prime_weight_sum X) /\
  (forall lnB, lnB <> 0 ->
     pp_to_S2 lnB 1%nat = (1, 0, 0) /\
     Forall (fun p => let '(_, _, Z) := pp_to_S2 lnB p in 0 < Z /\ Z < 1) ps).
Proof.
  intros sg theta P k Hsg HP ps L_lo L_hi.
  destruct (euler_partial_two_sided_ramanujan_cf sg theta P k Hsg HP)
    as [Hlo_pos [Hhi_pos [Hlo [Hhi [Hlo_q [Hlo_nz [_ [Hhi_q [Hhi_nz _]]]]]]]]].
  destruct (euler_partial_strip_341_ramanujan_cf sg theta P k Hsg HP)
    as [H341 _].
  destruct idele_and_spectral_collapse_consolidation
    as [Hprin [_ [Hsand [_ [Hweil_sym [Hweil_bd _]]]]]].
  destruct s2_unified_cylinder_closure as [_ [_ [_ [Hpp _]]]].
  split; [repeat split; assumption |].
  split; [exact H341 |].
  split; [exact Hprin |].
  split; [exact Hsand |].
  split; [exact Hweil_sym |].
  split; [exact Hweil_bd |].
  intros lnB HlnB.
  destruct (Hpp lnB HlnB) as [H1 Hnorth].
  split; [exact H1 |].
  pose proof (primes_up_to_ge_2 P) as Hge2.
  fold ps in Hge2.
  induction Hge2 as [| p rest Hp _ IH]; constructor; [exact (Hnorth p Hp) | exact IH].
Qed.

(** ========================================================================= *)
(** 7. KUTTAKA / RAMANUJAN CF WEIL POSITIVITY WIRED TO THE EULER PRODUCT      *)
(** ========================================================================= *)

Lemma ew_chain_ram_exp_det_sq_pos : forall L k,
  L <> 0 ->
  0 < rmat2_det (ew_chain (ram_exp_a L) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a L) ram_exp_b k).
Proof.
  intros L k HL.
  rewrite ew_chain_det_exact.
  assert (Hpow_sq : pow (- 1) k * pow (- 1) k = 1).
  { clear. induction k as [| k' IH]; cbn [pow]; [ring |].
    replace (- 1 * pow (- 1) k' * (- 1 * pow (- 1) k'))
      with (pow (- 1) k' * pow (- 1) k') by ring. exact IH. }
  assert (Ha_pos : forall j, (1 <= j)%nat -> 0 < ram_exp_a L j).
  { intros j _. unfold ram_exp_a.
    destruct (Rtotal_order L 0) as [Hlt | [Heq | Hgt]]; [nra | contradiction | nra]. }
  pose proof (Rprod_from1_pos (ram_exp_a L) k Ha_pos) as Hprod_pos.
  replace (pow (- 1) k * Rprod_from1 (ram_exp_a L) k *
           (pow (- 1) k * Rprod_from1 (ram_exp_a L) k))
    with ((pow (- 1) k * pow (- 1) k) *
          (Rprod_from1 (ram_exp_a L) k * Rprod_from1 (ram_exp_a L) k)) by ring.
  rewrite Hpow_sq. nra.
Qed.

(** Kuttaka / Ramanujan CF Weil Positivity wired directly to the finite Euler
    product across ALL `0 < sg`, `theta : R`, `P >= 2`, CF depth `k`, `X : nat`:
      1. Strictly positive Euler-Wallis transfer-matrix Weil energy
         `0 < det(ew_chain)^2` on BOTH `L_lo` (`het_sum_u`) and `L_hi` (`het_diff_u`).
      2. Exact unimodular Kuttaka prime-line norm-1: `det(prime_line_kuttaka_prod)^2 = 1`.
      3. Non-negative CF-convergent + prime-power Weil quadratic positivity
         `0 <= spec_quad_sum (C_lo :: C_hi :: cs) + weil_prime_sum (f^2) X`,
         plus L-infinity bound `<= 2 * M^2 * weil_prime_weight_sum X`.
      4. Two-sided Ramanujan CF bracket and 3-4-1 phase-positivity bound. *)
Theorem euler_cf_kuttaka_weil_positivity :
  forall sg theta (P k X : nat) (cs : list R) (f : R -> R),
  0 < sg -> (2 <= P)%nat ->
  let ps := primes_up_to P in
  let L_lo := log_euler_lower ps sg in
  let L_hi := log_euler_partial ps sg in
  let C_lo := rm12 (ew_chain (ram_exp_a L_lo) ram_exp_b k) /
              rm22 (ew_chain (ram_exp_a L_lo) ram_exp_b k) in
  let C_hi := rm12 (ew_chain (ram_exp_a L_hi) ram_exp_b k) /
              rm22 (ew_chain (ram_exp_a L_hi) ram_exp_b k) in
  (* 1. Strictly positive Ramanujan exp CF Euler-Wallis determinant-squared *)
  0 < rmat2_det (ew_chain (ram_exp_a L_lo) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a L_lo) ram_exp_b k) /\
  0 < rmat2_det (ew_chain (ram_exp_a L_hi) ram_exp_b k) *
      rmat2_det (ew_chain (ram_exp_a L_hi) ram_exp_b k) /\
  (* 2. Exact prime-line Kuttaka unimodular det^2 = 1 *)
  IZR (mat2_det (prime_line_kuttaka_prod ps)) *
    IZR (mat2_det (prime_line_kuttaka_prod ps)) = 1 /\
  (* 3. CF-weighted spectral + prime-power Weil positivity *)
  0 <= spec_quad_sum (C_lo :: C_hi :: cs) +
       weil_prime_sum (fun x => f x * f x) X /\
  (forall M, 0 <= M -> (forall x, Rabs (f x) <= M) ->
     weil_prime_sum (fun x => f x * f x) X <=
       2 * (M * M) * weil_prime_weight_sum X) /\
  (* 4. Two-sided Ramanujan CF bracket & 3-4-1 phase positivity *)
  exp (- L_lo) <= c_abs (euler_partial ps (sg, theta)) /\
  c_abs (euler_partial ps (sg, theta)) <= exp L_hi /\
  1 <= pow (exp L_hi) 3 *
       pow (c_abs (euler_partial ps (sg, theta))) 4 *
       c_abs (euler_partial ps (sg, 2 * theta)).
Proof.
  intros sg theta P k X cs f Hsg HP ps L_lo L_hi C_lo C_hi.
  destruct (euler_partial_two_sided_ramanujan_cf sg theta P k Hsg HP)
    as [Hlo_pos [Hhi_pos [Hlo [Hhi _]]]].
  destruct (euler_partial_strip_341_ramanujan_cf sg theta P k Hsg HP)
    as [H341 _].
  fold ps L_lo L_hi in Hlo_pos, Hhi_pos, Hlo, Hhi, H341.
  pose proof (ew_chain_ram_exp_det_sq_pos L_lo k ltac:(lra)) as Hd_lo.
  pose proof (ew_chain_ram_exp_det_sq_pos L_hi k ltac:(lra)) as Hd_hi.
  assert (Hkut1 : IZR (mat2_det (prime_line_kuttaka_prod ps)) *
                  IZR (mat2_det (prime_line_kuttaka_prod ps)) = 1).
  { rewrite prime_line_kuttaka_det, <- mult_IZR, Z_neg1_pow_sq. reflexivity. }
  pose proof (spec_quad_sum_nonneg (C_lo :: C_hi :: cs)) as Hq.
  pose proof (weil_prime_sq_nonneg f X) as Hw.
  split; [exact Hd_lo |].
  split; [exact Hd_hi |].
  split; [exact Hkut1 |].
  split; [lra |].
  split; [intros M HM Hf; exact (proj2 (weil_prime_sq_abs_bound f M X HM Hf)) |].
  repeat split; assumption.
Qed.

(** ========================================================================= *)
(** 8. EXACT OUTER MOBIUS Un_cv CONVERGENCE TO THE FINITE EULER PRODUCT       *)
(**    AND DISAMBIGUATED PRIME-LIST KUTTAKA PRODUCT                           *)
(** ========================================================================= *)

(** Connects the outer Mobius transform [ram_exp_mobius] of Ramanujan's `exp`
    continued fraction directly via [Un_cv] to BOTH envelopes of the finite
    Euler product [E_P(sg + i*theta)], discharges [ram_ln] monotonicity
    unconditionally for every prime factor, and explicitly disambiguates
    [P85e_EulerSieve.primes_up_to] (descending) vs
    [P02b_PrimePositionCylinder.primes_up_to] (ascending). *)
Theorem euler_partial_mobius_cf_converges_exact :
  forall (sg theta : R) (P : nat),
  0 < sg -> (2 <= P)%nat ->
  let ps_desc := P85e_EulerSieve.primes_up_to P in
  let ps_asc  := P02b_PrimePositionCylinder.primes_up_to P in
  let L_hi := log_euler_partial ps_desc sg in
  let L_lo := log_euler_lower ps_desc sg in
  (* 1. Exact Un_cv convergence of Ramanujan outer Mobius CF to the real Euler
        product E_P(sg) = exp(L_hi) and to the lower envelope exp(- L_lo) *)
  Un_cv (ram_exp_mobius L_hi) (fst (euler_partial ps_desc (sg, 0))) /\
  Un_cv (ram_exp_mobius (- L_lo)) (exp (- L_lo)) /\
  (* 2. Two-sided modulus bracket anchored by those exact CF limits *)
  exp (- L_lo) <= c_abs (euler_partial ps_desc (sg, theta)) /\
  c_abs (euler_partial ps_desc (sg, theta)) <= fst (euler_partial ps_desc (sg, 0)) /\
  (* 3. Unconditional Pringsheim monotonicity of ram_ln CF on every prime p >= 2 *)
  (forall p k, (2 <= p)%nat ->
     let u := het_diff_u (sg * ln (INR p)) in
     gcf_p (fun j => - (INR j * INR j) * (u * u)) (fun j => 2 * INR j + 1) (S k) /
     gcf_q (fun j => - (INR j * INR j) * (u * u)) (fun j => 2 * INR j + 1) (S k) <=
     gcf_p (fun j => - (INR j * INR j) * (u * u)) (fun j => 2 * INR j + 1) k /
     gcf_q (fun j => - (INR j * INR j) * (u * u)) (fun j => 2 * INR j + 1) k) /\
  (* 4. Explicit ascending-order P02b prime-line Kuttaka unimodular determinant *)
  mat2_det (prime_line_kuttaka_prod ps_asc) = ((- 1) ^ Z.of_nat (length ps_asc))%Z.
Proof.
  intros sg theta P Hsg HP ps_desc ps_asc L_hi L_lo.
  pose proof (primes_up_to_PrimeDescList P) as Hdesc.
  destruct (euler_partial_real_eq_exp_cayley ps_desc sg Hdesc Hsg) as [_ [_ [Hre _]]].
  destruct (euler_partial_strip_two_sided_bracket ps_desc sg theta Hdesc Hsg) as [_ [Hlo Hhi]].
  fold ps_desc L_hi L_lo in Hre, Hlo, Hhi.
  split; [rewrite Hre; apply ram_exp_mobius_cv_exp |].
  split; [apply ram_exp_mobius_cv_exp |].
  split; [exact Hlo |].
  split; [rewrite Hre; exact Hhi |].
  split.
  - intros p k Hp u.
    assert (Hpsi : 0 < sg * ln (INR p)).
    { assert (Hp2 : 1 < INR p) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
      assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
      nra. }
    destruct (het_cayley_in_unit_open (sg * ln (INR p)) Hpsi) as [_ [_ [Hu0 Hu1]]].
    fold u in Hu0, Hu1.
    apply ramanujan_ln_cf_monotone_unconditional.
    rewrite Rabs_pos_eq by lra; lra.
  - apply prime_line_kuttaka_det.
Qed.


(** ========================================================================= *)
(** 9. POLYLOGARITHMIC CRITICAL-STRIP ZERO-FREE COLLAR VIA RAMANUJAN &        *)
(**    KUTTAKA UNIT RECIPROCAL CONTINUED FRACTIONS                            *)
(** ========================================================================= *)

From SBP Require P87j_BoundaryNonVanishing.

Definition height_cf_u (t : R) : R := (Rabs t + 2) / (Rabs t + 4).
Definition zfr_collar_cf_a (_ : nat) : R := 1.
Definition zfr_collar_cf_b (D : R) (j : nat) : R :=
  match j with O => 0 | _ => D end.

Lemma height_cf_u_spec : forall t : R,
  1 / 2 <= height_cf_u t /\
  height_cf_u t < 1 /\
  (1 + height_cf_u t) / (1 - height_cf_u t) = Rabs t + 3.
Proof.
  intros t. unfold height_cf_u.
  pose proof (Rabs_pos t) as Ht.
  assert (Hd : 0 < Rabs t + 4) by lra.
  split; [| split].
  - apply (Rmult_le_reg_r (Rabs t + 4)); [exact Hd |].
    replace ((Rabs t + 2) / (Rabs t + 4) * (Rabs t + 4)) with (Rabs t + 2) by (field; lra). lra.
  - apply (Rmult_lt_reg_r (Rabs t + 4)); [exact Hd |].
    replace ((Rabs t + 2) / (Rabs t + 4) * (Rabs t + 4)) with (Rabs t + 2) by (field; lra). lra.
  - assert (H1m : 1 - (Rabs t + 2) / (Rabs t + 4) = 2 / (Rabs t + 4)) by (field; lra).
    assert (H1m_pos : 0 < 2 / (Rabs t + 4)) by (apply Rdiv_lt_0_compat; lra).
    rewrite H1m; field; lra.
Qed.

Theorem height_cf_ram_ln_converges : forall t : R,
  exists L : R,
    0 <= L /\
    Un_cv (fun k => gcf_p (ram_ln_a (height_cf_u t)) ram_ln_b k /
                    gcf_q (ram_ln_a (height_cf_u t)) ram_ln_b k) L.
Proof.
  intros t.
  destruct (height_cf_u_spec t) as [Hu_lo [Hu_hi _]].
  assert (Hu_abs : Rabs (height_cf_u t) <= 1) by (rewrite Rabs_pos_eq by lra; lra).
  destruct (ramanujan_ln_cf_converges (height_cf_u t) Hu_abs) as [L [HL Hcv]].
  exists L. split; [exact HL | exact Hcv].
Qed.

Theorem polylog_zero_free_collar_cf_bridge :
  exists B0 B_zfr : R,
    8 <= B0 /\ 0 < B_zfr /\
    forall t : R, t <> 0 ->
      let D_t := B0 + B_zfr * pow (ln ((1 + height_cf_u t) / (1 - height_cf_u t))) 9 in
      let C_zfr := ew_chain zfr_collar_cf_a (zfr_collar_cf_b D_t) 1 in
      let delta_cf := rm12 C_zfr / rm22 C_zfr in
      0 < rm22 C_zfr /\
      rmat2_det C_zfr = - 1 /\
      0 < delta_cf /\
      delta_cf <= 1 / 8 /\
      (/ (B0 + B_zfr)) / pow (ln (Rabs t + 3)) 9 <= delta_cf /\
      (forall sg, 1 - delta_cf < sg <= 1 ->
         ~ (exists Z_em, c_lim (P87j_BoundaryNonVanishing.zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
      (forall sg, 1 - delta_cf < sg < 1 ->
         ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E)).
Proof.
  destruct P87j_BoundaryNonVanishing.polylog_critical_strip_zero_free_region
    as [B0 [B_zfr [HB0 [HBz Hreg]]]].
  exists B0, B_zfr. split; [exact HB0 | split; [exact HBz |]].
  intros t Ht D_t C_zfr delta_cf.
  destruct (Hreg t Ht) as [Hpl_pos [Hpl_18 [Hzeta_pl Heta_pl]]].
  destruct (height_cf_u_spec t) as [_ [_ Hu_eq]].
  pose proof (P87j_BoundaryNonVanishing.ln_abs_add_3_gt_1 t) as HL1.
  assert (HL9_ge1 : 1 <= pow (ln (Rabs t + 3)) 9).
  { assert (Haux : forall k : nat, 1 <= pow (ln (Rabs t + 3)) k)
      by (induction k as [| k IH]; cbn [pow]; [lra | nra]).
    exact (Haux 9%nat). }
  assert (HD_eq : D_t = B0 + B_zfr * pow (ln (Rabs t + 3)) 9)
    by (unfold D_t; rewrite Hu_eq; reflexivity).
  assert (HD_pos : 0 < D_t) by (rewrite HD_eq; nra).
  assert (Hrm12 : rm12 C_zfr = 1).
  { unfold C_zfr, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hrm22 : rm22 C_zfr = D_t).
  { unfold C_zfr, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hdet : rmat2_det C_zfr = - 1).
  { unfold rmat2_det, C_zfr, ew_chain, rmat2_mul, ew_step_mat, zfr_collar_cf_a, zfr_collar_cf_b;
      cbn [rm11 rm12 rm21 rm22]; ring. }
  assert (Hdel_eq : delta_cf = / (B0 + B_zfr * pow (ln (Rabs t + 3)) 9)).
  { unfold delta_cf; rewrite Hrm12, Hrm22, HD_eq; field; nra. }
  split; [rewrite Hrm22; exact HD_pos |].
  split; [exact Hdet |].
  split; [rewrite Hdel_eq; exact Hpl_pos |].
  split; [rewrite Hdel_eq; exact Hpl_18 |].
  split.
  - rewrite Hdel_eq.
    replace (/ (B0 + B_zfr) / pow (ln (Rabs t + 3)) 9)
      with (/ ((B0 + B_zfr) * pow (ln (Rabs t + 3)) 9))
      by (field; split; lra).
    apply Rinv_le_contravar; nra.
  - rewrite Hdel_eq. split; [exact Hzeta_pl | exact Heta_pl].
Qed.
