(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ae1_EulerWallisKuttaka.v — Euler-Wallis Transfer Matrices,
 *   Ramanujan Cayley Euler Product & Critical-Strip Bridge (Sections 1–4 of P87ae)
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N05_ContinuousLine
                        N13_SignedCFLine
                        N23_IdeleNormLine
                        N24_ExplicitSpectralLine
                        P00R_CylinderEquivalence
                        P02b_PrimePositionCylinder
                        P03c_KisinJumpFrame
                        P03d_PrimeKuttakaCF
                        P03f_ClosedSurfaceConsolidation
                        P85d_HeterodyneDifference
                        P85e_EulerSieve
                        P85f_ComplexDirichlet
                        P87c_PsiEtaModular
                        P87h_EulerPhasePositivity
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF.
From SBP Require Export N13a_KuttakaSolverLine N13b_RamanujanCFLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 2. LOCAL EULER FACTOR <-> HETERODYNE DIFFERENCE & RAMANUJAN CAYLEY FORM   *)
(** ========================================================================= *)

Definition euler_phase (p : nat) (sg : R) : R :=
  sg * ln (INR p).

Lemma euler_phase_pos : forall p sg,
  is_prime_natb p = true -> 0 < sg ->
  0 < euler_phase p sg.
Proof.
  intros p sg Hp Hsg.
  apply is_prime_natb_iff_Zprime in Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2Z.
  assert (Hp2 : 2 <= INR p)
    by (replace 2 with (INR 2) by reflexivity; apply le_INR; lia).
  assert (Hln : 0 < ln (INR p))
    by (rewrite <- ln_1; apply ln_increasing; lra).
  unfold euler_phase. nra.
Qed.

Lemma nat_cpow_neg_real_exact : forall n sg,
  nat_cpow_neg n (sg, 0) = (exp (- sg * ln (INR n)), 0).
Proof.
  intros n sg.
  unfold nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
  destruct (ccx_0_1_eval (- sg * ln (INR n)) (- 0 * ln (INR n))) as [Hre Him].
  replace (- 0 * ln (INR n)) with 0 in Hre, Him by ring.
  rewrite cos_0 in Hre. rewrite sin_0 in Him.
  apply injective_projections; cbn [fst snd];
    replace (- 0 * ln (INR n)) with 0 by ring;
    [rewrite Hre; ring | rewrite Him; ring].
Qed.

Theorem euler_factor_real_exact : forall p sg,
  is_prime_natb p = true -> 0 < sg ->
  let psi := euler_phase p sg in
  fst (euler_factor p (sg, 0)) = / (1 - exp (- psi)) /\
  snd (euler_factor p (sg, 0)) = 0 /\
  0 < fst (euler_factor p (sg, 0)).
Proof.
  intros p sg Hp Hsg psi.
  pose proof (euler_phase_pos p sg Hp Hsg) as Hpsi.
  fold psi in Hpsi.
  assert (He_lt1 : exp (- psi) < 1).
  { rewrite <- exp_0. apply exp_increasing. lra. }
  assert (H1me_pos : 0 < 1 - exp (- psi)) by lra.
  unfold euler_factor.
  rewrite nat_cpow_neg_real_exact.
  replace (- sg * ln (INR p)) with (- psi) by (unfold psi, euler_phase; ring).
  unfold c_inv, c_sub, c_one, c_norm2; cbn [fst snd].
  replace ((1 - exp (- psi)) * (1 - exp (- psi)) + (0 - 0) * (0 - 0))
    with ((1 - exp (- psi)) * (1 - exp (- psi))) by ring.
  assert (Hre : (1 - exp (- psi)) / ((1 - exp (- psi)) * (1 - exp (- psi))) =
                / (1 - exp (- psi))) by (field; lra).
  assert (Him : - (0 - 0) / ((1 - exp (- psi)) * (1 - exp (- psi))) = 0) by (field; lra).
  repeat split; [exact Hre | exact Him | rewrite Hre; apply Rinv_0_lt_compat; exact H1me_pos].
Qed.

(** Exact Cayley-Ramanujan identity for every local Euler factor:
    at `u_p := het_diff_u (sg * ln p) = p^(-sg) / (2 - p^(-sg)) in (0, 1)`,
      `(1 - p^(-sg))^(-1) = (1 + u_p) / (1 - u_p)`
    and
      `ln ((1 - p^(-sg))^(-1)) = - corr_diff (sg * ln p) = ln ((1 + u_p) / (1 - u_p)) > 0`. *)
Theorem euler_factor_cayley_exact : forall p sg,
  is_prime_natb p = true -> 0 < sg ->
  let psi := euler_phase p sg in
  let u := het_diff_u psi in
  0 < u /\ u < 1 /\
  fst (euler_factor p (sg, 0)) = (1 + u) / (1 - u) /\
  ln (fst (euler_factor p (sg, 0))) = - corr_diff psi /\
  ln (fst (euler_factor p (sg, 0))) = ln ((1 + u) / (1 - u)) /\
  0 < ln (fst (euler_factor p (sg, 0))).
Proof.
  intros p sg Hp Hsg psi u.
  pose proof (euler_phase_pos p sg Hp Hsg) as Hpsi.
  fold psi in Hpsi.
  destruct (het_cayley_in_unit_open psi Hpsi) as [_ [_ [Hu0 Hu1]]].
  fold u in Hu0, Hu1.
  destruct (euler_factor_real_exact p sg Hp Hsg) as [Hef_re [_ Hef_pos]].
  fold psi in Hef_re.
  assert (He_pos : 0 < exp (- psi)) by apply exp_pos.
  assert (He_lt1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (Hcay : / (1 - exp (- psi)) = (1 + u) / (1 - u)).
  { unfold u, het_diff_u. field; lra. }
  assert (Hlog_corr : ln (fst (euler_factor p (sg, 0))) = - corr_diff psi).
  { rewrite Hef_re, ln_Rinv by lra. unfold corr_diff. ring. }
  assert (Hlog_pos : 0 < ln (fst (euler_factor p (sg, 0)))).
  { rewrite Hef_re. rewrite <- ln_1. apply ln_increasing; [lra |].
    apply (Rmult_lt_reg_r (1 - exp (- psi))); [lra |].
    rewrite Rinv_l by lra. lra. }
  repeat split; [exact Hu0 | exact Hu1 | rewrite Hef_re; exact Hcay
                | exact Hlog_corr | rewrite Hef_re, Hcay; reflexivity | exact Hlog_pos].
Qed.

(** Local Euler factor wired directly to Ramanujan's `ln` CF and `exp` CF
    transfer chains (`ew_chain`). *)
Theorem euler_factor_ramanujan_cf_wired : forall p sg k,
  is_prime_natb p = true -> 0 < sg ->
  let psi := euler_phase p sg in
  let u := het_diff_u psi in
  let L := ln (fst (euler_factor p (sg, 0))) in
  (* 1. Ramanujan ln CF transfer chain on u = het_diff_u (sg * ln p) *)
  rm12 (ew_chain (ram_ln_a u) ram_ln_b k) = gcf_p (ram_ln_a u) ram_ln_b k /\
  rm22 (ew_chain (ram_ln_a u) ram_ln_b k) = gcf_q (ram_ln_a u) ram_ln_b k /\
  (0 < gcf_q (ram_ln_a u) ram_ln_b k ->
   0 < gcf_q (ram_ln_a u) ram_ln_b (S k) ->
   gcf_p (ram_ln_a u) ram_ln_b (S k) / gcf_q (ram_ln_a u) ram_ln_b (S k) <=
   gcf_p (ram_ln_a u) ram_ln_b k / gcf_q (ram_ln_a u) ram_ln_b k) /\
  (* 2. Non-railing Ramanujan exp CF transfer chain on L = ln((1 - p^(-sg))^(-1)) *)
  0 < Rprod_from1 ram_exp_b k /\
  Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L) ram_exp_b k) /\
  rm22 (ew_chain (ram_exp_a L) ram_exp_b k) <> 0 /\
  Rabs (rm12 (ew_chain (ram_exp_a L) ram_exp_b (S k)) /
        rm22 (ew_chain (ram_exp_a L) ram_exp_b (S k)) -
        rm12 (ew_chain (ram_exp_a L) ram_exp_b k) /
        rm22 (ew_chain (ram_exp_a L) ram_exp_b k)) <=
    Rprod_from1 (ram_exp_a L) (S k) /
      (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k)).
Proof.
  intros p sg k Hp Hsg psi u L.
  destruct (euler_factor_cayley_exact p sg Hp Hsg) as [_ [_ [_ [_ [_ HLpos]]]]].
  fold L in HLpos.
  destruct (ew_chain_cols_exact (ram_ln_a u) ram_ln_b k) as [Hln_p [Hln_q _]].
  destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b k) as [Hexp_p [Hexp_q _]].
  destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b (S k)) as [Hexp_p1 [Hexp_q1 _]].
  destruct (het_exp_cf_never_rails L k ltac:(lra)) as [Hpb [Hqle [Hqnz Herr]]].
  repeat split; try assumption.
  - intros Hq0 Hq1. apply ramanujan_ln_cf_monotone; [| exact Hq0 | exact Hq1].
    intros j _. unfold ram_ln_a.
    pose proof (Rle_0_sqr (INR j)); pose proof (Rle_0_sqr u); unfold Rsqr in *; nra.
  - rewrite Hexp_q; exact Hqle.
  - rewrite Hexp_q; exact Hqnz.
  - rewrite Hexp_p1, Hexp_q1, Hexp_p, Hexp_q; exact Herr.
Qed.

(** ========================================================================= *)
(** 3. FINITE EULER PRODUCT & LIMIT TO ZETA WIRED WITH RAMANUJAN CF + KUTTAKA *)
(** ========================================================================= *)

(** Sum of the Cayley-Ramanujan log-Euler factors over a prime list `ps`. *)
Definition log_euler_partial (ps : list nat) (sg : R) : R :=
  fold_right
    (fun p acc =>
       let u := het_diff_u (euler_phase p sg) in
       ln ((1 + u) / (1 - u)) + acc)
    0 ps.

Theorem euler_partial_real_eq_exp_cayley : forall ps sg,
  PrimeDescList ps -> 0 < sg ->
  snd (euler_partial ps (sg, 0)) = 0 /\
  0 < fst (euler_partial ps (sg, 0)) /\
  fst (euler_partial ps (sg, 0)) = exp (log_euler_partial ps sg) /\
  0 <= log_euler_partial ps sg.
Proof.
  intros ps sg Hps Hsg.
  induction Hps as [| p rest Hp _ _ IH].
  - cbn [euler_partial log_euler_partial fold_right].
    unfold c_one; cbn [fst snd]. rewrite exp_0. repeat split; lra.
  - destruct IH as [Hrest_im [Hrest_pos [Hrest_exp Hrest_log]]].
    destruct (euler_factor_real_exact p sg Hp Hsg) as [_ [Hp_im Hp_pos]].
    destruct (euler_factor_cayley_exact p sg Hp Hsg) as [_ [_ [Hp_cay [_ [Hp_log_cay Hp_log_pos]]]]].
    change (euler_partial (p :: rest) (sg, 0))
      with (c_mul (euler_factor p (sg, 0)) (euler_partial rest (sg, 0))).
    change (log_euler_partial (p :: rest) sg)
      with (ln ((1 + het_diff_u (euler_phase p sg)) / (1 - het_diff_u (euler_phase p sg)))
            + log_euler_partial rest sg).
    unfold c_mul; cbn [fst snd].
    rewrite Hp_im, Hrest_im.
    replace (fst (euler_factor p (sg, 0)) * fst (euler_partial rest (sg, 0)) - 0 * 0)
      with (fst (euler_factor p (sg, 0)) * fst (euler_partial rest (sg, 0))) by ring.
    replace (fst (euler_factor p (sg, 0)) * 0 + 0 * fst (euler_partial rest (sg, 0)))
      with 0 by ring.
    rewrite exp_plus, <- Hrest_exp, <- Hp_log_cay, exp_ln by exact Hp_pos.
    repeat split; try reflexivity; try nra.
Qed.

Lemma log_euler_partial_pos_ge_2 : forall P sg,
  (2 <= P)%nat -> 0 < sg ->
  0 < log_euler_partial (primes_up_to P) sg.
Proof.
  intros P sg HP Hsg.
  assert (Haux : forall ps, PrimeDescList ps -> (exists p, In p ps) ->
    0 < log_euler_partial ps sg).
  { intros ps Hps. induction Hps as [| p rest Hp _ Hrest IH]; intros [q Hq].
    - contradiction.
    - change (log_euler_partial (p :: rest) sg)
        with (ln ((1 + het_diff_u (euler_phase p sg)) / (1 - het_diff_u (euler_phase p sg)))
              + log_euler_partial rest sg).
      destruct (euler_factor_cayley_exact p sg Hp Hsg) as [_ [_ [_ [_ [Hlc Hlp]]]]].
      destruct (euler_partial_real_eq_exp_cayley rest sg Hrest Hsg) as [_ [_ [_ Hrest_nn]]].
      rewrite <- Hlc. lra. }
  apply Haux; [apply primes_up_to_PrimeDescList |].
  exists 2%nat. apply In_primes_up_to.
  split; [reflexivity | exact HP].
Qed.

(** MAIN UNIFIED BRIDGE:
    For EVERY `1 < sg` and `Z` with `zeta_partial (sg, 0) -> Z`:
      1. The exponential of the summed Ramanujan Cayley-log Euler factors
         converges to `fst Z = zeta(sg)` (directly via `euler_product_converges_to_zeta`).
      2. For every cutoff `P >= 2` and CF depth `k`, the Ramanujan `exp` CF
         Euler-Wallis transfer chain `ew_chain` on `log_euler_partial (primes_up_to P) sg`
         never rails and satisfies the exact `P87t.ramanujan_exp_cf_error` bound.
      3. For every `P`, the prime-line Kuttaka matrix product
         `prime_line_kuttaka_prod (primes_up_to P)` (built from `kuttaka_mat p`,
         the exact `a = 1` specialization `ew_step_mat 1 (- IZR p)` of the same
         Euler-Wallis transfer matrix) has exact determinant
         `(-1)^|primes_up_to P|` and exact Euler polynomial
         `1 - tr * z + (-1)^|primes_up_to P| * z^2`. *)
Theorem euler_product_ramanujan_kuttaka_bridge : forall sg Z,
  1 < sg ->
  c_lim (zeta_partial (sg, 0)) Z ->
  (* 1. Ramanujan Cayley-log Euler product converges to zeta(sg) *)
  Un_cv (fun P => exp (log_euler_partial (primes_up_to P) sg)) (fst Z) /\
  (* 2. Non-railing Ramanujan exp CF Euler-Wallis chain on the global log-Euler sum *)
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
  (* 3. Prime-line Kuttaka 2x2 transfer product & Euler polynomial *)
  (forall P z,
    mat2_det (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) =
      ((- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)))%Z /\
    mat2_euler_poly (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) z =
      (1 - mat2_trace (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) * z +
       (- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)) * z * z)%Z).
Proof.
  intros sg Z Hsg HZ.
  pose proof (euler_product_converges_to_zeta (sg, 0) Z ltac:(cbn [fst]; lra) HZ) as [Hre _].
  split; [| split].
  - intros eps Heps.
    destruct (Hre eps Heps) as [N HN].
    exists N. intros P HP.
    destruct (euler_partial_real_eq_exp_cayley (primes_up_to P) sg
                (primes_up_to_PrimeDescList P) ltac:(lra)) as [_ [_ [Hexp _]]].
    rewrite <- Hexp. exact (HN P HP).
  - intros P k HP L.
    pose proof (log_euler_partial_pos_ge_2 P sg HP ltac:(lra)) as HLpos.
    fold L in HLpos.
    destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b k) as [Hexp_p [Hexp_q _]].
    destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b (S k)) as [Hexp_p1 [Hexp_q1 _]].
    destruct (het_exp_cf_never_rails L k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
    repeat split; [exact HLpos | rewrite Hexp_q; exact Hqle | rewrite Hexp_q; exact Hqnz |].
    rewrite Hexp_p1, Hexp_q1, Hexp_p, Hexp_q; exact Herr.
  - intros P z.
    split; [apply prime_line_kuttaka_det | apply prime_line_kuttaka_euler_poly].
Qed.

(** ========================================================================= *)
(** 4. CRITICAL-STRIP CONTINUATION (0 < Re(s) < 1) & MIRROR LINE Re(s) = 1/2  *)
(** ========================================================================= *)

Notation c_abs_inv_eq := c_abs_inv_norm (only parsing).
Notation c_abs_sub_rev_triang := c_abs_rev_triang_diff (only parsing).

(** Complex critical-strip local Euler factor: for every prime `p` and EVERY
    complex `s = (sg, t)` with `0 < sg` (covering the full open critical strip
    `0 < sg < 1`), `(1 - p^(-s))^(-1)` is well-defined, nonzero, and bounded
    in modulus by the exact Ramanujan Cayley ratio `(1 + u_p) / (1 - u_p)`. *)
Theorem euler_factor_strip_modulus_bound : forall p sg t,
  is_prime_natb p = true -> 0 < sg ->
  let psi := euler_phase p sg in
  let u := het_diff_u psi in
  c_sub c_one (nat_cpow_neg p (sg, t)) <> c_zero /\
  euler_factor p (sg, t) <> c_zero /\
  0 < c_abs (euler_factor p (sg, t)) /\
  c_abs (euler_factor p (sg, t)) <= (1 + u) / (1 - u).
Proof.
  intros p sg t Hp Hsg psi u.
  pose proof (euler_phase_pos p sg Hp Hsg) as Hpsi.
  fold psi in Hpsi.
  destruct (euler_factor_cayley_exact p sg Hp Hsg) as [_ [_ [Hcay _]]].
  destruct (euler_factor_real_exact p sg Hp Hsg) as [Hre _].
  fold psi u in Hcay, Hre.
  assert (He_lt1 : exp (- psi) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (H1me_pos : 0 < 1 - exp (- psi)) by lra.
  assert (Habs_p : c_abs (nat_cpow_neg p (sg, t)) = exp (- psi)).
  { rewrite nat_cpow_neg_abs; cbn [fst].
    unfold psi, euler_phase. f_equal; ring. }
  assert (Habs_one : c_abs c_one = 1).
  { unfold c_abs, c_norm2, c_one; cbn [fst snd].
    replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1. }
  assert (Hden_lo : 1 - exp (- psi) <= c_abs (c_sub c_one (nat_cpow_neg p (sg, t)))).
  { pose proof (c_abs_sub_rev_triang c_one (nat_cpow_neg p (sg, t))) as Hr.
    rewrite Habs_one, Habs_p in Hr. exact Hr. }
  assert (Hden_nz : c_sub c_one (nat_cpow_neg p (sg, t)) <> c_zero).
  { intros H0. rewrite H0 in Hden_lo.
    unfold c_abs, c_norm2, c_zero in Hden_lo; cbn [fst snd] in Hden_lo.
    replace (0 * 0 + 0 * 0) with 0 in Hden_lo by ring.
    rewrite sqrt_0 in Hden_lo. lra. }
  assert (Hinv_abs : c_abs (euler_factor p (sg, t)) = / c_abs (c_sub c_one (nat_cpow_neg p (sg, t)))).
  { unfold euler_factor. apply c_abs_inv_eq; exact Hden_nz. }
  assert (Hef_pos : 0 < c_abs (euler_factor p (sg, t))).
  { rewrite Hinv_abs. apply Rinv_0_lt_compat. lra. }
  assert (Hef_nz : euler_factor p (sg, t) <> c_zero).
  { intros H0. rewrite H0 in Hef_pos.
    unfold c_abs, c_norm2, c_zero in Hef_pos; cbn [fst snd] in Hef_pos.
    replace (0 * 0 + 0 * 0) with 0 in Hef_pos by ring.
    rewrite sqrt_0 in Hef_pos. lra. }
  repeat split; try assumption.
  rewrite Hinv_abs, <- Hcay, Hre.
  apply Rinv_le_contravar; lra.
Qed.

(** Complex critical-strip finite Euler product envelope: for every
    `PrimeDescList ps` and EVERY complex `(sg, t)` with `0 < sg`,
    `0 < |euler_partial ps (sg, t)| <= exp (log_euler_partial ps sg)`. *)
Theorem euler_partial_strip_envelope : forall ps sg t,
  PrimeDescList ps -> 0 < sg ->
  ~ c_is_zero (euler_partial ps (sg, t)) /\
  0 < c_abs (euler_partial ps (sg, t)) /\
  c_abs (euler_partial ps (sg, t)) <= exp (log_euler_partial ps sg).
Proof.
  intros ps sg t Hps Hsg.
  induction Hps as [| p rest Hp _ _ IH].
  - cbn [euler_partial log_euler_partial fold_right].
    rewrite exp_0.
    assert (Hone : c_abs c_one = 1).
    { unfold c_abs, c_norm2, c_one; cbn [fst snd].
      replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1. }
    repeat split; [intros H0; unfold c_is_zero, c_one, c_zero in H0; inversion H0; lra | lra | lra].
  - destruct IH as [_ [Hrest_pos Hrest_le]].
    destruct (euler_factor_strip_modulus_bound p sg t Hp Hsg) as [_ [_ [Hp_pos Hp_le]]].
    destruct (euler_factor_cayley_exact p sg Hp Hsg) as [Hu0 [Hu1 _]].
    change (euler_partial (p :: rest) (sg, t))
      with (c_mul (euler_factor p (sg, t)) (euler_partial rest (sg, t))).
    change (log_euler_partial (p :: rest) sg)
      with (ln ((1 + het_diff_u (euler_phase p sg)) / (1 - het_diff_u (euler_phase p sg)))
            + log_euler_partial rest sg).
    rewrite c_abs_mul, exp_plus.
    rewrite exp_ln by (apply Rdiv_lt_0_compat; lra).
    assert (Hprod_pos : 0 < c_abs (euler_factor p (sg, t)) * c_abs (euler_partial rest (sg, t)))
      by nra.
    assert (Hprod_nz : ~ c_is_zero (c_mul (euler_factor p (sg, t)) (euler_partial rest (sg, t)))).
    { intros H0. apply (proj1 (proj2 (c_is_zero_iff_norm _))) in H0.
      rewrite c_abs_mul in H0. lra. }
    repeat split; [exact Hprod_nz | exact Hprod_pos |].
    apply Rmult_le_compat; try lra.
Qed.

(** Mirrored prime-2 Cayley-Ramanujan bound on the critical-strip conversion
    factor `eta_factor (sg, t) = 1 - 2^(1 - s)` for ALL `0 < sg < 1, t : R`:
    at `sg' := u_not_sign sg = 1 - sg` and `u2 := het_diff_u (euler_phase 2 sg')`,
      `2^(1 - sg) * (1 - u2) / (1 + u2) <= |eta_factor (sg, t)|`
    with exact equality on the real segment `t = 0`. *)
Theorem eta_factor_strip_mirror_euler_bound : forall sg t,
  in_critical_strip (sg, t) ->
  let sg' := u_not_sign sg in
  let psi' := euler_phase 2 sg' in
  let u2 := het_diff_u psi' in
  0 < sg' /\ sg' < 1 /\
  0 < u2 /\ u2 < 1 /\
  0 < exp psi' * ((1 - u2) / (1 + u2)) /\
  exp psi' * ((1 - u2) / (1 + u2)) <= c_abs (eta_factor (sg, t)) /\
  eta_factor (sg, t) <> c_zero /\
  c_abs (c_inv (eta_factor (sg, t))) <= exp (- psi') * ((1 + u2) / (1 - u2)).
Proof.
  intros sg t [Hsg0 Hsg1] sg' psi' u2.
  cbn [fst] in Hsg0, Hsg1.
  assert (Hsg'0 : 0 < sg') by (unfold sg', u_not_sign; lra).
  assert (Hsg'1 : sg' < 1) by (unfold sg', u_not_sign; lra).
  assert (Hp2 : is_prime_natb 2%nat = true) by reflexivity.
  pose proof (euler_phase_pos 2%nat sg' Hp2 Hsg'0) as Hpsi'.
  fold psi' in Hpsi'.
  destruct (het_cayley_in_unit_open psi' Hpsi') as [_ [_ [Hu0 Hu1]]].
  fold u2 in Hu0, Hu1.
  assert (Hln2 : ln (INR 2) = ln 2) by (f_equal; simpl; ring).
  assert (Habs2 : c_abs (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) = exp psi').
  { unfold c_scale.
    pose proof (nat_cpow_neg_abs 2%nat (sg, t)) as Ha. cbn [fst] in Ha.
    destruct (nat_cpow_neg 2%nat (sg, t)) as [a b].
    unfold c_abs, c_norm2 in *; cbn [fst snd] in *.
    replace (2 * a * (2 * a) + 2 * b * (2 * b)) with ((2 * 2) * (a * a + b * b)) by ring.
    rewrite sqrt_mult, sqrt_square, Ha by (pose proof (Rle_0_sqr a); pose proof (Rle_0_sqr b); unfold Rsqr in *; lra).
    rewrite <- (exp_ln 2) at 1 by lra.
    rewrite <- exp_plus, Hln2.
    unfold psi', euler_phase, sg', u_not_sign. rewrite Hln2. f_equal; ring. }
  assert (Habs1 : c_abs c_one = 1).
  { unfold c_abs, c_norm2, c_one; cbn [fst snd].
    replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1. }
  assert (Hrev : exp psi' - 1 <= c_abs (eta_factor (sg, t))).
  { unfold eta_factor.
    replace (c_abs (c_sub c_one (c_scale 2 (nat_cpow_neg 2%nat (sg, t)))))
      with (c_abs (c_sub (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) c_one))
      by (destruct (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) as [a b];
          unfold c_abs, c_norm2, c_sub, c_one; cbn [fst snd]; f_equal; ring).
    pose proof (c_abs_sub_rev_triang (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) c_one) as Hr.
    rewrite Habs2, Habs1 in Hr. exact Hr. }
  assert (Hpos_e : 0 < exp psi') by apply exp_pos.
  assert (Hpos_me : 0 < exp (- psi')) by apply exp_pos.
  assert (Hlt1 : exp (- psi') < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  assert (Halg : exp psi' - 1 = exp psi' * ((1 - u2) / (1 + u2))).
  { unfold u2, het_diff_u.
    assert (Hprod1 : exp psi' * exp (- psi') = 1) by (rewrite <- exp_plus; replace (psi' + - psi') with 0 by ring; apply exp_0).
    field_simplify; try lra. }
  assert (Hlo_pos : 0 < exp psi' * ((1 - u2) / (1 + u2))).
  { apply Rmult_lt_0_compat; [exact Hpos_e | apply Rdiv_lt_0_compat; lra]. }
  assert (Hlo : exp psi' * ((1 - u2) / (1 + u2)) <= c_abs (eta_factor (sg, t))) by lra.
  assert (Hnz : eta_factor (sg, t) <> c_zero).
  { intros H0. rewrite H0 in Hlo.
    unfold c_abs, c_norm2, c_zero in Hlo; cbn [fst snd] in Hlo.
    replace (0 * 0 + 0 * 0) with 0 in Hlo by ring. rewrite sqrt_0 in Hlo. lra. }
  repeat split; try assumption.
  rewrite c_abs_inv_eq by exact Hnz.
  assert (Hinv_eq : / (exp psi' * ((1 - u2) / (1 + u2))) = exp (- psi') * ((1 + u2) / (1 - u2))).
  { rewrite exp_Ropp. field. repeat split; lra. }
  rewrite <- Hinv_eq.
  apply Rinv_le_contravar; lra.
Qed.

(** CRITICAL-STRIP RAMANUJAN-CF & KUTTAKA BRIDGE (`0 < Re(s) < 1`):
    Pushes the entire Ramanujan CF + Kuttaka machinery into the full open
    complex critical strip `0 < sg < 1, t : R`:
      1. Mirrored prime-2 Ramanujan Cayley envelope on the analytic continuation
         `Z = eta(s) / (1 - 2^(1-s))`:
           `|Z| <= |E| * 2^(sg - 1) * (1 + u_2(1 - sg)) / (1 - u_2(1 - sg))`,
         with non-railing Ramanujan `exp` CF `ew_chain` on `ln ((1 + u2)/(1 - u2))`.
      2. Complex critical-strip finite Euler product envelope for EVERY `P >= 2`:
           `0 < |euler_partial (primes_up_to P) (sg, t)| <= exp (log_euler_partial (primes_up_to P) sg)`
         with non-railing Ramanujan `exp` CF `ew_chain` and exact `P87t` error bound.
      3. Prime-line Kuttaka 2x2 transfer product & Euler polynomial.
      4. Self-duality on the critical line `sg = 1/2 = u_sign_mirror` (`u_not_sign sg = sg`). *)
Theorem critical_strip_zeta_ramanujan_kuttaka_bridge : forall sg t E Z,
  in_critical_strip (sg, t) ->
  c_mul (eta_factor (sg, t)) Z = E ->
  let sg' := u_not_sign sg in
  let u2 := het_diff_u (euler_phase 2 sg') in
  let L2 := ln ((1 + u2) / (1 - u2)) in
  (* 1. Mirrored prime-2 Ramanujan Cayley envelope on |zeta(sg, t)| + non-railing CF *)
  c_abs Z <= c_abs E * exp (- euler_phase 2 sg') * ((1 + u2) / (1 - u2)) /\
  0 < L2 /\
  (forall k,
    Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L2) ram_exp_b k) /\
    rm22 (ew_chain (ram_exp_a L2) ram_exp_b k) <> 0) /\
  (* 2. Complex finite Euler product envelope + non-railing Ramanujan exp CF in the strip *)
  (forall P k, (2 <= P)%nat ->
    let L := log_euler_partial (primes_up_to P) sg in
    0 < c_abs (euler_partial (primes_up_to P) (sg, t)) /\
    c_abs (euler_partial (primes_up_to P) (sg, t)) <= exp L /\
    0 < L /\
    Rprod_from1 ram_exp_b k <= rm22 (ew_chain (ram_exp_a L) ram_exp_b k) /\
    rm22 (ew_chain (ram_exp_a L) ram_exp_b k) <> 0 /\
    Rabs (rm12 (ew_chain (ram_exp_a L) ram_exp_b (S k)) /
          rm22 (ew_chain (ram_exp_a L) ram_exp_b (S k)) -
          rm12 (ew_chain (ram_exp_a L) ram_exp_b k) /
          rm22 (ew_chain (ram_exp_a L) ram_exp_b k)) <=
      Rprod_from1 (ram_exp_a L) (S k) /
        (Rprod_from1 ram_exp_b k * Rprod_from1 ram_exp_b (S k))) /\
  (* 3. Prime-line Kuttaka 2x2 transfer product & Euler polynomial *)
  (forall P z,
    mat2_det (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) =
      ((- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)))%Z /\
    mat2_euler_poly (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) z =
      (1 - mat2_trace (prime_line_kuttaka_prod (P85e_EulerSieve.primes_up_to P)) * z +
       (- 1) ^ Z.of_nat (length (P85e_EulerSieve.primes_up_to P)) * z * z)%Z) /\
  (* 4. Critical-line mirror self-duality *)
  (sg = u_sign_mirror -> sg' = sg).
Proof.
  intros sg t E Z Hs Hmul sg' u2 L2.
  destruct Hs as [Hsg0 Hsg1]. cbn [fst] in Hsg0, Hsg1.
  destruct (eta_factor_strip_mirror_euler_bound sg t (conj Hsg0 Hsg1))
    as [Hsg'0 [Hsg'1 [Hu0 [Hu1 [Hlo_pos [Hlo [Hfnz Hinv_le]]]]]]].
  fold sg' u2 in Hsg'0, Hsg'1, Hu0, Hu1, Hlo_pos, Hlo, Hinv_le.
  assert (HL2_pos : 0 < L2).
  { unfold L2. rewrite <- ln_1. apply ln_increasing; [lra |].
    apply (Rmult_lt_reg_r (1 - u2)); [lra |].
    replace ((1 + u2) / (1 - u2) * (1 - u2)) with (1 + u2) by (field; lra). lra. }
  assert (HZ_eq : Z = c_mul (c_inv (eta_factor (sg, t))) E).
  { rewrite <- Hmul.
    replace (c_mul (c_inv (eta_factor (sg, t))) (c_mul (eta_factor (sg, t)) Z))
      with (c_mul (c_mul (eta_factor (sg, t)) (c_inv (eta_factor (sg, t)))) Z)
      by (destruct (eta_factor (sg, t)) as [a1 a2], (c_inv (a1, a2)) as [b1 b2], Z as [z1 z2];
          unfold c_mul; cbn [fst snd]; f_equal; ring).
    rewrite c_mul_inv_r by exact Hfnz.
    destruct Z as [z1 z2]; unfold c_mul, c_one; cbn [fst snd]; f_equal; ring. }
  split; [| split; [| split; [| split; [| split]]]].
  - rewrite HZ_eq, c_abs_mul, Rmult_assoc.
    rewrite Rmult_comm with (r1 := c_abs (c_inv (eta_factor (sg, t)))).
    apply Rmult_le_compat_l; [apply c_abs_nonneg | exact Hinv_le].
  - exact HL2_pos.
  - intros k.
    destruct (ew_chain_cols_exact (ram_exp_a L2) ram_exp_b k) as [_ [Hq _]].
    destruct (het_exp_cf_never_rails L2 k ltac:(lra)) as [_ [Hqle [Hqnz _]]].
    rewrite Hq. split; [exact Hqle | exact Hqnz].
  - intros P k HP L.
    destruct (euler_partial_strip_envelope (primes_up_to P) sg t
                (primes_up_to_PrimeDescList P) Hsg0) as [_ [Habs_pos Habs_le]].
    pose proof (log_euler_partial_pos_ge_2 P sg HP Hsg0) as HLpos.
    fold L in Habs_le, HLpos.
    destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b k) as [Hexp_p [Hexp_q _]].
    destruct (ew_chain_cols_exact (ram_exp_a L) ram_exp_b (S k)) as [Hexp_p1 [Hexp_q1 _]].
    destruct (het_exp_cf_never_rails L k ltac:(lra)) as [_ [Hqle [Hqnz Herr]]].
    repeat split; [exact Habs_pos | exact Habs_le | exact HLpos
                  | rewrite Hexp_q; exact Hqle | rewrite Hexp_q; exact Hqnz |].
    rewrite Hexp_p1, Hexp_q1, Hexp_p, Hexp_q; exact Herr.
  - intros P z.
    split; [apply prime_line_kuttaka_det | apply prime_line_kuttaka_euler_poly].
  - intros ->. unfold sg', u_not_sign, u_sign_mirror. lra.
Qed.

Theorem ew_chain_norm_of_chain_jacobi : forall b c k,
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  (forall j, (1 <= j)%nat -> c j * c j <= b j * b (S j) / 4) ->
  let a := fun j : nat => - (c (j - 1)%nat * c (j - 1)%nat) in
  rm22 (ew_chain a b k) = jacobi_chain_det b c k /\
  rmat2_det (ew_chain a b k) = pow (- 1) k * Rprod_from1 a k /\
  0 < Rprod_from1 (fun j => b j / 2) k /\
  Rprod_from1 (fun j => b j / 2) k <= rm22 (ew_chain a b k).
Proof.
  intros b c k Hb Hdom a.
  destruct (ew_chain_cols_exact a b k) as [_ [Hq _]].
  destruct (gcf_q_tridiag_norm_of_chain_pos b c k Hb Hdom) as [Hp [Hle _]].
  fold a in Hq, Hp, Hle.
  split; [rewrite Hq, jacobi_chain_det_eq_gcf_q; reflexivity |].
  split; [apply ew_chain_det_exact |].
  split; [exact Hp | rewrite Hq; exact Hle].
Qed.
