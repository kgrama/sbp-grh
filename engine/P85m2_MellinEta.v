(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85m2_MellinEta.v — Mellin–Eta Integral Identity on Re(s) > 0
    (P85 sum/ops series).

    Composes `P85f_ComplexDirichlet`, `P85l1_GammaIntegral`, and `P85m1_PsiEtaKernel`
    to prove the exact Mellin representation of the Dirichlet eta function for ALL
    `0 < Re(s)`:
      1. Convergence of `int_0^infty psi_eta(t) * t^(s/2 - 1) dt` for all `0 < Re(s)`.
      2. Termwise Mellin transform of `gauss_kernel t (INR n)`:
           `int_0^infty exp(-PI * n^2 * t) * t^(s/2 - 1) dt = PI^(-s/2) * Gamma(s/2) * n^(-s)`.
      3. Finite alternating sum Mellin transform (`mellin_psi_eta_partial_eq`).
      4. Tail domination via `psi_eta_tail_bound` and `radial_decay_cv_0` (`N09`),
         yielding `mellin_eta_identity`:
           `int_0^infty psi_eta(t) * t^(s/2 - 1) dt = PI^(-s/2) * Gamma(s/2) * eta(s)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral P85m1_PsiEtaKernel.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. HALF-EXPONENT & MELLIN INTEGRAND OF psi_eta                            *)
(** ========================================================================= *)

Definition s_half (s : C) : C := (fst s / 2, snd s / 2).

Definition pi_cpow_neg_half (s : C) : C :=
  r_cpow PI (- fst s / 2, - snd s / 2).

Lemma pi_cpow_neg_half_nonzero : forall s,
  pi_cpow_neg_half s <> c_zero.
Proof. intros s. apply r_cpow_nonzero. Qed.

Definition mellin_psi_eta_integrand (s : C) (t : R) : C :=
  c_scale (psi_eta t / t) (r_cpow t (s_half s)).

Lemma mellin_psi_eta_cont : forall s t,
  0 < t ->
  continuity_pt (fun u => fst (mellin_psi_eta_integrand s u)) t /\
  continuity_pt (fun u => snd (mellin_psi_eta_integrand s u)) t.
Proof.
  intros s t Ht. unfold mellin_psi_eta_integrand, c_scale; cbn [fst snd].
  assert (Hc : continuity_pt (fun u => psi_eta u / u) t)
    by (unfold Rdiv; apply continuity_pt_mult; [apply psi_eta_cont | apply continuity_pt_inv_pos]; exact Ht).
  split; apply continuity_pt_mult; try exact Hc; [apply r_cpow_re_cont | apply r_cpow_im_cont]; exact Ht.
Qed.

Theorem mellin_psi_eta_exists : forall s,
  0 < fst s ->
  exists I : C, c_improper_int_pos (mellin_psi_eta_integrand s) I.
Proof.
  intros [x y] Hx; cbn [fst snd] in Hx.
  assert (Hx2 : 0 < x / 2) by lra.
  assert (Hre_c : forall t, 0 < t -> continuity_pt (fun u => fst (mellin_psi_eta_integrand (x, y) u)) t)
    by (intros t Ht; exact (proj1 (mellin_psi_eta_cont (x, y) t Ht))).
  assert (Him_c : forall t, 0 < t -> continuity_pt (fun u => snd (mellin_psi_eta_integrand (x, y) u)) t)
    by (intros t Ht; exact (proj2 (mellin_psi_eta_cont (x, y) t Ht))).
  assert (Hg0_c : forall t, 0 < t -> continuity_pt (fun u => exp ((x / 2 - 1) * ln u)) t).
  { intros t Ht. apply (continuity_pt_comp (fun u => (x / 2 - 1) * ln u) exp t);
      [apply continuity_pt_scal; apply continuity_pt_ln_pos; exact Ht
      | apply derivable_continuous_pt; exists (exp ((x / 2 - 1) * ln t)); apply derivable_pt_lim_exp]. }
  assert (Hdom0 : forall t, 0 < t <= 1 ->
    Rabs (fst (mellin_psi_eta_integrand (x, y) t)) <= exp ((x / 2 - 1) * ln t) /\
    Rabs (snd (mellin_psi_eta_integrand (x, y) t)) <= exp ((x / 2 - 1) * ln t)).
  { intros t Ht. pose proof (psi_eta_global_bound t (proj1 Ht)) as [Hp0 Hp1].
    pose proof PI_RGT_0.
    assert (He1 : exp (- PI * t) <= 1) by (rewrite <- exp_0; left; apply exp_increasing; nra).
    unfold mellin_psi_eta_integrand, c_scale, s_half; rewrite !r_cpow_cartesian; cbn [fst snd].
    assert (Hpw : exp (x / 2 * ln t) / t = exp ((x / 2 - 1) * ln t)).
    { replace ((x / 2 - 1) * ln t) with (x / 2 * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra. field; lra. }
    pose proof (COS_bound (y / 2 * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (SIN_bound (y / 2 * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (exp_pos ((x / 2 - 1) * ln t)).
    split.
    - replace (psi_eta t / t * (exp (x / 2 * ln t) * cos (y / 2 * ln t)))
        with (psi_eta t * exp ((x / 2 - 1) * ln t) * cos (y / 2 * ln t)) by (rewrite <- Hpw; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (psi_eta t)), (Rabs_pos_eq (exp ((x / 2 - 1) * ln t))) by lra.
      assert (H1 : 0 <= psi_eta t * exp ((x / 2 - 1) * ln t)) by nra.
      assert (H2 : psi_eta t * exp ((x / 2 - 1) * ln t) * Rabs (cos (y / 2 * ln t)) <= psi_eta t * exp ((x / 2 - 1) * ln t) * 1) by nra.
      nra.
    - replace (psi_eta t / t * (exp (x / 2 * ln t) * sin (y / 2 * ln t)))
        with (psi_eta t * exp ((x / 2 - 1) * ln t) * sin (y / 2 * ln t)) by (rewrite <- Hpw; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (psi_eta t)), (Rabs_pos_eq (exp ((x / 2 - 1) * ln t))) by lra.
      assert (H1 : 0 <= psi_eta t * exp ((x / 2 - 1) * ln t)) by nra.
      assert (H2 : psi_eta t * exp ((x / 2 - 1) * ln t) * Rabs (sin (y / 2 * ln t)) <= psi_eta t * exp ((x / 2 - 1) * ln t) * 1) by nra.
      nra. }
  destruct (improper_int_0_1_of_dom_sig _ _ (/ (x / 2)) Hre_c Hg0_c (fun t Ht => proj1 (Hdom0 t Ht))
              (improper_int_0_1_power (x / 2) Hx2)) as [Ir0 HIr0].
  destruct (improper_int_0_1_of_dom_sig _ _ (/ (x / 2)) Him_c Hg0_c (fun t Ht => proj2 (Hdom0 t Ht))
              (improper_int_0_1_power (x / 2) Hx2)) as [Ii0 HIi0].
  (* On [1, infty): dominate by scaled gamma_integrand with c = PI > 0 *)
  destruct (gamma_mellin_exp PI (x / 2, 0) (gamma_val (x / 2, 0) Hx2) PI_RGT_0
              (gamma_val_spec (x / 2, 0) Hx2)) as [[Gx0 [Gx1 [_ [HGx1 _]]]] _].
  cbn [fst snd] in HGx1.
  assert (Hdom1 : forall t, 1 <= t ->
    Rabs (fst (mellin_psi_eta_integrand (x, y) t)) <= fst (c_scale (exp (- PI * t) / t) (r_cpow t (x / 2, 0))) /\
    Rabs (snd (mellin_psi_eta_integrand (x, y) t)) <= fst (c_scale (exp (- PI * t) / t) (r_cpow t (x / 2, 0)))).
  { intros t Ht. pose proof (psi_eta_global_bound t ltac:(lra)) as [Hp0 Hp1].
    unfold mellin_psi_eta_integrand, c_scale, s_half; rewrite !r_cpow_cartesian; cbn [fst snd].
    rewrite Rmult_0_l, cos_0, Rmult_1_r.
    pose proof (COS_bound (y / 2 * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (SIN_bound (y / 2 * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (exp_pos (x / 2 * ln t)).
    assert (Hinv : 0 < / t) by (apply Rinv_0_lt_compat; lra).
    split.
    - rewrite !Rabs_mult, (Rabs_pos_eq (psi_eta t / t)), (Rabs_pos_eq (exp (x / 2 * ln t)))
        by (unfold Rdiv; nra).
      assert (H1 : 0 <= psi_eta t / t) by (unfold Rdiv; nra).
      assert (H2 : 0 <= exp (x / 2 * ln t) * Rabs (cos (y / 2 * ln t))) by (pose proof (Rabs_pos (cos (y / 2 * ln t))); nra).
      assert (H3 : exp (x / 2 * ln t) * Rabs (cos (y / 2 * ln t)) <= exp (x / 2 * ln t)) by nra.
      assert (H4 : psi_eta t / t <= exp (- PI * t) / t) by (unfold Rdiv; nra).
      nra.
    - rewrite !Rabs_mult, (Rabs_pos_eq (psi_eta t / t)), (Rabs_pos_eq (exp (x / 2 * ln t)))
        by (unfold Rdiv; nra).
      assert (H1 : 0 <= psi_eta t / t) by (unfold Rdiv; nra).
      assert (H2 : 0 <= exp (x / 2 * ln t) * Rabs (sin (y / 2 * ln t))) by (pose proof (Rabs_pos (sin (y / 2 * ln t))); nra).
      assert (H3 : exp (x / 2 * ln t) * Rabs (sin (y / 2 * ln t)) <= exp (x / 2 * ln t)) by nra.
      assert (H4 : psi_eta t / t <= exp (- PI * t) / t) by (unfold Rdiv; nra).
      nra. }
  destruct (improper_int_1_inf_of_dom_sig _ _ Gx1 (fun t Ht => Hre_c t ltac:(lra)) (fun t Ht => proj1 (Hdom1 t Ht)) HGx1)
    as [Ir1 HIr1].
  destruct (improper_int_1_inf_of_dom_sig _ _ Gx1 (fun t Ht => Him_c t ltac:(lra)) (fun t Ht => proj2 (Hdom1 t Ht)) HGx1)
    as [Ii1 HIi1].
  exists (Ir0 + Ir1, Ii0 + Ii1).
  split; cbn [fst snd];
    [exists Ir0, Ir1; split; [exact HIr0 | split; [exact HIr1 | reflexivity]]
    | exists Ii0, Ii1; split; [exact HIi0 | split; [exact HIi1 | reflexivity]]].
Qed.

(** ========================================================================= *)
(** 2. TERMWISE & FINITE-SUM MELLIN TRANSFORMS                                *)
(** ========================================================================= *)

Lemma r_cpow_pi_nsq : forall n s,
  (1 <= n)%nat ->
  r_cpow (PI * (INR n * INR n)) (- fst (s_half s), - snd (s_half s)) =
    c_mul (pi_cpow_neg_half s) (nat_cpow_neg n s).
Proof.
  intros n [x y] Hn.
  pose proof PI_RGT_0.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  unfold pi_cpow_neg_half, s_half; cbn [fst snd].
  rewrite r_cpow_mul_base by nra.
  replace (- (x / 2)) with (- x / 2) by lra.
  replace (- (y / 2)) with (- y / 2) by lra.
  f_equal.
  rewrite <- r_cpow_nat_neg by exact Hn.
  unfold r_cpow; cbn [fst snd].
  rewrite ln_mult by exact HnR.
  f_equal; field.
Qed.

Theorem mellin_gauss_term : forall n s G,
  (1 <= n)%nat ->
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_improper_int_pos
    (fun t => c_scale (gauss_kernel t (INR n) / t) (r_cpow t (s_half s)))
    (c_mul (pi_cpow_neg_half s) (c_mul G (nat_cpow_neg n s))).
Proof.
  intros n s G Hn HG.
  pose proof PI_RGT_0.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hn2 : 0 < INR n * INR n) by nra.
  assert (Hc : 0 < PI * (INR n * INR n)) by nra.
  pose proof (gamma_mellin_exp (PI * (INR n * INR n)) (s_half s) G Hc HG) as Hm.
  rewrite r_cpow_pi_nsq in Hm by exact Hn.
  assert (Hassoc : c_mul (c_mul (pi_cpow_neg_half s) (nat_cpow_neg n s)) G =
                   c_mul (pi_cpow_neg_half s) (c_mul G (nat_cpow_neg n s)))
    by (destruct (pi_cpow_neg_half s), (nat_cpow_neg n s), G; unfold c_mul; simpl; f_equal; ring).
  rewrite Hassoc in Hm.
  destruct Hm as [Hre Him].
  assert (Hext_g : forall t, 0 < t -> exp (- (PI * (INR n * INR n)) * t) = gauss_kernel t (INR n)).
  { intros t Ht. unfold gauss_kernel. f_equal; ring. }
  assert (Hcont_g : forall t, 0 < t -> continuity_pt (fun u => gauss_kernel u (INR n) / u) t).
  { intros t Ht. unfold Rdiv, gauss_kernel. apply continuity_pt_mult; [| apply continuity_pt_inv_pos; exact Ht].
    apply (continuity_pt_comp (fun u => - PI * u * INR n * INR n) exp t).
    - apply derivable_continuous_pt; exists (- PI * INR n * INR n).
      intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((- PI * (t + h) * INR n * INR n - - PI * t * INR n * INR n) / h - - PI * INR n * INR n)
        with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps.
    - apply derivable_continuous_pt; exists (exp (- PI * t * INR n * INR n)); apply derivable_pt_lim_exp. }
  split.
  - apply (improper_int_pos_ext
             (fun t => fst (c_scale (exp (- (PI * (INR n * INR n)) * t) / t) (r_cpow t (s_half s)))) _ _);
      [intros t Ht; unfold c_scale; cbn [fst]; rewrite Hext_g by exact Ht; reflexivity
      | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold c_scale; cbn [fst]; apply continuity_pt_mult; [apply Hcont_g | apply r_cpow_re_cont]; lra]
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; unfold c_scale; cbn [fst]; apply continuity_pt_mult; [apply Hcont_g | apply r_cpow_re_cont]; lra]
      | exact Hre].
  - apply (improper_int_pos_ext
             (fun t => snd (c_scale (exp (- (PI * (INR n * INR n)) * t) / t) (r_cpow t (s_half s)))) _ _);
      [intros t Ht; unfold c_scale; cbn [snd]; rewrite Hext_g by exact Ht; reflexivity
      | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; unfold c_scale; cbn [snd]; apply continuity_pt_mult; [apply Hcont_g | apply r_cpow_im_cont]; lra]
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; unfold c_scale; cbn [snd]; apply continuity_pt_mult; [apply Hcont_g | apply r_cpow_im_cont]; lra]
      | exact Him].
Qed.

Theorem mellin_psi_eta_partial_eq : forall N s G,
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_improper_int_pos
    (fun t => c_scale (psi_eta_partial t N / t) (r_cpow t (s_half s)))
    (c_mul (pi_cpow_neg_half s) (c_mul G (eta_partial s N))).
Proof.
  intros N s G HG. induction N as [| k IH].
  - unfold psi_eta_partial, eta_partial, c_sum_from1; cbn [Rsum_nat c_sum].
    replace (c_mul (pi_cpow_neg_half s) (c_mul G c_zero)) with c_zero
      by (destruct (pi_cpow_neg_half s), G; unfold c_mul, c_zero; simpl; f_equal; ring).
    assert (H0 : improper_int_pos (fct_cte 0) 0).
    { exists 0, 0. split; [split | split; [split | ring]].
      - intros a Ha; constructor; apply (RiemannInt_P14 a 1 0).
      - intros eps Heps; exists 1; split; [lra | intros a pr Ha].
        rewrite (RiemannInt_P5 pr (RiemannInt_P14 a 1 0)), RiemannInt_P15.
        replace (0 * (1 - a) - 0) with 0 by ring; rewrite Rabs_R0; exact Heps.
      - intros B HB; constructor; apply (RiemannInt_P14 1 B 0).
      - intros eps Heps; exists 1; split; [lra | intros B pr HB].
        rewrite (RiemannInt_P5 pr (RiemannInt_P14 1 B 0)), RiemannInt_P15.
        replace (0 * (B - 1) - 0) with 0 by ring; rewrite Rabs_R0; exact Heps. }
    split.
    + apply (improper_int_pos_ext (fct_cte 0) _ 0);
        [intros t Ht; unfold fct_cte, c_scale; cbn [fst]; field; lra
        | intros a Ha; constructor; apply (Riemann_integrable_ext_fun (fct_cte 0) _ a 1); [intros t; unfold fct_cte, c_scale; cbn [fst]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l; reflexivity | apply (RiemannInt_P14 a 1 0)]
        | intros B HB; constructor; apply (Riemann_integrable_ext_fun (fct_cte 0) _ 1 B); [intros t; unfold fct_cte, c_scale; cbn [fst]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l; reflexivity | apply (RiemannInt_P14 1 B 0)]
        | exact H0].
    + apply (improper_int_pos_ext (fct_cte 0) _ 0);
        [intros t Ht; unfold fct_cte, c_scale; cbn [snd]; field; lra
        | intros a Ha; constructor; apply (Riemann_integrable_ext_fun (fct_cte 0) _ a 1); [intros t; unfold fct_cte, c_scale; cbn [snd]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l; reflexivity | apply (RiemannInt_P14 a 1 0)]
        | intros B HB; constructor; apply (Riemann_integrable_ext_fun (fct_cte 0) _ 1 B); [intros t; unfold fct_cte, c_scale; cbn [snd]; unfold Rdiv; rewrite Rmult_0_l, Rmult_0_l; reflexivity | apply (RiemannInt_P14 1 B 0)]
        | exact H0].
  - pose proof (mellin_gauss_term (S k) s G ltac:(lia) HG) as Hterm.
    pose proof (c_improper_int_pos_cmul (pow (- 1) k, 0) _ _ Hterm) as Hsterm.
    pose proof (c_improper_int_pos_add _ _ _ _ IH Hsterm) as Hsum.
    assert (Hval_eq :
      c_add (c_mul (pi_cpow_neg_half s) (c_mul G (eta_partial s k)))
            (c_mul (pow (- 1) k, 0) (c_mul (pi_cpow_neg_half s) (c_mul G (nat_cpow_neg (S k) s)))) =
      c_mul (pi_cpow_neg_half s) (c_mul G (eta_partial s (S k)))).
    { unfold eta_partial, c_sum_from1; cbn [c_sum].
      replace (S k - 1)%nat with k by lia.
      destruct (pi_cpow_neg_half s), G, (c_sum (fun k0 => c_scale (pow (- 1) (S k0 - 1)) (nat_cpow_neg (S k0) s)) k), (nat_cpow_neg (S k) s);
        unfold c_add, c_mul, c_scale; simpl; f_equal; ring. }
    rewrite Hval_eq in Hsum.
    destruct Hsum as [Hre Him].
    split.
    + apply (improper_int_pos_ext
               (fun t => fst (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                    (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
               _ _); [| | | exact Hre].
      * intros t Ht. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. field; lra.
      * intros a Ha. destruct Hre as [L0 [_ [[Hri0 _] _]]]. destruct (Hri0 a Ha) as [pr]. constructor.
        apply (Riemann_integrable_ext_fun
                 (fun t => fst (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                      (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
                 _ a 1); [| exact pr].
        intros t. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. unfold Rdiv; ring.
      * intros B HB. destruct Hre as [_ [L1 [_ [[Hri1 _] _]]]]. destruct (Hri1 B HB) as [pr]. constructor.
        apply (Riemann_integrable_ext_fun
                 (fun t => fst (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                      (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
                 _ 1 B); [| exact pr].
        intros t. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. unfold Rdiv; ring.
    + apply (improper_int_pos_ext
               (fun t => snd (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                    (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
               _ _); [| | | exact Him].
      * intros t Ht. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. field; lra.
      * intros a Ha. destruct Him as [L0 [_ [[Hri0 _] _]]]. destruct (Hri0 a Ha) as [pr]. constructor.
        apply (Riemann_integrable_ext_fun
                 (fun t => snd (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                      (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
                 _ a 1); [| exact pr].
        intros t. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. unfold Rdiv; ring.
      * intros B HB. destruct Him as [_ [L1 [_ [[Hri1 _] _]]]]. destruct (Hri1 B HB) as [pr]. constructor.
        apply (Riemann_integrable_ext_fun
                 (fun t => snd (c_add (c_scale (psi_eta_partial t k / t) (r_cpow t (s_half s)))
                                      (c_mul (pow (- 1) k, 0) (c_scale (gauss_kernel t (INR (S k)) / t) (r_cpow t (s_half s))))))
                 _ 1 B); [| exact pr].
        intros t. unfold psi_eta_partial, c_add, c_mul, c_scale; cbn [Rsum_nat fst snd]. unfold Rdiv; ring.
Qed.

(** ========================================================================= *)
(** 3. MAIN MELLIN–ETA IDENTITY ON Re(s) > 0                                  *)
(** ========================================================================= *)

Theorem mellin_eta_identity : forall s G E,
  0 < fst s ->
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_lim (eta_partial s) E ->
  c_improper_int_pos (mellin_psi_eta_integrand s)
    (c_mul (pi_cpow_neg_half s) (c_mul G E)).
Proof.
  intros [x y] G [Er Ei] Hx HG [HEr HEi]; cbn [fst snd] in Hx, HEr, HEi.
  destruct (mellin_psi_eta_exists (x, y) Hx) as [[Ir Ii] [HIr HIi]].
  cbn [fst snd] in HIr, HIi.
  (* Positive real Gamma(x/2) for the tail bound *)
  destruct (gamma_val_sig (s_half (x, 0)) ltac:(unfold s_half; simpl; lra)) as [[Gx Gxi] HGx_full].
  destruct HGx_full as [HGx HGxi]. cbn [fst snd] in HGx, HGxi.
  set (Cfac := c_mul (pi_cpow_neg_half (x, y)) G).
  (* Show both sequences c_mul Cfac (eta_partial (x, y) (2 * M)) converge to (Ir, Ii) AND to c_mul Cfac (Er, Ei) *)
  assert (Htail_bound : forall M : nat,
    Rabs (Ir - fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) <=
      exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat /\
    Rabs (Ii - snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) <=
      exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat).
  { intros M.
    pose proof (mellin_psi_eta_partial_eq (2 * M)%nat (x, y) G HG) as [Hpr_r Hpr_i].
    assert (Hassoc : c_mul (pi_cpow_neg_half (x, y)) (c_mul G (eta_partial (x, y) (2 * M)%nat)) =
                     c_mul Cfac (eta_partial (x, y) (2 * M)%nat))
      by (unfold Cfac; destruct (pi_cpow_neg_half (x, y)), G, (eta_partial (x, y) (2 * M)%nat); unfold c_mul; simpl; f_equal; ring).
    rewrite Hassoc in Hpr_r, Hpr_i.
    (* Real majorant integral: int_0^infty gauss_kernel t (2*M+1) * t^(x/2 - 1) dt *)
    pose proof (mellin_gauss_term (S (2 * M)) (x, 0) (Gx, Gxi) ltac:(lia) (conj HGx HGxi)) as [Hmaj _].
    (* Simplify majorant value *)
    assert (Hmaj_val : fst (c_mul (pi_cpow_neg_half (x, 0)) (c_mul (Gx, Gxi) (nat_cpow_neg (S (2 * M)) (x, 0)))) =
                       exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat).
    { unfold pi_cpow_neg_half, radial_decay, c_mul.
      rewrite <- r_cpow_nat_neg by lia. rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (- 0 / 2) with 0 by lra. replace (- 0 * ln (INR (S (2 * M)))) with 0 by ring.
      rewrite !Rmult_0_l, !cos_0, !sin_0. ring. }
    rewrite Hmaj_val in Hmaj.
    (* Difference integrals *)
    pose proof (improper_int_pos_add _ _ Ir (- 1 * fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat)))
                  HIr (improper_int_pos_scale (- 1) _ _ Hpr_r)) as Hdr.
    pose proof (improper_int_pos_add _ _ Ii (- 1 * snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat)))
                  HIi (improper_int_pos_scale (- 1) _ _ Hpr_i)) as Hdi.
    replace (Ir + - 1 * fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat)))
      with (Ir - fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) in Hdr by ring.
    replace (Ii + - 1 * snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat)))
      with (Ii - snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) in Hdi by ring.
    split.
    - eapply improper_int_pos_bound; [| exact Hdr | exact Hmaj].
      intros t Ht.
      pose proof (psi_eta_tail_bound t M Ht) as [Ht0 Ht1].
      unfold mellin_psi_eta_integrand, c_scale, s_half; rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (0 / 2) with 0 by lra. rewrite Rmult_0_l, cos_0, Rmult_1_r.
      replace (psi_eta t / t * (exp (x / 2 * ln t) * cos (y / 2 * ln t)) +
               - 1 * (psi_eta_partial t (2 * M) / t * (exp (x / 2 * ln t) * cos (y / 2 * ln t))))
        with ((psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * cos (y / 2 * ln t)) by (field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq ((psi_eta t - psi_eta_partial t (2 * M)) / t)),
        (Rabs_pos_eq (exp (x / 2 * ln t))) by (try (unfold Rdiv; pose proof (Rinv_0_lt_compat t Ht); nra); left; apply exp_pos).
      pose proof (COS_bound (y / 2 * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
      assert (Hinv : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
      pose proof (exp_pos (x / 2 * ln t)).
      assert (H1 : 0 <= (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t))
        by (assert (Ha : 0 <= (psi_eta t - psi_eta_partial t (2 * M)) / t) by (unfold Rdiv; nra); nra).
      assert (H2 : (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * Rabs (cos (y / 2 * ln t)) <=
                   (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * 1) by nra.
      assert (H3 : (psi_eta t - psi_eta_partial t (2 * M)) / t <= gauss_kernel t (INR (S (2 * M))) / t) by (unfold Rdiv; nra).
      nra.
    - eapply improper_int_pos_bound; [| exact Hdi | exact Hmaj].
      intros t Ht.
      pose proof (psi_eta_tail_bound t M Ht) as [Ht0 Ht1].
      unfold mellin_psi_eta_integrand, c_scale, s_half; rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (0 / 2) with 0 by lra. rewrite Rmult_0_l, cos_0, Rmult_1_r.
      replace (psi_eta t / t * (exp (x / 2 * ln t) * sin (y / 2 * ln t)) +
               - 1 * (psi_eta_partial t (2 * M) / t * (exp (x / 2 * ln t) * sin (y / 2 * ln t))))
        with ((psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * sin (y / 2 * ln t)) by (field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq ((psi_eta t - psi_eta_partial t (2 * M)) / t)),
        (Rabs_pos_eq (exp (x / 2 * ln t))) by (try (unfold Rdiv; pose proof (Rinv_0_lt_compat t Ht); nra); left; apply exp_pos).
      pose proof (SIN_bound (y / 2 * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
      assert (Hinv : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
      pose proof (exp_pos (x / 2 * ln t)).
      assert (H1 : 0 <= (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t))
        by (assert (Ha : 0 <= (psi_eta t - psi_eta_partial t (2 * M)) / t) by (unfold Rdiv; nra); nra).
      assert (H2 : (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * Rabs (sin (y / 2 * ln t)) <=
                   (psi_eta t - psi_eta_partial t (2 * M)) / t * exp (x / 2 * ln t) * 1) by nra.
      assert (H3 : (psi_eta t - psi_eta_partial t (2 * M)) / t <= gauss_kernel t (INR (S (2 * M))) / t) by (unfold Rdiv; nra).
      nra. }
  (* Conclude (Ir, Ii) = c_mul Cfac (Er, Ei) by uniqueness of limits *)
  set (K := Rabs (exp (- x / 2 * ln PI) * Gx) + 1).
  assert (HK : 0 < K) by (unfold K; pose proof (Rabs_pos (exp (- x / 2 * ln PI) * Gx)); lra).
  assert (Hcv_I_r : Un_cv (fun M => fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) Ir).
  { intros eps Heps.
    destruct (radial_decay_cv_0 x Hx (eps / K) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
    exists N. intros M HM. unfold R_dist.
    rewrite Rabs_minus_sym.
    apply Rle_lt_trans with (exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat);
      [exact (proj1 (Htail_bound M)) |].
    pose proof (HN (2 * M)%nat ltac:(lia)) as Hnm. unfold R_dist in Hnm.
    rewrite Rminus_0_r, Rabs_pos_eq in Hnm by (unfold radial_decay; left; apply exp_pos).
    assert (Hnn : 0 <= radial_decay x (2 * M)%nat) by (unfold radial_decay; left; apply exp_pos).
    pose proof (Rle_abs (exp (- x / 2 * ln PI) * Gx)).
    assert (Hlt : exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat < K * (eps / K))
      by (unfold K in *; pose proof (Rdiv_lt_0_compat eps K Heps HK); nra).
    replace (K * (eps / K)) with eps in Hlt by (field; lra). exact Hlt. }
  assert (Hcv_I_i : Un_cv (fun M => snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) Ii).
  { intros eps Heps.
    destruct (radial_decay_cv_0 x Hx (eps / K) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
    exists N. intros M HM. unfold R_dist.
    rewrite Rabs_minus_sym.
    apply Rle_lt_trans with (exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat);
      [exact (proj2 (Htail_bound M)) |].
    pose proof (HN (2 * M)%nat ltac:(lia)) as Hnm. unfold R_dist in Hnm.
    rewrite Rminus_0_r, Rabs_pos_eq in Hnm by (unfold radial_decay; left; apply exp_pos).
    assert (Hnn : 0 <= radial_decay x (2 * M)%nat) by (unfold radial_decay; left; apply exp_pos).
    pose proof (Rle_abs (exp (- x / 2 * ln PI) * Gx)).
    assert (Hlt : exp (- x / 2 * ln PI) * Gx * radial_decay x (2 * M)%nat < K * (eps / K))
      by (unfold K in *; pose proof (Rdiv_lt_0_compat eps K Heps HK); nra).
    replace (K * (eps / K)) with eps in Hlt by (field; lra). exact Hlt. }
  set (Mc := Rabs (fst Cfac) + Rabs (snd Cfac) + 1).
  assert (HMc : 0 < Mc) by (unfold Mc; pose proof (Rabs_pos (fst Cfac)); pose proof (Rabs_pos (snd Cfac)); lra).
  assert (Hcv_E_r : Un_cv (fun M => fst (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) (fst (c_mul Cfac (Er, Ei)))).
  { intros eps Heps.
    destruct (HEr (eps / (2 * Mc)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1].
    destruct (HEi (eps / (2 * Mc)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
    exists (Nat.max N1 N2). intros M HM.
    specialize (HN1 (2 * M)%nat ltac:(lia)); specialize (HN2 (2 * M)%nat ltac:(lia)).
    unfold R_dist, c_mul in *; cbn [fst snd] in *.
    replace (fst Cfac * fst (eta_partial (x, y) (2 * M)) - snd Cfac * snd (eta_partial (x, y) (2 * M)) -
             (fst Cfac * Er - snd Cfac * Ei))
      with (fst Cfac * (fst (eta_partial (x, y) (2 * M)) - Er) + - (snd Cfac * (snd (eta_partial (x, y) (2 * M)) - Ei))) by ring.
    apply Rle_lt_trans with (Rabs (fst Cfac * (fst (eta_partial (x, y) (2 * M)) - Er)) +
                             Rabs (- (snd Cfac * (snd (eta_partial (x, y) (2 * M)) - Ei)))); [apply Rabs_triang |].
    rewrite Rabs_Ropp, !Rabs_mult.
    pose proof (Rabs_pos (fst Cfac)); pose proof (Rabs_pos (snd Cfac)).
    pose proof (Rabs_pos (fst (eta_partial (x, y) (2 * M)) - Er)); pose proof (Rabs_pos (snd (eta_partial (x, y) (2 * M)) - Ei)).
    assert (He2 : 0 < eps / (2 * Mc)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hlt : Rabs (fst Cfac) * Rabs (fst (eta_partial (x, y) (2 * M)) - Er) +
                  Rabs (snd Cfac) * Rabs (snd (eta_partial (x, y) (2 * M)) - Ei) <
                  Mc * (eps / (2 * Mc)) + Mc * (eps / (2 * Mc))) by (unfold Mc in *; nra).
    replace (Mc * (eps / (2 * Mc)) + Mc * (eps / (2 * Mc))) with eps in Hlt by (field; lra). exact Hlt. }
  assert (Hcv_E_i : Un_cv (fun M => snd (c_mul Cfac (eta_partial (x, y) (2 * M)%nat))) (snd (c_mul Cfac (Er, Ei)))).
  { intros eps Heps.
    destruct (HEr (eps / (2 * Mc)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1].
    destruct (HEi (eps / (2 * Mc)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
    exists (Nat.max N1 N2). intros M HM.
    specialize (HN1 (2 * M)%nat ltac:(lia)); specialize (HN2 (2 * M)%nat ltac:(lia)).
    unfold R_dist, c_mul in *; cbn [fst snd] in *.
    replace (fst Cfac * snd (eta_partial (x, y) (2 * M)) + snd Cfac * fst (eta_partial (x, y) (2 * M)) -
             (fst Cfac * Ei + snd Cfac * Er))
      with (fst Cfac * (snd (eta_partial (x, y) (2 * M)) - Ei) + snd Cfac * (fst (eta_partial (x, y) (2 * M)) - Er)) by ring.
    apply Rle_lt_trans with (Rabs (fst Cfac * (snd (eta_partial (x, y) (2 * M)) - Ei)) +
                             Rabs (snd Cfac * (fst (eta_partial (x, y) (2 * M)) - Er))); [apply Rabs_triang |].
    rewrite !Rabs_mult.
    pose proof (Rabs_pos (fst Cfac)); pose proof (Rabs_pos (snd Cfac)).
    pose proof (Rabs_pos (fst (eta_partial (x, y) (2 * M)) - Er)); pose proof (Rabs_pos (snd (eta_partial (x, y) (2 * M)) - Ei)).
    assert (He2 : 0 < eps / (2 * Mc)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hlt : Rabs (fst Cfac) * Rabs (snd (eta_partial (x, y) (2 * M)) - Ei) +
                  Rabs (snd Cfac) * Rabs (fst (eta_partial (x, y) (2 * M)) - Er) <
                  Mc * (eps / (2 * Mc)) + Mc * (eps / (2 * Mc))) by (unfold Mc in *; nra).
    replace (Mc * (eps / (2 * Mc)) + Mc * (eps / (2 * Mc))) with eps in Hlt by (field; lra). exact Hlt. }
  pose proof (UL_sequence _ _ _ Hcv_I_r Hcv_E_r) as Heq_r.
  pose proof (UL_sequence _ _ _ Hcv_I_i Hcv_E_i) as Heq_i.
  assert (Hassoc : c_mul (pi_cpow_neg_half (x, y)) (c_mul G (Er, Ei)) = c_mul Cfac (Er, Ei))
    by (unfold Cfac; destruct (pi_cpow_neg_half (x, y)), G; unfold c_mul; simpl; f_equal; ring).
  rewrite Hassoc. split; [rewrite <- Heq_r; exact HIr | rewrite <- Heq_i; exact HIi].
Qed.
