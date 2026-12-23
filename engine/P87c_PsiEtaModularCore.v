(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87c_PsiEtaModularCore.v — Modular Identity for psi_eta and Completed Zeta xi(s)
    (P87 composed analysis series).

    Composes `P87b_PoissonTheta.jacobi_theta_modular` with `P85g3_ImproperPosIntegral`,
    `P85l1_GammaIntegral`, and `P85m1_PsiEtaKernel` on the SBP continuous cylinder:
      1. Modular transformation of `psi_val` and exact singularity cancellation in
         `psi_eta`:
           `psi_eta t = 1/2 + (/ sqrt t) * (psi_val (/ t) - psi_val (/ (4 * t)))`.
      2. Completed zeta `xi_spec s X` on `0 < Re(s) < 1`:
           `xi(s) = 1/(s*(s-1)) + int_1^infty psi(t) * (t^(s/2) + t^((1-s)/2)) dt/t`,
         with immediate mirror symmetry `xi_mirror_sym`: `xi(1 - s) = xi(s)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85i_JacobiTheta P85l1_GammaIntegral P85l2_GammaNonzero
                        P85m1_PsiEtaKernel P85m2_MellinEta P87b_PoissonTheta.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. MODULAR IDENTITY FOR psi_val AND EXACT CANCELLATION IN psi_eta         *)
(** ========================================================================= *)

Theorem psi_val_modular : forall t,
  0 < t ->
  psi_val t = (/ sqrt t - 1) / 2 + (/ sqrt t) * psi_val (/ t).
Proof.
  intros t Ht.
  assert (Hth1 : Un_cv (theta_partial t) (1 + 2 * psi_val t)).
  { intros eps Heps. destruct (psi_val_spec t Ht (eps / 2) ltac:(lra)) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). unfold R_dist, theta_partial in *.
    replace (1 + 2 * psi_partial t n - (1 + 2 * psi_val t)) with (2 * (psi_partial t n - psi_val t)) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
  assert (Hth2 : Un_cv (theta_partial (/ t)) (1 + 2 * psi_val (/ t))).
  { intros eps Heps. destruct (psi_val_spec (/ t) (Rinv_0_lt_compat t Ht) (eps / 2) ltac:(lra)) as [N HN].
    exists N. intros n Hn. specialize (HN n Hn). unfold R_dist, theta_partial in *.
    replace (1 + 2 * psi_partial (/ t) n - (1 + 2 * psi_val (/ t))) with (2 * (psi_partial (/ t) n - psi_val (/ t))) by ring.
    rewrite Rabs_mult, (Rabs_pos_eq 2) by lra. lra. }
  pose proof (jacobi_theta_modular t (1 + 2 * psi_val t) (1 + 2 * psi_val (/ t)) Ht Hth1 Hth2) as Hmod.
  assert (Hsq : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  apply Rmult_eq_reg_l with (2 * sqrt t); [| lra].
  replace (2 * sqrt t * ((/ sqrt t - 1) / 2 + / sqrt t * psi_val (/ t)))
    with (1 + 2 * psi_val (/ t) - sqrt t) by (field; lra).
  lra.
Qed.

Theorem psi_eta_modular : forall t,
  0 < t ->
  psi_eta t = 1 / 2 + (/ sqrt t) * (psi_val (/ t) - psi_val (/ (4 * t))).
Proof.
  intros t Ht. unfold psi_eta.
  rewrite (psi_val_modular t Ht), (psi_val_modular (4 * t) ltac:(lra)).
  assert (Hsq4 : sqrt (4 * t) = 2 * sqrt t).
  { rewrite sqrt_mult by lra.
    replace 4 with (2 * 2) by ring. rewrite sqrt_square by lra. reflexivity. }
  rewrite Hsq4.
  assert (Hsq : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
  field; lra.
Qed.

(** ========================================================================= *)
(** 2. COMPLETED ZETA xi(s) ON THE CYLINDER & MIRROR SYMMETRY xi(1-s) = xi(s) *)
(** ========================================================================= *)

Definition s_mirror (s : C) : C := (u_not_sign (fst s), - snd s).

Lemma s_mirror_invol : forall s, s_mirror (s_mirror s) = s.
Proof.
  intros [x y]. unfold s_mirror, u_not_sign; cbn [fst snd]. f_equal; ring.
Qed.

Definition psi_mellin_integrand (s : C) (t : R) : C :=
  c_scale (psi_val t / t) (r_cpow t (s_half s)).

Lemma psi_mellin_cont : forall s t,
  0 < t ->
  continuity_pt (fun u => fst (psi_mellin_integrand s u)) t /\
  continuity_pt (fun u => snd (psi_mellin_integrand s u)) t.
Proof.
  intros s t Ht. unfold psi_mellin_integrand, c_scale; cbn [fst snd].
  assert (Hc : continuity_pt (fun u => psi_val u / u) t)
    by (unfold Rdiv; apply continuity_pt_mult; [apply psi_val_cont | apply continuity_pt_inv_pos]; exact Ht).
  split; apply continuity_pt_mult; try exact Hc; [apply r_cpow_re_cont | apply r_cpow_im_cont]; exact Ht.
Qed.

Theorem psi_mellin_1_inf_exists : forall s,
  exists J : C,
    improper_int_1_inf (fun t => fst (psi_mellin_integrand s t)) (fst J) /\
    improper_int_1_inf (fun t => snd (psi_mellin_integrand s t)) (snd J).
Proof.
  intros [x y].
  pose proof PI_RGT_0.
  assert (H1m : 0 < 1 - exp (- PI))
    by (rewrite <- exp_0; pose proof (exp_increasing (- PI) 0 ltac:(lra)); lra).
  set (C0 := / (1 - exp (- PI))).
  assert (HC0 : 0 < C0) by (unfold C0; apply Rinv_0_lt_compat; exact H1m).
  set (p := x / 2 - 1).
  set (M := if Rle_lt_dec p 0 then 1 else exp (p * ln (2 * p / PI))).
  assert (HM_pos : 0 < M) by (unfold M; destruct (Rle_lt_dec p 0); [lra | apply exp_pos]).
  assert (Hpow_pi : forall t, 1 <= t -> exp (p * ln t) <= M * exp ((PI / 2) * t)).
  { intros t Ht. unfold M. destruct (Rle_lt_dec p 0) as [Hp | Hp].
    - rewrite Rmult_1_l.
      assert (Hln : 0 <= ln t) by (rewrite <- ln_1; destruct Ht as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
      left; apply exp_increasing; nra.
    - rewrite <- exp_plus.
      assert (Hu : 0 < PI * t / (2 * p)) by (apply Rdiv_lt_0_compat; nra).
      assert (Heu : PI * t / (2 * p) < exp (PI * t / (2 * p)))
        by (pose proof (exp_ineq1 (PI * t / (2 * p)) ltac:(lra)); lra).
      assert (Hlnu : ln (PI * t / (2 * p)) < PI * t / (2 * p))
        by (rewrite <- (ln_exp (PI * t / (2 * p))) at 2; apply ln_increasing; [exact Hu | exact Heu]).
      assert (Hrew : PI * t / (2 * p) = t / (2 * p / PI)) by (field; split; lra).
      rewrite Hrew in Hlnu.
      assert (H2p : 0 < 2 * p / PI) by (apply Rdiv_lt_0_compat; lra).
      unfold Rdiv in Hlnu at 1; rewrite ln_mult, ln_Rinv in Hlnu by (try apply Rinv_0_lt_compat; lra).
      assert (Hmul : p * (ln t + - ln (2 * p / PI)) < p * (PI * t / (2 * p))) by (rewrite <- Hrew in Hlnu; nra).
      replace (p * (PI * t / (2 * p))) with (PI / 2 * t) in Hmul by (field; lra).
      left; apply exp_increasing; nra. }
  assert (Hdom : forall t, 1 <= t ->
    Rabs (fst (psi_mellin_integrand (x, y) t)) <= (C0 * M) * exp (- (PI / 2) * t) /\
    Rabs (snd (psi_mellin_integrand (x, y) t)) <= (C0 * M) * exp (- (PI / 2) * t)).
  { intros t Ht.
    pose proof (psi_val_decay_ge1 t Ht) as [Hp0 Hp1]; fold C0 in Hp1.
    pose proof (Hpow_pi t Ht) as Hpt.
    unfold psi_mellin_integrand, c_scale, s_half; rewrite r_cpow_cartesian; cbn [fst snd].
    assert (Hpw : exp (x / 2 * ln t) / t = exp (p * ln t)).
    { unfold p. replace ((x / 2 - 1) * ln t) with (x / 2 * ln t + - ln t) by ring.
      rewrite exp_plus, (exp_Ropp (ln t)), exp_ln by lra. field; lra. }
    pose proof (COS_bound (y / 2 * ln t)) as [Hc1 Hc2]; assert (Hca : Rabs (cos (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (SIN_bound (y / 2 * ln t)) as [Hs1 Hs2]; assert (Hsa : Rabs (sin (y / 2 * ln t)) <= 1) by (apply Rabs_le; lra).
    pose proof (exp_pos (p * ln t)). pose proof (exp_pos (- PI * t)).
    assert (Hexp_id : C0 * exp (- PI * t) * (M * exp (PI / 2 * t)) = C0 * M * exp (- (PI / 2) * t)).
    { replace (- (PI / 2) * t) with (- PI * t + PI / 2 * t) by lra. rewrite exp_plus. ring. }
    split.
    - replace (psi_val t / t * (exp (x / 2 * ln t) * cos (y / 2 * ln t)))
        with (psi_val t * exp (p * ln t) * cos (y / 2 * ln t)) by (rewrite <- Hpw; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (psi_val t)), (Rabs_pos_eq (exp (p * ln t))) by lra.
      assert (Ha1 : 0 <= psi_val t * exp (p * ln t)) by nra.
      assert (Ha2 : psi_val t * exp (p * ln t) * Rabs (cos (y / 2 * ln t)) <= psi_val t * exp (p * ln t) * 1) by nra.
      assert (Ha3 : psi_val t * exp (p * ln t) <= (C0 * exp (- PI * t)) * (M * exp (PI / 2 * t)))
        by (assert (Ha : 0 <= C0 * exp (- PI * t)) by nra; nra).
      lra.
    - replace (psi_val t / t * (exp (x / 2 * ln t) * sin (y / 2 * ln t)))
        with (psi_val t * exp (p * ln t) * sin (y / 2 * ln t)) by (rewrite <- Hpw; field; lra).
      rewrite !Rabs_mult, (Rabs_pos_eq (psi_val t)), (Rabs_pos_eq (exp (p * ln t))) by lra.
      assert (Ha1 : 0 <= psi_val t * exp (p * ln t)) by nra.
      assert (Ha2 : psi_val t * exp (p * ln t) * Rabs (sin (y / 2 * ln t)) <= psi_val t * exp (p * ln t) * 1) by nra.
      assert (Ha3 : psi_val t * exp (p * ln t) <= (C0 * exp (- PI * t)) * (M * exp (PI / 2 * t)))
        by (assert (Ha : 0 <= C0 * exp (- PI * t)) by nra; nra).
      lra. }
  destruct (improper_int_1_inf_of_dom_sig _ _ ((C0 * M) * (exp (- (PI / 2)) / (PI / 2)))
              (fun t Ht => proj1 (psi_mellin_cont (x, y) t ltac:(lra)))
              (fun t Ht => proj1 (Hdom t Ht))
              (improper_int_1_inf_scale (C0 * M) _ _ (improper_int_1_inf_exp_decay (PI / 2) ltac:(lra)))) as [Jr HJr].
  destruct (improper_int_1_inf_of_dom_sig _ _ ((C0 * M) * (exp (- (PI / 2)) / (PI / 2)))
              (fun t Ht => proj2 (psi_mellin_cont (x, y) t ltac:(lra)))
              (fun t Ht => proj2 (Hdom t Ht))
              (improper_int_1_inf_scale (C0 * M) _ _ (improper_int_1_inf_exp_decay (PI / 2) ltac:(lra)))) as [Ji HJi].
  exists (Jr, Ji); split; assumption.
Qed.

Definition xi_integrand (s : C) (t : R) : C :=
  c_add (psi_mellin_integrand s t) (psi_mellin_integrand (s_mirror s) t).

Definition xi_pole_term (s : C) : C :=
  c_inv (c_mul s (c_sub s c_one)).

Definition xi_spec (s : C) (X : C) : Prop :=
  exists J : C,
    improper_int_1_inf (fun t => fst (xi_integrand s t)) (fst J) /\
    improper_int_1_inf (fun t => snd (xi_integrand s t)) (snd J) /\
    X = c_add (xi_pole_term s) J.

Theorem xi_exists : forall s, exists X : C, xi_spec s X.
Proof.
  intros s.
  destruct (psi_mellin_1_inf_exists s) as [[a1 b1] [Ha1 Hb1]].
  destruct (psi_mellin_1_inf_exists (s_mirror s)) as [[a2 b2] [Ha2 Hb2]].
  cbn [fst snd] in Ha1, Hb1, Ha2, Hb2.
  exists (c_add (xi_pole_term s) (a1 + a2, b1 + b2)).
  exists (a1 + a2, b1 + b2). split; [| split; [| reflexivity]].
  - apply improper_int_1_inf_add; assumption.
  - apply improper_int_1_inf_add; assumption.
Qed.

Theorem xi_unique : forall s X1 X2,
  xi_spec s X1 -> xi_spec s X2 -> X1 = X2.
Proof.
  intros s X1 X2 [[a1 b1] [Hr1 [Hi1 ->]]] [[a2 b2] [Hr2 [Hi2 ->]]]; cbn [fst snd] in *.
  f_equal. f_equal; [exact (improper_int_1_inf_unique _ _ _ Hr1 Hr2)
                    | exact (improper_int_1_inf_unique _ _ _ Hi1 Hi2)].
Qed.

(** Manifest mirror symmetry of completed zeta: `xi(1 - s) = xi(s)`! *)
Theorem xi_mirror_sym : forall s X,
  xi_spec s X -> xi_spec (s_mirror s) X.
Proof.
  intros s X [J [Hr [Hi ->]]].
  assert (Hpole : xi_pole_term (s_mirror s) = xi_pole_term s).
  { unfold xi_pole_term, s_mirror, u_not_sign, c_mul, c_sub, c_one; destruct s as [x y]; cbn [fst snd].
    f_equal; f_equal; ring. }
  assert (Hext_r : forall t, 1 <= t -> fst (xi_integrand s t) = fst (xi_integrand (s_mirror s) t)).
  { intros t _. unfold xi_integrand, c_add; rewrite s_mirror_invol; cbn [fst]; ring. }
  assert (Hext_i : forall t, 1 <= t -> snd (xi_integrand s t) = snd (xi_integrand (s_mirror s) t)).
  { intros t _. unfold xi_integrand, c_add; rewrite s_mirror_invol; cbn [snd]; ring. }
  exists J. split; [| split; [| rewrite Hpole; reflexivity]].
  - apply (improper_int_1_inf_ext _ _ _ Hext_r); [| exact Hr].
    intros B HB; destruct Hr as [Hri _]; destruct (Hri B HB) as [pr]; constructor.
    apply (Riemann_integrable_ext_fun (fun t => fst (xi_integrand s t)) _ 1 B);
      [intros t; unfold xi_integrand, c_add; rewrite s_mirror_invol; cbn [fst]; ring | exact pr].
  - apply (improper_int_1_inf_ext _ _ _ Hext_i); [| exact Hi].
    intros B HB; destruct Hi as [Hri _]; destruct (Hri B HB) as [pr]; constructor.
    apply (Riemann_integrable_ext_fun (fun t => snd (xi_integrand s t)) _ 1 B);
      [intros t; unfold xi_integrand, c_add; rewrite s_mirror_invol; cbn [snd]; ring | exact pr].
Qed.
