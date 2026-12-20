(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87c_PsiEtaModular.v — Modular Identity for psi_eta, Completed Zeta xi(s),
    Mirror Symmetry xi(1 - s) = xi(s), and Critical-Strip Mellin–Xi Link
    (P87 composed analysis series).

    Composes `P87b_PoissonTheta.jacobi_theta_modular` with `P85g3_ImproperPosIntegral`,
    `P85l1_GammaIntegral`, and `P85m1_PsiEtaKernel` on the SBP continuous cylinder:
      1. Modular transformation of `psi_val` and exact singularity cancellation in
         `psi_eta`:
           `psi_eta t = 1/2 + (/ sqrt t) * (psi_val (/ t) - psi_val (/ (4 * t)))`.
      2. Completed zeta `xi_spec s X` on `0 < Re(s) < 1`:
           `xi(s) = 1/(s*(s-1)) + int_1^infty psi(t) * (t^(s/2) + t^((1-s)/2)) dt/t`,
         with immediate mirror symmetry `xi_mirror_sym`: `xi(1 - s) = xi(s)`.
      3. Direct critical-strip identity `mellin_psi_eta_eq_xi` (no analytic continuation):
           `int_0^infty psi_eta(t) * t^(s/2 - 1) dt = (1 - 2^(1-s)) * xi(s)`.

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

(** ========================================================================= *)
(** 3. CRITICAL-STRIP IDENTITY: int_0^infty psi_eta(t) t^(s/2-1) dt = (1-2^(1-s))*xi *)
(** ========================================================================= *)

Definition eta_factor (s : C) : C :=
  c_sub c_one (c_scale 2 (nat_cpow_neg 2%nat s)).

Lemma r_cpow_4_half : forall s,
  c_scale 2 (r_cpow 4 (- fst (s_half s), - snd (s_half s))) = c_scale 2 (nat_cpow_neg 2%nat s).
Proof.
  intros [x y]. f_equal.
  rewrite <- r_cpow_nat_neg by lia.
  unfold r_cpow, s_half; cbn [fst snd].
  replace 4 with (2 * 2) by ring. rewrite ln_mult by lra.
  replace (INR 2) with 2 by (simpl; ring).
  f_equal; field.
Qed.

Lemma r_cpow_4_mirror_half : forall s,
  r_cpow 4 (s_half (s_mirror s)) = c_scale 2 (nat_cpow_neg 2%nat s).
Proof.
  intros [x y].
  rewrite <- r_cpow_nat_neg by lia.
  rewrite !r_cpow_cartesian. unfold s_half, s_mirror, u_not_sign, c_scale; cbn [fst snd].
  replace 4 with (2 * 2) by ring. rewrite ln_mult by lra.
  replace (INR 2) with 2 by (simpl; ring).
  replace ((1 - x) / 2 * (ln 2 + ln 2)) with (ln 2 + - x * ln 2) by field.
  replace (- y / 2 * (ln 2 + ln 2)) with (- y * ln 2) by field.
  rewrite exp_plus, exp_ln by lra. f_equal; ring.
Qed.

Lemma improper_int_1_inf_cmul : forall c f L,
  improper_int_1_inf (fun t => fst (f t)) (fst L) /\
  improper_int_1_inf (fun t => snd (f t)) (snd L) ->
  improper_int_1_inf (fun t => fst (c_mul c (f t))) (fst (c_mul c L)) /\
  improper_int_1_inf (fun t => snd (c_mul c (f t))) (snd (c_mul c L)).
Proof.
  intros [cr ci] f [Lr Li] [Hr Hi]; unfold c_mul; cbn [fst snd] in *.
  split.
  - replace (cr * Lr - ci * Li) with (cr * Lr + (- ci) * Li) by ring.
    pose proof (improper_int_1_inf_add _ _ _ _
                  (improper_int_1_inf_scale cr _ _ Hr)
                  (improper_int_1_inf_scale (- ci) _ _ Hi)) as H3.
    apply (improper_int_1_inf_ext (fun t => cr * fst (f t) + - ci * snd (f t)) _ _);
      [intros t _; ring | | exact H3].
    intros B HB; destruct H3 as [Hri _]; destruct (Hri B HB) as [pr]; constructor.
    apply (Riemann_integrable_ext_fun (fun t => cr * fst (f t) + - ci * snd (f t)) _ 1 B);
      [intros t; ring | exact pr].
  - apply improper_int_1_inf_add; apply improper_int_1_inf_scale; assumption.
Qed.

Lemma improper_int_1_inf_scale_shift : forall c f L
  (pr_f : Riemann_integrable (fun u => f u / u) (Rmin 1 c) (Rmax 1 c)),
  0 < c ->
  (forall t, 0 < t -> continuity_pt f t) ->
  improper_int_1_inf (fun u => f u / u) L ->
  improper_int_1_inf (fun t => f (c * t) / t)
    (if Rle_lt_dec c 1 then L + RiemannInt pr_f else L - RiemannInt pr_f).
Proof.
  intros c f L pr_f Hc Hf [Hri1 Hcv1].
  assert (Hcont_fu : forall u, 0 < u -> continuity_pt (fun y => f y / y) u)
    by (intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply Hf; exact Hu | apply continuity_pt_inv_pos; exact Hu]).
  assert (Hri_fc : forall B, 1 <= B -> Riemann_integrable (fun t => f (c * t) / t) 1 B).
  { intros B HB. apply continuity_implies_RiemannInt; [exact HB | intros t Ht].
    unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
    apply (continuity_pt_comp (fun y => c * y) f t);
      [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply Hf; nra]. }
  split; [intros B HB; constructor; apply Hri_fc; exact HB |].
  intros eps Heps. destruct (Hcv1 eps Heps) as [B0 [HB0 H]].
  exists (Rmax 1 (B0 / c)). split; [apply Rmax_l |].
  intros B pr HB.
  assert (HB1 : 1 <= B) by (pose proof (Rmax_l 1 (B0 / c)); lra).
  assert (HcB : B0 <= c * B).
  { assert (HB_bd : B0 / c <= B) by (pose proof (Rmax_r 1 (B0 / c)); lra).
    apply Rle_trans with (c * (B0 / c)); [replace (c * (B0 / c)) with B0 by (field; lra); lra | nra]. }
  assert (Hpr_c_cB : Riemann_integrable (fun u => f u / u) (c * 1) (c * B))
    by (apply continuity_implies_RiemannInt; [nra | intros u Hu; apply Hcont_fu; nra]).
  rewrite (RiemannInt_scale_haar f c 1 B pr Hpr_c_cB Hc ltac:(lra) HB1 (fun u Hu => Hf u ltac:(nra))).
  assert (Hpr_c_cB' : Riemann_integrable (fun u => f u / u) c (c * B))
    by (rewrite Rmult_1_r in Hpr_c_cB; exact Hpr_c_cB).
  assert (Heq_c : RiemannInt Hpr_c_cB = RiemannInt Hpr_c_cB').
  { generalize Hpr_c_cB. rewrite Rmult_1_r. intros p. apply RiemannInt_P5. }
  rewrite Heq_c.
  destruct (Hri1 (c * B) ltac:(lra)) as [pr_cB].
  destruct (Rle_lt_dec c 1) as [Hc1 | Hc1].
  - assert (Hprc : Riemann_integrable (fun u => f u / u) c 1)
      by (apply continuity_implies_RiemannInt; [exact Hc1 | intros u Hu; apply Hcont_fu; lra]).
    assert (Heq_pf : RiemannInt pr_f = RiemannInt Hprc).
    { generalize pr_f. rewrite (Rmin_right 1 c Hc1), (Rmax_left 1 c Hc1). intros p; apply RiemannInt_P5. }
    pose proof (RiemannInt_P26 Hprc pr_cB Hpr_c_cB') as Hch.
    replace (RiemannInt Hpr_c_cB' - (L + RiemannInt pr_f)) with (RiemannInt pr_cB - L) by lra.
    apply H; exact HcB.
  - assert (Hprc : Riemann_integrable (fun u => f u / u) 1 c)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; apply Hcont_fu; lra]).
    assert (Heq_pf : RiemannInt pr_f = RiemannInt Hprc).
    { generalize pr_f. rewrite (Rmin_left 1 c ltac:(lra)), (Rmax_right 1 c ltac:(lra)). intros p; apply RiemannInt_P5. }
    pose proof (RiemannInt_P26 Hprc Hpr_c_cB' pr_cB) as Hch.
    replace (RiemannInt Hpr_c_cB' - (L - RiemannInt pr_f)) with (RiemannInt pr_cB - L) by lra.
    apply H; exact HcB.
Qed.

(** Direct critical-strip Mellin–Xi identity (no analytic continuation needed!):
    `int_0^infty psi_eta(t) * t^(s/2 - 1) dt = (1 - 2^(1-s)) * xi(s)` for `0 < Re(s) < 1`. *)
Theorem mellin_psi_eta_eq_xi : forall s X,
  0 < fst s < 1 ->
  xi_spec s X ->
  c_improper_int_pos (mellin_psi_eta_integrand s) (c_mul (eta_factor s) X).
Proof.
  intros [x y] X [Hx0 Hx1] HX; cbn [fst snd] in Hx0, Hx1.
  set (s := (x, y)).
  set (sm := s_mirror s).
  assert (Hs_nz : s <> c_zero) by (unfold s; intros Heq; inversion Heq; lra).
  assert (Hsm_nz : sm <> c_zero) by (unfold sm, s_mirror, s, u_not_sign; cbn [fst snd]; intros Heq; inversion Heq; lra).
  assert (Hsh_nz : s_half s <> c_zero) by (unfold s_half, s; cbn [fst snd]; intros Heq; inversion Heq; lra).
  assert (Hsmh_nz : s_half sm <> c_zero) by (unfold s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd]; intros Heq; inversion Heq; lra).
  destruct (psi_mellin_1_inf_exists s) as [J1 [HJ1r HJ1i]].
  destruct (psi_mellin_1_inf_exists sm) as [J2 [HJ2r HJ2i]].
  assert (HX_eq : X = c_add (xi_pole_term s) (c_add J1 J2)).
  { apply (xi_unique s X _ HX).
    exists (c_add J1 J2). split; [| split; [| reflexivity]];
      apply improper_int_1_inf_add; assumption. }
  (* Finite integrals K1 = int_1^4 psi(u)*u^(s/2)/u du and K2 = int_{1/4}^1 psi(u)*u^((1-s)/2)/u du *)
  assert (Hpr_K1r : Riemann_integrable (fun u => fst (psi_mellin_integrand s u)) 1 4)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (psi_mellin_cont s u ltac:(lra)))]).
  assert (Hpr_K1i : Riemann_integrable (fun u => snd (psi_mellin_integrand s u)) 1 4)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj2 (psi_mellin_cont s u ltac:(lra)))]).
  assert (Hpr_K2r : Riemann_integrable (fun u => fst (psi_mellin_integrand sm u)) (/ 4) 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (psi_mellin_cont sm u ltac:(lra)))]).
  assert (Hpr_K2i : Riemann_integrable (fun u => snd (psi_mellin_integrand sm u)) (/ 4) 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj2 (psi_mellin_cont sm u ltac:(lra)))]).
  set (K1 := (RiemannInt Hpr_K1r, RiemannInt Hpr_K1i)).
  set (K2 := (RiemannInt Hpr_K2r, RiemannInt Hpr_K2i)).
  set (w2 := c_scale 2 (nat_cpow_neg 2%nat s)).
  (* --- PART A: Finite-interval modular identity K2 = K1 + (2^s - 1)/s - (1 - 2^(s-1))/(1-s) --- *)
  assert (HK2_eq : K2 = c_add K1 (c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                                        (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))))).
  { (* Apply psi_val_modular on [1/4, 1]: psi(u) = (u^(-1/2) - 1)/2 + u^(-1/2)*psi(1/u) *)
    assert (Hsqrt_pow : forall u, 0 < u ->
      c_scale (/ sqrt u) (r_cpow u (s_half sm)) = r_cpow u (- fst (s_half s), - snd (s_half s))).
    { intros u Hu. rewrite !r_cpow_cartesian. unfold c_scale, s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd].
      assert (Hsq_e : / sqrt u = exp (- (1 / 2) * ln u)).
      { rewrite <- (exp_ln u) at 1 by exact Hu.
        replace (ln u) with (1 / 2 * ln u + 1 / 2 * ln u) by lra.
        rewrite exp_plus, sqrt_square by (left; apply exp_pos).
        replace (- (1 / 2) * (1 / 2 * ln u + 1 / 2 * ln u)) with (- (1 / 2 * ln u)) by lra.
        rewrite exp_Ropp. reflexivity. }
      rewrite Hsq_e.
      replace (- (x / 2)) with (- (1 / 2) + (1 - x) / 2) by lra.
      replace ((- (1 / 2) + (1 - x) / 2) * ln u) with (- (1 / 2) * ln u + (1 - x) / 2 * ln u) by ring.
      rewrite exp_plus. replace (- (y / 2)) with (- y / 2) by lra.
      f_equal; ring. }
    assert (Hp1r : Riemann_integrable (fun u => fst (r_cpow u (- fst (s_half s), - snd (s_half s))) / u) (/ 4) 1)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]).
    assert (Hp1i : Riemann_integrable (fun u => snd (r_cpow u (- fst (s_half s), - snd (s_half s))) / u) (/ 4) 1)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]).
    assert (Hp2r : Riemann_integrable (fun u => fst (r_cpow u (s_half sm)) / u) (/ 4) 1)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]).
    assert (Hp2i : Riemann_integrable (fun u => snd (r_cpow u (s_half sm)) / u) (/ 4) 1)
      by (apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]).
    assert (Hp3r : Riemann_integrable (fun u => (psi_val (/ u) * fst (r_cpow (/ u) (s_half s))) / u) (/ 4) 1).
    { apply continuity_implies_RiemannInt; [lra | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
      apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv psi_val u); [apply continuity_pt_inv_pos; lra | apply psi_val_cont; apply Rinv_0_lt_compat; lra]
        | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half s))) u); [apply continuity_pt_inv_pos; lra | apply r_cpow_re_cont; apply Rinv_0_lt_compat; lra]]. }
    assert (Hp3i : Riemann_integrable (fun u => (psi_val (/ u) * snd (r_cpow (/ u) (s_half s))) / u) (/ 4) 1).
    { apply continuity_implies_RiemannInt; [lra | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult; [| apply continuity_pt_inv_pos; lra].
      apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv psi_val u); [apply continuity_pt_inv_pos; lra | apply psi_val_cont; apply Rinv_0_lt_compat; lra]
        | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half s))) u); [apply continuity_pt_inv_pos; lra | apply r_cpow_im_cont; apply Rinv_0_lt_compat; lra]]. }
    (* Evaluate (Hp3r, Hp3i) = K1 by RiemannInt_inv_haar on [1, 4]! *)
    assert (HK1_r_eq : RiemannInt Hp3r = RiemannInt Hpr_K1r).
    { assert (Hp3r' : Riemann_integrable (fun u => (psi_val (/ u) * fst (r_cpow (/ u) (s_half s))) / u) (/ 4) (/ 1))
        by (rewrite Rinv_1; exact Hp3r).
      assert (Heq_a : RiemannInt Hp3r = RiemannInt Hp3r')
        by (generalize Hp3r'; rewrite Rinv_1; intros p; apply RiemannInt_P5).
      assert (Hpr_K1r' : Riemann_integrable (fun v => (psi_val v * fst (r_cpow v (s_half s))) / v) 1 4)
        by (apply continuity_implies_RiemannInt; [lra | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]).
      rewrite Heq_a, (RiemannInt_inv_haar (fun v => psi_val v * fst (r_cpow v (s_half s))) 1 4 Hp3r' Hpr_K1r' ltac:(lra) ltac:(lra)
                        (fun v Hv => continuity_pt_mult _ _ v (psi_val_cont v ltac:(lra)) (r_cpow_re_cont (s_half s) v ltac:(lra)))).
      apply RiemannInt_P18; [lra | intros v Hv; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra]. }
    assert (HK1_i_eq : RiemannInt Hp3i = RiemannInt Hpr_K1i).
    { assert (Hp3i' : Riemann_integrable (fun u => (psi_val (/ u) * snd (r_cpow (/ u) (s_half s))) / u) (/ 4) (/ 1))
        by (rewrite Rinv_1; exact Hp3i).
      assert (Heq_a : RiemannInt Hp3i = RiemannInt Hp3i')
        by (generalize Hp3i'; rewrite Rinv_1; intros p; apply RiemannInt_P5).
      assert (Hpr_K1i' : Riemann_integrable (fun v => (psi_val v * snd (r_cpow v (s_half s))) / v) 1 4)
        by (apply continuity_implies_RiemannInt; [lra | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]).
      rewrite Heq_a, (RiemannInt_inv_haar (fun v => psi_val v * snd (r_cpow v (s_half s))) 1 4 Hp3i' Hpr_K1i' ltac:(lra) ltac:(lra)
                        (fun v Hv => continuity_pt_mult _ _ v (psi_val_cont v ltac:(lra)) (r_cpow_im_cont (s_half s) v ltac:(lra)))).
      apply RiemannInt_P18; [lra | intros v Hv; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra]. }
    (* Evaluate (Hp1r, Hp1i) and (Hp2r, Hp2i) by RiemannInt_r_cpow_haar! *)
    assert (Hneg_sh_nz : (- fst (s_half s), - snd (s_half s)) <> c_zero)
      by (unfold s_half, s; cbn [fst snd]; intros Heq; inversion Heq; lra).
    pose proof (RiemannInt_r_cpow_haar (- fst (s_half s), - snd (s_half s)) (/ 4) 1 Hp1r Hp1i Hneg_sh_nz ltac:(lra) ltac:(lra)) as Hev1.
    pose proof (RiemannInt_r_cpow_haar (s_half sm) (/ 4) 1 Hp2r Hp2i Hsmh_nz ltac:(lra) ltac:(lra)) as Hev2.
    rewrite r_cpow_1 in Hev1, Hev2.
    (* Express (RiemannInt Hpr_K2r, RiemannInt Hpr_K2i) as (1/2)*Hp1 - (1/2)*Hp2 + Hp3 *)
    assert (Hlin_K2 :
      RiemannInt Hpr_K2r = (1 / 2) * RiemannInt Hp1r + (- (1 / 2)) * RiemannInt Hp2r + RiemannInt Hp3r /\
      RiemannInt Hpr_K2i = (1 / 2) * RiemannInt Hp1i + (- (1 / 2)) * RiemannInt Hp2i + RiemannInt Hp3i).
    { assert (Hpr0 : Riemann_integrable (fct_cte 0) (/ 4) 1) by apply RiemannInt_P14.
      split.
      - assert (Ha : Riemann_integrable (fun u => fct_cte 0 u + (1 / 2) * (fst (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hp1r]).
        assert (Hb : Riemann_integrable (fun u => (fct_cte 0 u + (1 / 2) * (fst (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) +
                                                   (- (1 / 2)) * (fst (r_cpow u (s_half sm)) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Ha | exact Hp2r]).
        assert (Hc : Riemann_integrable (fun u => ((fct_cte 0 u + (1 / 2) * (fst (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) +
                                                   (- (1 / 2)) * (fst (r_cpow u (s_half sm)) / u)) +
                                                   1 * ((psi_val (/ u) * fst (r_cpow (/ u) (s_half s))) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Hb | exact Hp3r]).
        assert (Heq_k : RiemannInt Hpr_K2r = RiemannInt Hc).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold psi_mellin_integrand, c_scale, fct_cte; cbn [fst].
          rewrite (psi_val_modular u ltac:(lra)).
          pose proof (Hsqrt_pow u ltac:(lra)) as Hsq.
          pose proof (f_equal fst Hsq) as Hsq_r; unfold c_scale in Hsq_r; cbn [fst] in Hsq_r.
          rewrite (r_cpow_inv_base u (s_half s) ltac:(lra)).
          pose proof (sqrt_lt_R0 u ltac:(lra)).
          replace (((/ sqrt u - 1) / 2 + / sqrt u * psi_val (/ u)) / u * fst (r_cpow u (s_half sm)))
            with ((1 / 2) * ((/ sqrt u * fst (r_cpow u (s_half sm))) / u) - (1 / 2) * (fst (r_cpow u (s_half sm)) / u) +
                  (psi_val (/ u) * (/ sqrt u * fst (r_cpow u (s_half sm)))) / u) by (field; split; lra).
          rewrite Hsq_r. ring. }
        rewrite Heq_k, (RiemannInt_P13 Hb Hp3r Hc), (RiemannInt_P13 Ha Hp2r Hb), (RiemannInt_P13 Hpr0 Hp1r Ha), RiemannInt_P15. ring.
      - assert (Ha : Riemann_integrable (fun u => fct_cte 0 u + (1 / 2) * (snd (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Hpr0 | exact Hp1i]).
        assert (Hb : Riemann_integrable (fun u => (fct_cte 0 u + (1 / 2) * (snd (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) +
                                                   (- (1 / 2)) * (snd (r_cpow u (s_half sm)) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Ha | exact Hp2i]).
        assert (Hc : Riemann_integrable (fun u => ((fct_cte 0 u + (1 / 2) * (snd (r_cpow u (- fst (s_half s), - snd (s_half s))) / u)) +
                                                   (- (1 / 2)) * (snd (r_cpow u (s_half sm)) / u)) +
                                                   1 * ((psi_val (/ u) * snd (r_cpow (/ u) (s_half s))) / u)) (/ 4) 1)
          by (apply RiemannInt_P10; [exact Hb | exact Hp3i]).
        assert (Heq_k : RiemannInt Hpr_K2i = RiemannInt Hc).
        { apply RiemannInt_P18; [lra | intros u Hu].
          unfold psi_mellin_integrand, c_scale, fct_cte; cbn [snd].
          rewrite (psi_val_modular u ltac:(lra)).
          pose proof (Hsqrt_pow u ltac:(lra)) as Hsq.
          pose proof (f_equal snd Hsq) as Hsq_i; unfold c_scale in Hsq_i; cbn [snd] in Hsq_i.
          rewrite (r_cpow_inv_base u (s_half s) ltac:(lra)).
          pose proof (sqrt_lt_R0 u ltac:(lra)).
          replace (((/ sqrt u - 1) / 2 + / sqrt u * psi_val (/ u)) / u * snd (r_cpow u (s_half sm)))
            with ((1 / 2) * ((/ sqrt u * snd (r_cpow u (s_half sm))) / u) - (1 / 2) * (snd (r_cpow u (s_half sm)) / u) +
                  (psi_val (/ u) * (/ sqrt u * snd (r_cpow u (s_half sm)))) / u) by (field; split; lra).
          rewrite Hsq_i. ring. }
        rewrite Heq_k, (RiemannInt_P13 Hb Hp3i Hc), (RiemannInt_P13 Ha Hp2i Hb), (RiemannInt_P13 Hpr0 Hp1i Ha), RiemannInt_P15. ring. }
    (* Match the complex algebraic values *)
    assert (Hp1_simp : c_scale (1 / 2) (c_mul (c_inv (- fst (s_half s), - snd (s_half s))) (c_sub c_one (r_cpow (/ 4) (- fst (s_half s), - snd (s_half s))))) =
                       c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)).
    { rewrite (r_cpow_inv_base 4 _ ltac:(lra)); cbn [fst snd].
      replace (r_cpow 4 (- - fst (s_half s), - - snd (s_half s))) with (r_cpow 2 s).
      - assert (Hinv_s : c_scale (1 / 2) (c_inv (- fst (s_half s), - snd (s_half s))) = c_scale (- 1) (c_inv s)).
        { unfold c_scale, c_inv, c_norm2, s_half, s; cbn [fst snd].
          assert (Hn2 : 0 < x * x + y * y) by nra.
          f_equal; field; lra. }
        assert (Hsc_m : forall r u v, c_scale r (c_mul u v) = c_mul (c_scale r u) v)
          by (intros r [u1 u2] [v1 v2]; unfold c_scale, c_mul; simpl; f_equal; ring).
        rewrite Hsc_m, Hinv_s.
        destruct (c_inv s) as [a1 b1], (r_cpow 2 s) as [a2 b2]; unfold c_scale, c_mul, c_sub, c_one; simpl; f_equal; ring.
      - unfold r_cpow, s_half, s; cbn [fst snd].
        replace 4 with (2 * 2) by ring. rewrite ln_mult by lra.
        f_equal; field. }
    assert (Hp2_simp : c_scale (1 / 2) (c_mul (c_inv (s_half sm)) (c_sub c_one (r_cpow (/ 4) (s_half sm)))) =
                       c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))).
    { rewrite (r_cpow_inv_base 4 _ ltac:(lra)); cbn [fst snd].
      replace (r_cpow 4 (- fst (s_half sm), - snd (s_half sm))) with (r_cpow 2 (c_sub s c_one)).
      - assert (Hinv_sm : c_scale (1 / 2) (c_inv (s_half sm)) = c_inv sm).
        { unfold c_scale, c_inv, c_norm2, s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd].
          assert (Hn2 : 0 < (1 - x) * (1 - x) + (- y) * (- y)) by nra.
          f_equal; field; lra. }
        assert (Hsc_m : forall r u v, c_scale r (c_mul u v) = c_mul (c_scale r u) v)
          by (intros r [u1 u2] [v1 v2]; unfold c_scale, c_mul; simpl; f_equal; ring).
        rewrite Hsc_m, Hinv_sm. reflexivity.
      - unfold r_cpow, s_half, sm, s_mirror, s, u_not_sign, c_sub, c_one; cbn [fst snd].
        replace 4 with (2 * 2) by ring. rewrite ln_mult by lra.
        f_equal; field. }
    unfold K2, K1.
    destruct Hlin_K2 as [Hr2 Hi2].
    pose proof (f_equal fst Hev1) as H1r; pose proof (f_equal snd Hev1) as H1i; cbn [fst snd] in H1r, H1i.
    pose proof (f_equal fst Hev2) as H2r; pose proof (f_equal snd Hev2) as H2i; cbn [fst snd] in H2r, H2i.
    pose proof (f_equal fst Hp1_simp) as Hs1r; pose proof (f_equal snd Hp1_simp) as Hs1i; unfold c_scale in Hs1r, Hs1i; cbn [fst snd] in Hs1r, Hs1i.
    pose proof (f_equal fst Hp2_simp) as Hs2r; pose proof (f_equal snd Hp2_simp) as Hs2i; unfold c_scale in Hs2r, Hs2i; cbn [fst snd] in Hs2r, Hs2i.
    apply injective_projections;
      [change (RiemannInt Hpr_K2r = RiemannInt Hpr_K1r + (fst (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) - fst (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))));
       rewrite Hr2, HK1_r_eq, H1r, H2r; lra
      | change (RiemannInt Hpr_K2i = RiemannInt Hpr_K1i + (snd (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) - snd (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))));
        rewrite Hi2, HK1_i_eq, H1i, H2i; lra]. }
  (* --- PART B: [1, infty) half = J1 - w2 * (J1 - K1) --- *)
  assert (H_1_inf :
    improper_int_1_inf (fun t => fst (mellin_psi_eta_integrand s t)) (fst (c_sub J1 (c_mul w2 (c_sub J1 K1)))) /\
    improper_int_1_inf (fun t => snd (mellin_psi_eta_integrand s t)) (snd (c_sub J1 (c_mul w2 (c_sub J1 K1))))).
  { assert (Hpr_K1r' : Riemann_integrable (fun u => (psi_val u * fst (r_cpow u (s_half s))) / u) (Rmin 1 4) (Rmax 1 4)).
    { rewrite (Rmin_left 1 4 ltac:(lra)), (Rmax_right 1 4 ltac:(lra)).
      apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
    assert (Hpr_K1i' : Riemann_integrable (fun u => (psi_val u * snd (r_cpow u (s_half s))) / u) (Rmin 1 4) (Rmax 1 4)).
    { rewrite (Rmin_left 1 4 ltac:(lra)), (Rmax_right 1 4 ltac:(lra)).
      apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
    assert (HK1r_e : RiemannInt Hpr_K1r' = fst K1).
    { unfold K1; cbn [fst]. generalize Hpr_K1r'. rewrite (Rmin_left 1 4 ltac:(lra)), (Rmax_right 1 4 ltac:(lra)).
      intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra]. }
    assert (HK1i_e : RiemannInt Hpr_K1i' = snd K1).
    { unfold K1; cbn [snd]. generalize Hpr_K1i'. rewrite (Rmin_left 1 4 ltac:(lra)), (Rmax_right 1 4 ltac:(lra)).
      intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra]. }
    assert (HJ1r' : improper_int_1_inf (fun u => (psi_val u * fst (r_cpow u (s_half s))) / u) (fst J1)).
    { apply (improper_int_1_inf_ext (fun u => fst (psi_mellin_integrand s u)) _ _);
        [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]
        | exact HJ1r]. }
    assert (HJ1i' : improper_int_1_inf (fun u => (psi_val u * snd (r_cpow u (s_half s))) / u) (snd J1)).
    { apply (improper_int_1_inf_ext (fun u => snd (psi_mellin_integrand s u)) _ _);
        [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]
        | exact HJ1i]. }
    pose proof (improper_int_1_inf_scale_shift 4 (fun u => psi_val u * fst (r_cpow u (s_half s))) (fst J1) Hpr_K1r' ltac:(lra)
                  (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_re_cont (s_half s) u Hu)) HJ1r') as Hsh1r.
    pose proof (improper_int_1_inf_scale_shift 4 (fun u => psi_val u * snd (r_cpow u (s_half s))) (snd J1) Hpr_K1i' ltac:(lra)
                  (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_im_cont (s_half s) u Hu)) HJ1i') as Hsh1i.
    destruct (Rle_lt_dec 4 1) as [H4 | _]; [lra |].
    rewrite HK1r_e in Hsh1r; rewrite HK1i_e in Hsh1i.
    pose proof (improper_int_1_inf_cmul w2
                  (fun t => ((psi_val (4 * t) * fst (r_cpow (4 * t) (s_half s))) / t,
                             (psi_val (4 * t) * snd (r_cpow (4 * t) (s_half s))) / t))
                  (c_sub J1 K1) (conj Hsh1r Hsh1i)) as [Hm1r Hm1i].
    assert (Hw2_cancel : forall t, 0 < t ->
      c_mul w2 (r_cpow (4 * t) (s_half s)) = c_scale 2 (r_cpow t (s_half s))).
    { intros t Ht. unfold w2. rewrite <- r_cpow_4_half, r_cpow_mul_base by lra.
      assert (Hsc : forall r u v, c_mul (c_scale r u) v = c_scale r (c_mul u v))
        by (intros r [u1 u2] [v1 v2]; unfold c_scale, c_mul; simpl; f_equal; ring).
      rewrite Hsc. f_equal.
      replace (c_mul (r_cpow 4 (- fst (s_half s), - snd (s_half s))) (c_mul (r_cpow 4 (s_half s)) (r_cpow t (s_half s))))
        with (c_mul (c_mul (r_cpow 4 (- fst (s_half s), - snd (s_half s))) (r_cpow 4 (s_half s))) (r_cpow t (s_half s)))
        by (destruct (r_cpow 4 (- fst (s_half s), - snd (s_half s))), (r_cpow 4 (s_half s)), (r_cpow t (s_half s)); unfold c_mul; simpl; f_equal; ring).
      rewrite <- r_cpow_add_exp.
      replace (c_add (- fst (s_half s), - snd (s_half s)) (s_half s)) with c_zero
        by (destruct (s_half s); unfold c_add, c_zero; simpl; f_equal; ring).
      replace (r_cpow 4 c_zero) with c_one
        by (rewrite r_cpow_cartesian; unfold c_zero, c_one; cbn [fst snd]; rewrite !Rmult_0_l, exp_0, cos_0, sin_0; f_equal; ring).
      destruct (r_cpow t (s_half s)); unfold c_mul, c_one; simpl; f_equal; ring. }
    pose proof (improper_int_1_inf_add _ _ _ _ HJ1r (improper_int_1_inf_scale (- 1) _ _ Hm1r)) as Hsubr.
    pose proof (improper_int_1_inf_add _ _ _ _ HJ1i (improper_int_1_inf_scale (- 1) _ _ Hm1i)) as Hsubi.
    replace (fst J1 + - 1 * fst (c_mul w2 (c_sub J1 K1))) with (fst (c_sub J1 (c_mul w2 (c_sub J1 K1)))) in Hsubr by (unfold c_sub; cbn [fst]; ring).
    replace (snd J1 + - 1 * snd (c_mul w2 (c_sub J1 K1))) with (snd (c_sub J1 (c_mul w2 (c_sub J1 K1)))) in Hsubi by (unfold c_sub; cbn [snd]; ring).
    split.
    - eapply improper_int_1_inf_ext; [| | exact Hsubr].
      + intros t Ht. pose proof (Hw2_cancel t ltac:(lra)) as Hc.
        pose proof (f_equal fst Hc) as Hcr.
        unfold mellin_psi_eta_integrand, psi_mellin_integrand, psi_eta, c_mul, c_scale in *; cbn [fst snd] in *.
        replace (fst w2 * (psi_val (4 * t) * fst (r_cpow (4 * t) (s_half s)) / t) -
                 snd w2 * (psi_val (4 * t) * snd (r_cpow (4 * t) (s_half s)) / t))
          with ((psi_val (4 * t) / t) * (fst w2 * fst (r_cpow (4 * t) (s_half s)) - snd w2 * snd (r_cpow (4 * t) (s_half s))))
          by (field; lra).
        rewrite Hcr. field; lra.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj1 (mellin_psi_eta_cont s t ltac:(lra)))].
    - eapply improper_int_1_inf_ext; [| | exact Hsubi].
      + intros t Ht. pose proof (Hw2_cancel t ltac:(lra)) as Hc.
        pose proof (f_equal snd Hc) as Hci.
        unfold mellin_psi_eta_integrand, psi_mellin_integrand, psi_eta, c_mul, c_scale in *; cbn [fst snd] in *.
        replace (fst w2 * (psi_val (4 * t) * snd (r_cpow (4 * t) (s_half s)) / t) +
                 snd w2 * (psi_val (4 * t) * fst (r_cpow (4 * t) (s_half s)) / t))
          with ((psi_val (4 * t) / t) * (fst w2 * snd (r_cpow (4 * t) (s_half s)) + snd w2 * fst (r_cpow (4 * t) (s_half s))))
          by (field; lra).
        rewrite Hci. field; lra.
      + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj2 (mellin_psi_eta_cont s t ltac:(lra)))]. }
  (* --- PART C: (0, 1] half = 1/s + J2 - w2 * (J2 + K2) --- *)
  assert (H_0_1 :
    improper_int_0_1 (fun t => fst (mellin_psi_eta_integrand s t)) (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) /\
    improper_int_0_1 (fun t => snd (mellin_psi_eta_integrand s t)) (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2)))))).
  { (* Term 1: int_0^1 (1/2) * t^(s/2) / t dt = 1/s *)
    assert (HT1 : improper_int_0_1 (fun t => (1 / 2) * (fst (r_cpow t (s_half s)) / t)) (fst (c_inv s)) /\
                  improper_int_0_1 (fun t => (1 / 2) * (snd (r_cpow t (s_half s)) / t)) (snd (c_inv s))).
    { pose proof (beta_integral_eval 0%nat (s_half s) ltac:(unfold s_half, s; cbn [fst]; lra)) as [Hbr Hbi].
      cbn [euler_inv_prod] in Hbr, Hbi.
      assert (Hinv_sh : c_scale (1 / 2) (c_inv (s_half s)) = c_inv s).
      { unfold c_scale, c_inv, c_norm2, s_half, s; cbn [fst snd].
        assert (Hn2 : 0 < x * x + y * y) by nra. f_equal; field; lra. }
      pose proof (improper_int_0_1_scale (1 / 2) _ _ Hbr) as Hbr'.
      pose proof (improper_int_0_1_scale (1 / 2) _ _ Hbi) as Hbi'.
      pose proof (f_equal fst Hinv_sh) as Hsr; pose proof (f_equal snd Hinv_sh) as Hsi; unfold c_scale in Hsr, Hsi; cbn [fst snd] in Hsr, Hsi.
      rewrite Hsr in Hbr'; rewrite Hsi in Hbi'.
      split.
      - eapply improper_int_0_1_ext; [| | exact Hbr'];
          [intros t _; cbn [pow]; ring
          | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_scal; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_re_cont | apply continuity_pt_inv_pos]; lra]].
      - eapply improper_int_0_1_ext; [| | exact Hbi'];
          [intros t _; cbn [pow]; ring
          | intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; apply continuity_pt_scal; unfold Rdiv; apply continuity_pt_mult; [apply r_cpow_im_cont | apply continuity_pt_inv_pos]; lra]]. }
    (* Term 2: int_0^1 (1/sqrt t) * psi(1/t) * t^(s/2) / t dt = J2 via improper_int_0_1_inv_haar! *)
    assert (Hsqrt_pos : forall t, 0 < t ->
      c_scale (/ sqrt t) (r_cpow t (s_half s)) = r_cpow (/ t) (s_half sm)).
    { intros t Ht. rewrite !r_cpow_cartesian. unfold c_scale, s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd].
      rewrite ln_Rinv by exact Ht.
      assert (Hsq_e : / sqrt t = exp (- (1 / 2) * ln t)).
      { rewrite <- (exp_ln t) at 1 by exact Ht.
        replace (ln t) with (1 / 2 * ln t + 1 / 2 * ln t) by lra.
        rewrite exp_plus, sqrt_square by (left; apply exp_pos).
        replace (- (1 / 2) * (1 / 2 * ln t + 1 / 2 * ln t)) with (- (1 / 2 * ln t)) by lra.
        rewrite exp_Ropp. reflexivity. }
      rewrite Hsq_e.
      replace ((1 - x) / 2 * - ln t) with (- (1 / 2) * ln t + x / 2 * ln t) by lra.
      rewrite exp_plus. replace (- y / 2 * - ln t) with (y / 2 * ln t) by lra.
      f_equal; ring. }
    assert (HJ2r' : improper_int_1_inf (fun u => (psi_val u * fst (r_cpow u (s_half sm))) / u) (fst J2)).
    { apply (improper_int_1_inf_ext (fun u => fst (psi_mellin_integrand sm u)) _ _);
        [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]
        | exact HJ2r]. }
    assert (HJ2i' : improper_int_1_inf (fun u => (psi_val u * snd (r_cpow u (s_half sm))) / u) (snd J2)).
    { apply (improper_int_1_inf_ext (fun u => snd (psi_mellin_integrand sm u)) _ _);
        [intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra
        | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]
        | exact HJ2i]. }
    assert (HT2 : improper_int_0_1 (fun t => (psi_val (/ t) * fst (r_cpow (/ t) (s_half sm))) / t) (fst J2) /\
                  improper_int_0_1 (fun t => (psi_val (/ t) * snd (r_cpow (/ t) (s_half sm))) / t) (snd J2)).
    { split.
      - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ t) * fst (r_cpow (/ t) (s_half sm))) (fst J2)
                        (fun t Ht => continuity_pt_mult _ _ t (continuity_pt_comp Rinv psi_val t (continuity_pt_inv_pos t Ht) (psi_val_cont (/ t) (Rinv_0_lt_compat t Ht)))
                                       (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_re_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
        eapply improper_int_1_inf_ext; [| | exact HJ2r'];
          [intros u Hu; rewrite Rinv_inv; reflexivity
          | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun v => psi_val (/ v)) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv psi_val (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply psi_val_cont; rewrite Rinv_inv; lra]] | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow (/ v) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_re_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]].
      - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ t) * snd (r_cpow (/ t) (s_half sm))) (snd J2)
                        (fun t Ht => continuity_pt_mult _ _ t (continuity_pt_comp Rinv psi_val t (continuity_pt_inv_pos t Ht) (psi_val_cont (/ t) (Rinv_0_lt_compat t Ht)))
                                       (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_im_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
        eapply improper_int_1_inf_ext; [| | exact HJ2i'];
          [intros u Hu; rewrite Rinv_inv; reflexivity
          | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun v => psi_val (/ v)) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv psi_val (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply psi_val_cont; rewrite Rinv_inv; lra]] | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow (/ v) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_im_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]]. }
    (* Term 3: int_0^1 (1/sqrt t) * psi(1/(4t)) * t^(s/2) / t dt = w2 * (J2 + K2) via inv_haar + scale_shift(1/4)! *)
    assert (Hpr_K2r' : Riemann_integrable (fun u => (psi_val u * fst (r_cpow u (s_half sm))) / u) (Rmin 1 (/ 4)) (Rmax 1 (/ 4))).
    { rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
      apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_re_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
    assert (Hpr_K2i' : Riemann_integrable (fun u => (psi_val u * snd (r_cpow u (s_half sm))) / u) (Rmin 1 (/ 4)) (Rmax 1 (/ 4))).
    { rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
      apply continuity_implies_RiemannInt; [lra | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply psi_val_cont | apply r_cpow_im_cont]; lra | apply continuity_pt_inv_pos; lra]]. }
    assert (HK2r_e : RiemannInt Hpr_K2r' = fst K2).
    { unfold K2; cbn [fst]. generalize Hpr_K2r'. rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
      intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [fst]; field; lra]. }
    assert (HK2i_e : RiemannInt Hpr_K2i' = snd K2).
    { unfold K2; cbn [snd]. generalize Hpr_K2i'. rewrite (Rmin_right 1 (/ 4) ltac:(lra)), (Rmax_left 1 (/ 4) ltac:(lra)).
      intros p. apply RiemannInt_P18; [lra | intros u Hu; unfold psi_mellin_integrand, c_scale; cbn [snd]; field; lra]. }
    pose proof (improper_int_1_inf_scale_shift (/ 4) (fun u => psi_val u * fst (r_cpow u (s_half sm))) (fst J2) Hpr_K2r' ltac:(lra)
                  (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_re_cont (s_half sm) u Hu)) HJ2r') as Hsh2r.
    pose proof (improper_int_1_inf_scale_shift (/ 4) (fun u => psi_val u * snd (r_cpow u (s_half sm))) (snd J2) Hpr_K2i' ltac:(lra)
                  (fun u Hu => continuity_pt_mult _ _ u (psi_val_cont u Hu) (r_cpow_im_cont (s_half sm) u Hu)) HJ2i') as Hsh2i.
    destruct (Rle_lt_dec (/ 4) 1) as [_ | H4]; [| lra].
    rewrite HK2r_e in Hsh2r; rewrite HK2i_e in Hsh2i.
    pose proof (improper_int_1_inf_cmul w2
                  (fun v => ((psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm))) / v,
                             (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm))) / v))
                  (c_add J2 K2) (conj Hsh2r Hsh2i)) as [Hm2r Hm2i].
    assert (Hw2_sm : forall v, 0 < v -> c_mul w2 (r_cpow (/ 4 * v) (s_half sm)) = r_cpow v (s_half sm)).
    { intros v Hv. unfold w2. rewrite <- r_cpow_4_mirror_half, r_cpow_mul_base by lra. fold sm.
      replace (c_mul (r_cpow 4 (s_half sm)) (c_mul (r_cpow (/ 4) (s_half sm)) (r_cpow v (s_half sm))))
        with (c_mul (c_mul (r_cpow 4 (s_half sm)) (r_cpow (/ 4) (s_half sm))) (r_cpow v (s_half sm)))
        by (destruct (r_cpow 4 (s_half sm)), (r_cpow (/ 4) (s_half sm)), (r_cpow v (s_half sm)); unfold c_mul; simpl; f_equal; ring).
      replace (c_mul (r_cpow 4 (s_half sm)) (r_cpow (/ 4) (s_half sm)))
        with (r_cpow (4 * / 4) (s_half sm)) by (apply r_cpow_mul_base; lra).
      rewrite Rinv_r by lra. rewrite r_cpow_1.
      destruct (r_cpow v (s_half sm)); unfold c_mul, c_one; simpl; f_equal; ring. }
    assert (HT3_1inf :
      improper_int_1_inf (fun v => (psi_val (/ 4 * v) * fst (r_cpow v (s_half sm))) / v) (fst (c_mul w2 (c_add J2 K2))) /\
      improper_int_1_inf (fun v => (psi_val (/ 4 * v) * snd (r_cpow v (s_half sm))) / v) (snd (c_mul w2 (c_add J2 K2)))).
    { split.
      - eapply improper_int_1_inf_ext; [| | exact Hm2r].
        + intros v Hv. pose proof (f_equal fst (Hw2_sm v ltac:(lra))) as Hvr.
          unfold c_mul in Hvr |- *; cbn [fst snd] in *.
          replace (fst w2 * (psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm)) / v) -
                   snd w2 * (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm)) / v))
            with ((psi_val (/ 4 * v) / v) * (fst w2 * fst (r_cpow (/ 4 * v) (s_half sm)) - snd w2 * snd (r_cpow (/ 4 * v) (s_half sm))))
            by (field; lra).
          rewrite Hvr. field; lra.
        + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => / 4 * y0) psi_val v); [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply psi_val_cont; lra] | apply r_cpow_re_cont; lra] | apply continuity_pt_inv_pos; lra]].
      - eapply improper_int_1_inf_ext; [| | exact Hm2i].
        + intros v Hv. pose proof (f_equal snd (Hw2_sm v ltac:(lra))) as Hvi.
          unfold c_mul in Hvi |- *; cbn [fst snd] in *.
          replace (fst w2 * (psi_val (/ 4 * v) * snd (r_cpow (/ 4 * v) (s_half sm)) / v) +
                   snd w2 * (psi_val (/ 4 * v) * fst (r_cpow (/ 4 * v) (s_half sm)) / v))
            with ((psi_val (/ 4 * v) / v) * (fst w2 * snd (r_cpow (/ 4 * v) (s_half sm)) + snd w2 * fst (r_cpow (/ 4 * v) (s_half sm))))
            by (field; lra).
          rewrite Hvi. field; lra.
        + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros v Hv; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp (fun y0 => / 4 * y0) psi_val v); [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply psi_val_cont; lra] | apply r_cpow_im_cont; lra] | apply continuity_pt_inv_pos; lra]]. }
    assert (HT3 : improper_int_0_1 (fun t => (psi_val (/ (4 * t)) * fst (r_cpow (/ t) (s_half sm))) / t) (fst (c_mul w2 (c_add J2 K2))) /\
                  improper_int_0_1 (fun t => (psi_val (/ (4 * t)) * snd (r_cpow (/ t) (s_half sm))) / t) (snd (c_mul w2 (c_add J2 K2)))).
    { assert (Hcont_p4 : forall t, 0 < t -> continuity_pt (fun y0 => psi_val (/ (4 * y0))) t).
      { intros t Ht. apply (continuity_pt_comp (fun y0 => / (4 * y0)) psi_val t).
        - apply (continuity_pt_comp (fun y0 => 4 * y0) Rinv t);
            [apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | apply continuity_pt_inv_pos; lra].
        - apply psi_val_cont; apply Rinv_0_lt_compat; lra. }
      split.
      - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ (4 * t)) * fst (r_cpow (/ t) (s_half sm))) _
                        (fun t Ht => continuity_pt_mult _ _ t (Hcont_p4 t Ht)
                                       (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_re_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
        eapply improper_int_1_inf_ext; [| | exact (proj1 HT3_1inf)].
        + intros u Hu. replace (/ (4 * / u)) with (/ 4 * u) by (field; lra). rewrite Rinv_inv. reflexivity.
        + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun y0 => psi_val (/ (4 * y0))) u); [apply continuity_pt_inv_pos; lra | apply Hcont_p4; apply Rinv_0_lt_compat; lra] | apply (continuity_pt_comp Rinv (fun y0 => fst (r_cpow (/ y0) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => fst (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_re_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]].
      - apply (proj2 (improper_int_0_1_inv_haar (fun t => psi_val (/ (4 * t)) * snd (r_cpow (/ t) (s_half sm))) _
                        (fun t Ht => continuity_pt_mult _ _ t (Hcont_p4 t Ht)
                                       (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) t (continuity_pt_inv_pos t Ht) (r_cpow_im_cont (s_half sm) (/ t) (Rinv_0_lt_compat t Ht)))))).
        eapply improper_int_1_inf_ext; [| | exact (proj2 HT3_1inf)].
        + intros u Hu. replace (/ (4 * / u)) with (/ 4 * u) by (field; lra). rewrite Rinv_inv. reflexivity.
        + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu; unfold Rdiv; apply continuity_pt_mult; [apply continuity_pt_mult; [apply (continuity_pt_comp Rinv (fun y0 => psi_val (/ (4 * y0))) u); [apply continuity_pt_inv_pos; lra | apply Hcont_p4; apply Rinv_0_lt_compat; lra] | apply (continuity_pt_comp Rinv (fun y0 => snd (r_cpow (/ y0) (s_half sm))) u); [apply continuity_pt_inv_pos; lra | apply (continuity_pt_comp Rinv (fun v => snd (r_cpow v (s_half sm))) (/ u)); [apply continuity_pt_inv_pos; apply Rinv_0_lt_compat; lra | apply r_cpow_im_cont; rewrite Rinv_inv; lra]]] | apply continuity_pt_inv_pos; lra]]. }
    (* Combine T1 + T2 - T3 on (0, 1] *)
    pose proof (improper_int_0_1_add _ _ _ _ (proj1 HT1)
                  (improper_int_0_1_add _ _ _ _ (proj1 HT2) (improper_int_0_1_scale (- 1) _ _ (proj1 HT3)))) as H0r.
    pose proof (improper_int_0_1_add _ _ _ _ (proj2 HT1)
                  (improper_int_0_1_add _ _ _ _ (proj2 HT2) (improper_int_0_1_scale (- 1) _ _ (proj2 HT3)))) as H0i.
    replace (fst (c_inv s) + (fst J2 + - 1 * fst (c_mul w2 (c_add J2 K2))))
      with (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) in H0r by (unfold c_add, c_sub; cbn [fst]; ring).
    replace (snd (c_inv s) + (snd J2 + - 1 * snd (c_mul w2 (c_add J2 K2))))
      with (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))) in H0i by (unfold c_add, c_sub; cbn [snd]; ring).
    split.
    - eapply improper_int_0_1_ext; [| | exact H0r].
      + intros t Ht. unfold mellin_psi_eta_integrand, c_scale; cbn [fst].
        rewrite (psi_eta_modular t (proj1 Ht)).
        pose proof (f_equal fst (Hsqrt_pos t (proj1 Ht))) as Hsr; unfold c_scale in Hsr; cbn [fst] in Hsr.
        pose proof (sqrt_lt_R0 t (proj1 Ht)).
        replace ((1 / 2 + / sqrt t * (psi_val (/ t) - psi_val (/ (4 * t)))) / t * fst (r_cpow t (s_half s)))
          with (1 / 2 * (fst (r_cpow t (s_half s)) / t) +
                ((psi_val (/ t) * (/ sqrt t * fst (r_cpow t (s_half s)))) / t +
                 - 1 * ((psi_val (/ (4 * t)) * (/ sqrt t * fst (r_cpow t (s_half s)))) / t))) by (field; split; lra).
        rewrite Hsr. reflexivity.
      + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (mellin_psi_eta_cont s t ltac:(lra)))].
    - eapply improper_int_0_1_ext; [| | exact H0i].
      + intros t Ht. unfold mellin_psi_eta_integrand, c_scale; cbn [snd].
        rewrite (psi_eta_modular t (proj1 Ht)).
        pose proof (f_equal snd (Hsqrt_pos t (proj1 Ht))) as Hsi; unfold c_scale in Hsi; cbn [snd] in Hsi.
        pose proof (sqrt_lt_R0 t (proj1 Ht)).
        replace ((1 / 2 + / sqrt t * (psi_val (/ t) - psi_val (/ (4 * t)))) / t * snd (r_cpow t (s_half s)))
          with (1 / 2 * (snd (r_cpow t (s_half s)) / t) +
                ((psi_val (/ t) * (/ sqrt t * snd (r_cpow t (s_half s)))) / t +
                 - 1 * ((psi_val (/ (4 * t)) * (/ sqrt t * snd (r_cpow t (s_half s)))) / t))) by (field; split; lra).
        rewrite Hsi. reflexivity.
      + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (mellin_psi_eta_cont s t ltac:(lra)))]. }
  (* --- PART D: Algebraic assembly (0, 1] + [1, infty) = (1 - w2) * X --- *)
  assert (Halg :
    c_add (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))
          (c_sub J1 (c_mul w2 (c_sub J1 K1))) =
    c_mul (eta_factor s) X).
  { rewrite HX_eq, HK2_eq. unfold eta_factor. fold w2.
    (* Check the pole-term identity:
       1/s - w2 * ((2^s - 1)/s - (1 - 2^(s-1))/(1-s)) = (1 - w2) * 1/(s*(s-1))! *)
    assert (Hw2_2s : c_mul w2 (r_cpow 2 s) = (2, 0)).
    { unfold w2. rewrite <- r_cpow_nat_neg by lia.
      replace (INR 2) with 2 by (simpl; ring).
      assert (Hsc : forall r u v, c_mul (c_scale r u) v = c_scale r (c_mul u v))
        by (intros r [u1 u2] [v1 v2]; unfold c_scale, c_mul; simpl; f_equal; ring).
      rewrite Hsc, <- r_cpow_add_exp.
      replace (c_add (- fst s, - snd s) s) with c_zero
        by (destruct s; unfold c_add, c_zero; simpl; f_equal; ring).
      replace (r_cpow 2 c_zero) with c_one
        by (rewrite r_cpow_cartesian; unfold c_zero, c_one; cbn [fst snd]; rewrite !Rmult_0_l, exp_0, cos_0, sin_0; f_equal; ring).
      unfold c_scale, c_one; simpl; f_equal; ring. }
    assert (Hw2_2sm1 : c_mul w2 (r_cpow 2 (c_sub s c_one)) = c_one).
    { replace (c_sub s c_one) with (c_add s (- 1, 0))
        by (destruct s; unfold c_sub, c_add, c_one; simpl; f_equal; ring).
      rewrite r_cpow_add_exp.
      replace (c_mul w2 (c_mul (r_cpow 2 s) (r_cpow 2 (- 1, 0))))
        with (c_mul (c_mul w2 (r_cpow 2 s)) (r_cpow 2 (- 1, 0)))
        by (destruct w2, (r_cpow 2 s), (r_cpow 2 (- 1, 0)); unfold c_mul; simpl; f_equal; ring).
      rewrite Hw2_2s, r_cpow_cartesian; cbn [fst snd].
      rewrite Rmult_0_l, cos_0, sin_0.
      replace (- 1 * ln 2) with (- ln 2) by ring. rewrite exp_Ropp, exp_ln by lra.
      unfold c_mul, c_one; simpl; f_equal; field. }
    assert (Hpole_sum : c_add (c_inv s) (c_inv sm) = c_scale (- 1) (xi_pole_term s)).
    { unfold xi_pole_term, sm, s_mirror, s, u_not_sign, c_add, c_inv, c_mul, c_sub, c_one, c_scale, c_norm2; cbn [fst snd].
      assert (H1 : 0 < x * x + y * y) by nra.
      assert (H2 : 0 < (1 - x) * (1 - x) + - y * - y) by nra.
      assert (H3 : 0 < (x * (x - 1) - y * (y - 0)) * (x * (x - 1) - y * (y - 0)) +
                       (x * (y - 0) + y * (x - 1)) * (x * (y - 0) + y * (x - 1))).
      { replace ((x * (x - 1) - y * (y - 0)) * (x * (x - 1) - y * (y - 0)) +
                 (x * (y - 0) + y * (x - 1)) * (x * (y - 0) + y * (x - 1)))
          with ((x * x + y * y) * ((1 - x) * (1 - x) + (- y) * (- y))) by ring. nra. }
      f_equal; field; repeat split; lra. }
    (* Multiply out using Hw2_2s, Hw2_2sm1, Hpole_sum *)
    assert (Hpole_eq :
      c_sub (c_inv s)
            (c_mul w2 (c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                             (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))))) =
      c_mul (c_sub c_one w2) (xi_pole_term s)).
    { (* First simplify w2 * (2^s - 1) = (2, 0) - w2 and w2 * (1 - 2^(s-1)) = w2 - 1 *)
      assert (H_a : c_mul w2 (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) =
                    c_mul (c_inv s) (c_sub (2, 0) w2)).
      { rewrite <- Hw2_2s.
        destruct w2, (c_inv s), (r_cpow 2 s); unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
      assert (H_b : c_mul w2 (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one)))) =
                    c_mul (c_inv sm) (c_sub w2 c_one)).
      { rewrite <- Hw2_2sm1 at 3.
        destruct w2, (c_inv sm), (r_cpow 2 (c_sub s c_one)); unfold c_mul, c_sub, c_one; simpl; f_equal; ring. }
      assert (Hdist : forall a b c, c_mul a (c_sub b c) = c_sub (c_mul a b) (c_mul a c))
        by (intros [a1 a2] [b1 b2] [c1 c2]; unfold c_mul, c_sub; simpl; f_equal; ring).
      rewrite Hdist, H_a, H_b.
      (* LHS = 1/s - (1/s)*(2 - w2) + (1/sm)*(w2 - 1) = (w2 - 1) * (1/s + 1/sm) = (1 - w2) * xi_pole_term s *)
      assert (Hfac : c_sub (c_inv s) (c_sub (c_mul (c_inv s) (c_sub (2, 0) w2)) (c_mul (c_inv sm) (c_sub w2 c_one))) =
                     c_mul (c_sub w2 c_one) (c_add (c_inv s) (c_inv sm)))
        by (destruct w2, (c_inv s), (c_inv sm); unfold c_mul, c_add, c_sub, c_one; simpl; f_equal; ring).
      rewrite Hfac, Hpole_sum.
      destruct w2, (xi_pole_term s); unfold c_mul, c_sub, c_one, c_scale; simpl; f_equal; ring. }
    set (P1 := c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
                     (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))).
    fold P1 in Hpole_eq.
    assert (Hrew :
      c_add (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 (c_add K1 P1)))))
            (c_sub J1 (c_mul w2 (c_sub J1 K1))) =
      c_add (c_sub (c_inv s) (c_mul w2 P1)) (c_mul (c_sub c_one w2) (c_add J1 J2)))
      by (destruct (c_inv s), J1, J2, w2, K1, P1; unfold c_add, c_sub, c_mul, c_one; simpl; f_equal; ring).
    rewrite Hrew, Hpole_eq.
    destruct (c_sub c_one w2), (xi_pole_term s), (c_add J1 J2); unfold c_add, c_mul; simpl; f_equal; ring. }
  rewrite <- Halg.
  split;
    [exists (fst (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))),
            (fst (c_sub J1 (c_mul w2 (c_sub J1 K1))));
     split; [exact (proj1 H_0_1) | split; [exact (proj1 H_1_inf) | unfold c_add; cbn [fst]; reflexivity]]
    | exists (snd (c_add (c_inv s) (c_sub J2 (c_mul w2 (c_add J2 K2))))),
             (snd (c_sub J1 (c_mul w2 (c_sub J1 K1))));
      split; [exact (proj2 H_0_1) | split; [exact (proj2 H_1_inf) | unfold c_add; cbn [snd]; reflexivity]]].
Qed.
