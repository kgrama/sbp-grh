(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao3_TwistedMellinLambda.v — Completed Primitive Dirichlet L-Functions
    Lambda0 / Lambda1 and Exact Functional Equations (P87 composed analysis series,
    strictly below P108/P117).

    Re-exports [P87ao3a_TwistedMellinL] and proves:
      1. [mellin_theta0_1_inf_exists] and [mellin_theta1_1_inf_exists] for ALL [s : C].
      2. Completed L-functions [lambda0_spec] and [lambda1_spec] (existence & uniqueness).
      3. Haar-inversion links [mellin_theta0_eq_lambda0] and [mellin_theta1_eq_lambda1].
      4. Exact mirror functional equations [lambda0_functional_eq] and
         [lambda1_functional_eq].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp RiemannInt.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N09_RadialDecayLine
                        N11_GaussianLine N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral P85m2_MellinEta P87c_PsiEtaModular
                        P87ao1b_PrimitiveGaussSums P87ao2_TwistedThetaModular.
From SBP Require Export P87ao3a_TwistedMellinL.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. [1, infty) EXISTENCE FOR ALL s : C & COMPLETED LAMBDA FUNCTIONS        *)
(** ========================================================================= *)

Definition c_improper_int_1_inf (f : R -> C) (L : C) : Prop :=
  improper_int_1_inf (fun t => fst (f t)) (fst L) /\
  improper_int_1_inf (fun t => snd (f t)) (snd L).

Lemma c_improper_int_1_inf_unique : forall f L1 L2,
  c_improper_int_1_inf f L1 -> c_improper_int_1_inf f L2 -> L1 = L2.
Proof.
  intros f [a1 b1] [a2 b2] [Hr1 Hi1] [Hr2 Hi2]; f_equal;
    [exact (improper_int_1_inf_unique _ _ _ Hr1 Hr2)
    | exact (improper_int_1_inf_unique _ _ _ Hi1 Hi2)].
Qed.

Lemma c_improper_int_1_inf_add : forall f g Lf Lg,
  c_improper_int_1_inf f Lf -> c_improper_int_1_inf g Lg ->
  c_improper_int_1_inf (fun t => c_add (f t) (g t)) (c_add Lf Lg).
Proof.
  intros f g [fr fi] [gr gi] [Hfr Hfi] [Hgr Hgi]; split; cbn [fst snd];
    apply improper_int_1_inf_add; assumption.
Qed.

Lemma c_improper_int_1_inf_ext_cont : forall f g L,
  (forall t, 1 <= t -> f t = g t) ->
  (forall t, 1 <= t -> continuity_pt (fun u => fst (g u)) t /\ continuity_pt (fun u => snd (g u)) t) ->
  c_improper_int_1_inf f L ->
  c_improper_int_1_inf g L.
Proof.
  intros f g L Hext Hcont [Hr Hi]; split.
  - apply (improper_int_1_inf_ext (fun t => fst (f t)) (fun t => fst (g t)) (fst L));
      [intros t Ht; rewrite Hext by exact Ht; reflexivity
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj1 (Hcont t ltac:(lra)))]
      | exact Hr].
  - apply (improper_int_1_inf_ext (fun t => snd (f t)) (fun t => snd (g t)) (snd L));
      [intros t Ht; rewrite Hext by exact Ht; reflexivity
      | intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj2 (Hcont t ltac:(lra)))]
      | exact Hi].
Qed.

Lemma c_improper_int_1_inf_exists_dom : forall (f : R -> C) (c0 x B : R),
  0 < c0 -> 0 <= B ->
  (forall t, 1 <= t -> continuity_pt (fun u => fst (f u)) t /\ continuity_pt (fun u => snd (f u)) t) ->
  (forall t, 1 <= t -> c_abs (f t) <= B * (exp (- c0 * t) / t * exp (x * ln t))) ->
  exists I : C, c_improper_int_1_inf f I.
Proof.
  intros f c0 x B Hc0 HB Hcont Hdom.
  set (xp := Rmax 1 x).
  assert (Hxp_pos : 0 < fst (xp, 0)) by (cbn [fst]; unfold xp; pose proof (Rmax_l 1 x); lra).
  destruct (gamma_mellin_exp c0 (xp, 0) (gamma_val (xp, 0) Hxp_pos) Hc0 (gamma_val_spec (xp, 0) Hxp_pos))
    as [[Gx0 [Gx1 [_ [HGx1 _]]]] _].
  cbn [fst snd] in HGx1.
  assert (Hg_eq : forall t, 1 <= t ->
    B * fst (c_scale (exp (- c0 * t) / t) (r_cpow t (xp, 0))) = B * (exp (- c0 * t) / t * exp (xp * ln t))).
  { intros t Ht; unfold c_scale; rewrite r_cpow_cartesian; cbn [fst snd]; rewrite Rmult_0_l, cos_0, Rmult_1_r; reflexivity. }
  assert (Hg_int : improper_int_1_inf (fun t => B * (exp (- c0 * t) / t * exp (xp * ln t))) (B * Gx1)).
  { pose proof (improper_int_1_inf_scale B _ _ HGx1) as Hsc.
    apply (improper_int_1_inf_ext _ _ (B * Gx1) Hg_eq); [| exact Hsc].
    intros B0 HB0; constructor; apply continuity_implies_RiemannInt; [exact HB0 | intros t Ht].
    apply continuity_pt_scal, continuity_pt_mult.
    - unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp (fun u => - c0 * u) exp t);
           [apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
           | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]
        | apply continuity_pt_inv_pos; lra].
    - apply (continuity_pt_comp (fun u => xp * ln u) exp t);
        [apply continuity_pt_scal, continuity_pt_ln_pos; lra | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]. }
  assert (Hdom' : forall t, 1 <= t -> c_abs (f t) <= B * (exp (- c0 * t) / t * exp (xp * ln t))).
  { intros t Ht. eapply Rle_trans; [apply Hdom; exact Ht |].
    assert (Hln : 0 <= ln t) by (rewrite <- ln_1; destruct Ht as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hxxp : x * ln t <= xp * ln t) by (unfold xp; pose proof (Rmax_r 1 x); nra).
    assert (Hex : exp (x * ln t) <= exp (xp * ln t))
      by (destruct Hxxp as [Hl | ->]; [left; apply exp_increasing; exact Hl | right; reflexivity]).
    pose proof (exp_pos (- c0 * t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; lra).
    replace (B * (exp (- c0 * t) / t * exp (x * ln t)))
      with (exp (x * ln t) * (B * (exp (- c0 * t) / t))) by (unfold Rdiv; ring).
    replace (B * (exp (- c0 * t) / t * exp (xp * ln t)))
      with (exp (xp * ln t) * (B * (exp (- c0 * t) / t))) by (unfold Rdiv; ring).
    apply Rmult_le_compat_r; [unfold Rdiv; repeat apply Rmult_le_pos; lra | exact Hex]. }
  assert (Hcomp : forall z, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z).
  { intros [a b]; unfold c_abs, c_norm2; cbn [fst snd]; split;
      rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra. }
  destruct (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => proj1 (Hcont t Ht))
              (fun t Ht => Rle_trans _ _ _ (proj1 (Hcomp (f t))) (Hdom' t Ht)) Hg_int) as [Ir HIr].
  destruct (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => proj2 (Hcont t Ht))
              (fun t Ht => Rle_trans _ _ _ (proj2 (Hcomp (f t))) (Hdom' t Ht)) Hg_int) as [Ii HIi].
  exists (Ir, Ii); split; assumption.
Qed.

Lemma mellin_theta0_1_inf_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  exists I : C, c_improper_int_1_inf (mellin_theta0_integrand q phi s) I.
Proof.
  intros q phi [x y] Hq Hprim.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  apply (c_improper_int_1_inf_exists_dom (mellin_theta0_integrand q phi (x, y)) (PI / IZR q) (x / 2) (2 * IZR q)
           ltac:(apply Rdiv_lt_0_compat; assumption) ltac:(lra)
           (fun t Ht => mellin_theta0_cont q phi (x, y) t Hq ltac:(lra))).
  intros t Ht. unfold mellin_theta0_integrand.
  rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
  pose proof (theta0_tail_bound q phi t 0%nat Hq Hprim ltac:(lra)) as Htl.
  cbn [theta0_partial c_sum_from1 c_sum] in Htl.
  replace (c_sub (theta0_val q phi t) c_zero) with (theta0_val q phi t) in Htl
    by (destruct (theta0_val q phi t); unfold c_sub, c_zero; simpl; f_equal; ring).
  assert (Hg_eq : gauss_kernel (t / IZR q) (INR 1) = exp (- (PI / IZR q) * t))
    by (unfold gauss_kernel; change (INR 1) with 1; f_equal; field; lra).
  rewrite Hg_eq in Htl.
  unfold s_half; cbn [fst]; pose proof (exp_pos (x / 2 * ln t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; lra).
  replace (/ t * (c_abs (theta0_val q phi t) * exp (x / 2 * ln t)))
    with (c_abs (theta0_val q phi t) * (/ t * exp (x / 2 * ln t))) by ring.
  eapply Rle_trans; [apply Rmult_le_compat_r; [nra | exact Htl] | unfold Rdiv; right; ring].
Qed.

Lemma mellin_theta1_1_inf_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  exists I : C, c_improper_int_1_inf (mellin_theta1_integrand q phi s) I.
Proof.
  intros q phi [x y] Hq Hprim.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  set (B := 2 * IZR q + 16 * IZR q * sqrt (IZR q / (2 * PI))).
  assert (HB_nn : 0 <= B) by (unfold B; pose proof (sqrt_pos (IZR q / (2 * PI))); apply Rplus_le_le_0_compat; repeat apply Rmult_le_pos; lra).
  apply (c_improper_int_1_inf_exists_dom (mellin_theta1_integrand q phi (x, y)) (PI / IZR q) ((x + 1) / 2) B
           ltac:(apply Rdiv_lt_0_compat; assumption) HB_nn
           (fun t Ht => mellin_theta1_cont q phi (x, y) t Hq ltac:(lra))).
  intros t Ht. unfold mellin_theta1_integrand, s_odd_half.
  rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
  pose proof (theta1_tail_bound q phi t 0%nat Hq Hprim ltac:(lra)) as Htl.
  cbn [theta1_partial c_sum_from1 c_sum] in Htl.
  replace (c_sub (theta1_val q phi t) c_zero) with (theta1_val q phi t) in Htl
    by (destruct (theta1_val q phi t); unfold c_sub, c_zero; simpl; f_equal; ring).
  assert (Hg_eq : gauss_kernel (t / IZR q) (INR 1) = exp (- (PI / IZR q) * t))
    by (unfold gauss_kernel; change (INR 1) with 1; f_equal; field; lra).
  rewrite Hg_eq in Htl; change (INR 1) with 1 in Htl.
  assert (Hsq1 : / sqrt t <= 1).
  { assert (Hsqt : 1 <= sqrt t)
      by (rewrite <- sqrt_1; destruct Ht as [Hl | <-]; [left; apply sqrt_lt_1_alt; lra | right; reflexivity]).
    apply Rmult_le_reg_l with (sqrt t); [lra | rewrite Rinv_r; lra]. }
  pose proof (sqrt_pos (IZR q / (2 * PI))); pose proof (exp_pos (- (PI / IZR q) * t)).
  assert (H2_t : 16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t * exp (- (PI / IZR q) * t) <=
                 16 * IZR q * sqrt (IZR q / (2 * PI)) * exp (- (PI / IZR q) * t)).
  { apply Rmult_le_compat_r; [lra |].
    rewrite <- (Rmult_1_r (16 * IZR q * sqrt (IZR q / (2 * PI)))) at 2.
    apply Rmult_le_compat_l; [repeat apply Rmult_le_pos; lra | exact Hsq1]. }
  assert (Hth : c_abs (theta1_val q phi t) <= B * exp (- (PI / IZR q) * t)).
  { replace (B * exp (- (PI / IZR q) * t))
      with (2 * IZR q * exp (- (PI / IZR q) * t) + 16 * IZR q * sqrt (IZR q / (2 * PI)) * exp (- (PI / IZR q) * t))
      by (unfold B; ring).
    lra. }
  cbn [fst]; pose proof (exp_pos ((x + 1) / 2 * ln t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; lra).
  replace (/ t * (c_abs (theta1_val q phi t) * exp ((x + 1) / 2 * ln t)))
    with (c_abs (theta1_val q phi t) * (/ t * exp ((x + 1) / 2 * ln t))) by ring.
  eapply Rle_trans; [apply Rmult_le_compat_r; [nra | exact Hth] | unfold Rdiv; right; ring].
Qed.

Definition lambda0_spec (q : Z) (phi : Z -> R) (s X : C) : Prop :=
  c_improper_int_1_inf
    (fun t => c_add (mellin_theta0_integrand q phi s t)
                    (c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t)))
    X.

Definition lambda1_spec (q : Z) (phi : Z -> R) (s X : C) : Prop :=
  c_improper_int_1_inf
    (fun t => c_add (mellin_theta1_integrand q phi s t)
                    (c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t)))
    X.

Lemma lambda0_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  exists X : C, lambda0_spec q phi s X.
Proof.
  intros q phi s Hq Hprim.
  destruct (mellin_theta0_1_inf_exists q phi s Hq Hprim) as [I1 HI1].
  destruct (mellin_theta0_1_inf_exists q (fun n => - phi n) (s_mirror s) Hq
              (phase_char_conj_is_primitive q phi Hprim)) as [I2 HI2].
  exists (c_add I1 (c_mul (eps0_chi q phi) I2)).
  apply c_improper_int_1_inf_add; [exact HI1 |].
  exact (improper_int_1_inf_cmul (eps0_chi q phi) _ I2 HI2).
Qed.

Lemma lambda1_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  exists X : C, lambda1_spec q phi s X.
Proof.
  intros q phi s Hq Hprim.
  destruct (mellin_theta1_1_inf_exists q phi s Hq Hprim) as [I1 HI1].
  destruct (mellin_theta1_1_inf_exists q (fun n => - phi n) (s_mirror s) Hq
              (phase_char_conj_is_primitive q phi Hprim)) as [I2 HI2].
  exists (c_add I1 (c_mul (eps1_chi q phi) I2)).
  apply c_improper_int_1_inf_add; [exact HI1 |].
  exact (improper_int_1_inf_cmul (eps1_chi q phi) _ I2 HI2).
Qed.

(** ========================================================================= *)
(** 2. HAAR INVERSION LINK & EXACT MIRROR FUNCTIONAL EQUATIONS                *)
(** ========================================================================= *)

Lemma mellin_theta0_0_1_haar : forall q phi s I2,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = 1 ->
  c_improper_int_1_inf (fun t => c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t)) I2 ->
  improper_int_0_1 (fun t => fst (mellin_theta0_integrand q phi s t)) (fst I2) /\
  improper_int_0_1 (fun t => snd (mellin_theta0_integrand q phi s t)) (snd I2).
Proof.
  intros q phi [x y] [I2r I2i] Hq Hprim Heven [HI2r HI2i]; cbn [fst snd] in *.
  set (f := fun t => c_mul (theta0_val q phi t) (r_cpow t (s_half (x, y)))).
  assert (Hf_cont : forall t, 0 < t -> continuity_pt (fun u => fst (f u)) t /\ continuity_pt (fun u => snd (f u)) t).
  { intros t Ht. destruct (theta0_val_cont q phi t Hq Ht) as [Htr Hti].
    pose proof (r_cpow_re_cont (s_half (x, y)) t Ht); pose proof (r_cpow_im_cont (s_half (x, y)) t Ht).
    unfold f, c_mul; cbn [fst snd]; split; [apply continuity_pt_minus | apply continuity_pt_plus];
      apply continuity_pt_mult; assumption. }
  assert (Hf_inv : forall u, 1 <= u ->
    (fst (f (/ u)) / u, snd (f (/ u)) / u) =
    c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror (x, y)) u)).
  { intros u Hu.
    assert (Hu0 : 0 < u) by lra.
    assert (Hiu0 : 0 < / u) by (apply Rinv_0_lt_compat; exact Hu0).
    replace (fst (f (/ u)) / u, snd (f (/ u)) / u) with (c_scale (/ u) (f (/ u)))
      by (unfold f, c_scale; cbn [fst snd]; f_equal; unfold Rdiv; ring).
    unfold f. rewrite (theta0_modular q phi (/ u) Hq Hprim Heven Hiu0).
    replace (/ (/ u)) with u by (field; lra).
    rewrite r_cpow_inv_base by exact Hu0.
    assert (Hpow_eq : c_scale (/ sqrt (/ u)) (r_cpow u (- fst (s_half (x, y)), - snd (s_half (x, y)))) =
                      r_cpow u (s_half (s_mirror (x, y)))).
    { replace (/ sqrt (/ u)) with (sqrt u).
      - rewrite sqrt_exp_half_ln by exact Hu0.
        rewrite !r_cpow_cartesian; unfold s_half, s_mirror, u_not_sign, c_scale; cbn [fst snd].
        replace (- (x / 2) * ln u) with (- x / 2 * ln u) by field.
        replace (- (y / 2) * ln u) with (- y / 2 * ln u) by field.
        replace ((1 - x) / 2 * ln u) with (1 / 2 * ln u + - x / 2 * ln u) by field.
        rewrite exp_plus; f_equal; ring.
      - pose proof (sqrt_lt_R0 (/ u) Hiu0).
        apply Rsqr_inj; [apply sqrt_pos | left; apply Rinv_0_lt_compat; lra |].
        unfold Rsqr.
        replace (/ sqrt (/ u) * / sqrt (/ u)) with (/ (sqrt (/ u) * sqrt (/ u))) by (field; nra).
        rewrite !sqrt_sqrt by lra; field; lra. }
    unfold mellin_theta0_integrand.
    rewrite <- Hpow_eq.
    destruct (eps0_chi q phi), (theta0_val q (fun n => - phi n) u),
             (r_cpow u (- fst (s_half (x, y)), - snd (s_half (x, y))));
      unfold c_scale, c_mul; simpl; f_equal; ring. }
  assert (Hre1 : improper_int_1_inf (fun u => fst (f (/ u)) / u) I2r).
  { apply (improper_int_1_inf_ext
             (fun u => fst (c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror (x, y)) u)))
             (fun u => fst (f (/ u)) / u) I2r).
    - intros u Hu; pose proof (Hf_inv u Hu) as Hfeq; injection Hfeq as H1 _; symmetry; exact H1.
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv (fun t => fst (f t)) u); [apply continuity_pt_inv_pos; lra | apply (proj1 (Hf_cont (/ u) (Rinv_0_lt_compat u ltac:(lra))))]
        | apply continuity_pt_inv_pos; lra].
    - exact HI2r. }
  assert (Him1 : improper_int_1_inf (fun u => snd (f (/ u)) / u) I2i).
  { apply (improper_int_1_inf_ext
             (fun u => snd (c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror (x, y)) u)))
             (fun u => snd (f (/ u)) / u) I2i).
    - intros u Hu; pose proof (Hf_inv u Hu) as Hfeq; injection Hfeq as _ H2; symmetry; exact H2.
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv (fun t => snd (f t)) u); [apply continuity_pt_inv_pos; lra | apply (proj2 (Hf_cont (/ u) (Rinv_0_lt_compat u ltac:(lra))))]
        | apply continuity_pt_inv_pos; lra].
    - exact HI2i. }
  pose proof (proj2 (improper_int_0_1_inv_haar (fun t => fst (f t)) I2r (fun t Ht => proj1 (Hf_cont t Ht))) Hre1) as Hr0.
  pose proof (proj2 (improper_int_0_1_inv_haar (fun t => snd (f t)) I2i (fun t Ht => proj2 (Hf_cont t Ht))) Him1) as Hi0.
  split.
  - apply (improper_int_0_1_ext (fun t => fst (f t) / t) _ I2r).
    + intros t Ht; unfold mellin_theta0_integrand, f, c_scale; cbn [fst]; unfold Rdiv; ring.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (mellin_theta0_cont q phi (x, y) t Hq ltac:(lra)))].
    + exact Hr0.
  - apply (improper_int_0_1_ext (fun t => snd (f t) / t) _ I2i).
    + intros t Ht; unfold mellin_theta0_integrand, f, c_scale; cbn [snd]; unfold Rdiv; ring.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (mellin_theta0_cont q phi (x, y) t Hq ltac:(lra)))].
    + exact Hi0.
Qed.

Lemma mellin_theta1_0_1_haar : forall q phi s I2,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = - 1 ->
  c_improper_int_1_inf (fun t => c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t)) I2 ->
  improper_int_0_1 (fun t => fst (mellin_theta1_integrand q phi s t)) (fst I2) /\
  improper_int_0_1 (fun t => snd (mellin_theta1_integrand q phi s t)) (snd I2).
Proof.
  intros q phi [x y] [I2r I2i] Hq Hprim Hodd [HI2r HI2i]; cbn [fst snd] in *.
  set (f := fun t => c_mul (theta1_val q phi t) (r_cpow t (s_odd_half (x, y)))).
  assert (Hf_cont : forall t, 0 < t -> continuity_pt (fun u => fst (f u)) t /\ continuity_pt (fun u => snd (f u)) t).
  { intros t Ht. destruct (theta1_val_cont q phi t Hq Ht) as [Htr Hti].
    pose proof (r_cpow_re_cont (s_odd_half (x, y)) t Ht); pose proof (r_cpow_im_cont (s_odd_half (x, y)) t Ht).
    unfold f, c_mul; cbn [fst snd]; split; [apply continuity_pt_minus | apply continuity_pt_plus];
      apply continuity_pt_mult; assumption. }
  assert (Hf_inv : forall u, 1 <= u ->
    (fst (f (/ u)) / u, snd (f (/ u)) / u) =
    c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror (x, y)) u)).
  { intros u Hu.
    assert (Hu0 : 0 < u) by lra.
    assert (Hiu0 : 0 < / u) by (apply Rinv_0_lt_compat; exact Hu0).
    replace (fst (f (/ u)) / u, snd (f (/ u)) / u) with (c_scale (/ u) (f (/ u)))
      by (unfold f, c_scale; cbn [fst snd]; f_equal; unfold Rdiv; ring).
    unfold f. rewrite (theta1_modular q phi (/ u) Hq Hprim Hodd Hiu0).
    replace (/ (/ u)) with u by (field; lra).
    rewrite r_cpow_inv_base by exact Hu0.
    assert (Hpow_eq : c_scale (/ (/ u * sqrt (/ u))) (r_cpow u (- fst (s_odd_half (x, y)), - snd (s_odd_half (x, y)))) =
                      r_cpow u (s_odd_half (s_mirror (x, y)))).
    { assert (Hs : / sqrt (/ u) = sqrt u).
      { pose proof (sqrt_lt_R0 (/ u) Hiu0).
        apply Rsqr_inj; [left; apply Rinv_0_lt_compat; lra | apply sqrt_pos |].
        unfold Rsqr; replace (/ sqrt (/ u) * / sqrt (/ u)) with (/ (sqrt (/ u) * sqrt (/ u))) by (field; nra).
        rewrite !sqrt_sqrt by lra; field; lra. }
      replace (/ (/ u * sqrt (/ u))) with (u * / sqrt (/ u))
        by (field; split; [lra | apply Rgt_not_eq, sqrt_lt_R0; exact Hiu0]).
      rewrite Hs.
      rewrite sqrt_exp_half_ln, <- (exp_ln u Hu0) at 1 by exact Hu0.
      rewrite <- exp_plus.
      rewrite !r_cpow_cartesian; unfold s_odd_half, s_mirror, u_not_sign, c_scale; cbn [fst snd].
      replace (- ((x + 1) / 2) * ln u) with (- (x + 1) / 2 * ln u) by field.
      replace (- (y / 2) * ln u) with (- y / 2 * ln u) by field.
      replace ((1 - x + 1) / 2 * ln u) with ((ln u + 1 / 2 * ln u) + - (x + 1) / 2 * ln u) by field.
      rewrite !exp_plus; f_equal; unfold Rdiv; ring. }
    unfold mellin_theta1_integrand.
    rewrite <- Hpow_eq.
    destruct (eps1_chi q phi), (theta1_val q (fun n => - phi n) u),
             (r_cpow u (- fst (s_odd_half (x, y)), - snd (s_odd_half (x, y))));
      unfold c_scale, c_mul; simpl; f_equal; ring. }
  assert (Hre1 : improper_int_1_inf (fun u => fst (f (/ u)) / u) I2r).
  { apply (improper_int_1_inf_ext
             (fun u => fst (c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror (x, y)) u)))
             (fun u => fst (f (/ u)) / u) I2r).
    - intros u Hu; pose proof (Hf_inv u Hu) as Hfeq; injection Hfeq as H1 _; symmetry; exact H1.
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv (fun t => fst (f t)) u); [apply continuity_pt_inv_pos; lra | apply (proj1 (Hf_cont (/ u) (Rinv_0_lt_compat u ltac:(lra))))]
        | apply continuity_pt_inv_pos; lra].
    - exact HI2r. }
  assert (Him1 : improper_int_1_inf (fun u => snd (f (/ u)) / u) I2i).
  { apply (improper_int_1_inf_ext
             (fun u => snd (c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror (x, y)) u)))
             (fun u => snd (f (/ u)) / u) I2i).
    - intros u Hu; pose proof (Hf_inv u Hu) as Hfeq; injection Hfeq as _ H2; symmetry; exact H2.
    - intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros u Hu].
      unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp Rinv (fun t => snd (f t)) u); [apply continuity_pt_inv_pos; lra | apply (proj2 (Hf_cont (/ u) (Rinv_0_lt_compat u ltac:(lra))))]
        | apply continuity_pt_inv_pos; lra].
    - exact HI2i. }
  pose proof (proj2 (improper_int_0_1_inv_haar (fun t => fst (f t)) I2r (fun t Ht => proj1 (Hf_cont t Ht))) Hre1) as Hr0.
  pose proof (proj2 (improper_int_0_1_inv_haar (fun t => snd (f t)) I2i (fun t Ht => proj2 (Hf_cont t Ht))) Him1) as Hi0.
  split.
  - apply (improper_int_0_1_ext (fun t => fst (f t) / t) _ I2r).
    + intros t Ht; unfold mellin_theta1_integrand, f, c_scale; cbn [fst]; unfold Rdiv; ring.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (mellin_theta1_cont q phi (x, y) t Hq ltac:(lra)))].
    + exact Hr0.
  - apply (improper_int_0_1_ext (fun t => snd (f t) / t) _ I2i).
    + intros t Ht; unfold mellin_theta1_integrand, f, c_scale; cbn [snd]; unfold Rdiv; ring.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (mellin_theta1_cont q phi (x, y) t Hq ltac:(lra)))].
    + exact Hi0.
Qed.

Theorem mellin_theta0_eq_lambda0 : forall q phi s X,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = 1 ->
  lambda0_spec q phi s X ->
  c_improper_int_pos (mellin_theta0_integrand q phi s) X.
Proof.
  intros q phi s X Hq Hprim Heven HX.
  destruct (mellin_theta0_1_inf_exists q phi s Hq Hprim) as [[I1r I1i] [HI1r HI1i]].
  destruct (mellin_theta0_1_inf_exists q (fun n => - phi n) (s_mirror s) Hq
              (phase_char_conj_is_primitive q phi Hprim)) as [I2 HI2].
  pose proof (improper_int_1_inf_cmul (eps0_chi q phi) _ I2 HI2) as HI2e.
  pose proof (c_improper_int_1_inf_add _ _ _ _ (conj HI1r HI1i) HI2e) as HX'.
  pose proof (c_improper_int_1_inf_unique _ _ _ HX HX') as ->.
  destruct (mellin_theta0_0_1_haar q phi s (c_mul (eps0_chi q phi) I2) Hq Hprim Heven HI2e) as [H0r H0i].
  unfold c_add; split; cbn [fst snd];
    [exists (fst (c_mul (eps0_chi q phi) I2)), I1r; split; [exact H0r | split; [exact HI1r | ring]]
    | exists (snd (c_mul (eps0_chi q phi) I2)), I1i; split; [exact H0i | split; [exact HI1i | ring]]].
Qed.

Theorem mellin_theta1_eq_lambda1 : forall q phi s X,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = - 1 ->
  lambda1_spec q phi s X ->
  c_improper_int_pos (mellin_theta1_integrand q phi s) X.
Proof.
  intros q phi s X Hq Hprim Hodd HX.
  destruct (mellin_theta1_1_inf_exists q phi s Hq Hprim) as [[I1r I1i] [HI1r HI1i]].
  destruct (mellin_theta1_1_inf_exists q (fun n => - phi n) (s_mirror s) Hq
              (phase_char_conj_is_primitive q phi Hprim)) as [I2 HI2].
  pose proof (improper_int_1_inf_cmul (eps1_chi q phi) _ I2 HI2) as HI2e.
  pose proof (c_improper_int_1_inf_add _ _ _ _ (conj HI1r HI1i) HI2e) as HX'.
  pose proof (c_improper_int_1_inf_unique _ _ _ HX HX') as ->.
  destruct (mellin_theta1_0_1_haar q phi s (c_mul (eps1_chi q phi) I2) Hq Hprim Hodd HI2e) as [H0r H0i].
  unfold c_add; split; cbn [fst snd];
    [exists (fst (c_mul (eps1_chi q phi) I2)), I1r; split; [exact H0r | split; [exact HI1r | ring]]
    | exists (snd (c_mul (eps1_chi q phi) I2)), I1i; split; [exact H0i | split; [exact HI1i | ring]]].
Qed.

Theorem lambda0_functional_eq : forall q phi s X Y,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = 1 ->
  lambda0_spec q phi s X ->
  lambda0_spec q (fun n => - phi n) (s_mirror s) Y ->
  X = c_mul (eps0_chi q phi) Y.
Proof.
  intros q phi s X Y Hq Hprim Heven HX HY.
  pose proof (improper_int_1_inf_cmul (eps0_chi q phi) _ Y HY) as HYe.
  assert (HY' : lambda0_spec q phi s (c_mul (eps0_chi q phi) Y)).
  { apply (c_improper_int_1_inf_ext_cont
             (fun t => c_mul (eps0_chi q phi)
                             (c_add (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t)
                                    (c_mul (eps0_chi q (fun n => - phi n))
                                           (mellin_theta0_integrand q (fun n => - (- phi n)) (s_mirror (s_mirror s)) t))))
             _ _); [| | exact HYe].
    - intros t Ht. rewrite s_mirror_invol.
      assert (Hth_ext : theta0_val q (fun n => - (- phi n)) t = theta0_val q phi t)
        by (apply theta0_val_phi_ext; [exact Hq | lra | intros n; ring]).
      assert (Hm_ext : mellin_theta0_integrand q (fun n => - (- phi n)) s t = mellin_theta0_integrand q phi s t)
        by (unfold mellin_theta0_integrand; rewrite Hth_ext; reflexivity).
      rewrite Hm_ext.
      replace (c_mul (eps0_chi q phi)
                     (c_add (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t)
                            (c_mul (eps0_chi q (fun n => - phi n)) (mellin_theta0_integrand q phi s t))))
        with (c_add (c_mul (c_mul (eps0_chi q phi) (eps0_chi q (fun n => - phi n))) (mellin_theta0_integrand q phi s t))
                    (c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t)))
        by (destruct (eps0_chi q phi), (eps0_chi q (fun n => - phi n)),
                     (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t),
                     (mellin_theta0_integrand q phi s t);
            unfold c_mul, c_add; simpl; f_equal; ring).
      rewrite (eps0_chi_mul_conj q phi Hq Hprim Heven).
      destruct (mellin_theta0_integrand q phi s t),
               (c_mul (eps0_chi q phi) (mellin_theta0_integrand q (fun n => - phi n) (s_mirror s) t));
        unfold c_mul, c_add, c_one; simpl; f_equal; ring.
    - intros t Ht.
      destruct (mellin_theta0_cont q phi s t Hq ltac:(lra)) as [H1r H1i].
      destruct (mellin_theta0_cont q (fun n => - phi n) (s_mirror s) t Hq ltac:(lra)) as [H2r H2i].
      destruct (eps0_chi q phi) as [er ei]; unfold c_add, c_mul; cbn [fst snd]; split;
        apply continuity_pt_plus; [exact H1r | | exact H1i |];
        [apply continuity_pt_minus | apply continuity_pt_plus]; apply continuity_pt_scal; assumption. }
  exact (c_improper_int_1_inf_unique _ _ _ HX HY').
Qed.

Theorem lambda1_functional_eq : forall q phi s X Y,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = - 1 ->
  lambda1_spec q phi s X ->
  lambda1_spec q (fun n => - phi n) (s_mirror s) Y ->
  X = c_mul (eps1_chi q phi) Y.
Proof.
  intros q phi s X Y Hq Hprim Hodd HX HY.
  pose proof (improper_int_1_inf_cmul (eps1_chi q phi) _ Y HY) as HYe.
  assert (HY' : lambda1_spec q phi s (c_mul (eps1_chi q phi) Y)).
  { apply (c_improper_int_1_inf_ext_cont
             (fun t => c_mul (eps1_chi q phi)
                             (c_add (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t)
                                    (c_mul (eps1_chi q (fun n => - phi n))
                                           (mellin_theta1_integrand q (fun n => - (- phi n)) (s_mirror (s_mirror s)) t))))
             _ _); [| | exact HYe].
    - intros t Ht. rewrite s_mirror_invol.
      assert (Hth_ext : theta1_val q (fun n => - (- phi n)) t = theta1_val q phi t)
        by (apply theta1_val_phi_ext; [exact Hq | lra | intros n; ring]).
      assert (Hm_ext : mellin_theta1_integrand q (fun n => - (- phi n)) s t = mellin_theta1_integrand q phi s t)
        by (unfold mellin_theta1_integrand; rewrite Hth_ext; reflexivity).
      rewrite Hm_ext.
      replace (c_mul (eps1_chi q phi)
                     (c_add (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t)
                            (c_mul (eps1_chi q (fun n => - phi n)) (mellin_theta1_integrand q phi s t))))
        with (c_add (c_mul (c_mul (eps1_chi q phi) (eps1_chi q (fun n => - phi n))) (mellin_theta1_integrand q phi s t))
                    (c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t)))
        by (destruct (eps1_chi q phi), (eps1_chi q (fun n => - phi n)),
                     (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t),
                     (mellin_theta1_integrand q phi s t);
            unfold c_mul, c_add; simpl; f_equal; ring).
      rewrite (eps1_chi_mul_conj q phi Hq Hprim Hodd).
      destruct (mellin_theta1_integrand q phi s t),
               (c_mul (eps1_chi q phi) (mellin_theta1_integrand q (fun n => - phi n) (s_mirror s) t));
        unfold c_mul, c_add, c_one; simpl; f_equal; ring.
    - intros t Ht.
      destruct (mellin_theta1_cont q phi s t Hq ltac:(lra)) as [H1r H1i].
      destruct (mellin_theta1_cont q (fun n => - phi n) (s_mirror s) t Hq ltac:(lra)) as [H2r H2i].
      destruct (eps1_chi q phi) as [er ei]; unfold c_add, c_mul; cbn [fst snd]; split;
        apply continuity_pt_plus; [exact H1r | | exact H1i |];
        [apply continuity_pt_minus | apply continuity_pt_plus]; apply continuity_pt_scal; assumption. }
  exact (c_improper_int_1_inf_unique _ _ _ HX HY').
Qed.
