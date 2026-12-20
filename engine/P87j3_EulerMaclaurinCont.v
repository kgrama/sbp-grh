(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87j3_EulerMaclaurinCont.v — Euler-Maclaurin Continuation of Zeta
    (Section 5 part 1 of P87j_BoundaryNonVanishing).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp Ranalysis1 MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85l1_GammaIntegral P85l2_GammaNonzero
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87e_CylinderEta
                        P87h_EulerPhasePositivity.
From SBP Require Import P87j1_BoundaryPoleBounds P87j2_BoundaryEtaNonVanishing.

Open Scope R_scope.

(** ========================================================================= *)
(** 5. EULER-MACLAURIN CONTINUATION & UNCONDITIONAL STRIP ZERO-FREE REGION  *)
(** ========================================================================= *)

Definition zeta_em_term (s : C) (k : nat) : C :=
  c_sub (nat_cpow_neg (S k) s)
    (c_mul (c_inv (c_sub c_one s))
       (c_sub (r_cpow (INR (S (S k))) (c_sub c_one s))
              (r_cpow (INR (S k)) (c_sub c_one s)))).

Definition zeta_em_partial (s : C) (N : nat) : C :=
  c_add (c_inv (c_sub s c_one)) (c_sum (zeta_em_term s) N).

Lemma c_lim_mul_const : forall a u Lu,
  c_lim u Lu ->
  c_lim (fun n => c_mul a (u n)) (c_mul a Lu).
Proof.
  intros [ar ai] u [lr li] [Hur Hui].
  destruct (c_lim_const (ar, ai)) as [Har Hai]; cbn [fst snd] in Har, Hai.
  split; unfold c_mul; cbn [fst snd] in *;
    [apply CV_minus; apply CV_mult; assumption | apply CV_plus; apply CV_mult; assumption].
Qed.

Lemma c_lim_subseq_even : forall u L,
  c_lim u L -> c_lim (fun n => u (2 * n)%nat) L.
Proof.
  intros u L [Hr Hi]; split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]; exists N; intros n Hn; apply (HN (2 * n)%nat ltac:(lia)).
  - destruct (Hi eps Heps) as [N HN]; exists N; intros n Hn; apply (HN (2 * n)%nat ltac:(lia)).
Qed.

Lemma c_abs_inv_t_le : forall a t,
  t <> 0 -> c_abs (c_inv (a, t)) <= / Rabs t.
Proof.
  intros a t Ht.
  unfold c_abs, c_inv, c_norm2; cbn [fst snd].
  set (d := a * a + t * t).
  assert (Hd : t * t <= d) by (unfold d; nra).
  assert (Ht2 : 0 < t * t) by nra.
  replace (a / d * (a / d) + - t / d * (- t / d)) with (/ d) by (unfold d; field; nra).
  rewrite sqrt_inv by lra.
  rewrite <- (sqrt_Rsqr_abs t); unfold Rsqr.
  apply Rinv_le_contravar; [apply sqrt_lt_R0; exact Ht2 | apply sqrt_le_1_alt; exact Hd].
Qed.

Lemma RiemannInt_ext_le : forall f g a b
  (pr1 : Riemann_integrable f a b)
  (pr2 : Riemann_integrable g a b),
  a <= b ->
  (forall x, a <= x <= b -> f x = g x) ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros f g a b pr1 pr2 Hab Hext.
  apply Rle_antisym; apply RiemannInt_P19; try exact Hab;
    intros x Hx; rewrite Hext by lra; lra.
Qed.

Lemma ln_le_4_root4 : forall c,
  1 <= c -> ln c <= 4 * exp (ln c / 4).
Proof.
  intros c Hc.
  assert (Hln : 0 <= ln c).
  { rewrite <- ln_1. destruct Hc as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  destruct Hln as [Hlpos | Heq].
  - pose proof (exp_ineq1 (ln c / 4) ltac:(lra)). lra.
  - rewrite <- Heq, Rdiv_0_l, exp_0; lra.
Qed.

Lemma r_cpow_neg_deriv : forall sg t x,
  0 < x ->
  derivable_pt_lim (fun u => fst (r_cpow u (- sg, - t))) x
    ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x) /\
  derivable_pt_lim (fun u => snd (r_cpow u (- sg, - t))) x
    ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x).
Proof.
  intros sg t x Hx.
  assert (Hre_eq : forall u, fst (r_cpow u (- sg, - t)) = exp (- sg * ln u) * cos (- t * ln u)).
  { intros u. rewrite r_cpow_cartesian; reflexivity. }
  assert (Him_eq : forall u, snd (r_cpow u (- sg, - t)) = exp (- sg * ln u) * sin (- t * ln u)).
  { intros u. rewrite r_cpow_cartesian; reflexivity. }
  assert (Hexp : derivable_pt_lim (fun u => exp (- sg * ln u)) x
                   (exp (- sg * ln x) * (- sg * / x))).
  { apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_exp]. }
  assert (Hcos : derivable_pt_lim (fun u => cos (- t * ln u)) x
                   (- sin (- t * ln x) * (- t * / x))).
  { apply (derivable_pt_lim_comp (fun u => - t * ln u) cos x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_cos]. }
  assert (Hsin : derivable_pt_lim (fun u => sin (- t * ln u)) x
                   (cos (- t * ln x) * (- t * / x))).
  { apply (derivable_pt_lim_comp (fun u => - t * ln u) sin x);
      [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_sin]. }
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hcos).
    intros eps Heps. destruct (Hm eps Heps) as [del Hdel].
    exists del. intros h Hh0 Hh1. rewrite !Hre_eq.
    replace ((- sg * cos (- t * ln x) + t * sin (- t * ln x)) * exp (- sg * ln x) / x)
      with (exp (- sg * ln x) * (- sg * / x) * cos (- t * ln x) +
            exp (- sg * ln x) * (- sin (- t * ln x) * (- t * / x))) by (field; lra).
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hsin).
    intros eps Heps. destruct (Hm eps Heps) as [del Hdel].
    exists del. intros h Hh0 Hh1. rewrite !Him_eq.
    replace ((- sg * sin (- t * ln x) - t * cos (- t * ln x)) * exp (- sg * ln x) / x)
      with (exp (- sg * ln x) * (- sg * / x) * sin (- t * ln x) +
            exp (- sg * ln x) * (cos (- t * ln x) * (- t * / x))) by (field; lra).
    apply Hdel; assumption.
Qed.

Lemma r_cpow_tail_cv_0 : forall sg t,
  1 < sg ->
  c_lim (fun N => r_cpow (INR (S N)) (1 - sg, - t)) c_zero.
Proof.
  intros sg t Hsg1.
  assert (Habs_cv : Un_cv (fun N => exp ((1 - sg) * ln (INR (S N)))) 0).
  { intros eps Heps.
    destruct (archimed (exp (/ (sg - 1) * ln (/ eps + 1)))) as [Hu _].
    exists (Z.to_nat (Z.max 0 (up (exp (/ (sg - 1) * ln (/ eps + 1)))))).
    intros n Hn. unfold R_dist. rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
    assert (Hbig : exp (/ (sg - 1) * ln (/ eps + 1)) < INR (S n)).
    { apply Rlt_le_trans with (IZR (up (exp (/ (sg - 1) * ln (/ eps + 1))))); [exact Hu |].
      apply Rle_trans with (IZR (Z.max 0 (up (exp (/ (sg - 1) * ln (/ eps + 1)))))); [apply IZR_le; lia |].
      rewrite INR_IZR_INZ. apply IZR_le.
      rewrite <- (Z2Nat.id (Z.max 0 _)) by lia. lia. }
    assert (Hln_big : / (sg - 1) * ln (/ eps + 1) < ln (INR (S n))).
    { rewrite <- (ln_exp (/ (sg - 1) * ln (/ eps + 1))).
      apply ln_increasing; [apply exp_pos | exact Hbig]. }
    assert (Hprod : ln (/ eps + 1) < (sg - 1) * ln (INR (S n))).
    { apply (Rmult_lt_reg_l (/ (sg - 1))); [apply Rinv_0_lt_compat; lra |].
      rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra; exact Hln_big. }
    assert (Hexp_lt : exp ((1 - sg) * ln (INR (S n))) < / (/ eps + 1)).
    { replace ((1 - sg) * ln (INR (S n))) with (- ((sg - 1) * ln (INR (S n)))) by ring.
      rewrite exp_Ropp.
      replace (/ (/ eps + 1)) with (/ exp (ln (/ eps + 1)))
        by (rewrite exp_ln by (pose proof (Rinv_0_lt_compat eps Heps); lra); reflexivity).
      apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply exp_pos |].
      apply exp_increasing; exact Hprod. }
    apply Rlt_trans with (/ (/ eps + 1)); [exact Hexp_lt |].
    apply (Rmult_lt_reg_l (/ eps + 1)); [pose proof (Rinv_0_lt_compat eps Heps); lra |].
    rewrite Rinv_r by (pose proof (Rinv_0_lt_compat eps Heps); lra).
    replace ((/ eps + 1) * eps) with (1 + eps) by (field; lra); lra. }
  split; intros eps Heps; destruct (Habs_cv eps Heps) as [N HN]; exists N; intros n Hn;
    specialize (HN n Hn); unfold R_dist in *; rewrite Rminus_0_r in *;
    rewrite r_cpow_cartesian; cbn [fst snd]; rewrite Rabs_mult;
    rewrite Rabs_pos_eq in HN by (left; apply exp_pos);
    rewrite Rabs_pos_eq by (left; apply exp_pos).
  - pose proof (COS_bound (- t * ln (INR (S n))));
    assert (Hc : Rabs (cos (- t * ln (INR (S n)))) <= 1) by (apply Rabs_le; lra);
    pose proof (exp_pos ((1 - sg) * ln (INR (S n)))); nra.
  - pose proof (SIN_bound (- t * ln (INR (S n))));
    assert (Hs : Rabs (sin (- t * ln (INR (S n)))) <= 1) by (apply Rabs_le; lra);
    pose proof (exp_pos ((1 - sg) * ln (INR (S n)))); nra.
Qed.

Lemma zeta_em_term_int_eq : forall sg t k
  (Hpr_re : Riemann_integrable
     (fun u => fst (r_cpow (INR (S k)) (- sg, - t)) - fst (r_cpow u (- sg, - t)))
     (INR (S k)) (INR (S (S k))))
  (Hpr_im : Riemann_integrable
     (fun u => snd (r_cpow (INR (S k)) (- sg, - t)) - snd (r_cpow u (- sg, - t)))
     (INR (S k)) (INR (S (S k)))),
  (sg, t) <> (1, 0) ->
  zeta_em_term (sg, t) k = (RiemannInt Hpr_re, RiemannInt Hpr_im).
Proof.
  intros sg t k Hpr_re Hpr_im Hnz.
  assert (H1ms_nz : (1 - sg, - t) <> c_zero).
  { intros Heq. apply Hnz. inversion Heq. f_equal; lra. }
  set (a := INR (S k)) in *.
  set (b := INR (S (S k))) in *.
  assert (Ha0 : 0 < a) by (unfold a; apply lt_0_INR; lia).
  assert (Hab : a <= b) by (unfold a, b; apply le_INR; lia).
  assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
  assert (Hpr_re0 : Riemann_integrable (fun u => fst (r_cpow u (1 - sg, - t)) / u) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros u Hu. unfold Rdiv; apply continuity_pt_mult;
      [apply r_cpow_re_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
  assert (Hpr_im0 : Riemann_integrable (fun u => snd (r_cpow u (1 - sg, - t)) / u) a b).
  { apply continuity_implies_RiemannInt; [exact Hab |].
    intros u Hu. unfold Rdiv; apply continuity_pt_mult;
      [apply r_cpow_im_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
  pose proof (RiemannInt_r_cpow_haar (1 - sg, - t) a b Hpr_re0 Hpr_im0 H1ms_nz Ha0 Hab) as Hftc.
  assert (Hpr_re_pow : Riemann_integrable (fun u => fst (r_cpow u (- sg, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab | intros u Hu; apply r_cpow_re_cont; lra]. }
  assert (Hpr_im_pow : Riemann_integrable (fun u => snd (r_cpow u (- sg, - t))) a b).
  { apply continuity_implies_RiemannInt; [exact Hab | intros u Hu; apply r_cpow_im_cont; lra]. }
  assert (Hre_eq : forall u, a <= u <= b -> fst (r_cpow u (1 - sg, - t)) / u = fst (r_cpow u (- sg, - t))).
  { intros u Hu. rewrite !r_cpow_cartesian; cbn [fst snd].
    replace ((1 - sg) * ln u) with (ln u + - sg * ln u) by ring.
    rewrite exp_plus, exp_ln by lra. field; lra. }
  assert (Him_eq : forall u, a <= u <= b -> snd (r_cpow u (1 - sg, - t)) / u = snd (r_cpow u (- sg, - t))).
  { intros u Hu. rewrite !r_cpow_cartesian; cbn [fst snd].
    replace ((1 - sg) * ln u) with (ln u + - sg * ln u) by ring.
    rewrite exp_plus, exp_ln by lra. field; lra. }
  assert (Hri_re_eq : RiemannInt Hpr_re_pow = RiemannInt Hpr_re0)
    by (apply RiemannInt_ext_le; [exact Hab | intros x Hx; symmetry; apply Hre_eq; exact Hx]).
  assert (Hri_im_eq : RiemannInt Hpr_im_pow = RiemannInt Hpr_im0)
    by (apply RiemannInt_ext_le; [exact Hab | intros x Hx; symmetry; apply Him_eq; exact Hx]).
  assert (Hpr_c_re : Riemann_integrable (fct_cte (fst (r_cpow a (- sg, - t)))) a b) by apply RiemannInt_P14.
  assert (Hpr_g_re : Riemann_integrable
    (fun u => fct_cte (fst (r_cpow a (- sg, - t))) u + (- 1) * fst (r_cpow u (- sg, - t))) a b)
    by (apply RiemannInt_P10; [exact Hpr_c_re | exact Hpr_re_pow]).
  assert (Hpr_c_im : Riemann_integrable (fct_cte (snd (r_cpow a (- sg, - t)))) a b) by apply RiemannInt_P14.
  assert (Hpr_g_im : Riemann_integrable
    (fun u => fct_cte (snd (r_cpow a (- sg, - t))) u + (- 1) * snd (r_cpow u (- sg, - t))) a b)
    by (apply RiemannInt_P10; [exact Hpr_c_im | exact Hpr_im_pow]).
  assert (Hre_val : RiemannInt Hpr_re = fst (r_cpow a (- sg, - t)) - RiemannInt Hpr_re0).
  { transitivity (RiemannInt Hpr_g_re);
      [apply RiemannInt_ext_le; [exact Hab | intros x _; unfold a, fct_cte; ring] |].
    pose proof (RiemannInt_P13 Hpr_c_re Hpr_re_pow Hpr_g_re) as H13.
    rewrite (RiemannInt_P5 Hpr_c_re (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen, Hri_re_eq in H13.
    lra. }
  assert (Him_val : RiemannInt Hpr_im = snd (r_cpow a (- sg, - t)) - RiemannInt Hpr_im0).
  { transitivity (RiemannInt Hpr_g_im);
      [apply RiemannInt_ext_le; [exact Hab | intros x _; unfold a, fct_cte; ring] |].
    pose proof (RiemannInt_P13 Hpr_c_im Hpr_im_pow Hpr_g_im) as H13.
    rewrite (RiemannInt_P5 Hpr_c_im (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen, Hri_im_eq in H13.
    lra. }
  rewrite Hre_val, Him_val.
  unfold zeta_em_term.
  replace (c_sub c_one (sg, t)) with (1 - sg, - t)
    by (unfold c_sub, c_one; cbn [fst snd]; f_equal; ring).
  replace (nat_cpow_neg (S k) (sg, t)) with (r_cpow a (- sg, - t))
    by (unfold nat_cpow_neg, r_cpow, a; cbn [fst snd]; reflexivity).
  fold a b.
  rewrite <- Hftc.
  unfold c_sub; cbn [fst snd]; reflexivity.
Qed.

Lemma zeta_em_partial_eq : forall s N,
  s <> (1, 0) ->
  zeta_em_partial s N =
    c_sub (zeta_partial s N)
      (c_mul (c_inv (c_sub c_one s))
             (r_cpow (INR (S N)) (c_sub c_one s))).
Proof.
  intros [sg t] N Hnz.
  assert (Hinv_neg : c_inv (c_sub (sg, t) c_one) = c_sub c_zero (c_inv (c_sub c_one (sg, t)))).
  { assert (Hd1 : (sg - 1) * (sg - 1) + t * t <> 0).
    { intros H0. destruct (Req_dec (sg - 1) 0) as [Hs1 | Hs1];
        [destruct (Req_dec t 0) as [Ht0 | Ht0]; [apply Hnz; f_equal; lra | nra] | nra]. }
    assert (Hd2 : (1 - sg) * (1 - sg) + (- t) * (- t) <> 0) by nra.
    unfold c_inv, c_sub, c_zero, c_one, c_norm2; cbn [fst snd].
    f_equal; field; nra. }
  induction N as [| m IH].
  - unfold zeta_em_partial, zeta_partial, c_sum_from1; cbn [c_sum].
    change (INR 1) with 1; rewrite r_cpow_1.
    rewrite Hinv_neg.
    destruct (c_inv (c_sub c_one (sg, t)));
      unfold c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring.
  - assert (Hstep : zeta_em_partial (sg, t) (S m) =
                    c_add (zeta_em_partial (sg, t) m) (zeta_em_term (sg, t) m)).
    { unfold zeta_em_partial; cbn [c_sum].
      destruct (c_inv (c_sub (sg, t) c_one)), (c_sum (zeta_em_term (sg, t)) m), (zeta_em_term (sg, t) m);
        unfold c_add; cbn [fst snd]; f_equal; ring. }
    rewrite Hstep, IH.
    unfold zeta_partial, c_sum_from1; cbn [c_sum].
    unfold zeta_em_term.
    destruct (c_sum (fun k => nat_cpow_neg (S k) (sg, t)) m),
             (nat_cpow_neg (S m) (sg, t)),
             (c_inv (c_sub c_one (sg, t))),
             (r_cpow (INR (S m)) (c_sub c_one (sg, t))),
             (r_cpow (INR (S (S m))) (c_sub c_one (sg, t)));
      unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Theorem zeta_em_converges : forall sg t : R,
  1 / 2 <= sg ->
  (sg, t) <> (1, 0) ->
  exists Z_em : C, c_lim (zeta_em_partial (sg, t)) Z_em.
Proof.
  intros sg t Hsg Hnz.
  assert (Hterm_bd : forall k,
    Rabs (fst (zeta_em_term (sg, t) k)) <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k /\
    Rabs (snd (zeta_em_term (sg, t) k)) <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k).
  { intros k.
    set (a := INR (S k)). set (b := INR (S (S k))).
    assert (Ha1 : 1 <= a) by (unfold a; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hab : a <= b) by (unfold a, b; apply le_INR; lia).
    assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
    assert (Hpr_re : Riemann_integrable
      (fun u => fst (r_cpow a (- sg, - t)) - fst (r_cpow u (- sg, - t))) a b).
    { apply continuity_implies_RiemannInt; [exact Hab |].
      intros x Hx.
      apply (continuity_pt_minus (fun _ => fst (r_cpow a (- sg, - t)))
                                 (fun u => fst (r_cpow u (- sg, - t)))).
      - apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const.
      - apply r_cpow_re_cont; lra. }
    assert (Hpr_im : Riemann_integrable
      (fun u => snd (r_cpow a (- sg, - t)) - snd (r_cpow u (- sg, - t))) a b).
    { apply continuity_implies_RiemannInt; [exact Hab |].
      intros x Hx.
      apply (continuity_pt_minus (fun _ => snd (r_cpow a (- sg, - t)))
                                 (fun u => snd (r_cpow u (- sg, - t)))).
      - apply derivable_continuous_pt; exists 0; apply derivable_pt_lim_const.
      - apply r_cpow_im_cont; lra. }
    rewrite (zeta_em_term_int_eq sg t k Hpr_re Hpr_im Hnz).
    cbn [fst snd].
    assert (Hstep_bd : forall c, a <= c <= b ->
      exp (- sg * ln c) / c <= radial_decay (3 / 2) k).
    { intros c [Hc1 Hc2].
      assert (Hc0 : 0 < c) by lra.
      assert (Hln_a : 0 <= ln a).
      { rewrite <- ln_1. destruct Ha1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
      assert (Hln_ac : ln a <= ln c).
      { destruct Hc1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
      unfold radial_decay, Rdiv.
      replace (/ c) with (exp (- ln c)) by (rewrite exp_Ropp, exp_ln by exact Hc0; reflexivity).
      rewrite <- exp_plus.
      replace (- sg * ln c + - ln c) with (- (sg + 1) * ln c) by ring.
      assert (Hle : - (sg + 1) * ln c <= - (3 / 2) * ln a) by nra.
      destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
    assert (Hdiff_bd : forall x, a <= x <= b ->
      Rabs (fst (r_cpow a (- sg, - t)) - fst (r_cpow x (- sg, - t))) <=
        (Rabs sg + Rabs t) * radial_decay (3 / 2) k /\
      Rabs (snd (r_cpow a (- sg, - t)) - snd (r_cpow x (- sg, - t))) <=
        (Rabs sg + Rabs t) * radial_decay (3 / 2) k).
    { intros x [Hx1 Hx2].
      destruct Hx1 as [Hxlt | <-]; [| rewrite !Rminus_diag, !Rabs_R0;
        pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
        pose proof (radial_decay_nonneg (3 / 2) k); split; nra].
      assert (Hxa : Rabs (x - a) <= 1) by (rewrite Rabs_pos_eq by lra; lra).
      split.
      - destruct (MVT_cor2 (fun u => fst (r_cpow u (- sg, - t)))
                    (fun u => (- sg * cos (- t * ln u) + t * sin (- t * ln u)) * exp (- sg * ln u) / u)
                    a x Hxlt (fun c Hc => proj1 (r_cpow_neg_deriv sg t c ltac:(lra))))
          as [c [Hdiff [Hc1 Hc2]]].
        rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
        pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
        assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        assert (Htrig : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) <= Rabs sg + Rabs t).
        { eapply Rle_trans; [apply Rabs_triang |].
          rewrite !Rabs_mult, Rabs_Ropp. pose proof (Rabs_pos sg); pose proof (Rabs_pos t); nra. }
        assert (Hec_bd := Hstep_bd c ltac:(lra)).
        rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
        rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
        replace (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - a))
          with (Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - a))
          by (unfold Rdiv; ring).
        apply Rle_trans with ((Rabs sg + Rabs t) * radial_decay (3 / 2) k * 1); [| lra].
        assert (Hp1 : Rabs (- sg * cos (- t * ln c) + t * sin (- t * ln c)) * (exp (- sg * ln c) / c) <=
                      (Rabs sg + Rabs t) * radial_decay (3 / 2) k)
          by (pose proof (Rabs_pos (- sg * cos (- t * ln c) + t * sin (- t * ln c)));
              pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
              assert (Hec_nn : 0 <= exp (- sg * ln c) / c) by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]);
              nra).
        pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
        assert (Hrad_nn : 0 <= radial_decay (3 / 2) k) by apply radial_decay_nonneg;
        assert (Hp2 : 0 <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra; nra.
      - destruct (MVT_cor2 (fun u => snd (r_cpow u (- sg, - t)))
                    (fun u => (- sg * sin (- t * ln u) - t * cos (- t * ln u)) * exp (- sg * ln u) / u)
                    a x Hxlt (fun c Hc => proj2 (r_cpow_neg_deriv sg t c ltac:(lra))))
          as [c [Hdiff [Hc1 Hc2]]].
        rewrite Rabs_minus_sym, Hdiff; unfold Rdiv; rewrite !Rabs_mult.
        pose proof (COS_bound (- t * ln c)); pose proof (SIN_bound (- t * ln c)).
        assert (Hc_le : Rabs (cos (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        assert (Hs_le : Rabs (sin (- t * ln c)) <= 1) by (apply Rabs_le; lra).
        assert (Htrig : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) <= Rabs sg + Rabs t).
        { replace (- sg * sin (- t * ln c) - t * cos (- t * ln c))
            with (- sg * sin (- t * ln c) + (- t) * cos (- t * ln c)) by ring.
          eapply Rle_trans; [apply Rabs_triang |].
          rewrite !Rabs_mult, !Rabs_Ropp. pose proof (Rabs_pos sg); pose proof (Rabs_pos t); nra. }
        assert (Hec_bd := Hstep_bd c ltac:(lra)).
        rewrite Rabs_pos_eq with (x := / c) by (left; apply Rinv_0_lt_compat; lra).
        rewrite Rabs_pos_eq with (x := exp (- sg * ln c)) by (left; apply exp_pos).
        replace (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * exp (- sg * ln c) * / c * Rabs (x - a))
          with (Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) * Rabs (x - a))
          by (unfold Rdiv; ring).
        apply Rle_trans with ((Rabs sg + Rabs t) * radial_decay (3 / 2) k * 1); [| lra].
        assert (Hp1 : Rabs (- sg * sin (- t * ln c) - t * cos (- t * ln c)) * (exp (- sg * ln c) / c) <=
                      (Rabs sg + Rabs t) * radial_decay (3 / 2) k)
          by (pose proof (Rabs_pos (- sg * sin (- t * ln c) - t * cos (- t * ln c)));
              pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
              assert (Hec_nn : 0 <= exp (- sg * ln c) / c) by (left; apply Rdiv_lt_0_compat; [apply exp_pos | lra]);
              nra).
        pose proof (Rabs_pos (x - a)); pose proof (Rabs_pos sg); pose proof (Rabs_pos t);
        assert (Hrad_nn : 0 <= radial_decay (3 / 2) k) by apply radial_decay_nonneg;
        assert (Hp2 : 0 <= (Rabs sg + Rabs t) * radial_decay (3 / 2) k) by nra; nra. }
    assert (Habs_re : Riemann_integrable (fun u => Rabs (fst (r_cpow a (- sg, - t)) - fst (r_cpow u (- sg, - t)))) a b)
      by (apply RiemannInt_P16; exact Hpr_re).
    assert (Habs_im : Riemann_integrable (fun u => Rabs (snd (r_cpow a (- sg, - t)) - snd (r_cpow u (- sg, - t)))) a b)
      by (apply RiemannInt_P16; exact Hpr_im).
    assert (Hbd_ri : Riemann_integrable (fct_cte ((Rabs sg + Rabs t) * radial_decay (3 / 2) k)) a b)
      by apply RiemannInt_P14.
    split.
    - eapply Rle_trans; [apply (RiemannInt_P17 Hpr_re Habs_re Hab) |].
      eapply Rle_trans; [apply (RiemannInt_P19 Habs_re Hbd_ri Hab) |].
      + intros x Hx; exact (proj1 (Hdiff_bd x ltac:(lra))).
      + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra.
    - eapply Rle_trans; [apply (RiemannInt_P17 Hpr_im Habs_im Hab) |].
      eapply Rle_trans; [apply (RiemannInt_P19 Habs_im Hbd_ri Hab) |].
      + intros x Hx; exact (proj2 (Hdiff_bd x ltac:(lra))).
      + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra. }
  assert (HB_nn : 0 <= Rabs sg + Rabs t) by (pose proof (Rabs_pos sg); pose proof (Rabs_pos t); lra).
  destruct (Rsum_nat_converges_of_pseries_dom (fun k => fst (zeta_em_term (sg, t) k))
              (Rabs sg + Rabs t) (3 / 2) HB_nn ltac:(lra) (fun k => proj1 (Hterm_bd k))) as [Lr HLr].
  destruct (Rsum_nat_converges_of_pseries_dom (fun k => snd (zeta_em_term (sg, t) k))
              (Rabs sg + Rabs t) (3 / 2) HB_nn ltac:(lra) (fun k => proj2 (Hterm_bd k))) as [Li HLi].
  assert (Hsum_cv : c_lim (c_sum (zeta_em_term (sg, t))) (Lr, Li)).
  { split; cbn [fst snd]; intros eps Heps.
    - destruct (HLr eps Heps) as [N HN]; exists N; intros n Hn;
        rewrite (proj1 (c_sum_components _ n)); apply HN; exact Hn.
    - destruct (HLi eps Heps) as [N HN]; exists N; intros n Hn;
        rewrite (proj2 (c_sum_components _ n)); apply HN; exact Hn. }
  exists (c_add (c_inv (c_sub (sg, t) c_one)) (Lr, Li)).
  apply c_lim_add; [apply c_lim_const | exact Hsum_cv].
Qed.

Theorem zeta_em_agrees_re_gt_1 : forall sg t Z,
  1 < sg ->
  c_lim (zeta_partial (sg, t)) Z ->
  c_lim (zeta_em_partial (sg, t)) Z.
Proof.
  intros sg t Z Hsg HZ.
  assert (Hnz : (sg, t) <> (1, 0)) by (intros Heq; inversion Heq; lra).
  assert (Hsub_cv : c_lim
    (fun N => c_sub (zeta_partial (sg, t) N)
                (c_mul (c_inv (c_sub c_one (sg, t)))
                       (r_cpow (INR (S N)) (c_sub c_one (sg, t)))))
    (c_sub Z (c_mul (c_inv (c_sub c_one (sg, t))) c_zero))).
  { apply c_lim_sub; [exact HZ |].
    apply c_lim_mul_const.
    replace (c_sub c_one (sg, t)) with (1 - sg, - t)
      by (unfold c_sub, c_one; cbn [fst snd]; f_equal; ring).
    exact (r_cpow_tail_cv_0 sg t Hsg). }
  replace (c_sub Z (c_mul (c_inv (c_sub c_one (sg, t))) c_zero)) with Z in Hsub_cv
    by (destruct Z, (c_inv (c_sub c_one (sg, t))); unfold c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring).
  destruct Hsub_cv as [Hr Hi]; split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]; exists N; intros n Hn; rewrite zeta_em_partial_eq by exact Hnz; apply HN; exact Hn.
  - destruct (Hi eps Heps) as [N HN]; exists N; intros n Hn; rewrite zeta_em_partial_eq by exact Hnz; apply HN; exact Hn.
Qed.

Theorem eta_eq_factor_mul_zeta_em : forall sg t E Z_em,
  1 / 2 <= sg ->
  (sg, t) <> (1, 0) ->
  c_lim (eta_partial (sg, t)) E ->
  c_lim (zeta_em_partial (sg, t)) Z_em ->
  E = c_mul (eta_factor (sg, t)) Z_em.
Proof.
  intros sg t E Z_em Hsg Hnz HE HZ.
  set (s := (sg, t)).
  set (f := c_scale 2 (nat_cpow_neg 2%nat s)).
  assert (Hf_pow : f = r_cpow 2 (c_sub c_one s)).
  { unfold f, s, nat_cpow_neg, c_scale, c_exp_cyl, cyl_decode, c_sub, c_one; cbn [fst snd].
    rewrite r_cpow_cartesian; cbn [fst snd].
    replace (INR 2) with 2 by (simpl; ring).
    destruct (ccx_0_1_eval (- sg * ln 2) (- t * ln 2)) as [Hr Hi].
    rewrite Hr, Hi.
    replace ((1 - sg) * ln 2) with (ln 2 + - sg * ln 2) by ring.
    replace (0 - t) with (- t) by ring.
    rewrite exp_plus, exp_ln by lra.
    f_equal; ring. }
  assert (H1ms_nz : c_sub c_one s <> c_zero).
  { intros Heq. apply Hnz. unfold s, c_sub, c_one, c_zero in Heq.
    inversion Heq; f_equal; lra. }
  assert (Hrem_cv : c_lim
    (fun N => c_sub (eta_partial s (2 * N)%nat)
                (c_sub (zeta_em_partial s (2 * N)%nat) (c_mul f (zeta_em_partial s N))))
    c_zero).
  { assert (Hrem_bd : forall N,
      Rabs (fst (c_sub (eta_partial s (2 * N)%nat)
                   (c_sub (zeta_em_partial s (2 * N)%nat) (c_mul f (zeta_em_partial s N))))) <=
        radial_decay sg (2 * N)%nat /\
      Rabs (snd (c_sub (eta_partial s (2 * N)%nat)
                   (c_sub (zeta_em_partial s (2 * N)%nat) (c_mul f (zeta_em_partial s N))))) <=
        radial_decay sg (2 * N)%nat).
    { intros N.
      set (a := INR (S (2 * N))). set (b := INR (S (S (2 * N)))).
      assert (Ha0 : 0 < a) by (unfold a; apply lt_0_INR; lia).
      assert (Hab : a <= b) by (unfold a, b; apply le_INR; lia).
      assert (Hlen : b - a = 1) by (unfold a, b; rewrite S_INR; ring).
      assert (Hpr_re0 : Riemann_integrable (fun u => fst (r_cpow u (c_sub c_one s)) / u) a b).
      { apply continuity_implies_RiemannInt; [exact Hab |].
        intros u Hu. unfold Rdiv; apply continuity_pt_mult;
          [apply r_cpow_re_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
      assert (Hpr_im0 : Riemann_integrable (fun u => snd (r_cpow u (c_sub c_one s)) / u) a b).
      { apply continuity_implies_RiemannInt; [exact Hab |].
        intros u Hu. unfold Rdiv; apply continuity_pt_mult;
          [apply r_cpow_im_cont; lra | apply continuity_pt_inv; [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id | lra]]. }
      pose proof (RiemannInt_r_cpow_haar (c_sub c_one s) a b Hpr_re0 Hpr_im0 H1ms_nz Ha0 Hab) as Hftc.
      assert (Hdiff_eq :
        c_sub (eta_partial s (2 * N)%nat)
              (c_sub (zeta_em_partial s (2 * N)%nat) (c_mul f (zeta_em_partial s N))) =
        c_sub c_zero (RiemannInt Hpr_re0, RiemannInt Hpr_im0)).
      { pose proof (eta_zeta_partial_relation s N) as Hrel.
        fold f in Hrel.
        assert (Heta_eq : eta_partial s (2 * N)%nat =
          c_sub (zeta_partial s (2 * N)%nat) (c_mul f (zeta_partial s N))).
        { rewrite <- Hrel.
          destruct (zeta_partial s (2 * N)%nat), (eta_partial s (2 * N)%nat);
            unfold c_sub; cbn [fst snd]; f_equal; ring. }
        rewrite Heta_eq, !zeta_em_partial_eq by exact Hnz.
        assert (Hmul_r : c_mul f (r_cpow (INR (S N)) (c_sub c_one s)) =
                         r_cpow b (c_sub c_one s)).
        { rewrite Hf_pow, <- r_cpow_mul_base by (try lra; apply lt_0_INR; lia).
          replace (2 * INR (S N)) with b; [reflexivity |].
          unfold b. replace (S (S (2 * N))) with (2 * S N)%nat by lia.
          rewrite mult_INR. replace (INR 2) with 2 by (simpl; ring); reflexivity. }
        assert (Halg :
          c_sub (c_sub (zeta_partial s (2 * N)%nat) (c_mul f (zeta_partial s N)))
                (c_sub (c_sub (zeta_partial s (2 * N)%nat)
                              (c_mul (c_inv (c_sub c_one s)) (r_cpow a (c_sub c_one s))))
                       (c_mul f (c_sub (zeta_partial s N)
                                       (c_mul (c_inv (c_sub c_one s)) (r_cpow (INR (S N)) (c_sub c_one s)))))) =
          c_sub c_zero (c_mul (c_inv (c_sub c_one s))
                              (c_sub (r_cpow b (c_sub c_one s)) (r_cpow a (c_sub c_one s))))).
        { rewrite <- Hmul_r.
          destruct (zeta_partial s (2 * N)%nat), (zeta_partial s N), f,
                   (c_inv (c_sub c_one s)), (r_cpow a (c_sub c_one s)),
                   (r_cpow (INR (S N)) (c_sub c_one s));
            unfold c_sub, c_mul, c_zero; cbn [fst snd]; f_equal; ring. }
        unfold a, b in *. rewrite Halg, <- Hftc. reflexivity. }
      rewrite Hdiff_eq.
      unfold c_sub, c_zero; cbn [fst snd].
      assert (H0m : forall r : R, Rabs (0 - r) = Rabs r)
        by (intros r; replace (0 - r) with (- r) by ring; apply Rabs_Ropp).
      rewrite !H0m.
      assert (Habs_re : Riemann_integrable (fun u => Rabs (fst (r_cpow u (c_sub c_one s)) / u)) a b)
        by (apply RiemannInt_P16; exact Hpr_re0).
      assert (Habs_im : Riemann_integrable (fun u => Rabs (snd (r_cpow u (c_sub c_one s)) / u)) a b)
        by (apply RiemannInt_P16; exact Hpr_im0).
      assert (Hbd_ri : Riemann_integrable (fct_cte (radial_decay sg (2 * N)%nat)) a b)
        by apply RiemannInt_P14.
      assert (Hu_bd : forall x, a <= x <= b ->
        Rabs (fst (r_cpow x (c_sub c_one s)) / x) <= radial_decay sg (2 * N)%nat /\
        Rabs (snd (r_cpow x (c_sub c_one s)) / x) <= radial_decay sg (2 * N)%nat).
      { intros x [Hx1 Hx2].
        assert (Hx0 : 0 < x) by lra.
        assert (Hmod : exp (- sg * ln x) <= radial_decay sg (2 * N)%nat).
        { unfold radial_decay. fold a.
          assert (Hln_le : ln a <= ln x).
          { destruct Hx1 as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
          assert (Hle : - sg * ln x <= - sg * ln a) by nra.
          destruct Hle as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
        assert (Hre_x : fst (r_cpow x (c_sub c_one s)) / x = exp (- sg * ln x) * cos (- t * ln x)).
        { unfold s, c_sub, c_one; rewrite r_cpow_cartesian; cbn [fst snd].
          replace ((1 - sg) * ln x) with (ln x + - sg * ln x) by ring.
          replace ((0 - t) * ln x) with (- t * ln x) by ring.
          rewrite exp_plus, exp_ln by exact Hx0. field; lra. }
        assert (Him_x : snd (r_cpow x (c_sub c_one s)) / x = exp (- sg * ln x) * sin (- t * ln x)).
        { unfold s, c_sub, c_one; rewrite r_cpow_cartesian; cbn [fst snd].
          replace ((1 - sg) * ln x) with (ln x + - sg * ln x) by ring.
          replace ((0 - t) * ln x) with (- t * ln x) by ring.
          rewrite exp_plus, exp_ln by exact Hx0. field; lra. }
        rewrite Hre_x, Him_x, !Rabs_mult, Rabs_pos_eq by (left; apply exp_pos).
        pose proof (COS_bound (- t * ln x)); pose proof (SIN_bound (- t * ln x)).
        assert (Hc : Rabs (cos (- t * ln x)) <= 1) by (apply Rabs_le; lra).
        assert (Hs : Rabs (sin (- t * ln x)) <= 1) by (apply Rabs_le; lra).
        pose proof (exp_pos (- sg * ln x)); split; nra. }
      split.
      - eapply Rle_trans; [apply (RiemannInt_P17 Hpr_re0 Habs_re Hab) |].
        eapply Rle_trans; [apply (RiemannInt_P19 Habs_re Hbd_ri Hab) |].
        + intros x Hx; exact (proj1 (Hu_bd x ltac:(lra))).
        + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra.
      - eapply Rle_trans; [apply (RiemannInt_P17 Hpr_im0 Habs_im Hab) |].
        eapply Rle_trans; [apply (RiemannInt_P19 Habs_im Hbd_ri Hab) |].
        + intros x Hx; exact (proj2 (Hu_bd x ltac:(lra))).
        + rewrite (RiemannInt_P5 Hbd_ri (RiemannInt_P14 _ _ _)), RiemannInt_P15, Hlen; lra. }
    pose proof (radial_decay_cv_0 sg ltac:(lra)) as Hdec0.
    split; cbn [fst snd]; intros eps Heps; destruct (Hdec0 eps Heps) as [M HM]; exists M; intros n Hn;
      specialize (HM (2 * n)%nat ltac:(lia)); unfold R_dist in *;
      rewrite Rminus_0_r in *; rewrite Rabs_pos_eq in HM by apply radial_decay_nonneg;
      destruct (Hrem_bd n) as [Hr Hi]; lra. }
  assert (Hlim2 : c_lim
    (fun N => c_sub (eta_partial s (2 * N)%nat)
                (c_sub (zeta_em_partial s (2 * N)%nat) (c_mul f (zeta_em_partial s N))))
    (c_sub E (c_sub Z_em (c_mul f Z_em)))).
  { apply c_lim_sub; [apply c_lim_subseq_even; exact HE |].
    apply c_lim_sub; [apply c_lim_subseq_even; exact HZ | apply c_lim_mul_const; exact HZ]. }
  pose proof (c_lim_unique _ _ _ Hlim2 Hrem_cv) as Heq.
  unfold eta_factor; fold s f.
  destruct E, Z_em, f; unfold c_sub, c_mul, c_one, c_zero in *; cbn [fst snd] in *;
    inversion Heq; f_equal; nra.
Qed.
