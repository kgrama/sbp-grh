(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a2_ZetaRegCore.v — Pole-Free Regularized Zeta [zeta_reg],
    [Z_star(s) = (s - 1) * zeta(s)], and Re(s) > 0 Analyticity.

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 RiemannInt MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine N27_RebaseIntegralLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet P87c_PsiEtaModular
                        P87d_EtaZeroMirror P87w_EulerLogDeriv P87ao2a_TwistedThetaCore
                        P87ap2_HolomorphicBoxIdentity.
From SBP Require Export P87ap3a_DirichletLogDerivHol.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. POLE-FREE REGULARIZED ZETA & Z_star(s) = 1 + (s - 1) * zeta_reg(s)     *)
(** ========================================================================= *)

Definition cpow_neg_R (x : R) (s : C) : C :=
  c_exp_cyl (- fst s * ln x) (- snd s * ln x).

Definition zeta_reg_ig_re (n : nat) (s : C) (u : R) : R :=
  fst (c_sub (nat_cpow_neg (S n) s) (cpow_neg_R (INR (S n) + u) s)).

Definition zeta_reg_ig_im (n : nat) (s : C) (u : R) : R :=
  snd (c_sub (nat_cpow_neg (S n) s) (cpow_neg_R (INR (S n) + u) s)).

Definition zeta_reg_ig'_re (n : nat) (s : C) (u : R) : R :=
  fst (c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) s))
             (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s))).

Definition zeta_reg_ig'_im (n : nat) (s : C) (u : R) : R :=
  snd (c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) s))
             (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s))).

Lemma derivable_pt_lim_shift : forall (x0 : R) (f : R -> R) u l,
  derivable_pt_lim f (x0 + u) l -> derivable_pt_lim (fun v => f (x0 + v)) u l.
Proof.
  intros x0 f u l Hf eps Heps; destruct (Hf eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
  replace (x0 + (u + h)) with (x0 + u + h) by ring; exact (Hdel h Hh0 Hh1).
Qed.

Lemma cpow_neg_R_shift_cont : forall (x0 : R) (s : C),
  0 < x0 ->
  forall u, 0 <= u <= 1 ->
    continuity_pt (fun v => fst (cpow_neg_R (x0 + v) s)) u /\
    continuity_pt (fun v => snd (cpow_neg_R (x0 + v) s)) u /\
    continuity_pt (fun v => fst (c_scale (- ln (x0 + v)) (cpow_neg_R (x0 + v) s))) u /\
    continuity_pt (fun v => snd (c_scale (- ln (x0 + v)) (cpow_neg_R (x0 + v) s))) u.
Proof.
  intros x0 [sg t] Hx0 u Hu.
  assert (Hxu : 0 < x0 + u) by lra.
  destruct (cpow_neg_R_x_deriv sg t (x0 + u) Hxu) as [Hd1 Hd2].
  destruct (cpow_neg_R_x_ln_deriv sg t (x0 + u) Hxu) as [Hl1 Hl2].
  repeat split; apply derivable_continuous_pt; unfold cpow_neg_R; cbn [fst snd]; eexists.
  - exact (derivable_pt_lim_shift x0 (fun x => fst (c_exp_cyl (- sg * ln x) (- t * ln x))) u _ Hd1).
  - exact (derivable_pt_lim_shift x0 (fun x => snd (c_exp_cyl (- sg * ln x) (- t * ln x))) u _ Hd2).
  - exact (derivable_pt_lim_shift x0 (fun x => fst (c_scale (- ln x) (c_exp_cyl (- sg * ln x) (- t * ln x)))) u _ Hl1).
  - exact (derivable_pt_lim_shift x0 (fun x => snd (c_scale (- ln x) (c_exp_cyl (- sg * ln x) (- t * ln x)))) u _ Hl2).
Qed.

Lemma zeta_reg_ig_re_int : forall n s, Riemann_integrable (zeta_reg_ig_re n s) 0 1.
Proof.
  intros n s. apply continuity_implies_RiemannInt; [lra | intros u Hu].
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [Hc _].
  unfold zeta_reg_ig_re, c_sub; cbn [fst snd].
  apply continuity_pt_minus; [apply continuity_pt_const; intro; reflexivity | exact Hc].
Qed.

Lemma zeta_reg_ig_im_int : forall n s, Riemann_integrable (zeta_reg_ig_im n s) 0 1.
Proof.
  intros n s. apply continuity_implies_RiemannInt; [lra | intros u Hu].
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [_ [Hc _]].
  unfold zeta_reg_ig_im, c_sub; cbn [fst snd].
  apply continuity_pt_minus; [apply continuity_pt_const; intro; reflexivity | exact Hc].
Qed.

Lemma zeta_reg_ig'_re_int : forall n s, Riemann_integrable (zeta_reg_ig'_re n s) 0 1.
Proof.
  intros n s. apply continuity_implies_RiemannInt; [lra | intros u Hu].
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [_ [_ [Hc _]]].
  apply (continuity_pt_ext_eq
           (fun v => - fst (c_scale (- ln (INR (S n) + v)) (cpow_neg_R (INR (S n) + v) s)) -
                     fst (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s)))).
  - intro v. unfold zeta_reg_ig'_re; destruct (cpow_neg_R (INR (S n) + v) s);
      unfold c_sub, c_scale; cbn [fst snd]; ring.
  - apply continuity_pt_minus; [apply continuity_pt_opp; exact Hc | apply continuity_pt_const; intro; reflexivity].
Qed.

Lemma zeta_reg_ig'_im_int : forall n s, Riemann_integrable (zeta_reg_ig'_im n s) 0 1.
Proof.
  intros n s. apply continuity_implies_RiemannInt; [lra | intros u Hu].
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [_ [_ [_ Hc]]].
  apply (continuity_pt_ext_eq
           (fun v => - snd (c_scale (- ln (INR (S n) + v)) (cpow_neg_R (INR (S n) + v) s)) -
                     snd (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s)))).
  - intro v. unfold zeta_reg_ig'_im; destruct (cpow_neg_R (INR (S n) + v) s);
      unfold c_sub, c_scale; cbn [fst snd]; ring.
  - apply continuity_pt_minus; [apply continuity_pt_opp; exact Hc | apply continuity_pt_const; intro; reflexivity].
Qed.

Definition zeta_reg_term (n : nat) (s : C) : C :=
  (RiemannInt (zeta_reg_ig_re_int n s), RiemannInt (zeta_reg_ig_im_int n s)).

Definition zeta_reg_term' (n : nat) (s : C) : C :=
  (RiemannInt (zeta_reg_ig'_re_int n s), RiemannInt (zeta_reg_ig'_im_int n s)).

Lemma RiemannInt_c_lin3 : forall (f1 g1 h1 : R -> R) (c1 c2 : R) a b
  (pf : Riemann_integrable f1 a b) (pg : Riemann_integrable g1 a b)
  (ph : Riemann_integrable h1 a b),
  a <= b ->
  (forall x, a <= x <= b -> h1 x = c1 * f1 x + c2 * g1 x) ->
  RiemannInt ph = c1 * RiemannInt pf + c2 * RiemannInt pg.
Proof.
  intros f1 g1 h1 c1 c2 a b pf pg ph Hab Hext.
  assert (H0 : Riemann_integrable (fun _ : R => 0) a b) by apply RiemannInt_P14.
  assert (H0_eq : RiemannInt H0 = 0).
  { rewrite (RiemannInt_ftc _ (fun _ => 0) a b H0 Hab
               ltac:(intros x _; apply continuity_pt_const; intro; reflexivity)
               ltac:(intros x _; apply derivable_pt_lim_const)); ring. }
  assert (Hs : Riemann_integrable (fun x => 0 + c1 * f1 x) a b)
    by (apply RiemannInt_P10; [exact H0 | exact pf]).
  assert (Ht : Riemann_integrable (fun x => (0 + c1 * f1 x) + c2 * g1 x) a b)
    by (apply RiemannInt_P10; [exact Hs | exact pg]).
  transitivity (RiemannInt Ht);
    [apply RiemannInt_P18; [exact Hab | intros x Hx; rewrite (Hext x ltac:(lra)); ring]
    | rewrite (RiemannInt_P13 Hs pg Ht), (RiemannInt_P13 H0 pf Hs), H0_eq; ring].
Qed.

Lemma zeta_reg_term_box_bound : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
  forall n z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
    let w := (ln (INR (S (S n))) * ln (INR (S (S n))) + 1) *
             exp (- (a + 1) * ln (INR (S n))) in
    c_abs (zeta_reg_term n z) <= K * w /\
    c_abs (zeta_reg_term' n z) <= K * w /\
    c_abs (c_sub (c_sub (zeta_reg_term n (c_add z h)) (zeta_reg_term n z))
                 (c_mul (zeta_reg_term' n z) h)) <= K * w * (c_abs h * c_abs h) /\
    c_abs (c_sub (zeta_reg_term' n (c_add z h)) (zeta_reg_term' n z)) <= K * w * c_abs h.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (cpow_neg_R_x_quad_diff_bound a b c d Ha Hab Hcd) as [K0 [HK0 Hbd]].
  exists (2 * K0); split; [lra |].
  intros n z h Hz Hzh w.
  assert (Hw_u : forall u, 0 <= u <= 1 ->
    (INR (S n) + u - INR (S n)) *
    (ln (INR (S n) + u) * ln (INR (S n) + u) + 1) *
    exp (- (a + 1) * ln (INR (S n))) <= w).
  { intros u Hu.
    assert (Hx1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hxu : INR (S n) + u <= INR (S (S n))) by (rewrite (S_INR (S n)); lra).
    assert (Hln1 : 0 <= ln (INR (S n) + u))
      by (rewrite <- ln_1; destruct (Rle_lt_or_eq 1 (INR (S n) + u) ltac:(lra)) as [H | <-];
          [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hln2 : ln (INR (S n) + u) <= ln (INR (S (S n))))
      by (destruct Hxu as [H | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
    assert (Hpoly : ln (INR (S n) + u) * ln (INR (S n) + u) + 1 <=
                    ln (INR (S (S n))) * ln (INR (S (S n))) + 1) by nra.
    assert (Hexp0 : 0 <= exp (- (a + 1) * ln (INR (S n)))) by (left; apply exp_pos).
    unfold w.
    replace (INR (S n) + u - INR (S n)) with u by ring.
    apply Rmult_le_compat_r; [exact Hexp0 |].
    apply Rle_trans with (1 * (ln (INR (S n) + u) * ln (INR (S n) + u) + 1));
      [apply Rmult_le_compat_r; nra | lra]. }
  assert (Hx1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (HK0w : 0 <= K0 * w).
  { apply Rmult_le_pos; [exact HK0 | unfold w; apply Rmult_le_pos; [nra | left; apply exp_pos]]. }
  assert (Hpt_ig : forall z0, in_box a b c d z0 -> forall u, 0 <= u <= 1 ->
    Rabs (zeta_reg_ig_re n z0 u) <= K0 * w /\
    Rabs (zeta_reg_ig_im n z0 u) <= K0 * w /\
    Rabs (zeta_reg_ig'_re n z0 u) <= K0 * w /\
    Rabs (zeta_reg_ig'_im n z0 u) <= K0 * w).
  { intros z0 Hz0 u Hu.
    destruct (Hbd (INR (S n)) (INR (S n) + u) z0 c_zero ltac:(lra) ltac:(lra) Hz0
                ltac:(destruct z0; unfold c_add, c_zero, in_box in *; cbn [fst snd] in *; lra)) as [B1 [B2 _]].
    pose proof (Hw_u u Hu) as Hwu.
    assert (HB1 : c_abs (c_sub (nat_cpow_neg (S n) z0) (cpow_neg_R (INR (S n) + u) z0)) <= K0 * w)
      by (eapply Rle_trans; [exact B1 | apply Rmult_le_compat_l; assumption]).
    assert (HB2 : c_abs (c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) z0))
                               (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) z0))) <= K0 * w).
    { replace (c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) z0))
                     (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) z0)))
        with (c_sub (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z0 * ln (INR (S n))) (- snd z0 * ln (INR (S n)))))
                    (c_scale (- ln (INR (S n) + u)) (c_exp_cyl (- fst z0 * ln (INR (S n) + u)) (- snd z0 * ln (INR (S n) + u)))))
        by (unfold nat_cpow_neg, cpow_neg_R;
            destruct (c_exp_cyl (- fst z0 * ln (INR (S n))) (- snd z0 * ln (INR (S n)))),
                     (c_exp_cyl (- fst z0 * ln (INR (S n) + u)) (- snd z0 * ln (INR (S n) + u)));
            unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_sub_rev. eapply Rle_trans; [exact B2 | apply Rmult_le_compat_l; assumption]. }
    repeat split.
    - eapply Rle_trans; [apply (proj1 (c_abs_components _)) | exact HB1].
    - eapply Rle_trans; [apply (proj1 (proj2 (c_abs_components _))) | exact HB1].
    - eapply Rle_trans; [apply (proj1 (c_abs_components _)) | exact HB2].
    - eapply Rle_trans; [apply (proj1 (proj2 (c_abs_components _))) | exact HB2]. }
  assert (H1 : c_abs (zeta_reg_term n z) <= 2 * K0 * w).
  { unfold zeta_reg_term.
    eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w) (zeta_reg_ig_re_int n z) ltac:(lra)
                  (fun u Hu => proj1 (Hpt_ig z Hz u Hu))) as R1.
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w) (zeta_reg_ig_im_int n z) ltac:(lra)
                  (fun u Hu => proj1 (proj2 (Hpt_ig z Hz u Hu)))) as R2.
    lra. }
  assert (H2 : c_abs (zeta_reg_term' n z) <= 2 * K0 * w).
  { unfold zeta_reg_term'.
    eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w) (zeta_reg_ig'_re_int n z) ltac:(lra)
                  (fun u Hu => proj1 (proj2 (proj2 (Hpt_ig z Hz u Hu))))) as R1.
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w) (zeta_reg_ig'_im_int n z) ltac:(lra)
                  (fun u Hu => proj2 (proj2 (proj2 (Hpt_ig z Hz u Hu))))) as R2.
    lra. }
  assert (H3 : c_abs (c_sub (c_sub (zeta_reg_term n (c_add z h)) (zeta_reg_term n z))
                            (c_mul (zeta_reg_term' n z) h)) <= 2 * K0 * w * (c_abs h * c_abs h)).
  { set (ig := fun s u => c_sub (nat_cpow_neg (S n) s) (cpow_neg_R (INR (S n) + u) s)).
    set (ig' := fun s u => c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) s))
                                 (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s))).
    assert (Hdiff_pr1 : Riemann_integrable (fun u => fst (c_sub (ig (c_add z h) u) (ig z u))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := -1); [exact (zeta_reg_ig_re_int n (c_add z h)) | exact (zeta_reg_ig_re_int n z)] |].
      intros u _; unfold ig, zeta_reg_ig_re, c_sub; cbn [fst snd]; ring. }
    assert (Hdiff_pr2 : Riemann_integrable (fun u => snd (c_sub (ig (c_add z h) u) (ig z u))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := -1); [exact (zeta_reg_ig_im_int n (c_add z h)) | exact (zeta_reg_ig_im_int n z)] |].
      intros u _; unfold ig, zeta_reg_ig_im, c_sub; cbn [fst snd]; ring. }
    assert (Hmul_pr1 : Riemann_integrable (fun u => fst (c_mul h (ig' z u))) 0 1).
    { destruct h as [hr hi].
      assert (Hp1 : Riemann_integrable (fun u => 0 + hr * zeta_reg_ig'_re n z u) 0 1)
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact (zeta_reg_ig'_re_int n z)]).
      eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := - hi); [exact Hp1 | exact (zeta_reg_ig'_im_int n z)] |].
      intros u _; unfold ig', zeta_reg_ig'_re, zeta_reg_ig'_im, c_mul; cbn [fst snd]; ring. }
    assert (Hmul_pr2 : Riemann_integrable (fun u => snd (c_mul h (ig' z u))) 0 1).
    { destruct h as [hr hi].
      assert (Hp1 : Riemann_integrable (fun u => 0 + hr * zeta_reg_ig'_im n z u) 0 1)
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact (zeta_reg_ig'_im_int n z)]).
      eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := hi); [exact Hp1 | exact (zeta_reg_ig'_re_int n z)] |].
      intros u _; unfold ig', zeta_reg_ig'_re, zeta_reg_ig'_im, c_mul; cbn [fst snd]; ring. }
    assert (Hres_pr1 : Riemann_integrable (fun u => fst (c_sub (c_sub (ig (c_add z h) u) (ig z u)) (c_mul h (ig' z u)))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := - 1); [exact Hdiff_pr1 | exact Hmul_pr1] |].
      intros u _; unfold c_sub; cbn [fst snd]; ring. }
    assert (Hres_pr2 : Riemann_integrable (fun u => snd (c_sub (c_sub (ig (c_add z h) u) (ig z u)) (c_mul h (ig' z u)))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := - 1); [exact Hdiff_pr2 | exact Hmul_pr2] |].
      intros u _; unfold c_sub; cbn [fst snd]; ring. }
    assert (Heq_int :
      c_sub (c_sub (zeta_reg_term n (c_add z h)) (zeta_reg_term n z)) (c_mul (zeta_reg_term' n z) h) =
      (RiemannInt Hres_pr1, RiemannInt Hres_pr2)).
    { assert (Hre1 : RiemannInt Hres_pr1 =
        RiemannInt (zeta_reg_ig_re_int n (c_add z h)) - RiemannInt (zeta_reg_ig_re_int n z) -
        (fst h * RiemannInt (zeta_reg_ig'_re_int n z) - snd h * RiemannInt (zeta_reg_ig'_im_int n z))).
      { rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 Hdiff_pr1 Hmul_pr1 Hres_pr1 ltac:(lra))
          by (intros u _; unfold c_sub; cbn [fst snd]; ring).
        rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 (zeta_reg_ig_re_int n (c_add z h)) (zeta_reg_ig_re_int n z) Hdiff_pr1 ltac:(lra))
          by (intros u _; unfold ig, zeta_reg_ig_re, c_sub; cbn [fst snd]; ring).
        rewrite (RiemannInt_c_lin3 _ _ _ (fst h) (- snd h) 0 1 (zeta_reg_ig'_re_int n z) (zeta_reg_ig'_im_int n z) Hmul_pr1 ltac:(lra))
          by (intros u _; unfold ig', zeta_reg_ig'_re, zeta_reg_ig'_im, c_mul; cbn [fst snd]; ring).
        ring. }
      assert (Him1 : RiemannInt Hres_pr2 =
        RiemannInt (zeta_reg_ig_im_int n (c_add z h)) - RiemannInt (zeta_reg_ig_im_int n z) -
        (snd h * RiemannInt (zeta_reg_ig'_re_int n z) + fst h * RiemannInt (zeta_reg_ig'_im_int n z))).
      { rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 Hdiff_pr2 Hmul_pr2 Hres_pr2 ltac:(lra))
          by (intros u _; unfold c_sub; cbn [fst snd]; ring).
        rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 (zeta_reg_ig_im_int n (c_add z h)) (zeta_reg_ig_im_int n z) Hdiff_pr2 ltac:(lra))
          by (intros u _; unfold ig, zeta_reg_ig_im, c_sub; cbn [fst snd]; ring).
        rewrite (RiemannInt_c_lin3 _ _ _ (snd h) (fst h) 0 1 (zeta_reg_ig'_re_int n z) (zeta_reg_ig'_im_int n z) Hmul_pr2 ltac:(lra))
          by (intros u _; unfold ig', zeta_reg_ig'_re, zeta_reg_ig'_im, c_mul; cbn [fst snd]; ring).
        ring. }
      rewrite Hre1, Him1. unfold zeta_reg_term, zeta_reg_term', c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
    rewrite Heq_int.
    assert (Hpt : forall u, 0 <= u <= 1 ->
      c_abs (c_sub (c_sub (ig (c_add z h) u) (ig z u)) (c_mul h (ig' z u))) <= K0 * w * (c_abs h * c_abs h)).
    { intros u Hu.
      destruct (Hbd (INR (S n)) (INR (S n) + u) z h ltac:(lra) ltac:(lra) Hz Hzh) as [_ [_ [B3 _]]].
      pose proof (Hw_u u Hu) as Hwu.
      replace (c_sub (c_sub (ig (c_add z h) u) (ig z u)) (c_mul h (ig' z u)))
        with (c_sub (c_sub (c_sub (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n))))
                                  (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))))
                           (c_mul (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n))))) h))
                    (c_sub (c_sub (c_exp_cyl (- fst (c_add z h) * ln (INR (S n) + u)) (- snd (c_add z h) * ln (INR (S n) + u)))
                                  (c_exp_cyl (- fst z * ln (INR (S n) + u)) (- snd z * ln (INR (S n) + u))))
                           (c_mul (c_scale (- ln (INR (S n) + u)) (c_exp_cyl (- fst z * ln (INR (S n) + u)) (- snd z * ln (INR (S n) + u)))) h))).
      - rewrite c_abs_sub_rev.
        eapply Rle_trans; [exact B3 |].
        pose proof (c_abs_nonneg' h).
        apply Rmult_le_compat_r; [nra | apply Rmult_le_compat_l; assumption].
      - unfold ig, ig', nat_cpow_neg, cpow_neg_R.
        destruct (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))),
                 (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))),
                 (c_exp_cyl (- fst (c_add z h) * ln (INR (S n) + u)) (- snd (c_add z h) * ln (INR (S n) + u))),
                 (c_exp_cyl (- fst z * ln (INR (S n) + u)) (- snd z * ln (INR (S n) + u))), h;
          unfold c_sub, c_scale, c_mul; cbn [fst snd]; f_equal; ring. }
    eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w * (c_abs h * c_abs h)) Hres_pr1 ltac:(lra)
                  (fun u Hu => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hpt u Hu))) as R1.
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w * (c_abs h * c_abs h)) Hres_pr2 ltac:(lra)
                  (fun u Hu => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hpt u Hu))) as R2.
    lra. }
  assert (H4 : c_abs (c_sub (zeta_reg_term' n (c_add z h)) (zeta_reg_term' n z)) <= 2 * K0 * w * c_abs h).
  { set (ig' := fun s u => c_sub (c_scale (ln (INR (S n) + u)) (cpow_neg_R (INR (S n) + u) s))
                                 (c_scale (ln (INR (S n))) (nat_cpow_neg (S n) s))).
    assert (Hres_pr1 : Riemann_integrable (fun u => fst (c_sub (ig' (c_add z h) u) (ig' z u))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := -1); [exact (zeta_reg_ig'_re_int n (c_add z h)) | exact (zeta_reg_ig'_re_int n z)] |].
      intros u _; unfold ig', zeta_reg_ig'_re, c_sub; cbn [fst snd]; ring. }
    assert (Hres_pr2 : Riemann_integrable (fun u => snd (c_sub (ig' (c_add z h) u) (ig' z u))) 0 1).
    { eapply RiemannInt_ext_integrable;
        [apply RiemannInt_P10 with (l := -1); [exact (zeta_reg_ig'_im_int n (c_add z h)) | exact (zeta_reg_ig'_im_int n z)] |].
      intros u _; unfold ig', zeta_reg_ig'_im, c_sub; cbn [fst snd]; ring. }
    replace (c_sub (zeta_reg_term' n (c_add z h)) (zeta_reg_term' n z))
      with (RiemannInt Hres_pr1, RiemannInt Hres_pr2).
    2:{ assert (Hre1 : RiemannInt Hres_pr1 =
          RiemannInt (zeta_reg_ig'_re_int n (c_add z h)) - RiemannInt (zeta_reg_ig'_re_int n z)).
        { rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 (zeta_reg_ig'_re_int n (c_add z h)) (zeta_reg_ig'_re_int n z) Hres_pr1 ltac:(lra))
            by (intros u _; unfold ig', zeta_reg_ig'_re, c_sub; cbn [fst snd]; ring); ring. }
        assert (Him1 : RiemannInt Hres_pr2 =
          RiemannInt (zeta_reg_ig'_im_int n (c_add z h)) - RiemannInt (zeta_reg_ig'_im_int n z)).
        { rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 (zeta_reg_ig'_im_int n (c_add z h)) (zeta_reg_ig'_im_int n z) Hres_pr2 ltac:(lra))
            by (intros u _; unfold ig', zeta_reg_ig'_im, c_sub; cbn [fst snd]; ring); ring. }
        rewrite Hre1, Him1. unfold zeta_reg_term', c_sub; cbn [fst snd]; f_equal; ring. }
    assert (Hpt : forall u, 0 <= u <= 1 ->
      c_abs (c_sub (ig' (c_add z h) u) (ig' z u)) <= K0 * w * c_abs h).
    { intros u Hu.
      destruct (Hbd (INR (S n)) (INR (S n) + u) z h ltac:(lra) ltac:(lra) Hz Hzh) as [_ [_ [_ B4]]].
      pose proof (Hw_u u Hu) as Hwu.
      replace (c_sub (ig' (c_add z h) u) (ig' z u))
        with (c_sub (c_sub (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))))
                           (c_scale (- ln (INR (S n))) (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n))))))
                    (c_sub (c_scale (- ln (INR (S n) + u)) (c_exp_cyl (- fst (c_add z h) * ln (INR (S n) + u)) (- snd (c_add z h) * ln (INR (S n) + u))))
                           (c_scale (- ln (INR (S n) + u)) (c_exp_cyl (- fst z * ln (INR (S n) + u)) (- snd z * ln (INR (S n) + u)))))).
      - rewrite c_abs_sub_rev.
        eapply Rle_trans; [exact B4 |].
        pose proof (c_abs_nonneg' h); apply Rmult_le_compat_r; [exact H | apply Rmult_le_compat_l; assumption].
      - unfold ig', nat_cpow_neg, cpow_neg_R.
        destruct (c_exp_cyl (- fst (c_add z h) * ln (INR (S n))) (- snd (c_add z h) * ln (INR (S n)))),
                 (c_exp_cyl (- fst z * ln (INR (S n))) (- snd z * ln (INR (S n)))),
                 (c_exp_cyl (- fst (c_add z h) * ln (INR (S n) + u)) (- snd (c_add z h) * ln (INR (S n) + u))),
                 (c_exp_cyl (- fst z * ln (INR (S n) + u)) (- snd z * ln (INR (S n) + u)));
          unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring. }
    eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w * c_abs h) Hres_pr1 ltac:(lra)
                  (fun u Hu => Rle_trans _ _ _ (proj1 (c_abs_components _)) (Hpt u Hu))) as R1.
    pose proof (RiemannInt_abs_bound _ 0 1 (K0 * w * c_abs h) Hres_pr2 ltac:(lra)
                  (fun u Hu => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (Hpt u Hu))) as R2.
    lra. }
  repeat split; assumption.
Qed.

Lemma zeta_reg_cauchy_all : forall s,
  0 < fst s ->
  Cauchy_crit (Rsum_nat (fun n => fst (zeta_reg_term n s))) /\
  Cauchy_crit (Rsum_nat (fun n => snd (zeta_reg_term n s))) /\
  Cauchy_crit (Rsum_nat (fun n => fst (zeta_reg_term' n s))) /\
  Cauchy_crit (Rsum_nat (fun n => snd (zeta_reg_term' n s))).
Proof.
  intros [sg t] Hsg; cbn [fst] in Hsg.
  destruct (zeta_reg_term_box_bound (sg / 2) sg t t ltac:(lra) ltac:(lra) ltac:(lra)) as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges (sg / 2) ltac:(lra)) as [_ [_ Hlog]].
  destruct (Hlog 1 Rlt_0_1) as [Cm [HCm Hlog_bd]].
  assert (Hs_in : in_box (sg / 2) sg t t (sg, t)) by (unfold in_box; cbn [fst snd]; lra).
  assert (Hbd : forall n,
    c_abs (zeta_reg_term n (sg, t)) <= K * Cm * radial_decay (1 + sg / 2 / 2) n /\
    c_abs (zeta_reg_term' n (sg, t)) <= K * Cm * radial_decay (1 + sg / 2 / 2) n).
  { intro n.
    destruct (Hbox n (sg, t) c_zero Hs_in ltac:(unfold c_add, c_zero, in_box; cbn [fst snd]; lra)) as [B1 [B2 _]].
    pose proof (Hlog_bd n) as Hlb; rewrite Rmult_assoc; split.
    - eapply Rle_trans; [exact B1 | apply Rmult_le_compat_l; assumption].
    - eapply Rle_trans; [exact B2 | apply Rmult_le_compat_l; assumption]. }
  assert (HKCm : 0 <= K * Cm) by (apply Rmult_le_pos; assumption).
  repeat split.
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (proj1 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (proj1 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (proj2 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + sg / 2 / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (proj2 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
Qed.

Lemma zeta_reg_re_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun n => fst (zeta_reg_term n s))).
Proof. intros s Hs; exact (proj1 (zeta_reg_cauchy_all s Hs)). Qed.

Lemma zeta_reg_im_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun n => snd (zeta_reg_term n s))).
Proof. intros s Hs; exact (proj1 (proj2 (zeta_reg_cauchy_all s Hs))). Qed.

Lemma zeta_reg'_re_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun n => fst (zeta_reg_term' n s))).
Proof. intros s Hs; exact (proj1 (proj2 (proj2 (zeta_reg_cauchy_all s Hs)))). Qed.

Lemma zeta_reg'_im_cauchy : forall s,
  0 < fst s -> Cauchy_crit (Rsum_nat (fun n => snd (zeta_reg_term' n s))).
Proof. intros s Hs; exact (proj2 (proj2 (proj2 (zeta_reg_cauchy_all s Hs)))). Qed.

Definition zeta_reg (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (zeta_reg_re_cauchy s Hpos)),
       proj1_sig (R_complete _ (zeta_reg_im_cauchy s Hpos)))
  | right _ => c_zero
  end.

Definition zeta_reg' (s : C) : C :=
  match Rlt_le_dec 0 (fst s) with
  | left Hpos =>
      (proj1_sig (R_complete _ (zeta_reg'_re_cauchy s Hpos)),
       proj1_sig (R_complete _ (zeta_reg'_im_cauchy s Hpos)))
  | right _ => c_zero
  end.

Definition Z_star (s : C) : C :=
  c_add c_one (c_mul (c_sub s c_one) (zeta_reg s)).

Definition Z_star' (s : C) : C :=
  c_add (zeta_reg s) (c_mul (c_sub s c_one) (zeta_reg' s)).

Theorem zeta_reg_hol_re_pos : is_hol_halfplane 0 zeta_reg zeta_reg'.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (zeta_reg_term_box_bound a b c d Ha Hab Hcd) as [K [HK Hbox]].
  destruct (ln_pow2_pseries_converges a Ha) as [S_lim [HS_lim _]].
  set (w := fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) * exp (- (a + 1) * ln (INR (S k)))).
  set (M := fun k => K * w k).
  apply (hol_box_series_limit zeta_reg_term zeta_reg_term' zeta_reg zeta_reg' M (K * S_lim) a b c d).
  - intro k. unfold M, w. apply Rmult_le_pos; [exact HK | apply Rmult_le_pos; [pose proof (Rle_0_sqr (ln (INR (S (S k))))); unfold Rsqr in *; lra | left; apply exp_pos]].
  - assert (Hsc : forall N, Rsum_nat M N = K * Rsum_nat w N)
      by (clear; induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold M; ring]).
    intros eps Heps.
    destruct (Rle_lt_or_eq 0 K HK) as [HKpos | <-].
    + destruct (HS_lim (eps / K) (Rdiv_lt_0_compat eps K Heps HKpos)) as [N HN].
      exists N; intros n Hn; specialize (HN n Hn); unfold R_dist in *.
      rewrite Hsc; replace (K * Rsum_nat w n - K * S_lim) with (K * (Rsum_nat w n - S_lim)) by ring.
      rewrite Rabs_mult, (Rabs_pos_eq K) by lra.
      apply (Rmult_lt_reg_l (/ K)); [apply Rinv_0_lt_compat; exact HKpos |].
      rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
      replace (/ K * eps) with (eps / K) by (unfold Rdiv; ring); exact HN.
    + exists O; intros n _. unfold R_dist. rewrite Hsc.
      replace (0 * Rsum_nat w n - 0 * S_lim) with 0 by ring; rewrite Rabs_R0; exact Heps.
  - intros k z Hz.
    destruct (Hbox k z c_zero Hz ltac:(destruct z; unfold c_add, c_zero, in_box in *; cbn [fst snd] in *; lra)) as [B1 [B2 _]].
    split; assumption.
  - intros k z h Hz Hzh.
    destruct (Hbox k z h Hz Hzh) as [_ [_ [B3 B4]]].
    split; assumption.
  - intros z [[Hza _] _]. assert (Hzpos : 0 < fst z) by lra.
    unfold zeta_reg, zeta_reg'.
    destruct (Rlt_le_dec 0 (fst z)) as [Hp |]; [| exfalso; lra].
    destruct (R_complete _ (zeta_reg_re_cauchy z Hp)) as [Zr HZr],
             (R_complete _ (zeta_reg_im_cauchy z Hp)) as [Zi HZi],
             (R_complete _ (zeta_reg'_re_cauchy z Hp)) as [Dr HDr],
             (R_complete _ (zeta_reg'_im_cauchy z Hp)) as [Di HDi];
      cbn [proj1_sig fst snd].
    split; split; intros eps Heps.
    + destruct (HZr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HZi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HDr eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj1 (c_sum_components _ n)); exact (HN n Hn).
    + destruct (HDi eps Heps) as [N HN]; exists N; intros n Hn; rewrite (proj2 (c_sum_components _ n)); exact (HN n Hn).
Qed.

Theorem Z_star_hol_re_pos : is_hol_halfplane 0 Z_star Z_star'.
Proof.
  intros a b c d Ha Hab Hcd.
  pose proof (hol_halfplane_add 0 (fun _ => c_one) (fun _ => c_zero)
                (fun s => c_mul (c_sub s c_one) (zeta_reg s))
                (fun s => c_add (c_mul (c_sub c_one c_zero) (zeta_reg s)) (c_mul (c_sub s c_one) (zeta_reg' s)))
                (hol_halfplane_const 0 c_one)
                (hol_halfplane_mul 0 (fun s => c_sub s c_one) (fun _ => c_sub c_one c_zero) zeta_reg zeta_reg'
                   (hol_halfplane_sub 0 (fun s => s) (fun _ => c_one) (fun _ => c_one) (fun _ => c_zero)
                      (hol_halfplane_id 0) (hol_halfplane_const 0 c_one))
                   zeta_reg_hol_re_pos)
                a b c d Ha Hab Hcd) as [K [HK [H1 H2]]].
  assert (Hext1 : forall z, c_add c_one (c_mul (c_sub z c_one) (zeta_reg z)) = Z_star z) by reflexivity.
  assert (Hext2 : forall z, c_add c_zero (c_add (c_mul (c_sub c_one c_zero) (zeta_reg z)) (c_mul (c_sub z c_one) (zeta_reg' z))) = Z_star' z).
  { intro z. unfold Z_star'. destruct (zeta_reg z), (c_mul (c_sub z c_one) (zeta_reg' z));
      unfold c_add, c_sub, c_mul, c_zero, c_one; cbn [fst snd]; f_equal; ring. }
  exists K; split; [exact HK | split].
  - intros z Hz; rewrite <- Hext1, <- Hext2; exact (H1 z Hz).
  - intros z h Hz Hzh; rewrite <- !Hext1, <- !Hext2; exact (H2 z h Hz Hzh).
Qed.

Lemma zeta_reg_term_antideriv : forall s n,
  c_mul (c_sub s c_one) (zeta_reg_term n s) =
  c_sub (c_mul (c_sub s c_one) (nat_cpow_neg (S n) s))
        (c_sub (cpow_neg_R (INR (S n)) (c_sub s c_one))
               (cpow_neg_R (INR (S (S n))) (c_sub s c_one))).
Proof.
  intros s n.
  assert (Hn : 0 < INR (S n)) by (apply lt_0_INR; lia).
  assert (Hpr1 : Riemann_integrable (fun u => fst (cpow_neg_R (INR (S n) + u) s)) 0 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu))]).
  assert (Hpr2 : Riemann_integrable (fun u => snd (cpow_neg_R (INR (S n) + u) s)) 0 1)
    by (apply continuity_implies_RiemannInt; [lra | intros u Hu; exact (proj1 (proj2 (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu)))]).
  pose (Hconst_pr1 := RiemannInt_P14 0 1 (fst (nat_cpow_neg (S n) s))).
  pose (Hconst_pr2 := RiemannInt_P14 0 1 (snd (nat_cpow_neg (S n) s))).
  assert (Hsub_eq : zeta_reg_term n s = c_sub (nat_cpow_neg (S n) s) (RiemannInt Hpr1, RiemannInt Hpr2)).
  { unfold zeta_reg_term, c_sub; cbn [fst snd]; f_equal.
    - rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 Hconst_pr1 Hpr1 (zeta_reg_ig_re_int n s) ltac:(lra))
        by (intros u _; unfold fct_cte, zeta_reg_ig_re, c_sub; cbn [fst snd]; ring).
      rewrite RiemannInt_P15; ring.
    - rewrite (RiemannInt_c_lin3 _ _ _ 1 (-1) 0 1 Hconst_pr2 Hpr2 (zeta_reg_ig_im_int n s) ltac:(lra))
        by (intros u _; unfold fct_cte, zeta_reg_ig_im, c_sub; cbn [fst snd]; ring).
      rewrite RiemannInt_P15; ring. }
  assert (Hmul_pr1 : Riemann_integrable (fun u => fst (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + u) s))) 0 1).
  { destruct (c_sub c_one s) as [cr ci].
    assert (Hp1 : Riemann_integrable (fun u => 0 + cr * fst (cpow_neg_R (INR (S n) + u) s)) 0 1)
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hpr1]).
    eapply RiemannInt_ext_integrable;
      [apply RiemannInt_P10 with (l := - ci); [exact Hp1 | exact Hpr2] |].
    intros u _; unfold c_mul; cbn [fst snd]; ring. }
  assert (Hmul_pr2 : Riemann_integrable (fun u => snd (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + u) s))) 0 1).
  { destruct (c_sub c_one s) as [cr ci].
    assert (Hp1 : Riemann_integrable (fun u => 0 + cr * snd (cpow_neg_R (INR (S n) + u) s)) 0 1)
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hpr2]).
    eapply RiemannInt_ext_integrable;
      [apply RiemannInt_P10 with (l := ci); [exact Hp1 | exact Hpr1] |].
    intros u _; unfold c_mul; cbn [fst snd]; ring. }
  assert (Hftc :
    c_mul (c_sub c_one s) (RiemannInt Hpr1, RiemannInt Hpr2) =
    c_sub (cpow_neg_R (INR (S (S n))) (c_sub s c_one)) (cpow_neg_R (INR (S n)) (c_sub s c_one))).
  { assert (Hr1 : RiemannInt Hmul_pr1 = fst (c_sub c_one s) * RiemannInt Hpr1 - snd (c_sub c_one s) * RiemannInt Hpr2).
    { rewrite (RiemannInt_c_lin3 _ _ _ (fst (c_sub c_one s)) (- snd (c_sub c_one s)) 0 1 Hpr1 Hpr2 Hmul_pr1 ltac:(lra))
        by (intros u _; unfold c_mul; cbn [fst snd]; ring); ring. }
    assert (Hr2 : RiemannInt Hmul_pr2 = snd (c_sub c_one s) * RiemannInt Hpr1 + fst (c_sub c_one s) * RiemannInt Hpr2).
    { rewrite (RiemannInt_c_lin3 _ _ _ (snd (c_sub c_one s)) (fst (c_sub c_one s)) 0 1 Hpr1 Hpr2 Hmul_pr2 ltac:(lra))
        by (intros u _; unfold c_mul; cbn [fst snd]; ring); ring. }
    assert (Hmul_id : c_mul (c_sub c_one s) (RiemannInt Hpr1, RiemannInt Hpr2) = (RiemannInt Hmul_pr1, RiemannInt Hmul_pr2))
      by (rewrite Hr1, Hr2; unfold c_mul; cbn [fst snd]; f_equal; ring).
    rewrite Hmul_id.
    assert (Hcont1 : forall u, 0 <= u <= 1 -> continuity_pt (fun v => fst (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + v) s))) u).
    { intros u Hu. destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [Hc1 [Hc2 _]].
      destruct (c_sub c_one s) as [cr ci].
      apply (continuity_pt_ext_eq (fun v => cr * fst (cpow_neg_R (INR (S n) + v) s) - ci * snd (cpow_neg_R (INR (S n) + v) s)));
        [intro v; unfold c_mul; cbn [fst snd]; ring | apply continuity_pt_minus; apply continuity_pt_scal; assumption]. }
    assert (Hcont2 : forall u, 0 <= u <= 1 -> continuity_pt (fun v => snd (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + v) s))) u).
    { intros u Hu. destruct (cpow_neg_R_shift_cont (INR (S n)) s Hn u Hu) as [Hc1 [Hc2 _]].
      destruct (c_sub c_one s) as [cr ci].
      apply (continuity_pt_ext_eq (fun v => cr * snd (cpow_neg_R (INR (S n) + v) s) + ci * fst (cpow_neg_R (INR (S n) + v) s)));
        [intro v; unfold c_mul; cbn [fst snd]; ring | apply continuity_pt_plus; apply continuity_pt_scal; assumption]. }
    assert (Hanti : forall u, 0 <= u <= 1 ->
      derivable_pt_lim (fun v => fst (cpow_neg_R (INR (S n) + v) (c_sub s c_one))) u
                       (fst (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + u) s))) /\
      derivable_pt_lim (fun v => snd (cpow_neg_R (INR (S n) + v) (c_sub s c_one))) u
                       (snd (c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + u) s)))).
    { intros u Hu.
      destruct (cpow_neg_R_x_deriv (fst (c_sub s c_one)) (snd (c_sub s c_one)) (INR (S n) + u) ltac:(lra)) as [Hd1 Hd2].
      assert (Hrel :
        c_scale (/ (INR (S n) + u))
                (c_mul (c_sub c_zero (fst (c_sub s c_one), snd (c_sub s c_one)))
                       (c_exp_cyl (- fst (c_sub s c_one) * ln (INR (S n) + u))
                                  (- snd (c_sub s c_one) * ln (INR (S n) + u)))) =
        c_mul (c_sub c_one s) (cpow_neg_R (INR (S n) + u) s)).
      { assert (Hinv : / (INR (S n) + u) = exp (- ln (INR (S n) + u)))
          by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
        unfold cpow_neg_R.
        replace (c_exp_cyl (- fst (c_sub s c_one) * ln (INR (S n) + u))
                           (- snd (c_sub s c_one) * ln (INR (S n) + u)))
          with (c_mul (c_exp_cyl (ln (INR (S n) + u)) 0)
                      (c_exp_cyl (- fst s * ln (INR (S n) + u)) (- snd s * ln (INR (S n) + u)))).
        2:{ rewrite <- c_exp_cyl_add. f_equal; [unfold cline_add, c_sub, c_one; cbn [fst]; ring | unfold c_sub, c_one; cbn [snd]; ring]. }
        assert (Hcexp : c_exp_cyl (ln (INR (S n) + u)) 0 = (INR (S n) + u, 0))
          by (rewrite c_exp_cyl_eval, exp_ln, cos_0, sin_0 by lra; f_equal; ring).
        rewrite Hcexp.
        destruct (c_exp_cyl (- fst s * ln (INR (S n) + u)) (- snd s * ln (INR (S n) + u))), s;
          unfold c_scale, c_mul, c_sub, c_zero, c_one; cbn [fst snd]; f_equal; field; lra. }
      split.
      - rewrite <- (f_equal fst Hrel).
        apply (derivable_pt_lim_shift (INR (S n)) (fun x => fst (cpow_neg_R x (c_sub s c_one))) u).
        unfold cpow_neg_R; exact Hd1.
      - rewrite <- (f_equal snd Hrel).
        apply (derivable_pt_lim_shift (INR (S n)) (fun x => snd (cpow_neg_R x (c_sub s c_one))) u).
        unfold cpow_neg_R; exact Hd2. }
    pose proof (RiemannInt_ftc _ (fun v => fst (cpow_neg_R (INR (S n) + v) (c_sub s c_one)))
                  0 1 Hmul_pr1 ltac:(lra) Hcont1 (fun u Hu => proj1 (Hanti u Hu))) as HF1.
    pose proof (RiemannInt_ftc _ (fun v => snd (cpow_neg_R (INR (S n) + v) (c_sub s c_one)))
                  0 1 Hmul_pr2 ltac:(lra) Hcont2 (fun u Hu => proj2 (Hanti u Hu))) as HF2.
    rewrite HF1, HF2, !Rplus_0_r, <- !S_INR.
    unfold c_sub; cbn [fst snd]; reflexivity. }
  rewrite Hsub_eq.
  replace (c_mul (c_sub s c_one) (c_sub (nat_cpow_neg (S n) s) (RiemannInt Hpr1, RiemannInt Hpr2)))
    with (c_add (c_mul (c_sub s c_one) (nat_cpow_neg (S n) s))
                (c_mul (c_sub c_one s) (RiemannInt Hpr1, RiemannInt Hpr2)))
    by (destruct (nat_cpow_neg (S n) s), (RiemannInt Hpr1, RiemannInt Hpr2), s;
        unfold c_add, c_sub, c_mul, c_one; cbn [fst snd]; f_equal; ring).
  rewrite Hftc.
  destruct (c_mul (c_sub s c_one) (nat_cpow_neg (S n) s)),
           (cpow_neg_R (INR (S n)) (c_sub s c_one)),
           (cpow_neg_R (INR (S (S n))) (c_sub s c_one));
    unfold c_add, c_sub; cbn [fst snd]; f_equal; ring.
Qed.

Theorem zeta_reg_eq_re_gt_1 : forall s Zval,
  1 < fst s ->
  c_lim (zeta_partial s) Zval ->
  c_add (c_mul (c_sub s c_one) (zeta_reg s)) c_one = c_mul (c_sub s c_one) Zval.
Proof.
  intros s Zval Hsg HZ.
  assert (Hpos : 0 < fst s) by lra.
  pose proof (zeta_reg_term_antideriv s) as Hterm_id.
  assert (Hsum_id : forall N,
    c_add (c_mul (c_sub s c_one) (c_sum (fun n => zeta_reg_term n s) N)) c_one =
    c_add (c_mul (c_sub s c_one) (zeta_partial s N)) (cpow_neg_R (INR (S N)) (c_sub s c_one))).
  { intro N.
    assert (Hmul_l : forall w (f : nat -> C) K, c_mul w (c_sum f K) = c_sum (fun n => c_mul w (f n)) K).
    { clear; intros w f K; induction K as [| k IH]; cbn [c_sum].
      - destruct w; unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
      - rewrite <- IH; destruct w, (c_sum f k), (f k); unfold c_add, c_mul; cbn [fst snd]; f_equal; ring. }
    rewrite Hmul_l.
    replace (c_sum (fun n => c_mul (c_sub s c_one) (zeta_reg_term n s)) N)
      with (c_sub (c_sum (fun n => c_mul (c_sub s c_one) (nat_cpow_neg (S n) s)) N)
                  (c_sum (fun n => c_sub (cpow_neg_R (INR (S n)) (c_sub s c_one))
                                          (cpow_neg_R (INR (S (S n))) (c_sub s c_one))) N)).
    - rewrite <- Hmul_l.
      assert (Htel :
        c_sum (fun n => c_sub (cpow_neg_R (INR (S n)) (c_sub s c_one))
                              (cpow_neg_R (INR (S (S n))) (c_sub s c_one))) N =
        c_sub c_one (cpow_neg_R (INR (S N)) (c_sub s c_one))).
      { assert (H1 : cpow_neg_R (INR 1) (c_sub s c_one) = c_one)
          by (unfold cpow_neg_R; replace (INR 1) with 1 by reflexivity; rewrite ln_1, !Rmult_0_r; exact c_exp_cyl_0_0).
        induction N as [| k IH]; cbn [c_sum].
        - rewrite H1; unfold c_sub, c_zero, c_one; cbn [fst snd]; f_equal; ring.
        - rewrite IH; destruct (cpow_neg_R (INR (S k)) (c_sub s c_one)),
                               (cpow_neg_R (INR (S (S k))) (c_sub s c_one));
            unfold c_add, c_sub, c_one; cbn [fst snd]; f_equal; ring. }
      rewrite Htel.
      assert (Hz_eq : zeta_partial s N = c_sum (fun n => nat_cpow_neg (S n) s) N).
      { unfold zeta_partial, c_sum_from1. reflexivity. }
      rewrite <- Hz_eq.
      destruct (c_mul (c_sub s c_one) (zeta_partial s N)), (cpow_neg_R (INR (S N)) (c_sub s c_one));
        unfold c_add, c_sub, c_one; cbn [fst snd]; f_equal; ring.
    - symmetry. induction N as [| k IH]; cbn [c_sum].
      + unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring.
      + rewrite IH, Hterm_id.
        destruct (c_sum (fun n => c_mul (c_sub s c_one) (nat_cpow_neg (S n) s)) k),
                 (c_sum (fun n => c_sub (cpow_neg_R (INR (S n)) (c_sub s c_one)) (cpow_neg_R (INR (S (S n))) (c_sub s c_one))) k),
                 (c_mul (c_sub s c_one) (nat_cpow_neg (S k) s)),
                 (c_sub (cpow_neg_R (INR (S k)) (c_sub s c_one)) (cpow_neg_R (INR (S (S k))) (c_sub s c_one)));
          unfold c_add, c_sub; cbn [fst snd]; f_equal; ring. }
  assert (Hlim_lhs : c_lim (fun N => c_add (c_mul (c_sub s c_one) (c_sum (fun n => zeta_reg_term n s) N)) c_one)
                           (c_add (c_mul (c_sub s c_one) (zeta_reg s)) c_one)).
  { apply c_lim_add; [apply c_lim_mul_l | split; intros e He; exists O; intros _ _; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact He].
    unfold zeta_reg. destruct (Rlt_le_dec 0 (fst s)) as [Hp |]; [| exfalso; lra].
    destruct (R_complete _ (zeta_reg_re_cauchy s Hp)) as [Zr HZr],
             (R_complete _ (zeta_reg_im_cauchy s Hp)) as [Zi HZi]; cbn [proj1_sig fst snd].
    split; intros e He; [destruct (HZr e He) as [N HN] | destruct (HZi e He) as [N HN]];
      exists N; intros n Hn; [rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))]; exact (HN n Hn). }
  assert (Hlim_rhs : c_lim (fun N => c_add (c_mul (c_sub s c_one) (zeta_partial s N)) (cpow_neg_R (INR (S N)) (c_sub s c_one)))
                           (c_mul (c_sub s c_one) Zval)).
  { replace (c_mul (c_sub s c_one) Zval) with (c_add (c_mul (c_sub s c_one) Zval) c_zero)
      by (destruct (c_mul (c_sub s c_one) Zval); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring).
    apply c_lim_add; [apply c_lim_mul_l; exact HZ |].
    assert (Hpow0 : Un_cv (fun N => exp (- (fst s - 1) * ln (INR (S N)))) 0)
      by (apply exp_neg_sg_cv_0; lra).
    assert (Habs0 : forall N, c_abs (cpow_neg_R (INR (S N)) (c_sub s c_one)) = exp (- (fst s - 1) * ln (INR (S N)))).
    { intro N; unfold cpow_neg_R; rewrite c_exp_cyl_abs; unfold c_sub, c_one; cbn [fst]; reflexivity. }
    split; intros eps Heps; destruct (Hpow0 eps Heps) as [N HN]; exists N; intros n Hn;
      pose proof (HN n Hn) as Hdist; unfold R_dist in *;
      rewrite Rminus_0_r, Rabs_pos_eq in Hdist by (left; apply exp_pos);
      unfold c_zero; cbn [fst snd]; rewrite Rminus_0_r; rewrite <- Habs0 in Hdist.
    - eapply Rle_lt_trans; [apply (proj1 (c_abs_components _)) | exact Hdist].
    - eapply Rle_lt_trans; [apply (proj1 (proj2 (c_abs_components _))) | exact Hdist]. }
  assert (Hlim_rhs' : c_lim (fun N => c_add (c_mul (c_sub s c_one) (c_sum (fun n => zeta_reg_term n s) N)) c_one)
                            (c_mul (c_sub s c_one) Zval)).
  { destruct Hlim_rhs as [Hr Hi]; split; intros e He;
      [destruct (Hr e He) as [N HN] | destruct (Hi e He) as [N HN]];
      exists N; intros n Hn; rewrite Hsum_id; exact (HN n Hn). }
  destruct Hlim_lhs as [Hlr Hli], Hlim_rhs' as [Hrr Hri].
  apply injective_projections;
    [exact (UL_sequence _ _ _ Hlr Hrr) | exact (UL_sequence _ _ _ Hli Hri)].
Qed.

Theorem Z_star_eq_re_gt_1 : forall s Zval,
  1 < fst s ->
  c_lim (zeta_partial s) Zval ->
  Z_star s = c_mul (c_sub s c_one) Zval.
Proof.
  intros s Zval Hsg HZ.
  unfold Z_star.
  replace (c_add c_one (c_mul (c_sub s c_one) (zeta_reg s)))
    with (c_add (c_mul (c_sub s c_one) (zeta_reg s)) c_one)
    by (destruct (c_mul (c_sub s c_one) (zeta_reg s)); unfold c_add, c_one; cbn [fst snd]; f_equal; ring).
  exact (zeta_reg_eq_re_gt_1 s Zval Hsg HZ).
Qed.

Lemma derivable_pt_lim_unique_p3a2 : forall f x l1 l2,
  derivable_pt_lim f x l1 -> derivable_pt_lim f x l2 -> l1 = l2.
Proof.
  intros f x l1 l2 H1 H2; exact (uniqueness_limite f x l1 l2 H1 H2).
Qed.

Lemma hol_box_nat_cpow_neg_gt_1 : forall n a b c d,
  1 < a -> a <= b -> c <= d ->
  let M_n := (4 * ln (INR (S n)) * ln (INR (S n)) + 2 * ln (INR (S n)) + 1) *
             exp (- a * ln (INR (S n))) in
  (forall z, in_box a b c d z ->
     c_abs (nat_cpow_neg (S n) z) <= M_n /\
     c_abs (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) z)) <= M_n) /\
  (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
     c_abs (c_sub (c_sub (nat_cpow_neg (S n) (c_add z h)) (nat_cpow_neg (S n) z))
                  (c_mul (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) z)) h)) <= M_n * (c_abs h * c_abs h) /\
     c_abs (c_sub (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) (c_add z h)))
                  (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) z))) <= M_n * c_abs h).
Proof.
  intros n a b c d Ha Hab Hcd M_n.
  assert (Hn1 : 1 <= INR (S n)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hln0 : 0 <= ln (INR (S n)))
    by (rewrite <- ln_1; destruct Hn1 as [Hlt | <-]; [left; apply ln_increasing; lra | right; reflexivity]).
  assert (Habs_pt : forall z, in_box a b c d z -> c_abs (nat_cpow_neg (S n) z) <= exp (- a * ln (INR (S n)))).
  { intros [x y] [[Hx1 _] _]; cbn [fst] in Hx1. rewrite nat_cpow_neg_abs; cbn [fst].
    assert (Hexp : - x * ln (INR (S n)) <= - a * ln (INR (S n))) by nra.
    destruct Hexp as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; lra]. }
  assert (Hexp_neg : forall u z, in_box a b c d z -> in_box a b c d (c_add z u) ->
    exp (- fst z * ln (INR (S n))) * exp (Rmax 0 (- fst u * ln (INR (S n)))) <= exp (- a * ln (INR (S n)))).
  { intros u z [[Hx1 _] _] [[Hxh _] _]. rewrite <- exp_plus.
    assert (H1 : - fst z * ln (INR (S n)) + Rmax 0 (- fst u * ln (INR (S n))) <= - a * ln (INR (S n))).
    { unfold Rmax; destruct (Rle_dec 0 (- fst u * ln (INR (S n)))).
      - replace (- fst z * ln (INR (S n)) + - fst u * ln (INR (S n)))
          with (- fst (c_add z u) * ln (INR (S n))) by (unfold c_add; cbn [fst]; ring).
        cbn [fst] in Hxh; nra.
      - nra. }
    destruct H1 as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; lra]. }
  split.
  - intros z Hz; split.
    + eapply Rle_trans; [apply (Habs_pt z Hz) |].
      pose proof (exp_pos (- a * ln (INR (S n)))). unfold M_n; nra.
    + rewrite c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0.
      eapply Rle_trans; [apply Rmult_le_compat_l; [exact Hln0 | apply (Habs_pt z Hz)] |].
      pose proof (exp_pos (- a * ln (INR (S n)))). unfold M_n; nra.
  - intros z h Hz Hzh.
    assert (Hmul_h : nat_cpow_neg (S n) (c_add z h) =
      c_mul (nat_cpow_neg (S n) z) (c_exp_cyl (- fst h * ln (INR (S n))) (- snd h * ln (INR (S n)))))
      by (unfold nat_cpow_neg; apply c_exp_cyl_neg_add).
    set (E := c_exp_cyl (- fst h * ln (INR (S n))) (- snd h * ln (INR (S n)))).
    assert (Hc_hln : (- fst h * ln (INR (S n)), - snd h * ln (INR (S n))) = c_scale (- ln (INR (S n))) h)
      by (destruct h; unfold c_scale; cbn [fst snd]; f_equal; ring).
    assert (Habs_hln : c_abs (- fst h * ln (INR (S n)), - snd h * ln (INR (S n))) = ln (INR (S n)) * c_abs h)
      by (rewrite Hc_hln, c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0; reflexivity).
    split.
    + replace (c_sub (c_sub (nat_cpow_neg (S n) (c_add z h)) (nat_cpow_neg (S n) z))
                     (c_mul (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) z)) h))
        with (c_mul (nat_cpow_neg (S n) z)
                    (c_sub (c_sub E c_one) (- fst h * ln (INR (S n)), - snd h * ln (INR (S n))))).
      * rewrite c_abs_mul, nat_cpow_neg_abs.
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [left; apply exp_pos | apply c_exp_cyl_quad_bound] |].
        rewrite Habs_hln.
        replace (exp (- fst z * ln (INR (S n))) * (4 * exp (Rmax 0 (- fst h * ln (INR (S n)))) * ((ln (INR (S n)) * c_abs h) * (ln (INR (S n)) * c_abs h))))
          with (4 * ln (INR (S n)) * ln (INR (S n)) * (exp (- fst z * ln (INR (S n))) * exp (Rmax 0 (- fst h * ln (INR (S n))))) * (c_abs h * c_abs h)) by ring.
        pose proof (Hexp_neg h z Hz Hzh) as He1; pose proof (c_abs_nonneg' h) as Hh0.
        pose proof (exp_pos (- fst z * ln (INR (S n)))); pose proof (exp_pos (Rmax 0 (- fst h * ln (INR (S n))))); pose proof (exp_pos (- a * ln (INR (S n)))).
        unfold M_n; apply Rmult_le_compat_r; [nra |].
        apply Rle_trans with ((4 * ln (INR (S n)) * ln (INR (S n)) + 2 * ln (INR (S n)) + 1) *
                              (exp (- fst z * ln (INR (S n))) * exp (Rmax 0 (- fst h * ln (INR (S n))))));
          [apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; apply exp_pos | lra]
          | apply Rmult_le_compat_l; [pose proof (Rle_0_sqr (ln (INR (S n)))); unfold Rsqr in *; lra | exact He1]].
      * rewrite Hmul_h; change (c_exp_cyl (- fst h * ln (INR (S n))) (- snd h * ln (INR (S n)))) with E.
        destruct (nat_cpow_neg (S n) z), E, h; unfold c_mul, c_sub, c_scale, c_one; cbn [fst snd]; f_equal; ring.
    + replace (c_sub (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) (c_add z h)))
                     (c_scale (- ln (INR (S n))) (nat_cpow_neg (S n) z)))
        with (c_scale (- ln (INR (S n))) (c_mul (nat_cpow_neg (S n) z) (c_sub E c_one))).
      * rewrite c_abs_scale, c_abs_mul, nat_cpow_neg_abs, Rabs_Ropp, Rabs_pos_eq by exact Hln0.
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [exact Hln0 | apply Rmult_le_compat_l; [left; apply exp_pos | apply c_exp_cyl_lip_bound]] |].
        rewrite Habs_hln.
        replace (ln (INR (S n)) * (exp (- fst z * ln (INR (S n))) * (2 * exp (Rmax 0 (- fst h * ln (INR (S n)))) * (ln (INR (S n)) * c_abs h))))
          with (2 * ln (INR (S n)) * ln (INR (S n)) * (exp (- fst z * ln (INR (S n))) * exp (Rmax 0 (- fst h * ln (INR (S n))))) * c_abs h) by ring.
        pose proof (Hexp_neg h z Hz Hzh) as He1; pose proof (c_abs_nonneg' h) as Hh0.
        pose proof (exp_pos (- fst z * ln (INR (S n)))); pose proof (exp_pos (Rmax 0 (- fst h * ln (INR (S n))))); pose proof (exp_pos (- a * ln (INR (S n)))).
        unfold M_n; apply Rmult_le_compat_r; [exact Hh0 |].
        apply Rle_trans with ((4 * ln (INR (S n)) * ln (INR (S n)) + 2 * ln (INR (S n)) + 1) *
                              (exp (- fst z * ln (INR (S n))) * exp (Rmax 0 (- fst h * ln (INR (S n))))));
          [apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; apply exp_pos | nra]
          | apply Rmult_le_compat_l; [pose proof (Rle_0_sqr (ln (INR (S n)))); unfold Rsqr in *; lra | exact He1]].
      * rewrite Hmul_h; change (c_exp_cyl (- fst h * ln (INR (S n))) (- snd h * ln (INR (S n)))) with E.
        destruct (nat_cpow_neg (S n) z), E; unfold c_mul, c_sub, c_scale, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem Z_star_deriv_eq_re_gt_1 : forall s Zval Dval,
  1 < fst s ->
  c_lim (zeta_partial s) Zval ->
  c_lim (neg_zeta_deriv_partial s) Dval ->
  Z_star' s = c_sub Zval (c_mul (c_sub s c_one) Dval).
Proof.
  intros [sg t] Zval Dval Hsg HZ HD; cbn [fst] in Hsg.
  assert (Hz_cauchy : forall z, 1 < fst z ->
    Cauchy_crit (fun N => fst (zeta_partial z N)) /\
    Cauchy_crit (fun N => snd (zeta_partial z N)) /\
    Cauchy_crit (fun N => fst (neg_zeta_deriv_partial z N)) /\
    Cauchy_crit (fun N => snd (neg_zeta_deriv_partial z N))).
  { intros z Hz.
    destruct (zeta_converges_re_gt_1 z Hz) as [Z0 [HZre HZim]].
    destruct (neg_zeta_deriv_converges_re_gt_1 z Hz) as [D0 [HDre HDim]].
    repeat split; eapply un_cv_implies_cauchy; eassumption. }
  set (zeta_gt1 := fun z =>
    match Rlt_le_dec 1 (fst z) with
    | left H => (proj1_sig (R_complete _ (proj1 (Hz_cauchy z H))),
                 proj1_sig (R_complete _ (proj1 (proj2 (Hz_cauchy z H)))))
    | right _ => c_zero
    end).
  set (nzd_gt1 := fun z =>
    match Rlt_le_dec 1 (fst z) with
    | left H => (proj1_sig (R_complete _ (proj1 (proj2 (proj2 (Hz_cauchy z H))))),
                 proj1_sig (R_complete _ (proj2 (proj2 (proj2 (Hz_cauchy z H))))))
    | right _ => c_zero
    end).
  assert (Hz_spec : forall z, 1 < fst z -> c_lim (zeta_partial z) (zeta_gt1 z) /\
                                          c_lim (neg_zeta_deriv_partial z) (nzd_gt1 z)).
  { intros z Hz. unfold zeta_gt1, nzd_gt1.
    destruct (Rlt_le_dec 1 (fst z)) as [Hp |]; [| exfalso; lra].
    destruct (R_complete _ (proj1 (Hz_cauchy z Hp))) as [zr Hzr],
             (R_complete _ (proj1 (proj2 (Hz_cauchy z Hp)))) as [zi Hzi],
             (R_complete _ (proj1 (proj2 (proj2 (Hz_cauchy z Hp))))) as [dr Hdr],
             (R_complete _ (proj2 (proj2 (proj2 (Hz_cauchy z Hp))))) as [di Hdi];
      cbn [proj1_sig fst snd].
    split; split; assumption. }
  assert (Hz_hol : is_hol_halfplane 1 zeta_gt1 (fun z => c_sub c_zero (nzd_gt1 z))).
  { intros a b c d Ha Hab Hcd.
    destruct (ln_pow2_pseries_converges (a - 1) ltac:(lra)) as [S_lim [HS_lim _]].
    set (w := fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) * exp (- ((a - 1) + 1) * ln (INR (S k)))).
    set (M := fun k => 5 * w k).
    set (fn := fun k z => nat_cpow_neg (S k) z).
    set (fn' := fun k z => c_scale (- ln (INR (S k))) (nat_cpow_neg (S k) z)).
    apply (hol_box_series_limit fn fn' zeta_gt1 (fun z => c_sub c_zero (nzd_gt1 z)) M (5 * S_lim) a b c d).
    - intro k; unfold M, w. apply Rmult_le_pos; [lra | apply Rmult_le_pos; [pose proof (Rle_0_sqr (ln (INR (S (S k))))); unfold Rsqr in *; lra | left; apply exp_pos]].
    - assert (Hsc : forall N, Rsum_nat M N = 5 * Rsum_nat w N)
        by (clear; induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; unfold M; ring]).
      intros eps Heps; destruct (HS_lim (eps / 5) ltac:(lra)) as [N HN]; exists N; intros n Hn; specialize (HN n Hn).
      unfold R_dist in *; rewrite Hsc; replace (5 * Rsum_nat w n - 5 * S_lim) with (5 * (Rsum_nat w n - S_lim)) by ring.
      rewrite Rabs_mult, Rabs_pos_eq by lra.
      assert (H5 : Rabs (Rsum_nat w n - S_lim) < eps / 5) by exact HN; lra.
    - intros k z Hz.
      destruct (hol_box_nat_cpow_neg_gt_1 k a b c d Ha Hab Hcd) as [Hbd _].
      destruct (Hbd z Hz) as [B1 B2].
      assert (HleM : (4 * ln (INR (S k)) * ln (INR (S k)) + 2 * ln (INR (S k)) + 1) * exp (- a * ln (INR (S k))) <= M k).
      { unfold M, w. replace (- ((a - 1) + 1) * ln (INR (S k))) with (- a * ln (INR (S k))) by ring.
        rewrite <- Rmult_assoc; apply Rmult_le_compat_r; [left; apply exp_pos |].
        assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hln0 : 0 <= ln (INR (S k))) by (rewrite <- ln_1; destruct Hk1 as [Hlt | <-]; [left; apply ln_increasing; lra | lra]).
        assert (Hln_inc : ln (INR (S k)) <= ln (INR (S (S k)))) by (left; apply ln_increasing; [lra | apply lt_INR; lia]).
        assert (Hsq : ln (INR (S k)) * ln (INR (S k)) <= ln (INR (S (S k))) * ln (INR (S (S k)))) by nra.
        assert (H21 : 2 * ln (INR (S k)) <= ln (INR (S k)) * ln (INR (S k)) + 1) by (pose proof (Rle_0_sqr (ln (INR (S k)) - 1)); unfold Rsqr in *; nra).
        nra. }
      unfold fn, fn'; split; eapply Rle_trans; eassumption.
    - intros k z h Hz Hzh.
      destruct (hol_box_nat_cpow_neg_gt_1 k a b c d Ha Hab Hcd) as [_ Hder].
      destruct (Hder z h Hz Hzh) as [D1 D2].
      assert (HleM : (4 * ln (INR (S k)) * ln (INR (S k)) + 2 * ln (INR (S k)) + 1) * exp (- a * ln (INR (S k))) <= M k).
      { unfold M, w. replace (- ((a - 1) + 1) * ln (INR (S k))) with (- a * ln (INR (S k))) by ring.
        rewrite <- Rmult_assoc; apply Rmult_le_compat_r; [left; apply exp_pos |].
        assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hln0 : 0 <= ln (INR (S k))) by (rewrite <- ln_1; destruct Hk1 as [Hlt | <-]; [left; apply ln_increasing; lra | lra]).
        assert (Hln_inc : ln (INR (S k)) <= ln (INR (S (S k)))) by (left; apply ln_increasing; [lra | apply lt_INR; lia]).
        assert (Hsq : ln (INR (S k)) * ln (INR (S k)) <= ln (INR (S (S k))) * ln (INR (S (S k)))) by nra.
        assert (H21 : 2 * ln (INR (S k)) <= ln (INR (S k)) * ln (INR (S k)) + 1) by (pose proof (Rle_0_sqr (ln (INR (S k)) - 1)); unfold Rsqr in *; nra).
        nra. }
      pose proof (c_abs_nonneg' h).
      unfold fn, fn'; split; [eapply Rle_trans; [exact D1 | apply Rmult_le_compat_r; [nra | exact HleM]]
                             | eapply Rle_trans; [exact D2 | apply Rmult_le_compat_r; [nra | exact HleM]]].
    - intros z [[Hza _] _]. destruct (Hz_spec z ltac:(lra)) as [[Hzr Hzi] [Hdr Hdi]].
      assert (Hzp : forall N, zeta_partial z N = c_sum (fun k => fn k z) N) by reflexivity.
      assert (Hdp : forall N, c_sub c_zero (neg_zeta_deriv_partial z N) = c_sum (fun k => fn' k z) N).
      { intro N. induction N as [| k IH]; [cbn [neg_zeta_deriv_partial dirichlet_partial c_sum_from1 c_sum]; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring |].
        change (neg_zeta_deriv_partial z (S k))
          with (c_add (neg_zeta_deriv_partial z k) (c_mul (ln (INR (S k)), 0) (nat_cpow_neg (S k) z))).
        cbn [c_sum].
        replace (c_sub c_zero (c_add (neg_zeta_deriv_partial z k) (c_mul (ln (INR (S k)), 0) (nat_cpow_neg (S k) z))))
          with (c_add (c_sub c_zero (neg_zeta_deriv_partial z k)) (fn' k z))
          by (unfold fn'; destruct (neg_zeta_deriv_partial z k), (nat_cpow_neg (S k) z);
              unfold c_sub, c_add, c_mul, c_scale, c_zero; cbn [fst snd]; f_equal; ring).
        rewrite IH; reflexivity. }
      split; split; intros eps Heps.
      + destruct (Hzr eps Heps) as [N HN]; exists N; intros n Hn; exact (HN n Hn).
      + destruct (Hzi eps Heps) as [N HN]; exists N; intros n Hn; exact (HN n Hn).
      + destruct (Hdr eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- Hdp;
          specialize (HN n Hn); unfold R_dist in *; apply Rabs_def2 in HN; destruct HN;
          cbn beta; unfold c_sub, c_zero; cbn [fst snd]; apply Rabs_def1; lra.
      + destruct (Hdi eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- Hdp;
          specialize (HN n Hn); unfold R_dist in *; apply Rabs_def2 in HN; destruct HN;
          cbn beta; unfold c_sub, c_zero; cbn [fst snd]; apply Rabs_def1; lra. }
  assert (Hprod_hol : is_hol_halfplane 1
                        (fun z => c_mul (c_sub z c_one) (zeta_gt1 z))
                        (fun z => c_sub (zeta_gt1 z) (c_mul (c_sub z c_one) (nzd_gt1 z)))).
  { intros a b c d Ha Hab Hcd.
    pose proof (hol_halfplane_mul 1 (fun z => c_sub z c_one) (fun _ => c_sub c_one c_zero)
                  zeta_gt1 (fun z => c_sub c_zero (nzd_gt1 z))
                  (hol_halfplane_sub 1 (fun z => z) (fun _ => c_one) (fun _ => c_one) (fun _ => c_zero)
                     (hol_halfplane_id 1) (hol_halfplane_const 1 c_one))
                  Hz_hol a b c d Ha Hab Hcd) as [K [HK [H1 H2]]].
    assert (Hext : forall z,
      c_add (c_mul (c_sub c_one c_zero) (zeta_gt1 z)) (c_mul (c_sub z c_one) (c_sub c_zero (nzd_gt1 z))) =
      c_sub (zeta_gt1 z) (c_mul (c_sub z c_one) (nzd_gt1 z))).
    { intro z; destruct (zeta_gt1 z), (c_sub z c_one), (nzd_gt1 z);
        unfold c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring. }
    exists K; split; [exact HK | split];
      [intros z Hz; rewrite <- Hext; exact (H1 z Hz)
      | intros z h Hz Hzh; rewrite <- !Hext; exact (H2 z h Hz Hzh)]. }
  assert (Hagree : forall u, 1 < u -> c_mul (c_sub (u, t) c_one) (zeta_gt1 (u, t)) = Z_star (u, t)).
  { intros u Hu. symmetry. apply Z_star_eq_re_gt_1; [cbn [fst]; exact Hu | exact (proj1 (Hz_spec (u, t) Hu))]. }
  destruct (hol_halfplane_horiz_deriv 0 Z_star Z_star' sg (sg + 1) t
              ltac:(lra) ltac:(lra) Z_star_hol_re_pos) as [Hdz _].
  destruct (Hdz sg ltac:(lra)) as [Hd_z1 Hd_z2].
  destruct (hol_halfplane_horiz_deriv 1
              (fun z => c_mul (c_sub z c_one) (zeta_gt1 z))
              (fun z => c_sub (zeta_gt1 z) (c_mul (c_sub z c_one) (nzd_gt1 z)))
              sg (sg + 1) t
              ltac:(lra) ltac:(lra) Hprod_hol) as [Hdp _].
  destruct (Hdp sg ltac:(lra)) as [Hd_p1 Hd_p2].
  assert (Hd_p1' : derivable_pt_lim (fun u => fst (Z_star (u, t))) sg
                     (fst (c_sub (zeta_gt1 (sg, t)) (c_mul (c_sub (sg, t) c_one) (nzd_gt1 (sg, t)))))).
  { intros eps Heps.
    set (gap := (sg - 1) / 2).
    destruct (Hd_p1 eps Heps) as [del Hdel].
    assert (Hmin : 0 < Rmin gap (pos del)) by (apply Rmin_pos; [unfold gap; lra | exact (cond_pos del)]).
    exists (mkposreal (Rmin gap (pos del)) Hmin); intros h Hh0 Hh1; cbn [pos] in Hh1.
    assert (Hh_gap : Rabs h < gap) by (eapply Rlt_le_trans; [exact Hh1 | apply Rmin_l]).
    assert (Hh_del : Rabs h < del) by (eapply Rlt_le_trans; [exact Hh1 | apply Rmin_r]).
    apply Rabs_def2 in Hh_gap.
    rewrite <- (Hagree sg ltac:(lra)), <- (Hagree (sg + h) ltac:(unfold gap in Hh_gap; lra)).
    exact (Hdel h Hh0 Hh_del). }
  assert (Hd_p2' : derivable_pt_lim (fun u => snd (Z_star (u, t))) sg
                     (snd (c_sub (zeta_gt1 (sg, t)) (c_mul (c_sub (sg, t) c_one) (nzd_gt1 (sg, t)))))).
  { intros eps Heps.
    set (gap := (sg - 1) / 2).
    destruct (Hd_p2 eps Heps) as [del Hdel].
    assert (Hmin : 0 < Rmin gap (pos del)) by (apply Rmin_pos; [unfold gap; lra | exact (cond_pos del)]).
    exists (mkposreal (Rmin gap (pos del)) Hmin); intros h Hh0 Hh1; cbn [pos] in Hh1.
    assert (Hh_gap : Rabs h < gap) by (eapply Rlt_le_trans; [exact Hh1 | apply Rmin_l]).
    assert (Hh_del : Rabs h < del) by (eapply Rlt_le_trans; [exact Hh1 | apply Rmin_r]).
    apply Rabs_def2 in Hh_gap.
    rewrite <- (Hagree sg ltac:(lra)), <- (Hagree (sg + h) ltac:(unfold gap in Hh_gap; lra)).
    exact (Hdel h Hh0 Hh_del). }
  pose proof (derivable_pt_lim_unique_p3a2 _ sg _ _ Hd_z1 Hd_p1') as E1.
  pose proof (derivable_pt_lim_unique_p3a2 _ sg _ _ Hd_z2 Hd_p2') as E2.
  destruct (Hz_spec (sg, t) ltac:(cbn [fst]; exact Hsg)) as [[Hzr Hzi] [Hdr Hdi]].
  destruct HZ as [HZre HZim], HD as [HDre HDim].
  assert (EZ : zeta_gt1 (sg, t) = Zval)
    by (apply injective_projections; [exact (UL_sequence _ _ _ Hzr HZre) | exact (UL_sequence _ _ _ Hzi HZim)]).
  assert (ED : nzd_gt1 (sg, t) = Dval)
    by (apply injective_projections; [exact (UL_sequence _ _ _ Hdr HDre) | exact (UL_sequence _ _ _ Hdi HDim)]).
  rewrite <- EZ, <- ED. apply injective_projections; assumption.
Qed.

Theorem Z_star_nonzero_re_ge_3 : forall s,
  3 <= fst s -> Z_star s <> c_zero.
Proof.
  intros s Hsg.
  destruct (zeta_converges_re_gt_1 s ltac:(lra)) as [Zval HZ].
  rewrite (Z_star_eq_re_gt_1 s Zval ltac:(lra) HZ).
  intro Hmul. apply (proj1 (c_mul_zero_iff _ _)) in Hmul.
  destruct Hmul as [Hs1 | Hz].
  - unfold c_sub, c_one, c_zero in Hs1; inversion Hs1; lra.
  - apply (zeta_nonzero_re_gt_1 s Zval ltac:(lra) HZ). rewrite Hz. unfold c_is_zero, c_zero; reflexivity.
Qed.
