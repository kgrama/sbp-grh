(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85g2_GaussianIntegral.v — Laplace's 1D Gaussian Integral
    `int_{-infty}^{infty} exp(-PI * x^2) dx = 1` (P85 sum/ops series).

    Composes `N11_GaussianLine` and `P85g1_RiemannCalculus` via Laplace's 1D
    identity (no 2D integrals or polar coordinates):
      - `laplace_gaussian_identity`:
          `(int_0^a exp(-x^2) dx)^2 + int_0^1 exp(-a^2(1+u^2)) / (1+u^2) du = PI / 4`
      - `gauss_integral_1`:
          `improper_int_R (gauss_kernel 1) _ 1` (`int_{-infty}^{infty} e^(-PI*x^2) dx = 1`)

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT Ratan RiemannInt.
From SBP Require Import N11_GaussianLine P85g1_RiemannCalculus.

Open Scope R_scope.

Lemma exp_neg_sq_cont : continuity (fun x => exp (- x * x)).
Proof.
  intros x. apply (continuity_pt_comp (fun u => - u * u) exp x).
  - apply derivable_continuous_pt. exists (- 2 * x).
    intros eps Heps.
    exists (mkposreal (Rmin 1 (eps / 2)) ltac:(apply Rmin_pos; lra)).
    intros h Hh Hhd.
    replace ((- (x + h) * (x + h) - - x * x) / h - - 2 * x) with (- h) by (field; exact Hh).
    rewrite Rabs_Ropp.
    apply Rlt_le_trans with (Rmin 1 (eps / 2)); [exact Hhd |].
    apply Rle_trans with (eps / 2); [apply Rmin_r | lra].
  - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp.
Qed.

Lemma laplace_G_integrand_cont : forall a,
  continuity (fun u => exp (- a * a * (1 + u * u)) / (1 + u * u)).
Proof.
  intros a u. unfold Rdiv.
  apply continuity_pt_mult.
  - apply (continuity_pt_comp (fun y => - a * a * (1 + y * y)) exp u).
    + apply derivable_continuous_pt. exists (- 2 * a * a * u).
      intros eps Heps.
      set (d := Rmin 1 (eps / (a * a + 1))).
      assert (Hd : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; nra]).
      exists (mkposreal d Hd). intros h Hh Hhd.
      replace ((- a * a * (1 + (u + h) * (u + h)) - - a * a * (1 + u * u)) / h - - 2 * a * a * u)
        with (- (a * a) * h) by (field; exact Hh).
      rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (a * a)) by nra.
      assert (Hhd' : Rabs h < eps / (a * a + 1))
        by (apply Rlt_le_trans with d; [exact Hhd | unfold d; apply Rmin_r]).
      assert (Hkey : a * a * (eps / (a * a + 1)) <= eps).
      { unfold Rdiv. apply Rmult_le_reg_r with (a * a + 1); [nra |].
        replace (a * a * (eps * / (a * a + 1)) * (a * a + 1))
          with (a * a * eps * (/ (a * a + 1) * (a * a + 1))) by ring.
        rewrite Rinv_l by nra. nra. }
      pose proof (Rabs_pos h). nra.
    + apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp.
  - apply continuity_pt_inv; [| nra].
    apply continuity_pt_plus; [apply continuity_pt_const; unfold constant; intros; reflexivity |].
    apply continuity_pt_mult; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_id.
Qed.

Lemma laplace_I_integrand_cont : forall y,
  continuity (fun u => y * exp (- y * y * (1 + u * u))).
Proof.
  intros y u. apply continuity_pt_scal.
  apply (continuity_pt_comp (fun v => - y * y * (1 + v * v)) exp u);
    [| apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp].
  apply derivable_continuous_pt. exists (- 2 * y * y * u).
  intros eps Heps.
  set (d := Rmin 1 (eps / (y * y + 1))).
  assert (Hd : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; nra]).
  exists (mkposreal d Hd). intros h Hh Hhd.
  replace ((- y * y * (1 + (u + h) * (u + h)) - - y * y * (1 + u * u)) / h - - 2 * y * y * u)
    with (- (y * y) * h) by (field; exact Hh).
  rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (y * y)) by nra.
  assert (Hhd' : Rabs h < eps / (y * y + 1))
    by (apply Rlt_le_trans with d; [exact Hhd | unfold d; apply Rmin_r]).
  assert (Hkey : y * y * (eps / (y * y + 1)) <= eps).
  { unfold Rdiv. apply Rmult_le_reg_r with (y * y + 1); [nra |].
    replace (y * y * (eps * / (y * y + 1)) * (y * y + 1))
      with (y * y * eps * (/ (y * y + 1) * (y * y + 1))) by ring.
    rewrite Rinv_l by nra. nra. }
  pose proof (Rabs_pos h). nra.
Qed.

(** Laplace's exact 1D identity for ALL `a >= 0`:
    `(int_0^a exp(-x^2) dx)^2 + int_0^1 exp(-a^2(1+u^2)) / (1+u^2) du = PI / 4`. *)
Theorem laplace_gaussian_identity : forall a (Ha : 0 <= a)
  (prF : Riemann_integrable (fun x => exp (- x * x)) 0 a)
  (prG : Riemann_integrable (fun u => exp (- a * a * (1 + u * u)) / (1 + u * u)) 0 1),
  RiemannInt prF * RiemannInt prF + RiemannInt prG = PI / 4.
Proof.
  intros a Ha prF prG.
  set (f_exp := fun x => exp (- x * x)).
  set (prF_all := fun x (Hx : 0 <= x) =>
    continuity_implies_RiemannInt Hx (fun u _ => exp_neg_sq_cont u)).
  set (prG_all := fun x =>
    continuity_implies_RiemannInt (Rle_0_1) (fun u _ => laplace_G_integrand_cont x u)).
  set (F := fun x => match Rle_dec 0 x with
                     | left Hx => let v := RiemannInt (prF_all x Hx) in v * v
                     | right _ => 0
                     end).
  set (G := fun x => RiemannInt (prG_all x)).
  assert (HF_eq : F a = RiemannInt prF * RiemannInt prF).
  { unfold F. destruct (Rle_dec 0 a) as [H | H]; [| contradiction].
    rewrite (RiemannInt_P5 (prF_all a H) prF). reflexivity. }
  assert (HG_eq : G a = RiemannInt prG) by (unfold G; apply RiemannInt_P5).
  transitivity (F a + G a); [rewrite HF_eq, HG_eq; reflexivity |].
  assert (H0 : F 0 + G 0 = PI / 4).
  { assert (HF0 : F 0 = 0).
    { unfold F. destruct (Rle_dec 0 0) as [H | H]; [rewrite RiemannInt_P9; ring | lra]. }
    assert (HG0 : G 0 = PI / 4).
    { unfold G.
      assert (Hatan : forall u, 0 <= u <= 1 ->
        derivable_pt_lim atan u (exp (- 0 * 0 * (1 + u * u)) / (1 + u * u))).
      { intros u _.
        replace (exp (- 0 * 0 * (1 + u * u)) / (1 + u * u)) with (/ (1 + u ^ 2)).
        - apply derivable_pt_lim_atan.
        - replace (- 0 * 0 * (1 + u * u)) with 0 by ring. rewrite exp_0.
          unfold Rdiv. rewrite Rmult_1_l. f_equal; ring. }
      rewrite (RiemannInt_ftc _ atan 0 1 (prG_all 0) Rle_0_1
                 (fun u _ => laplace_G_integrand_cont 0 u) Hatan).
      rewrite atan_1, atan_0. ring. }
    lra. }
  rewrite <- H0.
  apply (deriv_zero_const (fun y => F y + G y) 0 a Ha).
  intros x [Hx1 Hx2].
  set (prI := fun y => continuity_implies_RiemannInt Rle_0_1
    (fun u _ => laplace_I_integrand_cont y u)).
  set (Ix := RiemannInt (prI x)).
  replace 0 with (2 * Ix + (- 2 * Ix)) by ring.
  apply derivable_pt_lim_plus.
  - (* F'(x) = 2 * Ix *)
    destruct Hx1 as [Hx_pos | <-].
    + set (b := x + 1).
      assert (Hb : 0 <= b) by (unfold b; lra).
      set (P := primitive Hb (FTC_P1 Hb (fun u _ => exp_neg_sq_cont u))).
      assert (HP_eq : forall y (Hy0 : 0 <= y), y <= b -> P y = RiemannInt (prF_all y Hy0)).
      { intros y Hy0 Hyb. unfold P, primitive.
        repeat destruct Rle_dec; try contradiction; try lra; apply RiemannInt_P5. }
      assert (HFP : forall y, 0 <= y <= b -> F y = P y * P y).
      { intros y [Hy0 Hyb]. unfold F. destruct (Rle_dec 0 y) as [Hy0' | Hy0']; [| lra].
        rewrite (HP_eq y Hy0' Hyb). reflexivity. }
      assert (HPd : derivable_pt_lim P x (exp (- x * x)))
        by exact (@RiemannInt_P28 (fun u => exp (- u * u)) 0 b x Hb
                    (fun u _ => exp_neg_sq_cont u) ltac:(unfold b; split; lra)).
      assert (HP2d : derivable_pt_lim (fun y => P y * P y) x (2 * exp (- x * x) * P x)).
      { replace (2 * exp (- x * x) * P x) with (exp (- x * x) * P x + P x * exp (- x * x)) by ring.
        exact (derivable_pt_lim_mult P P x _ _ HPd HPd). }
      assert (H2Ix : 2 * Ix = 2 * exp (- x * x) * P x).
      { assert (Hx0 : 0 <= x) by lra.
        rewrite (HP_eq x Hx0 ltac:(unfold b; lra)).
        assert (Hsub_pr : Riemann_integrable (fun u => x * exp (- (x * u + 0) * (x * u + 0))) 0 1).
        { apply continuity_implies_RiemannInt; [exact Rle_0_1 |].
          intros u _. apply continuity_pt_scal.
          apply (continuity_pt_comp (fun v => x * v + 0) f_exp u).
          - apply derivable_continuous_pt. exists x.
            intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
            replace ((x * (u + h) + 0 - (x * u + 0)) / h - x) with 0 by (field; exact Hh).
            rewrite Rabs_R0; exact Heps.
          - apply exp_neg_sq_cont. }
        assert (Hpr_x : Riemann_integrable f_exp (x * 0 + 0) (x * 1 + 0))
          by (apply continuity_implies_RiemannInt; [lra | intros u _; apply exp_neg_sq_cont]).
        pose proof (RiemannInt_lin_subst f_exp x 0 0 1 Hsub_pr Hpr_x Hx_pos Rle_0_1
                      (fun u _ => exp_neg_sq_cont u)) as Hls.
        assert (Hpr_eq : RiemannInt Hpr_x = RiemannInt (prF_all x Hx0)).
        { assert (Hgen : forall a0 b0, a0 = 0 -> b0 = x ->
            forall pr : Riemann_integrable f_exp a0 b0, RiemannInt pr = RiemannInt (prF_all x Hx0)).
          { intros a0 b0 -> -> pr. apply RiemannInt_P5. }
          exact (Hgen (x * 0 + 0) (x * 1 + 0) ltac:(ring) ltac:(ring) Hpr_x). }
        rewrite <- Hpr_eq, <- Hls.
        unfold Ix.
        assert (Hmul_int : RiemannInt (prI x) = exp (- x * x) * RiemannInt Hsub_pr).
        { set (c := exp (- x * x)).
          assert (Hsc : Riemann_integrable (fun u => 0 + c * (x * exp (- (x * u + 0) * (x * u + 0)))) 0 1)
            by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact Hsub_pr]).
          pose proof (RiemannInt_P13 (RiemannInt_P14 0 1 0) Hsub_pr Hsc) as Hlin.
          rewrite RiemannInt_P15 in Hlin.
          transitivity (RiemannInt Hsc); [| unfold fct_cte in Hlin; rewrite Hlin; unfold c; ring].
          apply RiemannInt_P18; [exact Rle_0_1 |].
          intros u _. unfold c.
          replace (- (x * u + 0) * (x * u + 0)) with (- x * x * u * u) by ring.
          replace (0 + exp (- x * x) * (x * exp (- x * x * u * u)))
            with (x * (exp (- x * x) * exp (- x * x * u * u))) by ring.
          rewrite <- exp_plus. f_equal. f_equal. ring. }
        rewrite Hmul_int. unfold f_exp. ring. }
      rewrite H2Ix.
      intros eps Heps. destruct (HP2d eps Heps) as [d Hd].
      set (d' := Rmin d (Rmin x 1)).
      assert (Hd' : 0 < d') by (unfold d'; apply Rmin_pos; [apply cond_pos | apply Rmin_pos; lra]).
      exists (mkposreal d' Hd'). intros h Hh Hhd.
      assert (Hxh : 0 <= x + h <= b).
      { cbn [pos] in Hhd. apply Rabs_def2 in Hhd. destruct Hhd.
        assert (Hdl : d' <= Rmin x 1) by (unfold d'; apply Rmin_r).
        assert (Hdx : Rmin x 1 <= x) by apply Rmin_l.
        assert (Hd1 : Rmin x 1 <= 1) by apply Rmin_r.
        unfold b; split; lra. }
      rewrite (HFP (x + h) Hxh), (HFP x ltac:(unfold b; split; lra)).
      apply Hd; [exact Hh | apply Rlt_le_trans with d'; [exact Hhd | unfold d'; apply Rmin_l]].
    + assert (HI0 : Ix = 0).
      { unfold Ix.
        replace (RiemannInt (prI 0)) with (RiemannInt (RiemannInt_P14 0 1 0));
          [rewrite RiemannInt_P15; ring | apply RiemannInt_P18; [exact Rle_0_1 | intros u _; unfold fct_cte; ring]]. }
      rewrite HI0. replace (2 * 0) with 0 by ring.
      intros eps Heps. exists (mkposreal (Rmin 1 eps) ltac:(apply Rmin_pos; lra)).
      intros h Hh Hhd.
      rewrite Rplus_0_l, Rminus_0_r.
      assert (HF0 : F 0 = 0) by (unfold F; destruct (Rle_dec 0 0); [rewrite RiemannInt_P9; ring | lra]).
      rewrite HF0, Rminus_0_r.
      unfold F. destruct (Rle_dec 0 h) as [Hh0 | Hh0].
      * assert (Hbd : Rabs (RiemannInt (prF_all h Hh0)) <= h).
        { assert (Hnn : 0 <= RiemannInt (prF_all h Hh0)).
          { replace 0 with (RiemannInt (RiemannInt_P14 0 h 0)) at 1 by (rewrite RiemannInt_P15; ring).
            apply RiemannInt_P19; [exact Hh0 | intros u _; unfold fct_cte; left; apply exp_pos]. }
          rewrite Rabs_pos_eq by exact Hnn.
          apply Rle_trans with (RiemannInt (RiemannInt_P14 0 h 1)).
          - apply RiemannInt_P19; [exact Hh0 | intros u _; unfold fct_cte; rewrite <- exp_0;
              destruct (Req_dec u 0) as [-> | Hu0]; [replace (- 0 * 0) with 0 by ring; lra |
              left; apply exp_increasing; nra]].
          - rewrite RiemannInt_P15. lra. }
        unfold Rdiv. rewrite !Rabs_mult, Rabs_inv by exact Hh.
        rewrite (Rabs_pos_eq h) by exact Hh0.
        assert (Hlt : Rabs (RiemannInt (prF_all h Hh0)) * Rabs (RiemannInt (prF_all h Hh0)) * / h <= h).
        { apply Rmult_le_reg_r with h; [lra |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
          assert (Hv0 : 0 <= Rabs (RiemannInt (prF_all h Hh0))) by apply Rabs_pos.
          apply Rmult_le_compat; assumption. }
        apply Rle_lt_trans with h; [exact Hlt |].
        apply Rlt_le_trans with (Rmin 1 eps);
          [cbn [pos] in Hhd; rewrite Rabs_pos_eq in Hhd by exact Hh0; exact Hhd | apply Rmin_r].
      * unfold Rdiv. rewrite Rmult_0_l, Rabs_R0. exact Heps.
  - (* G'(x) = - 2 * Ix via MVT on [0, 1] *)
    intros eps Heps.
    set (M := 8 * (x + 1) * (x + 1) + 4).
    assert (HM : 0 < M) by (unfold M; nra).
    set (d := Rmin 1 (eps / M)).
    assert (Hd : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]).
    exists (mkposreal d Hd). intros h Hh Hhd.
    unfold G, Ix.
    set (g_diff := fun u =>
      (exp (- (x + h) * (x + h) * (1 + u * u)) / (1 + u * u) -
       exp (- x * x * (1 + u * u)) / (1 + u * u)) / h +
      2 * (x * exp (- x * x * (1 + u * u)))).
    assert (H1 : Riemann_integrable
      (fun u => exp (- (x + h) * (x + h) * (1 + u * u)) / (1 + u * u) +
                (- 1) * (exp (- x * x * (1 + u * u)) / (1 + u * u))) 0 1)
      by (apply RiemannInt_P10; apply prG_all).
    assert (H2 : Riemann_integrable
      (fun u => 0 + (/ h) * (exp (- (x + h) * (x + h) * (1 + u * u)) / (1 + u * u) +
                             (- 1) * (exp (- x * x * (1 + u * u)) / (1 + u * u)))) 0 1)
      by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact H1]).
    assert (H3 : Riemann_integrable
      (fun u => (0 + (/ h) * (exp (- (x + h) * (x + h) * (1 + u * u)) / (1 + u * u) +
                              (- 1) * (exp (- x * x * (1 + u * u)) / (1 + u * u)))) +
                2 * (x * exp (- x * x * (1 + u * u)))) 0 1)
      by (apply RiemannInt_P10; [exact H2 | apply prI]).
    assert (Hgd_cont : continuity g_diff).
    { intros u. unfold g_diff. apply continuity_pt_plus.
      - unfold Rdiv. apply continuity_pt_mult; [| apply continuity_pt_const; unfold constant; intros; reflexivity].
        apply continuity_pt_minus; apply laplace_G_integrand_cont.
      - apply continuity_pt_scal. apply laplace_I_integrand_cont. }
    assert (Hgd_pr : Riemann_integrable g_diff 0 1)
      by (apply continuity_implies_RiemannInt; [exact Rle_0_1 | intros u _; apply Hgd_cont]).
    assert (Hval : (RiemannInt (prG_all (x + h)) - RiemannInt (prG_all x)) / h - - 2 * RiemannInt (prI x) =
                   RiemannInt Hgd_pr).
    { pose proof (RiemannInt_P13 (prG_all (x + h)) (prG_all x) H1) as E1.
      pose proof (RiemannInt_P13 (RiemannInt_P14 0 1 0) H1 H2) as E2.
      pose proof (RiemannInt_P13 H2 (prI x) H3) as E3.
      rewrite RiemannInt_P15 in E2.
      assert (E4 : RiemannInt H3 = RiemannInt Hgd_pr)
        by (apply RiemannInt_P18; [exact Rle_0_1 | intros u _; unfold g_diff; field; split; [nra | exact Hh]]).
      unfold fct_cte in E2. rewrite <- E4, E3, E2, E1. unfold Rdiv. ring. }
    rewrite Hval.
    assert (Hpt : forall u, 0 <= u <= 1 -> Rabs (g_diff u) <= M * Rabs h).
    { intros u [Hu1 Hu2].
      set (phi := fun y => exp (- y * y * (1 + u * u)) / (1 + u * u)).
      set (phi' := fun y => - 2 * y * exp (- y * y * (1 + u * u))).
      set (phi'' := fun y => (4 * y * y * (1 + u * u) - 2) * exp (- y * y * (1 + u * u))).
      assert (Hpoly : forall y, derivable_pt_lim (fun z => - z * z * (1 + u * u)) y (- 2 * y * (1 + u * u))).
      { intros y e0 He0.
        exists (mkposreal (Rmin 1 (e0 / (1 + u * u))) ltac:(apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; nra])).
        intros h0 Hh0 Hh0d.
        replace ((- (y + h0) * (y + h0) * (1 + u * u) - - y * y * (1 + u * u)) / h0 - - 2 * y * (1 + u * u))
          with (- (1 + u * u) * h0) by (field; exact Hh0).
        rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq (1 + u * u)) by nra.
        assert (Hlt : Rabs h0 < e0 / (1 + u * u))
          by (apply Rlt_le_trans with (Rmin 1 (e0 / (1 + u * u))); [exact Hh0d | apply Rmin_r]).
        apply Rmult_lt_compat_l with (r := 1 + u * u) in Hlt; [| nra].
        replace ((1 + u * u) * (e0 / (1 + u * u))) with e0 in Hlt by (field; nra).
        lra. }
      assert (Hphi' : forall y, derivable_pt_lim phi y (phi' y)).
      { intros y. unfold phi, phi', Rdiv.
        assert (He : derivable_pt_lim (fun z => exp (- z * z * (1 + u * u))) y
                       (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u))))
          by exact (derivable_pt_lim_comp _ exp y _ _ (Hpoly y) (derivable_pt_lim_exp _)).
        replace (- 2 * y * exp (- y * y * (1 + u * u)))
          with (/ (1 + u * u) * (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u))))
          by (field; nra).
        assert (Hsc : derivable_pt_lim (fun z => / (1 + u * u) * exp (- z * z * (1 + u * u))) y
                        (/ (1 + u * u) * (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u)))))
          by (apply derivable_pt_lim_scal; exact He).
        intros e0 He0. destruct (Hsc e0 He0) as [d0 Hd0]. exists d0. intros h0 Hh0 Hh0d.
        specialize (Hd0 h0 Hh0 Hh0d).
        replace ((exp (- (y + h0) * (y + h0) * (1 + u * u)) * / (1 + u * u) -
                  exp (- y * y * (1 + u * u)) * / (1 + u * u)) / h0 -
                 / (1 + u * u) * (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u))))
          with ((/ (1 + u * u) * exp (- (y + h0) * (y + h0) * (1 + u * u)) -
                 / (1 + u * u) * exp (- y * y * (1 + u * u))) / h0 -
                / (1 + u * u) * (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u)))) by (field; split; [nra | exact Hh0]).
        exact Hd0. }
      assert (Hphi'' : forall y, derivable_pt_lim phi' y (phi'' y)).
      { intros y. unfold phi', phi''.
        assert (Hlin : derivable_pt_lim (fun z => - 2 * z) y (- 2)).
        { intros e0 He0. exists (mkposreal 1 ltac:(lra)). intros h0 Hh0 _.
          replace ((- 2 * (y + h0) - - 2 * y) / h0 - - 2) with 0 by (field; exact Hh0).
          rewrite Rabs_R0; exact He0. }
        assert (He : derivable_pt_lim (fun z => exp (- z * z * (1 + u * u))) y
                       (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u))))
          by exact (derivable_pt_lim_comp _ exp y _ _ (Hpoly y) (derivable_pt_lim_exp _)).
        replace ((4 * y * y * (1 + u * u) - 2) * exp (- y * y * (1 + u * u)))
          with (- 2 * exp (- y * y * (1 + u * u)) +
                (- 2 * y) * (exp (- y * y * (1 + u * u)) * (- 2 * y * (1 + u * u)))) by ring.
        exact (derivable_pt_lim_mult (fun z => - 2 * z) (fun z => exp (- z * z * (1 + u * u))) y _ _ Hlin He). }
      assert (Hc1 : exists c1, (phi (x + h) - phi x) / h = phi' c1 /\ Rabs (c1 - x) <= Rabs h).
      { destruct (Rtotal_order h 0) as [Hneg | [H0' | Hpos]].
        - destruct (MVT_cor2 phi phi' (x + h) x ltac:(lra) (fun z _ => Hphi' z)) as [c1 [Hmv [Hc1a Hc1b]]].
          exists c1. split;
            [replace (phi (x + h) - phi x) with (- (phi x - phi (x + h))) by ring; rewrite Hmv; field; exact Hh
            | rewrite (Rabs_left h Hneg); apply Rabs_le; lra].
        - contradiction.
        - destruct (MVT_cor2 phi phi' x (x + h) ltac:(lra) (fun z _ => Hphi' z)) as [c1 [Hmv [Hc1a Hc1b]]].
          exists c1. split; [rewrite Hmv; field; exact Hh | rewrite (Rabs_pos_eq h) by lra; apply Rabs_le; lra]. }
      destruct Hc1 as [c1 [Heq1 Hc1d]].
      replace (g_diff u) with (phi' c1 - phi' x) by (rewrite <- Heq1; unfold g_diff, phi, phi'; ring).
      assert (Hc2 : exists c2, Rabs (phi' c1 - phi' x) = Rabs (phi'' c2) * Rabs (c1 - x) /\ Rabs (c2 - x) <= Rabs h).
      { destruct (Rtotal_order c1 x) as [Hlt | [-> | Hgt]].
        - destruct (MVT_cor2 phi' phi'' c1 x Hlt (fun z _ => Hphi'' z)) as [c2 [Hmv [Ha2 Hb2]]].
          exists c2. split;
            [rewrite Rabs_minus_sym, Hmv, Rabs_mult, (Rabs_minus_sym x c1); reflexivity
            | apply Rabs_le; unfold Rabs in *; destruct (Rcase_abs (c1 - x)), (Rcase_abs h); lra].
        - exists x. rewrite !Rminus_diag_eq, !Rabs_R0, Rmult_0_r by reflexivity.
          split; [reflexivity | apply Rabs_pos].
        - destruct (MVT_cor2 phi' phi'' x c1 Hgt (fun z _ => Hphi'' z)) as [c2 [Hmv [Ha2 Hb2]]].
          exists c2. split;
            [rewrite Hmv, Rabs_mult; reflexivity
            | apply Rabs_le; unfold Rabs in *; destruct (Rcase_abs (c1 - x)), (Rcase_abs h); lra]. }
      destruct Hc2 as [c2 [Heq2 Hc2d]].
      rewrite Heq2.
      assert (Habs_h1 : Rabs h <= 1) by (apply Rle_trans with d; [left; exact Hhd | unfold d; apply Rmin_l]).
      assert (Hc2_bd : Rabs c2 <= x + 1).
      { apply Rabs_le. unfold Rabs in Hc2d, Habs_h1; destruct (Rcase_abs (c2 - x)), (Rcase_abs h); lra. }
      assert (Hphi''_bd : Rabs (phi'' c2) <= M).
      { unfold phi'', M.
        rewrite Rabs_mult, (Rabs_pos_eq (exp _)) by (left; apply exp_pos).
        assert (Hexp1 : exp (- c2 * c2 * (1 + u * u)) <= 1).
        { rewrite <- exp_0 at 2. destruct (Req_dec c2 0) as [-> | Hc0];
            [replace (- 0 * 0 * (1 + u * u)) with 0 by ring; lra
            | left; apply exp_increasing; assert (Hc2p : 0 < c2 * c2) by nra; assert (Hu2p : 0 < 1 + u * u) by nra; nra]. }
        assert (Hc2sq : c2 * c2 <= (x + 1) * (x + 1)) by (unfold Rabs in Hc2_bd; destruct (Rcase_abs c2); nra).
        assert (Hpoly_bd : Rabs (4 * c2 * c2 * (1 + u * u) - 2) <= 8 * (x + 1) * (x + 1) + 4).
        { assert (Hu2le : 1 + u * u <= 2) by nra.
          assert (Hc2nn : 0 <= c2 * c2) by nra.
          assert (Hprod : c2 * c2 * (1 + u * u) <= 2 * ((x + 1) * (x + 1))) by nra.
          apply Rabs_le; split; nra. }
        pose proof (exp_pos (- c2 * c2 * (1 + u * u))).
        pose proof (Rabs_pos (4 * c2 * c2 * (1 + u * u) - 2)). nra. }
      pose proof (Rabs_pos (phi'' c2)). pose proof (Rabs_pos (c1 - x)). nra. }
    assert (Habs_pr : Riemann_integrable (fun u => Rabs (g_diff u)) 0 1).
    { apply continuity_implies_RiemannInt; [exact Rle_0_1 | intros u _;
        exact (continuity_pt_comp g_diff Rabs u (Hgd_cont u) (Rcontinuity_abs (g_diff u)))]. }
    apply Rle_lt_trans with (RiemannInt Habs_pr); [apply RiemannInt_P17; exact Rle_0_1 |].
    apply Rle_lt_trans with (RiemannInt (RiemannInt_P14 0 1 (M * Rabs h))).
    + apply RiemannInt_P19; [exact Rle_0_1 | intros u [Hu1 Hu2]; unfold fct_cte; apply Hpt; lra].
    + rewrite RiemannInt_P15.
      assert (Hhd' : Rabs h < eps / M) by (apply Rlt_le_trans with d; [exact Hhd | unfold d; apply Rmin_r]).
      apply Rmult_lt_compat_l with (r := M) in Hhd'; [| exact HM].
      replace (M * (eps / M)) with eps in Hhd' by (field; lra).
      lra.
Qed.

(** Corollary: `int_{-infty}^{infty} exp(-PI * x^2) dx = 1`. *)
Theorem gauss_integral_1 :
  let Hcont := fun x => derivable_continuous_pt (gauss_kernel 1) x (exist _ _ (gauss_kernel_deriv 1 x)) in
  let Hf := fun N : nat => continuity_implies_RiemannInt
              (ltac:(pose proof (pos_INR N); lra) : - INR N <= INR N) (fun x _ => Hcont x) in
  improper_int_R (gauss_kernel 1) Hf 1.
Proof.
  intros Hcont Hf.
  pose proof PI_RGT_0 as Hpi.
  assert (Hsqpi : 0 < sqrt PI) by (apply sqrt_lt_R0; lra).
  assert (Hval : forall N : nat,
    forall prF : Riemann_integrable (fun x => exp (- x * x)) 0 (sqrt PI * INR N),
    RiemannInt (Hf N) = (2 / sqrt PI) * RiemannInt prF).
  { intros N prF.
    assert (HN0 : 0 <= INR N) by apply pos_INR.
    set (pr_pos := continuity_implies_RiemannInt HN0 (fun x _ => Hcont x)).
    rewrite (RiemannInt_even (gauss_kernel 1) (INR N) (Hf N) pr_pos HN0
               (gauss_kernel_even 1) (fun x _ => Hcont x)).
    assert (Hsub : Riemann_integrable (fun u => sqrt PI * exp (- (sqrt PI * u + 0) * (sqrt PI * u + 0))) 0 (INR N)).
    { apply continuity_implies_RiemannInt; [exact HN0 |].
      intros u _. apply continuity_pt_scal.
      apply (continuity_pt_comp (fun y => sqrt PI * y + 0) (fun y => exp (- y * y)) u).
      - apply derivable_continuous_pt. exists (sqrt PI).
        intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h Hh _.
        replace ((sqrt PI * (u + h) + 0 - (sqrt PI * u + 0)) / h - sqrt PI) with 0 by (field; exact Hh).
        rewrite Rabs_R0; exact Heps.
      - apply exp_neg_sq_cont. }
    assert (HprF' : Riemann_integrable (fun x => exp (- x * x)) (sqrt PI * 0 + 0) (sqrt PI * INR N + 0))
      by (apply continuity_implies_RiemannInt; [nra | intros u _; apply exp_neg_sq_cont]).
    pose proof (RiemannInt_lin_subst (fun x => exp (- x * x)) (sqrt PI) 0 0 (INR N) Hsub HprF'
                  Hsqpi HN0 (fun u _ => exp_neg_sq_cont u)) as Hls.
    assert (HprF_eq : RiemannInt HprF' = RiemannInt prF).
    { assert (Hgen : forall a0 b0, a0 = 0 -> b0 = sqrt PI * INR N ->
        forall pr : Riemann_integrable (fun x => exp (- x * x)) a0 b0, RiemannInt pr = RiemannInt prF).
      { intros a0 b0 -> -> pr. apply RiemannInt_P5. }
      exact (Hgen (sqrt PI * 0 + 0) (sqrt PI * INR N + 0) ltac:(ring) ltac:(ring) HprF'). }
    assert (Hsc : RiemannInt Hsub = sqrt PI * RiemannInt pr_pos).
    { assert (Hsc_pr : Riemann_integrable (fun u => 0 + sqrt PI * gauss_kernel 1 u) 0 (INR N))
        by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr_pos]).
      pose proof (RiemannInt_P13 (RiemannInt_P14 0 (INR N) 0) pr_pos Hsc_pr) as Hlin.
      rewrite RiemannInt_P15 in Hlin.
      transitivity (RiemannInt Hsc_pr); [| unfold fct_cte in Hlin; rewrite Hlin; ring].
      apply RiemannInt_P18; [exact HN0 |].
      intros u _. unfold gauss_kernel. rewrite Rplus_0_l. f_equal. f_equal.
      replace (- (sqrt PI * u + 0) * (sqrt PI * u + 0)) with (- (sqrt PI * sqrt PI) * u * u) by ring.
      rewrite sqrt_sqrt by lra. ring. }
    rewrite <- HprF_eq, <- Hls, Hsc. field. lra. }
  unfold improper_int_R. intros eps Heps.
  set (M := - ln (Rmin 1 (eps * PI / 4)) / PI).
  destruct (archimed M) as [Hu _].
  exists (Nat.max 1 (Z.to_nat (Z.max 0 (up M)))). intros N HN.
  set (a := sqrt PI * INR N).
  assert (Ha : 0 <= a) by (unfold a; pose proof (pos_INR N); nra).
  set (prF := continuity_implies_RiemannInt Ha (fun u _ => exp_neg_sq_cont u)).
  set (prG := continuity_implies_RiemannInt Rle_0_1 (fun u _ => laplace_G_integrand_cont a u)).
  pose proof (laplace_gaussian_identity a Ha prF prG) as Hlap.
  pose proof (Hval N prF) as Hv.
  assert (HF_nn : 0 <= RiemannInt prF).
  { replace 0 with (RiemannInt (RiemannInt_P14 0 a 0)) at 1 by (rewrite RiemannInt_P15; ring).
    apply RiemannInt_P19; [exact Ha | intros u _; unfold fct_cte; left; apply exp_pos]. }
  assert (HG_nn : 0 <= RiemannInt prG).
  { replace 0 with (RiemannInt (RiemannInt_P14 0 1 0)) at 1 by (rewrite RiemannInt_P15; ring).
    apply RiemannInt_P19; [exact Rle_0_1 | intros u _; unfold fct_cte, Rdiv; pose proof (exp_pos (- a * a * (1 + u * u)));
      assert (Hinv : 0 < / (1 + u * u)) by (apply Rinv_0_lt_compat; nra); nra]. }
  assert (HG_ub : RiemannInt prG <= exp (- a * a)).
  { apply Rle_trans with (RiemannInt (RiemannInt_P14 0 1 (exp (- a * a)))).
    - apply RiemannInt_P19; [exact Rle_0_1 | intros u _; unfold fct_cte].
      assert (He : exp (- a * a * (1 + u * u)) <= exp (- a * a)).
      { assert (Ha2nn : 0 <= a * a) by nra. assert (Hu2nn : 0 <= u * u) by nra.
        assert (Hle : - a * a * (1 + u * u) <= - a * a) by nra.
        destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      unfold Rdiv.
      assert (Hinv : / (1 + u * u) <= 1) by (apply Rmult_le_reg_r with (1 + u * u); [nra | rewrite Rinv_l by nra; nra]).
      pose proof (exp_pos (- a * a * (1 + u * u))). nra.
    - rewrite RiemannInt_P15. lra. }
  assert (Hsq : RiemannInt (Hf N) * RiemannInt (Hf N) = 1 - (4 / PI) * RiemannInt prG).
  { transitivity ((4 / (sqrt PI * sqrt PI)) * (RiemannInt prF * RiemannInt prF));
      [rewrite Hv; unfold a; field; lra |].
    rewrite sqrt_sqrt by lra.
    replace (RiemannInt prF * RiemannInt prF) with (PI / 4 - RiemannInt prG) by lra.
    field; lra. }
  assert (Hnn : 0 <= RiemannInt (Hf N)) by (rewrite Hv; unfold a in HF_nn; unfold Rdiv; assert (Hinv : 0 < / sqrt PI) by (apply Rinv_0_lt_compat; lra); nra).
  assert (Hle1 : RiemannInt (Hf N) <= 1).
  { assert (Hsq1 : RiemannInt (Hf N) * RiemannInt (Hf N) <= 1) by (rewrite Hsq; unfold Rdiv; assert (Hinv : 0 < / PI) by (apply Rinv_0_lt_compat; lra); nra).
    nra. }
  assert (Hdiff : 1 - RiemannInt (Hf N) <= (4 / PI) * exp (- a * a)).
  { assert (H1 : 1 - RiemannInt (Hf N) <= 1 - RiemannInt (Hf N) * RiemannInt (Hf N)) by nra.
    rewrite Hsq in H1. assert (H4pi : 0 < 4 / PI) by (apply Rdiv_lt_0_compat; lra). nra. }
  assert (Ha2 : PI * INR N <= a * a).
  { unfold a. replace (sqrt PI * INR N * (sqrt PI * INR N)) with ((sqrt PI * sqrt PI) * (INR N * INR N)) by ring.
    rewrite sqrt_sqrt by lra.
    assert (HN1 : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hnsq : INR N <= INR N * INR N) by nra. nra. }
  assert (HN_gt : M < INR N).
  { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
    apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
    rewrite INR_IZR_INZ. apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
  assert (Hexp_lt : exp (- a * a) < eps * PI / 4).
  { apply Rle_lt_trans with (exp (- PI * INR N)).
    - assert (He : - a * a <= - PI * INR N) by lra.
      destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
    - apply Rlt_le_trans with (Rmin 1 (eps * PI / 4)); [| apply Rmin_r].
      assert (Hmp : 0 < Rmin 1 (eps * PI / 4)) by (apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; nra]).
      rewrite <- (exp_ln (Rmin 1 (eps * PI / 4)) Hmp). apply exp_increasing.
      unfold M in HN_gt.
      pose proof (Rmult_lt_compat_l PI _ _ Hpi HN_gt) as Hlt.
      replace (PI * (- ln (Rmin 1 (eps * PI / 4)) / PI)) with (- ln (Rmin 1 (eps * PI / 4))) in Hlt by (field; lra).
      lra. }
  unfold R_dist. rewrite Rabs_minus_sym, Rabs_pos_eq by lra.
  assert (H4pi : 0 < 4 / PI) by (apply Rdiv_lt_0_compat; lra).
  apply Rle_lt_trans with ((4 / PI) * exp (- a * a)); [exact Hdiff |].
  apply Rmult_lt_compat_l with (r := 4 / PI) in Hexp_lt; [| exact H4pi].
  replace ((4 / PI) * (eps * PI / 4)) with eps in Hexp_lt by (field; lra).
  exact Hexp_lt.
Qed.
