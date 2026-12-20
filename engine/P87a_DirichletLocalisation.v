(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87a_DirichletLocalisation.v — Dirichlet Kernel Localisation at 0 on `[0, 1/2]`
    (P87 series).

    Composes `P85g1_RiemannCalculus` and `P85k_DirichletKernel` to prove that
    for ANY `C^1` function `F` on `[0, 1/2]` with bounded continuous derivative `F'`,
      `Un_cv (fun K => 2 * int_0^(1/2) (F x * dirichlet_kernel K x) dx) (F 0)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import P85g1_RiemannCalculus P85k_DirichletKernel.

Open Scope R_scope.

Theorem dirichlet_localisation_at_0 : forall (F F' : R -> R)
  (HF : forall x, 0 <= x <= 1 / 2 -> derivable_pt_lim F x (F' x)),
  (forall x, 0 <= x <= 1 / 2 -> continuity_pt F' x) ->
  (exists L, 0 <= L /\ forall x, 0 <= x <= 1 / 2 -> Rabs (F' x) <= L) ->
  forall (Hf : forall K : nat, Riemann_integrable (fun x => F x * dirichlet_kernel K x) 0 (1 / 2)),
  Un_cv (fun K => 2 * RiemannInt (Hf K)) (F 0).
Proof.
  intros F F' HF HF' [L [HL Hbd']] Hf.
  pose proof PI_RGT_0 as Hpi.
  assert (HcontF : forall x, 0 <= x <= 1 / 2 -> continuity_pt F x)
    by (intros x Hx; apply derivable_continuous_pt; eexists; apply HF; exact Hx).
  assert (Hlip : forall x, 0 <= x <= 1 / 2 -> Rabs (F x - F 0) <= L * x).
  { intros x [Hx1 Hx2]. destruct Hx1 as [Hpos | <-].
    - destruct (MVT_cor2 F F' 0 x Hpos (fun u Hu => HF u ltac:(lra))) as [c [Hmv [Hc1 Hc2]]].
      rewrite Rminus_0_r in Hmv. rewrite Hmv, Rabs_mult, (Rabs_pos_eq x) by lra.
      pose proof (Hbd' c ltac:(lra)). nra.
    - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. lra. }
  intros eps Heps.
  set (delta := Rmin (1 / 4) (eps / (2 * (L + 1)))).
  assert (Hdelta_pos : 0 < delta) by (unfold delta; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]).
  assert (Hdelta_le : delta <= 1 / 4) by (unfold delta; apply Rmin_l).
  assert (Hdelta_small : L * delta < eps / 2).
  { assert (Hd2 : delta <= eps / (2 * (L + 1))) by (unfold delta; apply Rmin_r).
    apply Rle_lt_trans with (L * (eps / (2 * (L + 1)))); [nra |].
    unfold Rdiv. apply Rmult_lt_reg_r with (2 * (L + 1)); [lra |].
    replace (L * (eps * / (2 * (L + 1))) * (2 * (L + 1)))
      with (L * eps * (/ (2 * (L + 1)) * (2 * (L + 1)))) by ring.
    rewrite Rinv_l by lra.
    replace (eps * / 2 * (2 * (L + 1))) with (eps * (L + 1)) by (field; lra). nra. }
  set (phi := fun x => (F x - F 0) / sin (PI * x)).
  set (phi' := fun x => (F' x * sin (PI * x) - (F x - F 0) * (PI * cos (PI * x))) / (sin (PI * x) * sin (PI * x))).
  assert (Hsin_lo : forall x, delta <= x <= 1 / 2 -> 2 * delta <= sin (PI * x)).
  { intros x Hx. pose proof (sin_ge_2x_on_half x ltac:(lra)). lra. }
  assert (Hphi_deriv : forall x, delta <= x <= 1 / 2 -> derivable_pt_lim phi x (phi' x)).
  { intros x Hx.
    assert (Hspos : 0 < sin (PI * x)) by (pose proof (Hsin_lo x Hx); lra).
    assert (Hnum : derivable_pt_lim (fun u => F u - F 0) x (F' x)).
    { replace (F' x) with (F' x - 0) by ring.
      apply derivable_pt_lim_minus; [apply HF; lra | apply derivable_pt_lim_const]. }
    assert (Hden : derivable_pt_lim (fun u => sin (PI * u)) x (PI * cos (PI * x))).
    { assert (Hl : derivable_pt_lim (fun w => PI * w) x PI).
      { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
        replace ((PI * (x + h) - PI * x) / h - PI) with 0 by (field; exact Hh).
        rewrite Rabs_R0; exact He0. }
      replace (PI * cos (PI * x)) with (cos (PI * x) * PI) by ring.
      exact (derivable_pt_lim_comp (fun w => PI * w) sin x PI (cos (PI * x)) Hl (derivable_pt_lim_sin _)). }
    unfold phi, phi'.
    replace ((F' x * sin (PI * x) - (F x - F 0) * (PI * cos (PI * x))) / (sin (PI * x) * sin (PI * x)))
      with ((F' x * sin (PI * x) - PI * cos (PI * x) * (F x - F 0)) / Rsqr (sin (PI * x)))
      by (unfold Rsqr; field; lra).
    exact (derivable_pt_lim_div (fun u => F u - F 0) (fun u => sin (PI * u)) x _ _ Hnum Hden ltac:(lra)). }
  assert (Hphi'_cont : forall x, delta <= x <= 1 / 2 -> continuity_pt phi' x).
  { intros x Hx.
    assert (Hspos : 0 < sin (PI * x)) by (pose proof (Hsin_lo x Hx); lra).
    assert (Hsin_c : continuity_pt (fun u => sin (PI * u)) x).
    { apply (continuity_pt_comp (fun w => PI * w) sin x);
        [apply derivable_continuous_pt; exists PI; intros e0 He0; exists (mkposreal 1 ltac:(lra));
         intros h Hh _; replace ((PI * (x + h) - PI * x) / h - PI) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He0
        | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_sin]. }
    assert (Hcos_c : continuity_pt (fun u => cos (PI * u)) x).
    { apply (continuity_pt_comp (fun w => PI * w) cos x);
        [apply derivable_continuous_pt; exists PI; intros e0 He0; exists (mkposreal 1 ltac:(lra));
         intros h Hh _; replace ((PI * (x + h) - PI * x) / h - PI) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He0
        | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos]. }
    unfold phi', Rdiv. apply continuity_pt_mult.
    - apply continuity_pt_minus.
      + apply continuity_pt_mult; [apply HF'; lra | exact Hsin_c].
      + apply continuity_pt_mult;
          [apply continuity_pt_minus; [apply HcontF; lra | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply continuity_pt_scal; exact Hcos_c].
    - apply continuity_pt_inv; [apply continuity_pt_mult; exact Hsin_c | nra]. }
  set (Bphi := L / 2).
  set (Bphi' := (L + PI * L / 2) / (4 * delta * delta)).
  assert (Hphi_bd : forall x, delta <= x <= 1 / 2 -> Rabs (phi x) <= Bphi).
  { intros x Hx. unfold phi, Bphi, Rdiv.
    assert (Hsge : 2 * x <= sin (PI * x)) by (apply sin_ge_2x_on_half; lra).
    assert (Hspos : 0 < sin (PI * x)) by lra.
    rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (sin (PI * x))) by lra.
    pose proof (Hlip x ltac:(lra)) as Hlx.
    apply Rmult_le_reg_r with (sin (PI * x)); [exact Hspos |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
  assert (Hphi'_bd : forall x, delta <= x <= 1 / 2 -> Rabs (phi' x) <= Bphi').
  { intros x Hx. unfold phi', Bphi', Rdiv.
    assert (Hspos : 2 * delta <= sin (PI * x)) by (apply Hsin_lo; exact Hx).
    assert (Hs2 : 4 * delta * delta <= sin (PI * x) * sin (PI * x)) by nra.
    rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (sin (PI * x) * sin (PI * x))) by nra.
    assert (Hnum : Rabs (F' x * sin (PI * x) - (F x - F 0) * (PI * cos (PI * x))) <= L + PI * L / 2).
    { apply Rle_trans with (Rabs (F' x * sin (PI * x)) + Rabs (- ((F x - F 0) * (PI * cos (PI * x)))));
        [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult, (Rabs_pos_eq PI) by lra.
      pose proof (SIN_bound (PI * x)). pose proof (COS_bound (PI * x)).
      assert (Hsa : Rabs (sin (PI * x)) <= 1) by (apply Rabs_le; lra).
      assert (Hca : Rabs (cos (PI * x)) <= 1) by (apply Rabs_le; lra).
      pose proof (Hbd' x ltac:(lra)) as Hf'.
      pose proof (Hlip x ltac:(lra)) as Hfx.
      assert (Ht1 : Rabs (F' x) * Rabs (sin (PI * x)) <= L) by (pose proof (Rabs_pos (F' x)); nra).
      assert (Ht2 : Rabs (F x - F 0) * (PI * Rabs (cos (PI * x))) <= PI * L / 2).
      { assert (Hx_half : L * x <= L / 2) by nra.
        assert (Hfx2 : Rabs (F x - F 0) <= L / 2) by lra.
        assert (Hpc : 0 <= PI * Rabs (cos (PI * x)) /\ PI * Rabs (cos (PI * x)) <= PI)
          by (pose proof (Rabs_pos (cos (PI * x))); split; nra).
        pose proof (Rabs_pos (F x - F 0)). nra. }
      lra. }
    assert (Hinv : / (sin (PI * x) * sin (PI * x)) <= / (4 * delta * delta)) by (apply Rinv_le_contravar; nra).
    pose proof (Rabs_pos (F' x * sin (PI * x) - (F x - F 0) * (PI * cos (PI * x)))).
    assert (Hi0 : 0 < / (sin (PI * x) * sin (PI * x))) by (apply Rinv_0_lt_compat; nra).
    nra. }
  set (Ctail := 2 * (2 * Bphi + Bphi' / 2)).
  assert (HCtail : 0 <= Ctail).
  { unfold Ctail, Bphi, Bphi', Rdiv.
    assert (Hi : 0 < / (4 * delta * delta)) by (apply Rinv_0_lt_compat; nra).
    assert (Hpl : 0 <= L + PI * L * / 2) by nra. nra. }
  set (MK := (Ctail / (PI * (eps / 2))) + 1).
  destruct (archimed MK) as [Hmk _].
  exists (Z.to_nat (Z.max 0 (up MK))). intros K HK.
  unfold R_dist.
  set (g := fun x => (F x - F 0) * dirichlet_kernel K x).
  assert (Hg_cont : forall x, 0 <= x <= 1 / 2 -> continuity_pt g x).
  { intros x Hx. unfold g. apply continuity_pt_mult.
    - apply continuity_pt_minus; [apply HcontF; exact Hx | apply continuity_pt_const; unfold constant; intros; reflexivity].
    - apply dirichlet_kernel_continuous. }
  set (pr_g := continuity_implies_RiemannInt (ltac:(lra) : 0 <= 1 / 2) Hg_cont).
  assert (Hsub_eq : 2 * RiemannInt (Hf K) - F 0 = 2 * RiemannInt pr_g).
  { set (prD := continuity_implies_RiemannInt (ltac:(lra) : 0 <= 1 / 2) (fun x _ => dirichlet_kernel_continuous K x)).
    assert (Hlin_pr : Riemann_integrable (fun x => F x * dirichlet_kernel K x + (- F 0) * dirichlet_kernel K x) 0 (1 / 2))
      by (apply RiemannInt_P10; [apply Hf | exact prD]).
    pose proof (RiemannInt_P13 (Hf K) prD Hlin_pr) as Hlin.
    rewrite (dirichlet_kernel_int_half K prD) in Hlin.
    assert (Heq_g : RiemannInt Hlin_pr = RiemannInt pr_g)
      by (apply RiemannInt_P18; [lra | intros x _; unfold g; ring]).
    rewrite <- Heq_g, Hlin. field. }
  rewrite Hsub_eq.
  set (pr_g1 := continuity_implies_RiemannInt (ltac:(lra) : 0 <= delta) (fun x Hx => Hg_cont x ltac:(lra))).
  set (pr_g2 := continuity_implies_RiemannInt (ltac:(lra) : delta <= 1 / 2) (fun x Hx => Hg_cont x ltac:(lra))).
  pose proof (RiemannInt_P26 pr_g1 pr_g2 pr_g) as Hch.
  replace (2 * RiemannInt pr_g) with (2 * RiemannInt pr_g1 + 2 * RiemannInt pr_g2) by lra.
  apply Rle_lt_trans with (Rabs (2 * RiemannInt pr_g1) + Rabs (2 * RiemannInt pr_g2)); [apply Rabs_triang |].
  assert (Hp1 : Rabs (2 * RiemannInt pr_g1) < eps / 2).
  { rewrite Rabs_mult, (Rabs_pos_eq 2) by lra.
    assert (Habs1 : Riemann_integrable (fun x => Rabs (g x)) 0 delta).
    { apply continuity_implies_RiemannInt; [lra | intros x Hx;
        exact (continuity_pt_comp g Rabs x (Hg_cont x ltac:(lra)) (Rcontinuity_abs (g x)))]. }
    assert (Hbd1 : RiemannInt Habs1 <= (L / 2) * delta).
    { apply Rle_trans with (RiemannInt (RiemannInt_P14 0 delta (L / 2))).
      - apply RiemannInt_P19; [lra | intros x [Hx1 Hx2]; unfold fct_cte, g].
        assert (Hspos : 0 < sin (PI * x)) by (pose proof (sin_ge_2x_on_half x ltac:(lra)); lra).
        assert (Hclosed : g x = (F x - F 0) / sin (PI * x) * sin ((2 * INR K + 1) * PI * x)).
        { unfold g. apply Rmult_eq_reg_r with (sin (PI * x)); [| lra].
          replace ((F x - F 0) * dirichlet_kernel K x * sin (PI * x))
            with ((F x - F 0) * (sin (PI * x) * dirichlet_kernel K x)) by ring.
          rewrite dirichlet_kernel_closed_form. field; lra. }
        change ((F x - F 0) * dirichlet_kernel K x) with (g x). rewrite Hclosed.
        rewrite Rabs_mult. pose proof (SIN_bound ((2 * INR K + 1) * PI * x)).
        assert (Hs1 : Rabs (sin ((2 * INR K + 1) * PI * x)) <= 1) by (apply Rabs_le; lra).
        assert (Hfrac : Rabs ((F x - F 0) / sin (PI * x)) <= L / 2).
        { unfold Rdiv. rewrite Rabs_mult, Rabs_inv, (Rabs_pos_eq (sin (PI * x))) by lra.
          pose proof (Hlip x ltac:(lra)). pose proof (sin_ge_2x_on_half x ltac:(lra)).
          apply Rmult_le_reg_r with (sin (PI * x)); [exact Hspos |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra. nra. }
        pose proof (Rabs_pos ((F x - F 0) / sin (PI * x))). nra.
      - rewrite RiemannInt_P15. lra. }
    pose proof (RiemannInt_P17 pr_g1 Habs1 ltac:(lra)). lra. }
  assert (Hp2 : Rabs (2 * RiemannInt pr_g2) < eps / 2).
  { set (w := (2 * INR K + 1) * PI).
    assert (Hw : 0 < w) by (unfold w; pose proof (pos_INR K); nra).
    set (v := fun x => - cos (w * x) / w).
    assert (Hv_deriv : forall x, delta <= x <= 1 / 2 -> derivable_pt_lim v x (sin (w * x))).
    { intros x _. unfold v.
      assert (Hl : derivable_pt_lim (fun u => w * u) x w).
      { intros e0 He0; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
        replace ((w * (x + h) - w * x) / h - w) with 0 by (field; exact Hh).
        rewrite Rabs_R0; exact He0. }
      assert (Hc : derivable_pt_lim (fun u => cos (w * u)) x (- sin (w * x) * w))
        by exact (derivable_pt_lim_comp (fun u => w * u) cos x w (- sin (w * x)) Hl (derivable_pt_lim_cos _)).
      assert (Hsc : derivable_pt_lim (fun u => (- / w) * cos (w * u)) x ((- / w) * (- sin (w * x) * w)))
        by (apply derivable_pt_lim_scal; exact Hc).
      intros e0 He0; destruct (Hsc e0 He0) as [d0 Hd0]; exists d0; intros h Hh Hhd.
      specialize (Hd0 h Hh Hhd).
      replace ((- cos (w * (x + h)) / w - - cos (w * x) / w) / h - sin (w * x))
        with (((- / w) * cos (w * (x + h)) - (- / w) * cos (w * x)) / h - (- / w) * (- sin (w * x) * w))
        by (field; split; lra).
      exact Hd0. }
    assert (Hsin_w_cont : forall x, delta <= x <= 1 / 2 -> continuity_pt (fun u => sin (w * u)) x).
    { intros x _. apply (continuity_pt_comp (fun u => w * u) sin x);
        [apply derivable_continuous_pt; exists w; intros e0 He0; exists (mkposreal 1 ltac:(lra));
         intros h Hh _; replace ((w * (x + h) - w * x) / h - w) with 0 by (field; exact Hh); rewrite Rabs_R0; exact He0
        | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_sin]. }
    assert (Hpr_s : Riemann_integrable (fun x => sin (w * x) * phi x) delta (1 / 2)).
    { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply continuity_pt_mult;
        [apply Hsin_w_cont; exact Hx | apply derivable_continuous_pt; eexists; apply Hphi_deriv; exact Hx]]. }
    assert (Hpr_v : Riemann_integrable (fun x => v x * phi' x) delta (1 / 2)).
    { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply continuity_pt_mult;
        [apply derivable_continuous_pt; eexists; apply Hv_deriv; exact Hx | apply Hphi'_cont; exact Hx]]. }
    assert (Hg2_eq : RiemannInt pr_g2 = RiemannInt Hpr_s).
    { apply RiemannInt_P18; [lra | intros x [Hx1 Hx2]].
      unfold g, phi, w.
      assert (Hspos : 0 < sin (PI * x)) by (pose proof (Hsin_lo x ltac:(lra)); lra).
      apply Rmult_eq_reg_r with (sin (PI * x)); [| lra].
      replace ((F x - F 0) * dirichlet_kernel K x * sin (PI * x))
        with ((F x - F 0) * (sin (PI * x) * dirichlet_kernel K x)) by ring.
      rewrite dirichlet_kernel_closed_form. field; lra. }
    pose proof (RiemannInt_ibp v (fun x => sin (w * x)) phi phi' delta (1 / 2) Hpr_s Hpr_v ltac:(lra)
                  Hv_deriv Hphi_deriv Hsin_w_cont Hphi'_cont) as Hibp.
    rewrite Hg2_eq, Hibp.
    assert (Hbdy : Rabs (v (1 / 2) * phi (1 / 2) - v delta * phi delta) <= 2 * Bphi / w).
    { apply Rle_trans with (Rabs (v (1 / 2) * phi (1 / 2)) + Rabs (- (v delta * phi delta)));
        [apply Rabs_triang |].
      rewrite Rabs_Ropp, !Rabs_mult.
      assert (Hv_bd : forall x, Rabs (v x) <= / w).
      { intros x. unfold v, Rdiv. rewrite Rabs_mult, Rabs_Ropp, Rabs_inv, (Rabs_pos_eq w) by lra.
        pose proof (COS_bound (w * x)). assert (Hc : Rabs (cos (w * x)) <= 1) by (apply Rabs_le; lra).
        assert (Hiw : 0 < / w) by (apply Rinv_0_lt_compat; exact Hw). nra. }
      pose proof (Hv_bd (1 / 2)). pose proof (Hv_bd delta).
      pose proof (Hphi_bd (1 / 2) ltac:(lra)). pose proof (Hphi_bd delta ltac:(lra)).
      pose proof (Rabs_pos (v (1 / 2))). pose proof (Rabs_pos (v delta)).
      pose proof (Rabs_pos (phi (1 / 2))). pose proof (Rabs_pos (phi delta)).
      unfold Rdiv. nra. }
    assert (Hint_bd : Rabs (RiemannInt Hpr_v) <= (Bphi' / 2) / w).
    { assert (Habs_v : Riemann_integrable (fun x => Rabs (v x * phi' x)) delta (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros x Hx;
          apply (continuity_pt_comp (fun u => v u * phi' u) Rabs x);
          [apply continuity_pt_mult; [apply derivable_continuous_pt; eexists; apply Hv_deriv; exact Hx | apply Hphi'_cont; exact Hx]
          | apply Rcontinuity_abs]]. }
      apply Rle_trans with (RiemannInt Habs_v); [apply RiemannInt_P17; lra |].
      apply Rle_trans with (RiemannInt (RiemannInt_P14 delta (1 / 2) (Bphi' / w))).
      - apply RiemannInt_P19; [lra | intros x [Hx1 Hx2]; unfold fct_cte].
        rewrite Rabs_mult.
        assert (Hvb : Rabs (v x) <= / w).
        { unfold v, Rdiv. rewrite Rabs_mult, Rabs_Ropp, Rabs_inv, (Rabs_pos_eq w) by lra.
          pose proof (COS_bound (w * x)). assert (Hc : Rabs (cos (w * x)) <= 1) by (apply Rabs_le; lra).
          assert (Hiw : 0 < / w) by (apply Rinv_0_lt_compat; exact Hw). nra. }
        pose proof (Hphi'_bd x ltac:(lra)).
        pose proof (Rabs_pos (v x)). pose proof (Rabs_pos (phi' x)). unfold Rdiv. nra.
      - rewrite RiemannInt_P15.
        assert (Hbp : 0 <= Bphi' / w).
        { unfold Bphi', Rdiv.
          assert (Hi1 : 0 < / (4 * delta * delta)) by (apply Rinv_0_lt_compat; nra).
          assert (Hi2 : 0 < / w) by (apply Rinv_0_lt_compat; exact Hw).
          assert (Hpl : 0 <= L + PI * L * / 2) by nra.
          assert (Hbp0 : 0 <= (L + PI * L * / 2) * / (4 * delta * delta)) by nra.
          nra. }
        unfold Rdiv in *. nra. }
    rewrite Rabs_mult, (Rabs_pos_eq 2) by lra.
    assert (Htri2 : Rabs (v (1 / 2) * phi (1 / 2) - v delta * phi delta - RiemannInt Hpr_v) <=
                    Rabs (v (1 / 2) * phi (1 / 2) - v delta * phi delta) + Rabs (RiemannInt Hpr_v)).
    { unfold Rminus. rewrite <- (Rabs_Ropp (RiemannInt Hpr_v)). apply Rabs_triang. }
    assert (Htot : 2 * Rabs (v (1 / 2) * phi (1 / 2) - v delta * phi delta - RiemannInt Hpr_v) <= Ctail / w).
    { unfold Ctail, Rdiv in *. lra. }
    apply Rle_lt_trans with (Ctail / w); [exact Htot |].
    assert (HK_gt : MK < INR K).
    { apply Rlt_le_trans with (IZR (up MK)); [exact Hmk |].
      apply Rle_trans with (IZR (Z.max 0 (up MK))); [apply IZR_le; lia |].
      rewrite INR_IZR_INZ. apply IZR_le. rewrite <- (Z2Nat.id (Z.max 0 (up MK))) by lia. lia. }
    assert (Hw_gt : Ctail / (eps / 2) < w).
    { unfold w, MK in *.
      assert (Hpi_e : 0 < PI * (eps / 2)) by nra.
      assert (H1 : Ctail / (PI * (eps / 2)) < 2 * INR K + 1) by (pose proof (pos_INR K); lra).
      apply Rmult_lt_compat_l with (r := PI) in H1; [| exact Hpi].
      replace (PI * (Ctail / (PI * (eps / 2)))) with (Ctail / (eps / 2)) in H1 by (field; lra).
      nra. }
    unfold Rdiv. apply Rmult_lt_reg_r with w; [exact Hw |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    apply Rmult_lt_compat_l with (r := eps / 2) in Hw_gt; [| lra].
    replace (eps / 2 * (Ctail / (eps / 2))) with Ctail in Hw_gt by (field; lra).
    lra. }
  lra.
Qed.
