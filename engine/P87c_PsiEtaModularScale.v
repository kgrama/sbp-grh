(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87c_PsiEtaModularScale.v — Scaling Identities & Tail Bounds for psi_eta Mellin
    (P87 composed analysis series).

    Provides `eta_factor`, `r_cpow_4_half`, `r_cpow_4_mirror_half`, improper integral
    complex multiplication / Haar scale-shift lemmas, the finite-interval modular
    relation `mellin_finite_modular_rel`, and the `[1, infty)` tail identity
    `mellin_psi_eta_tail_1_inf`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85i_JacobiTheta P85l1_GammaIntegral
                        P85m1_PsiEtaKernel P85m2_MellinEta
                        P87c_PsiEtaModularCore.

Open Scope R_scope.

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

Lemma inv_sqrt_exp_ln : forall u,
  0 < u -> / sqrt u = exp (- (1 / 2) * ln u).
Proof.
  intros u Hu. rewrite <- (exp_ln u) at 1 by exact Hu.
  replace (ln u) with (1 / 2 * ln u + 1 / 2 * ln u) by lra.
  rewrite exp_plus, sqrt_square by (left; apply exp_pos).
  replace (- (1 / 2) * (1 / 2 * ln u + 1 / 2 * ln u)) with (- (1 / 2 * ln u)) by lra.
  rewrite exp_Ropp. reflexivity.
Qed.

Lemma c_scale_mul_l : forall r u v,
  c_mul (c_scale r u) v = c_scale r (c_mul u v).
Proof.
  intros r [u1 u2] [v1 v2]; unfold c_scale, c_mul; simpl; f_equal; ring.
Qed.

(** Finite-interval modular identity:
    `K2 = K1 + (2^s - 1)/s - (1 - 2^(s-1))/(1-s)`. *)
Lemma mellin_finite_modular_rel : forall s
  (Hpr_K1r : Riemann_integrable (fun u => fst (psi_mellin_integrand s u)) 1 4)
  (Hpr_K1i : Riemann_integrable (fun u => snd (psi_mellin_integrand s u)) 1 4)
  (Hpr_K2r : Riemann_integrable (fun u => fst (psi_mellin_integrand (s_mirror s) u)) (/ 4) 1)
  (Hpr_K2i : Riemann_integrable (fun u => snd (psi_mellin_integrand (s_mirror s) u)) (/ 4) 1),
  0 < fst s < 1 ->
  (RiemannInt Hpr_K2r, RiemannInt Hpr_K2i) =
  c_add (RiemannInt Hpr_K1r, RiemannInt Hpr_K1i)
        (c_sub (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one))
               (c_mul (c_inv (s_mirror s)) (c_sub c_one (r_cpow 2 (c_sub s c_one))))).
Proof.
  intros [x y] Hpr_K1r Hpr_K1i Hpr_K2r Hpr_K2i [Hx0 Hx1]; cbn [fst snd] in Hx0, Hx1.
  set (s := (x, y)).
  change (x, y) with s in Hpr_K1r, Hpr_K1i, Hpr_K2r, Hpr_K2i.
  set (sm := s_mirror s).
  fold sm in Hpr_K2r, Hpr_K2i.
  assert (Hsmh_nz : s_half sm <> c_zero)
    by (unfold s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd]; intros Heq; inversion Heq; lra).
  assert (Hsqrt_pow : forall u, 0 < u ->
    c_scale (/ sqrt u) (r_cpow u (s_half sm)) = r_cpow u (- fst (s_half s), - snd (s_half s))).
  { intros u Hu. rewrite !r_cpow_cartesian. unfold c_scale, s_half, sm, s_mirror, s, u_not_sign; cbn [fst snd].
    rewrite (inv_sqrt_exp_ln u Hu).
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
  assert (Hneg_sh_nz : (- fst (s_half s), - snd (s_half s)) <> c_zero)
    by (unfold s_half, s; cbn [fst snd]; intros Heq; inversion Heq; lra).
  pose proof (RiemannInt_r_cpow_haar (- fst (s_half s), - snd (s_half s)) (/ 4) 1 Hp1r Hp1i Hneg_sh_nz ltac:(lra) ltac:(lra)) as Hev1.
  pose proof (RiemannInt_r_cpow_haar (s_half sm) (/ 4) 1 Hp2r Hp2i Hsmh_nz ltac:(lra) ltac:(lra)) as Hev2.
  rewrite r_cpow_1 in Hev1, Hev2.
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
        pose proof (f_equal fst (Hsqrt_pow u ltac:(lra))) as Hsq_r; unfold c_scale in Hsq_r; cbn [fst] in Hsq_r.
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
        pose proof (f_equal snd (Hsqrt_pow u ltac:(lra))) as Hsq_i; unfold c_scale in Hsq_i; cbn [snd] in Hsq_i.
        rewrite (r_cpow_inv_base u (s_half s) ltac:(lra)).
        pose proof (sqrt_lt_R0 u ltac:(lra)).
        replace (((/ sqrt u - 1) / 2 + / sqrt u * psi_val (/ u)) / u * snd (r_cpow u (s_half sm)))
          with ((1 / 2) * ((/ sqrt u * snd (r_cpow u (s_half sm))) / u) - (1 / 2) * (snd (r_cpow u (s_half sm)) / u) +
                (psi_val (/ u) * (/ sqrt u * snd (r_cpow u (s_half sm)))) / u) by (field; split; lra).
        rewrite Hsq_i. ring. }
      rewrite Heq_k, (RiemannInt_P13 Hb Hp3i Hc), (RiemannInt_P13 Ha Hp2i Hb), (RiemannInt_P13 Hpr0 Hp1i Ha), RiemannInt_P15. ring. }
  assert (Hp1_simp : c_scale (1 / 2) (c_mul (c_inv (- fst (s_half s), - snd (s_half s))) (c_sub c_one (r_cpow (/ 4) (- fst (s_half s), - snd (s_half s))))) =
                     c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)).
  { rewrite (r_cpow_inv_base 4 _ ltac:(lra)); cbn [fst snd].
    replace (r_cpow 4 (- - fst (s_half s), - - snd (s_half s))) with (r_cpow 2 s).
    - assert (Hinv_s : c_scale (1 / 2) (c_inv (- fst (s_half s), - snd (s_half s))) = c_scale (- 1) (c_inv s)).
      { unfold c_scale, c_inv, c_norm2, s_half, s; cbn [fst snd].
        assert (Hn2 : 0 < x * x + y * y) by nra.
        f_equal; field; lra. }
      rewrite <- c_scale_mul_l, Hinv_s.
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
      rewrite <- c_scale_mul_l, Hinv_sm. reflexivity.
    - unfold r_cpow, s_half, sm, s_mirror, s, u_not_sign, c_sub, c_one; cbn [fst snd].
      replace 4 with (2 * 2) by ring. rewrite ln_mult by lra.
      f_equal; field. }
  destruct Hlin_K2 as [Hr2 Hi2].
  pose proof (f_equal fst Hev1) as H1r; pose proof (f_equal snd Hev1) as H1i; cbn [fst snd] in H1r, H1i.
  pose proof (f_equal fst Hev2) as H2r; pose proof (f_equal snd Hev2) as H2i; cbn [fst snd] in H2r, H2i.
  pose proof (f_equal fst Hp1_simp) as Hs1r; pose proof (f_equal snd Hp1_simp) as Hs1i; unfold c_scale in Hs1r, Hs1i; cbn [fst snd] in Hs1r, Hs1i.
  pose proof (f_equal fst Hp2_simp) as Hs2r; pose proof (f_equal snd Hp2_simp) as Hs2i; unfold c_scale in Hs2r, Hs2i; cbn [fst snd] in Hs2r, Hs2i.
  apply injective_projections;
    [change (RiemannInt Hpr_K2r = RiemannInt Hpr_K1r + (fst (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) - fst (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))));
     rewrite Hr2, HK1_r_eq, H1r, H2r; lra
    | change (RiemannInt Hpr_K2i = RiemannInt Hpr_K1i + (snd (c_mul (c_inv s) (c_sub (r_cpow 2 s) c_one)) - snd (c_mul (c_inv sm) (c_sub c_one (r_cpow 2 (c_sub s c_one))))));
      rewrite Hi2, HK1_i_eq, H1i, H2i; lra].
Qed.

(** `[1, infty)` half = `J1 - w2 * (J1 - K1)`. *)
Lemma mellin_psi_eta_tail_1_inf : forall s J1
  (Hpr_K1r : Riemann_integrable (fun u => fst (psi_mellin_integrand s u)) 1 4)
  (Hpr_K1i : Riemann_integrable (fun u => snd (psi_mellin_integrand s u)) 1 4),
  improper_int_1_inf (fun t => fst (psi_mellin_integrand s t)) (fst J1) ->
  improper_int_1_inf (fun t => snd (psi_mellin_integrand s t)) (snd J1) ->
  let K1 := (RiemannInt Hpr_K1r, RiemannInt Hpr_K1i) in
  let w2 := c_scale 2 (nat_cpow_neg 2%nat s) in
  improper_int_1_inf (fun t => fst (mellin_psi_eta_integrand s t)) (fst (c_sub J1 (c_mul w2 (c_sub J1 K1)))) /\
  improper_int_1_inf (fun t => snd (mellin_psi_eta_integrand s t)) (snd (c_sub J1 (c_mul w2 (c_sub J1 K1)))).
Proof.
  intros s J1 Hpr_K1r Hpr_K1i HJ1r HJ1i K1 w2.
  assert (Hpr_K1r' : Riemann_integrable (fun u => (psi_val u * fst (r_cpow u (s_half s))) / u) (Rmin 1 4) (Rmax 1 4)).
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
    rewrite c_scale_mul_l. f_equal.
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
    + intros t Ht. pose proof (f_equal fst (Hw2_cancel t ltac:(lra))) as Hcr.
      unfold mellin_psi_eta_integrand, psi_mellin_integrand, psi_eta, c_mul, c_scale in *; cbn [fst snd] in *.
      replace (fst w2 * (psi_val (4 * t) * fst (r_cpow (4 * t) (s_half s)) / t) -
               snd w2 * (psi_val (4 * t) * snd (r_cpow (4 * t) (s_half s)) / t))
        with ((psi_val (4 * t) / t) * (fst w2 * fst (r_cpow (4 * t) (s_half s)) - snd w2 * snd (r_cpow (4 * t) (s_half s))))
        by (field; lra).
      rewrite Hcr. field; lra.
    + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj1 (mellin_psi_eta_cont s t ltac:(lra)))].
  - eapply improper_int_1_inf_ext; [| | exact Hsubi].
    + intros t Ht. pose proof (f_equal snd (Hw2_cancel t ltac:(lra))) as Hci.
      unfold mellin_psi_eta_integrand, psi_mellin_integrand, psi_eta, c_mul, c_scale in *; cbn [fst snd] in *.
      replace (fst w2 * (psi_val (4 * t) * snd (r_cpow (4 * t) (s_half s)) / t) +
               snd w2 * (psi_val (4 * t) * fst (r_cpow (4 * t) (s_half s)) / t))
        with ((psi_val (4 * t) / t) * (fst w2 * snd (r_cpow (4 * t) (s_half s)) + snd w2 * fst (r_cpow (4 * t) (s_half s))))
        by (field; lra).
      rewrite Hci. field; lra.
    + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj2 (mellin_psi_eta_cont s t ltac:(lra)))].
Qed.
