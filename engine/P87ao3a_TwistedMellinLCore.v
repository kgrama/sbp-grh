(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao3a_TwistedMellinLCore.v — Integrands, Continuity & Mellin Transform
    Existence for Twisted Theta Series on Re(s) > 0
    (Part 1 of P87ao3a_TwistedMellinL).

    Composes [P85g3_ImproperPosIntegral], [P85l1_GammaIntegral],
    [P85m2_MellinEta], [P87an1_ComplexPrimitiveCylCore], and
    [P87ao2_TwistedThetaModular] to define the twisted Mellin integrands and
    prove existence of Mellin transforms [mellin_theta0_exists] and
    [mellin_theta1_exists] for ALL [(1 < q)%Z] and [0 < Re(s)].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N11_GaussianLine
                        N26_ComplexPrimitiveLine P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85g3_ImproperPosIntegral
                        P85l1_GammaIntegral P85m2_MellinEta
                        P87k_DirichletCylinderL P87an1_ComplexPrimitiveCylCore
                        P87ao1b_PrimitiveGaussSums P87ao2_TwistedThetaModular.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. INTEGRANDS, CONTINUITY & GENERIC EXISTENCE / CONVERGENCE HELPERS       *)
(** ========================================================================= *)

Definition pi_q_cpow_neg (q : Z) (z : C) : C :=
  r_cpow (PI / IZR q) (- fst z, - snd z).

Lemma pi_q_cpow_neg_nonzero : forall q z,
  pi_q_cpow_neg q z <> c_zero.
Proof. intros q z; apply r_cpow_nonzero. Qed.

Definition s_odd_half (s : C) : C := ((fst s + 1) / 2, snd s / 2).

Definition mellin_theta0_integrand (q : Z) (phi : Z -> R) (s : C) (t : R) : C :=
  c_scale (/ t) (c_mul (theta0_val q phi t) (r_cpow t (s_half s))).

Definition mellin_theta1_integrand (q : Z) (phi : Z -> R) (s : C) (t : R) : C :=
  c_scale (/ t) (c_mul (theta1_val q phi t) (r_cpow t (s_odd_half s))).

Lemma c_improper_int_pos_ext_cont : forall f g L,
  (forall t, 0 < t -> f t = g t) ->
  (forall t, 0 < t -> continuity_pt (fun u => fst (g u)) t /\ continuity_pt (fun u => snd (g u)) t) ->
  c_improper_int_pos f L ->
  c_improper_int_pos g L.
Proof.
  intros f g L Hext Hcont [Hre Him]; split.
  - apply (improper_int_pos_ext (fun t => fst (f t)) (fun t => fst (g t)) (fst L)).
    + intros t Ht; rewrite Hext by exact Ht; reflexivity.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj1 (Hcont t ltac:(lra)))].
    + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj1 (Hcont t ltac:(lra)))].
    + exact Hre.
  - apply (improper_int_pos_ext (fun t => snd (f t)) (fun t => snd (g t)) (snd L)).
    + intros t Ht; rewrite Hext by exact Ht; reflexivity.
    + intros a Ha; constructor; apply continuity_implies_RiemannInt; [lra | intros t Ht; exact (proj2 (Hcont t ltac:(lra)))].
    + intros B HB; constructor; apply continuity_implies_RiemannInt; [exact HB | intros t Ht; exact (proj2 (Hcont t ltac:(lra)))].
    + exact Him.
Qed.

Lemma zero_improper_int_pos : improper_int_pos (fun _ => 0) 0.
Proof.
  destruct (gamma_val_sig (1, 0) ltac:(cbn [fst]; lra)) as [[g1 g2] [Hg1 _]].
  apply (improper_int_pos_ext (fun t => 0 * fst (gamma_integrand (1, 0) t)) (fun _ => 0) 0).
  - intros t _; ring.
  - intros a Ha; constructor; apply continuity_implies_RiemannInt;
      [lra | intros t _; apply continuity_pt_const; intros x y; reflexivity].
  - intros B HB; constructor; apply continuity_implies_RiemannInt;
      [exact HB | intros t _; apply continuity_pt_const; intros x y; reflexivity].
  - pose proof (improper_int_pos_scale 0 _ g1 Hg1) as Hz; rewrite Rmult_0_l in Hz; exact Hz.
Qed.

Lemma c_improper_int_pos_zero : forall f,
  (forall t, f t = c_zero) ->
  c_improper_int_pos f c_zero.
Proof.
  intros f Hf.
  apply (c_improper_int_pos_ext_cont (fun _ => c_zero) f c_zero).
  - intros t _; symmetry; exact (Hf t).
  - intros t _; split; apply continuity_pt_const; intros x y; rewrite !Hf; reflexivity.
  - split; exact zero_improper_int_pos.
Qed.

Lemma c_scale_mul_cont : forall (f : R -> C) (z : C) t,
  0 < t ->
  (continuity_pt (fun u => fst (f u)) t /\ continuity_pt (fun u => snd (f u)) t) ->
  continuity_pt (fun u => fst (c_scale (/ u) (c_mul (f u) (r_cpow u z)))) t /\
  continuity_pt (fun u => snd (c_scale (/ u) (c_mul (f u) (r_cpow u z)))) t.
Proof.
  intros f z t Ht [Hfr Hfi].
  assert (Hinv : continuity_pt Rinv t) by (apply continuity_pt_inv_pos; exact Ht).
  assert (Hrr : continuity_pt (fun u => fst (r_cpow u z)) t) by (apply r_cpow_re_cont; exact Ht).
  assert (Hri : continuity_pt (fun u => snd (r_cpow u z)) t) by (apply r_cpow_im_cont; exact Ht).
  unfold c_scale, c_mul; cbn [fst snd].
  split; apply continuity_pt_mult; try exact Hinv;
    [apply continuity_pt_minus | apply continuity_pt_plus];
    apply continuity_pt_mult; assumption.
Qed.

Lemma c_sum_cont_gen : forall (f : nat -> R -> C) N t,
  (forall k, continuity_pt (fun u => fst (f k u)) t /\ continuity_pt (fun u => snd (f k u)) t) ->
  continuity_pt (fun u => fst (c_sum (fun k => f k u) N)) t /\
  continuity_pt (fun u => snd (c_sum (fun k => f k u) N)) t.
Proof.
  intros f N t Hcont. induction N as [| k [IHr IHi]].
  - cbn [c_sum c_zero fst snd]. split; apply continuity_pt_const; intros x y; reflexivity.
  - cbn [c_sum]; unfold c_add; cbn [fst snd].
    split; apply continuity_pt_plus;
      [exact IHr | exact (proj1 (Hcont k)) | exact IHi | exact (proj2 (Hcont k))].
Qed.

Lemma mellin_theta0_cont : forall q phi s t,
  (1 < q)%Z -> 0 < t ->
  continuity_pt (fun u => fst (mellin_theta0_integrand q phi s u)) t /\
  continuity_pt (fun u => snd (mellin_theta0_integrand q phi s u)) t.
Proof.
  intros q phi s t Hq Ht; apply c_scale_mul_cont; [exact Ht | apply theta0_val_cont; assumption].
Qed.

Lemma mellin_theta1_cont : forall q phi s t,
  (1 < q)%Z -> 0 < t ->
  continuity_pt (fun u => fst (mellin_theta1_integrand q phi s u)) t /\
  continuity_pt (fun u => snd (mellin_theta1_integrand q phi s u)) t.
Proof.
  intros q phi s t Hq Ht; apply c_scale_mul_cont; [exact Ht | apply theta1_val_cont; assumption].
Qed.

Lemma sqrt_exp_half_ln : forall t, 0 < t -> sqrt t = exp ((1 / 2) * ln t).
Proof.
  intros t Ht.
  apply Rsqr_inj; [apply sqrt_pos | left; apply exp_pos |].
  unfold Rsqr; rewrite sqrt_sqrt by lra.
  rewrite <- exp_plus; replace ((1 / 2) * ln t + (1 / 2) * ln t) with (ln t) by field.
  symmetry; apply exp_ln; exact Ht.
Qed.

Lemma c_improper_int_pos_exists_dom : forall (f : R -> C) (c0 x0 x1 A B : R),
  0 < c0 -> 0 < x0 -> 0 < x1 -> 0 <= A -> 0 <= B ->
  (forall t, 0 < t -> continuity_pt (fun u => fst (f u)) t /\ continuity_pt (fun u => snd (f u)) t) ->
  (forall t, 0 < t <= 1 -> c_abs (f t) <= A * exp ((x0 - 1) * ln t)) ->
  (forall t, 1 <= t -> c_abs (f t) <= B * (exp (- c0 * t) / t * exp (x1 * ln t))) ->
  exists I : C, c_improper_int_pos f I.
Proof.
  intros f c0 x0 x1 A B Hc0 Hx0 Hx1 HA HB Hcont Hdom0 Hdom1.
  assert (Hre_c : forall t, 0 < t -> continuity_pt (fun u => fst (f u)) t) by (intros t Ht; exact (proj1 (Hcont t Ht))).
  assert (Him_c : forall t, 0 < t -> continuity_pt (fun u => snd (f u)) t) by (intros t Ht; exact (proj2 (Hcont t Ht))).
  assert (Hcomp_le : forall z, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z).
  { intros [a b]; unfold c_abs, c_norm2; cbn [fst snd]; split;
      rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra. }
  assert (Hg0_c : forall t, 0 < t -> continuity_pt (fun u => A * exp ((x0 - 1) * ln u)) t).
  { intros t Ht. apply continuity_pt_scal, (continuity_pt_comp (fun u => (x0 - 1) * ln u) exp t);
      [apply continuity_pt_scal, continuity_pt_ln_pos; exact Ht
      | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]. }
  pose proof (improper_int_0_1_scale A _ (/ x0) (improper_int_0_1_power x0 Hx0)) as Hg0.
  destruct (improper_int_0_1_of_dom_sig _ _ _ Hre_c Hg0_c
              (fun t Ht => Rle_trans _ _ _ (proj1 (Hcomp_le (f t))) (Hdom0 t Ht)) Hg0) as [Ir0 HIr0].
  destruct (improper_int_0_1_of_dom_sig _ _ _ Him_c Hg0_c
              (fun t Ht => Rle_trans _ _ _ (proj2 (Hcomp_le (f t))) (Hdom0 t Ht)) Hg0) as [Ii0 HIi0].
  assert (Hx_pos : 0 < fst (x1, 0)) by (cbn [fst]; exact Hx1).
  destruct (gamma_mellin_exp c0 (x1, 0) (gamma_val (x1, 0) Hx_pos) Hc0 (gamma_val_spec (x1, 0) Hx_pos))
    as [[Gx0 [Gx1 [_ [HGx1 _]]]] _].
  cbn [fst snd] in HGx1.
  assert (Hg1_eq : forall t, 1 <= t ->
    B * fst (c_scale (exp (- c0 * t) / t) (r_cpow t (x1, 0))) = B * (exp (- c0 * t) / t * exp (x1 * ln t))).
  { intros t Ht; unfold c_scale; rewrite r_cpow_cartesian; cbn [fst snd]; rewrite Rmult_0_l, cos_0, Rmult_1_r; reflexivity. }
  assert (Hg1_int : improper_int_1_inf (fun t => B * (exp (- c0 * t) / t * exp (x1 * ln t))) (B * Gx1)).
  { pose proof (improper_int_1_inf_scale B _ _ HGx1) as Hsc.
    apply (improper_int_1_inf_ext _ _ (B * Gx1) Hg1_eq); [| exact Hsc].
    intros B0 HB0; constructor; apply continuity_implies_RiemannInt; [exact HB0 | intros t Ht].
    apply continuity_pt_scal, continuity_pt_mult.
    - unfold Rdiv; apply continuity_pt_mult;
        [apply (continuity_pt_comp (fun u => - c0 * u) exp t);
           [apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
           | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]
        | apply continuity_pt_inv_pos; lra].
    - apply (continuity_pt_comp (fun u => x1 * ln u) exp t);
        [apply continuity_pt_scal, continuity_pt_ln_pos; lra | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp]. }
  destruct (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => Hre_c t ltac:(lra))
              (fun t Ht => Rle_trans _ _ _ (proj1 (Hcomp_le (f t))) (Hdom1 t Ht)) Hg1_int) as [Ir1 HIr1].
  destruct (improper_int_1_inf_of_dom_sig _ _ _ (fun t Ht => Him_c t ltac:(lra))
              (fun t Ht => Rle_trans _ _ _ (proj2 (Hcomp_le (f t))) (Hdom1 t Ht)) Hg1_int) as [Ii1 HIi1].
  exists (Ir0 + Ir1, Ii0 + Ii1); split; cbn [fst snd];
    [exists Ir0, Ir1; split; [exact HIr0 | split; [exact HIr1 | reflexivity]]
    | exists Ii0, Ii1; split; [exact HIi0 | split; [exact HIi1 | reflexivity]]].
Qed.

Theorem mellin_theta0_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi -> 0 < fst s ->
  exists I : C, c_improper_int_pos (mellin_theta0_integrand q phi s) I.
Proof.
  intros q phi [x y] Hq Hprim Hx; cbn [fst snd] in Hx.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hc0 : 0 < PI / IZR q) by (apply Rdiv_lt_0_compat; assumption).
  apply (c_improper_int_pos_exists_dom (mellin_theta0_integrand q phi (x, y)) (PI / IZR q) (x / 2) (x / 2)
           (2 * IZR q) (2 * IZR q) Hc0 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)
           (fun t Ht => mellin_theta0_cont q phi (x, y) t Hq Ht)).
  - intros t [Ht0 Ht1]. unfold mellin_theta0_integrand.
    rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact Ht0).
    pose proof (theta0_tail_bound q phi t 0%nat Hq Hprim Ht0) as Htl.
    cbn [theta0_partial c_sum_from1 c_sum] in Htl.
    replace (c_sub (theta0_val q phi t) c_zero) with (theta0_val q phi t) in Htl
      by (destruct (theta0_val q phi t); unfold c_sub, c_zero; simpl; f_equal; ring).
    assert (Hg1 : gauss_kernel (t / IZR q) (INR 1) <= 1).
    { unfold gauss_kernel; rewrite <- exp_0; change (INR 1) with 1; left; apply exp_increasing; nra. }
    unfold s_half in *; cbn [fst] in *.
    assert (Hpw : / t * exp (x / 2 * ln t) = exp ((x / 2 - 1) * ln t)).
    { replace ((x / 2 - 1) * ln t) with (x / 2 * ln t + - ln t) by ring.
      rewrite exp_plus, exp_Ropp, exp_ln by exact Ht0. ring. }
    pose proof (exp_pos (x / 2 * ln t)). rewrite <- Hpw.
    assert (Hcab : 0 <= c_abs (theta0_val q phi t)) by (unfold c_abs; apply sqrt_pos).
    assert (Hth : c_abs (theta0_val q phi t) <= 2 * IZR q) by nra.
    assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht0).
    replace (/ t * (c_abs (theta0_val q phi t) * exp (x / 2 * ln t)))
      with (c_abs (theta0_val q phi t) * (/ t * exp (x / 2 * ln t))) by ring.
    apply Rmult_le_compat_r; [nra | exact Hth].
  - intros t Ht. unfold mellin_theta0_integrand.
    rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
    pose proof (theta0_tail_bound q phi t 0%nat Hq Hprim ltac:(lra)) as Htl.
    cbn [theta0_partial c_sum_from1 c_sum] in Htl.
    replace (c_sub (theta0_val q phi t) c_zero) with (theta0_val q phi t) in Htl
      by (destruct (theta0_val q phi t); unfold c_sub, c_zero; simpl; f_equal; ring).
    assert (Hg_eq : gauss_kernel (t / IZR q) (INR 1) = exp (- (PI / IZR q) * t))
      by (unfold gauss_kernel; change (INR 1) with 1; f_equal; field; lra).
    rewrite Hg_eq in Htl.
    unfold s_half; cbn [fst]. pose proof (exp_pos (x / 2 * ln t)). assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; lra).
    replace (/ t * (c_abs (theta0_val q phi t) * exp (x / 2 * ln t)))
      with (c_abs (theta0_val q phi t) * (/ t * exp (x / 2 * ln t))) by ring.
    eapply Rle_trans; [apply Rmult_le_compat_r; [nra | exact Htl] | unfold Rdiv; right; ring].
Qed.

Theorem mellin_theta1_exists : forall q phi s,
  (1 < q)%Z -> is_primitive_phase_char q phi -> 0 < fst s ->
  exists I : C, c_improper_int_pos (mellin_theta1_integrand q phi s) I.
Proof.
  intros q phi [x y] Hq Hprim Hx; cbn [fst snd] in Hx.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hc0 : 0 < PI / IZR q) by (apply Rdiv_lt_0_compat; assumption).
  set (B := 2 * IZR q + 16 * IZR q * sqrt (IZR q / (2 * PI))).
  assert (HB_nn : 0 <= B) by (unfold B; pose proof (sqrt_pos (IZR q / (2 * PI))); nra).
  apply (c_improper_int_pos_exists_dom (mellin_theta1_integrand q phi (x, y)) (PI / IZR q) (x / 2) ((x + 1) / 2)
           B B Hc0 ltac:(lra) ltac:(lra) HB_nn HB_nn
           (fun t Ht => mellin_theta1_cont q phi (x, y) t Hq Ht)).
  - intros t [Ht0 Ht1]. unfold mellin_theta1_integrand, s_odd_half.
    rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact Ht0).
    pose proof (theta1_tail_bound q phi t 0%nat Hq Hprim Ht0) as Htl.
    cbn [theta1_partial c_sum_from1 c_sum] in Htl.
    replace (c_sub (theta1_val q phi t) c_zero) with (theta1_val q phi t) in Htl
      by (destruct (theta1_val q phi t); unfold c_sub, c_zero; simpl; f_equal; ring).
    assert (Hg1 : gauss_kernel (t / IZR q) (INR 1) <= 1).
    { unfold gauss_kernel; rewrite <- exp_0; change (INR 1) with 1; left; apply exp_increasing; nra. }
    assert (Hsq1 : 1 <= / sqrt t).
    { assert (Hsqt : 0 < sqrt t <= 1).
      { split; [apply sqrt_lt_R0; exact Ht0 |].
        rewrite <- sqrt_1; destruct Ht1 as [Hl | ->]; [left; apply sqrt_lt_1_alt; lra | right; reflexivity]. }
      apply Rmult_le_reg_l with (sqrt t); [lra | rewrite Rinv_r; lra]. }
    change (INR 1) with 1 in Htl.
    pose proof (sqrt_pos (IZR q / (2 * PI))); pose proof (gauss_kernel_nonneg (t / IZR q) 1).
    assert (Hinv_sq : 0 < / sqrt t) by (apply Rinv_0_lt_compat, sqrt_lt_R0; exact Ht0).
    assert (H1_t : 2 * IZR q * 1 * gauss_kernel (t / IZR q) 1 <= 2 * IZR q * / sqrt t).
    { apply Rle_trans with (2 * IZR q).
      - apply Rle_trans with (2 * IZR q * 1 * 1); [apply Rmult_le_compat_l; [lra | exact Hg1] | lra].
      - replace (2 * IZR q) with (2 * IZR q * 1) at 1 by ring.
        apply Rmult_le_compat_l; [lra | exact Hsq1]. }
    assert (H2_t : 16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t * gauss_kernel (t / IZR q) 1 <=
                   16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t).
    { rewrite <- (Rmult_1_r (16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t)) at 2.
      apply Rmult_le_compat_l; [repeat apply Rmult_le_pos; lra | exact Hg1]. }
    assert (Hth : c_abs (theta1_val q phi t) <= B * / sqrt t).
    { replace (B * / sqrt t) with (2 * IZR q * / sqrt t + 16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t) by (unfold B; ring).
      lra. }
    rewrite sqrt_exp_half_ln, <- exp_Ropp in Hth by exact Ht0.
    cbn [fst].
    replace (B * exp ((x / 2 - 1) * ln t))
      with (/ t * (B * exp (- ((1 / 2) * ln t)) * exp ((x + 1) / 2 * ln t))).
    + apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact Ht0 |].
      apply Rmult_le_compat_r; [left; apply exp_pos | exact Hth].
    + replace ((x / 2 - 1) * ln t) with (- ((1 / 2) * ln t) + (x + 1) / 2 * ln t + - ln t) by field.
      rewrite !exp_plus, !exp_Ropp, exp_ln by exact Ht0. ring.
  - intros t Ht. unfold mellin_theta1_integrand, s_odd_half.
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
    cbn [fst]. pose proof (exp_pos ((x + 1) / 2 * ln t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; lra).
    replace (/ t * (c_abs (theta1_val q phi t) * exp ((x + 1) / 2 * ln t)))
      with (c_abs (theta1_val q phi t) * (/ t * exp ((x + 1) / 2 * ln t))) by ring.
    eapply Rle_trans; [apply Rmult_le_compat_r; [nra | exact Hth] | unfold Rdiv; right; ring].
Qed.
