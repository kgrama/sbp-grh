(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao3a_TwistedMellinL.v — Twisted Mellin-L Integral Identities on Re(s) > 0
    (P87 composed analysis series, strictly below P108/P117).

    Composes [P85g3_ImproperPosIntegral], [P85l1_GammaIntegral],
    [P85m2_MellinEta], [P87an1_ComplexPrimitiveCylCore], and
    [P87ao2_TwistedThetaModular] to prove:
      1. Existence of Mellin transforms [mellin_theta0_exists] and
         [mellin_theta1_exists] for ALL [(1 < q)%Z] and [0 < Re(s)].
      2. Termwise and full Mellin-L identities [mellin_theta0_identity] and
         [mellin_theta1_identity] on [0 < Re(s)].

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

(** ========================================================================= *)
(** 2. TERMWISE & FULL MELLIN-L IDENTITIES ON Re(s) > 0                       *)
(** ========================================================================= *)

Lemma r_cpow_pi_q_term : forall q s n,
  (1 < q)%Z -> (1 <= n)%nat ->
  r_cpow (PI * INR n * INR n / IZR q) (- fst s, - snd s) =
  c_mul (pi_q_cpow_neg q s) (r_cpow (INR n * INR n) (- fst s, - snd s)).
Proof.
  intros q s n Hq Hn.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  replace (PI * INR n * INR n / IZR q) with ((PI / IZR q) * (INR n * INR n)) by (field; lra).
  apply r_cpow_mul_base; [apply Rdiv_lt_0_compat; assumption | nra].
Qed.

Lemma r_cpow_n2_half : forall n s,
  (1 <= n)%nat ->
  r_cpow (INR n * INR n) (- fst (s_half s), - snd (s_half s)) = nat_cpow_neg n s.
Proof.
  intros n [x y] Hn.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  rewrite <- r_cpow_nat_neg by exact Hn.
  unfold r_cpow, s_half; cbn [fst snd].
  rewrite ln_mult by exact HnR.
  f_equal; field.
Qed.

Lemma r_cpow_n2_odd_half : forall n s,
  (1 <= n)%nat ->
  c_scale (INR n) (r_cpow (INR n * INR n) (- fst (s_odd_half s), - snd (s_odd_half s))) = nat_cpow_neg n s.
Proof.
  intros n [x y] Hn.
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  rewrite <- r_cpow_nat_neg by exact Hn.
  rewrite !r_cpow_cartesian. unfold s_odd_half, c_scale; cbn [fst snd].
  rewrite ln_mult by exact HnR.
  replace (- ((x + 1) / 2) * (ln (INR n) + ln (INR n))) with (- ln (INR n) + - x * ln (INR n)) by field.
  replace (- (y / 2) * (ln (INR n) + ln (INR n))) with (- y * ln (INR n)) by field.
  rewrite exp_plus, exp_Ropp, exp_ln by exact HnR.
  f_equal; field; lra.
Qed.

Lemma mellin_theta0_partial_eq : forall N q phi s G,
  (1 < q)%Z ->
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_improper_int_pos
    (fun t => c_scale (/ t) (c_mul (theta0_partial q phi t N) (r_cpow t (s_half s))))
    (c_mul (pi_q_cpow_neg q (s_half s)) (c_mul G (dirichlet_L_partial (phase_char_cyl q phi) s N))).
Proof.
  intros N q phi s G Hq HG.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  induction N as [| k IH].
  - unfold theta0_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
    replace (c_mul (pi_q_cpow_neg q (s_half s)) (c_mul G c_zero)) with c_zero
      by (destruct (pi_q_cpow_neg q (s_half s)), G; unfold c_mul, c_zero; simpl; f_equal; ring).
    apply c_improper_int_pos_zero; intros t; unfold c_scale, c_mul, c_zero; simpl; f_equal; ring.
  - unfold theta0_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
    assert (Hc_pos : 0 < PI * INR (S k) * INR (S k) / IZR q).
    { apply Rdiv_lt_0_compat; [pose proof (pos_INR k); rewrite S_INR; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra] | exact HqR]. }
    pose proof (gamma_mellin_exp (PI * INR (S k) * INR (S k) / IZR q) (s_half s) G Hc_pos HG) as Hterm.
    pose proof (c_improper_int_pos_cmul (phase_char_c q phi (Z.of_nat (S k))) _ _ Hterm) as Hterm_c.
    pose proof (c_improper_int_pos_add _ _ _ _ IH Hterm_c) as Hadd.
    assert (Hval : c_add (c_mul (pi_q_cpow_neg q (s_half s)) (c_mul G (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k)))
                         (c_mul (phase_char_c q phi (Z.of_nat (S k))) (c_mul (r_cpow (PI * INR (S k) * INR (S k) / IZR q) (- fst (s_half s), - snd (s_half s))) G)) =
                   c_mul (pi_q_cpow_neg q (s_half s))
                         (c_mul G (c_add (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k)
                                         (c_mul (cyl_decode (phase_char_cyl q phi (S k))) (nat_cpow_neg (S k) s))))).
    { rewrite r_cpow_pi_q_term, r_cpow_n2_half, phase_char_cyl_decode by (assumption || lia).
      destruct (pi_q_cpow_neg q (s_half s)), G,
               (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k),
               (nat_cpow_neg (S k) s).
      unfold phase_char_c, c_add, c_mul; cbn [fst snd]; f_equal; ring. }
    rewrite Hval in Hadd.
    apply (c_improper_int_pos_ext_cont
             (fun t => c_add (c_scale (/ t) (c_mul (c_sum (fun j => c_scale (gauss_kernel (t / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k) (r_cpow t (s_half s))))
                             (c_mul (phase_char_c q phi (Z.of_nat (S k))) (c_scale (exp (- (PI * INR (S k) * INR (S k) / IZR q) * t) / t) (r_cpow t (s_half s)))))
             _ _); [| | exact Hadd].
    + intros t Ht; unfold gauss_kernel.
      replace (- (PI * INR (S k) * INR (S k) / IZR q) * t)
        with (- PI * (t / IZR q) * INR (S k) * INR (S k)) by (field; lra).
      destruct (c_sum (fun j => c_scale (exp (- PI * (t / IZR q) * INR (S j) * INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k),
               (phase_char_c q phi (Z.of_nat (S k))), (r_cpow t (s_half s));
        unfold c_add, c_mul, c_scale, Rdiv; simpl; f_equal; ring.
    + intros t Ht; apply c_scale_mul_cont; [exact Ht |].
      destruct (c_sum_cont_gen (fun j u => c_scale (gauss_kernel (u / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k t)
        as [IHr IHi];
        [intros j; unfold c_scale, phase_char_c; cbn [fst snd];
         split; (apply continuity_pt_mult; [apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]) |].
      unfold c_add, c_scale; cbn [fst snd].
      split; apply continuity_pt_plus;
        [exact IHr
        | apply continuity_pt_mult; [apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]
        | exact IHi
        | apply continuity_pt_mult; [apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]].
Qed.

Lemma mellin_theta1_partial_eq : forall N q phi s G,
  (1 < q)%Z ->
  c_improper_int_pos (gamma_integrand (s_odd_half s)) G ->
  c_improper_int_pos
    (fun t => c_scale (/ t) (c_mul (theta1_partial q phi t N) (r_cpow t (s_odd_half s))))
    (c_mul (pi_q_cpow_neg q (s_odd_half s)) (c_mul G (dirichlet_L_partial (phase_char_cyl q phi) s N))).
Proof.
  intros N q phi s G Hq HG.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  induction N as [| k IH].
  - unfold theta1_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1; cbn [c_sum].
    replace (c_mul (pi_q_cpow_neg q (s_odd_half s)) (c_mul G c_zero)) with c_zero
      by (destruct (pi_q_cpow_neg q (s_odd_half s)), G; unfold c_mul, c_zero; simpl; f_equal; ring).
    apply c_improper_int_pos_zero; intros t; unfold c_scale, c_mul, c_zero; simpl; f_equal; ring.
  - unfold theta1_partial, dirichlet_L_partial, dirichlet_partial, c_sum_from1 in *; cbn [c_sum].
    assert (Hc_pos : 0 < PI * INR (S k) * INR (S k) / IZR q).
    { apply Rdiv_lt_0_compat; [pose proof (pos_INR k); rewrite S_INR; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra] | exact HqR]. }
    pose proof (gamma_mellin_exp (PI * INR (S k) * INR (S k) / IZR q) (s_odd_half s) G Hc_pos HG) as Hterm.
    pose proof (c_improper_int_pos_cmul (c_scale (INR (S k)) (phase_char_c q phi (Z.of_nat (S k)))) _ _ Hterm) as Hterm_c.
    pose proof (c_improper_int_pos_add _ _ _ _ IH Hterm_c) as Hadd.
    assert (Hval : c_add (c_mul (pi_q_cpow_neg q (s_odd_half s)) (c_mul G (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k)))
                         (c_mul (c_scale (INR (S k)) (phase_char_c q phi (Z.of_nat (S k))))
                                (c_mul (r_cpow (PI * INR (S k) * INR (S k) / IZR q) (- fst (s_odd_half s), - snd (s_odd_half s))) G)) =
                   c_mul (pi_q_cpow_neg q (s_odd_half s))
                         (c_mul G (c_add (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k)
                                         (c_mul (cyl_decode (phase_char_cyl q phi (S k))) (nat_cpow_neg (S k) s))))).
    { rewrite r_cpow_pi_q_term, <- (r_cpow_n2_odd_half (S k) s ltac:(lia)), phase_char_cyl_decode by (assumption || lia).
      destruct (pi_q_cpow_neg q (s_odd_half s)), G,
               (c_sum (fun n => c_mul (cyl_decode (phase_char_cyl q phi (S n))) (nat_cpow_neg (S n) s)) k),
               (r_cpow (INR (S k) * INR (S k)) (- fst (s_odd_half s), - snd (s_odd_half s))).
      unfold phase_char_c, c_add, c_mul, c_scale; cbn [fst snd]; f_equal; ring. }
    rewrite Hval in Hadd.
    apply (c_improper_int_pos_ext_cont
             (fun t => c_add (c_scale (/ t) (c_mul (c_sum (fun j => c_scale (INR (S j) * gauss_kernel (t / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k) (r_cpow t (s_odd_half s))))
                             (c_mul (c_scale (INR (S k)) (phase_char_c q phi (Z.of_nat (S k)))) (c_scale (exp (- (PI * INR (S k) * INR (S k) / IZR q) * t) / t) (r_cpow t (s_odd_half s)))))
             _ _); [| | exact Hadd].
    + intros t Ht; unfold gauss_kernel.
      replace (- (PI * INR (S k) * INR (S k) / IZR q) * t)
        with (- PI * (t / IZR q) * INR (S k) * INR (S k)) by (field; lra).
      destruct (c_sum (fun j => c_scale (INR (S j) * exp (- PI * (t / IZR q) * INR (S j) * INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k),
               (phase_char_c q phi (Z.of_nat (S k))), (r_cpow t (s_odd_half s));
        unfold c_add, c_mul, c_scale, Rdiv; simpl; f_equal; ring.
    + intros t Ht; apply c_scale_mul_cont; [exact Ht |].
      destruct (c_sum_cont_gen (fun j u => c_scale (INR (S j) * gauss_kernel (u / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k t)
        as [IHr IHi];
        [intros j; unfold c_scale, phase_char_c; cbn [fst snd];
         split; (apply continuity_pt_mult; [apply continuity_pt_scal, gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]) |].
      unfold c_add, c_scale; cbn [fst snd].
      split; apply continuity_pt_plus;
        [exact IHr
        | apply continuity_pt_mult; [apply continuity_pt_scal, gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]
        | exact IHi
        | apply continuity_pt_mult; [apply continuity_pt_scal, gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]].
Qed.

Lemma c_lim_eq_of_radial_tail : forall (u : nat -> C) (I Cfac L : C) x K,
  0 < x -> 0 <= K ->
  (forall N : nat, c_abs (c_sub I (c_mul Cfac (u N))) <= K * radial_decay x N) ->
  c_lim u L ->
  I = c_mul Cfac L.
Proof.
  intros u [Ir Ii] Cfac L x K Hx HK Htail HL.
  assert (Hlim1 : c_lim (fun N => c_mul Cfac (u N)) (Ir, Ii)).
  { assert (Hcomp : forall z, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z).
    { intros [a b]; unfold c_abs, c_norm2; cbn [fst snd]; split;
        rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra. }
    split; intros eps Heps;
      destruct (radial_decay_cv_0 x Hx (eps / (K + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN];
      exists N; intros n Hn;
      pose proof (HN n Hn) as Hrn; unfold R_dist in *;
      rewrite Rminus_0_r, Rabs_pos_eq in Hrn by (unfold radial_decay; left; apply exp_pos);
      pose proof (Htail n) as Htn;
      pose proof (radial_decay_nonneg x n);
      [pose proof (proj1 (Hcomp (c_sub (Ir, Ii) (c_mul Cfac (u n))))) as Hc
      | pose proof (proj2 (Hcomp (c_sub (Ir, Ii) (c_mul Cfac (u n))))) as Hc];
      pose proof (Rle_trans _ _ _ Hc Htn) as Hce;
      unfold c_sub in Hce; cbn [fst snd] in Hce; rewrite Rabs_minus_sym in Hce;
      assert (Hlt : K * radial_decay x n < (K + 1) * (eps / (K + 1))) by nra;
      replace ((K + 1) * (eps / (K + 1))) with eps in Hlt by (field; lra); cbn [fst snd]; lra. }
  exact (c_lim_unique (fun N => c_mul Cfac (u N)) (Ir, Ii) (c_mul Cfac L) Hlim1 (c_lim_mul_l u Cfac L HL)).
Qed.

Lemma gamma_real_nonneg : forall x Gx Gxi,
  0 < x ->
  c_improper_int_pos (gamma_integrand (x, 0)) (Gx, Gxi) ->
  0 <= Gx.
Proof.
  intros x Gx Gxi Hx [HGx _]; cbn [fst] in HGx.
  destruct (Rle_lt_dec 0 Gx) as [Hle | Hgt]; [exact Hle | exfalso].
  pose proof (improper_int_pos_bound (fun _ => 0) (fun t => fst (gamma_integrand (x, 0) t)) 0 Gx
                ltac:(intros t Ht; unfold gamma_integrand, c_scale; rewrite r_cpow_cartesian; cbn [fst snd];
                      rewrite Rmult_0_l, cos_0, Rabs_R0; pose proof (exp_pos (- t)); pose proof (exp_pos (x * ln t));
                      assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht); unfold Rdiv; repeat apply Rmult_le_pos; lra)
                zero_improper_int_pos HGx) as Hbd.
  rewrite Rabs_R0 in Hbd; lra.
Qed.

Lemma c_improper_int_pos_diff_bound : forall f g h Lf Lg B,
  c_improper_int_pos f Lf ->
  c_improper_int_pos g Lg ->
  improper_int_pos h B ->
  (forall t, 0 < t -> c_abs (c_sub (f t) (g t)) <= h t) ->
  c_abs (c_sub Lf Lg) <= 2 * B.
Proof.
  intros f g h [fr fi] [gr gi] B [Hfr Hfi] [Hgr Hgi] Hh Hdom; cbn [fst snd] in *.
  assert (Hcomp : forall z, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z).
  { intros [a b]; unfold c_abs, c_norm2; cbn [fst snd]; split;
      rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra. }
  pose proof (improper_int_pos_add _ _ fr (- 1 * gr) Hfr (improper_int_pos_scale (- 1) _ _ Hgr)) as Hdr.
  pose proof (improper_int_pos_add _ _ fi (- 1 * gi) Hfi (improper_int_pos_scale (- 1) _ _ Hgi)) as Hdi.
  replace (fr + - 1 * gr) with (fr - gr) in Hdr by ring.
  replace (fi + - 1 * gi) with (fi - gi) in Hdi by ring.
  assert (Hre : Rabs (fr - gr) <= B).
  { eapply improper_int_pos_bound; [| exact Hdr | exact Hh].
    intros t Ht; pose proof (proj1 (Hcomp (c_sub (f t) (g t)))) as Hc; pose proof (Hdom t Ht) as Hd.
    pose proof (Rle_trans _ _ _ Hc Hd) as Hle.
    unfold c_sub in Hle; cbn [fst] in Hle.
    eapply Rle_trans; [| exact Hle]; right; f_equal; ring. }
  assert (Him : Rabs (fi - gi) <= B).
  { eapply improper_int_pos_bound; [| exact Hdi | exact Hh].
    intros t Ht; pose proof (proj2 (Hcomp (c_sub (f t) (g t)))) as Hc; pose proof (Hdom t Ht) as Hd.
    pose proof (Rle_trans _ _ _ Hc Hd) as Hle.
    unfold c_sub in Hle; cbn [snd] in Hle.
    eapply Rle_trans; [| exact Hle]; right; f_equal; ring. }
  eapply Rle_trans; [apply c_abs_le_re_im |].
  unfold c_sub; cbn [fst snd]; lra.
Qed.

Theorem mellin_theta0_identity : forall q phi s G L,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  0 < fst s ->
  c_improper_int_pos (gamma_integrand (s_half s)) G ->
  c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
  c_improper_int_pos (mellin_theta0_integrand q phi s)
    (c_mul (pi_q_cpow_neg q (s_half s)) (c_mul G L)).
Proof.
  intros q phi [x y] G L Hq Hprim Hx HG HL; cbn [fst snd] in Hx.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  destruct (mellin_theta0_exists q phi (x, y) Hq Hprim Hx) as [[Ir Ii] HI].
  destruct (gamma_val_sig (s_half (x, 0)) ltac:(unfold s_half; simpl; lra)) as [[Gx Gxi] HGx_full].
  pose proof (gamma_real_nonneg (x / 2) Gx Gxi ltac:(lra)
                ltac:(unfold s_half in HGx_full; cbn [fst snd] in HGx_full; replace (0 / 2) with 0 in HGx_full by field; exact HGx_full)) as HGx_nn.
  destruct HGx_full as [HGx HGxi]; cbn [fst snd] in HGx, HGxi.
  set (Cfac := c_mul (pi_q_cpow_neg q (s_half (x, y))) G).
  set (K := 2 * IZR q * exp (- x / 2 * ln (PI / IZR q)) * Gx).
  assert (HK_nn : 0 <= K) by (unfold K; pose proof (exp_pos (- x / 2 * ln (PI / IZR q))); repeat apply Rmult_le_pos; lra).
  assert (Heq : (Ir, Ii) = c_mul Cfac L).
  { apply (c_lim_eq_of_radial_tail (dirichlet_L_partial (phase_char_cyl q phi) (x, y)) (Ir, Ii) Cfac L x (2 * K) Hx ltac:(lra));
      [| exact HL].
    intros N.
    pose proof (mellin_theta0_partial_eq N q phi (x, y) G Hq HG) as Hpr.
    assert (Hassoc : c_mul (pi_q_cpow_neg q (s_half (x, y))) (c_mul G (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N)) =
                     c_mul Cfac (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N))
      by (unfold Cfac; destruct (pi_q_cpow_neg q (s_half (x, y))), G, (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N);
          unfold c_mul; simpl; f_equal; ring).
    rewrite Hassoc in Hpr.
    set (cN := PI * INR (S N) * INR (S N) / IZR q).
    assert (HcN : 0 < cN) by (unfold cN; apply Rdiv_lt_0_compat; [pose proof (pos_INR N); rewrite S_INR; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra] | exact HqR]).
    pose proof (gamma_mellin_exp cN (s_half (x, 0)) (Gx, Gxi) HcN (conj HGx HGxi)) as [Hmaj _].
    pose proof (improper_int_pos_scale (2 * IZR q) _ _ Hmaj) as Hmaj_sc.
    assert (Hmaj_val : 2 * IZR q * fst (c_mul (r_cpow cN (- fst (s_half (x, 0)), - snd (s_half (x, 0)))) (Gx, Gxi)) =
                       K * radial_decay x N).
    { replace cN with ((PI / IZR q) * (INR (S N) * INR (S N))) by (unfold cN; field; lra).
      rewrite r_cpow_mul_base by (apply Rdiv_lt_0_compat; [assumption | assumption] || (pose proof (lt_0_INR (S N) ltac:(lia)); nra)).
      rewrite r_cpow_n2_half, <- r_cpow_nat_neg by lia.
      unfold pi_q_cpow_neg, s_half, radial_decay, c_mul; rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (- (x / 2) * ln (PI / IZR q)) with (- x / 2 * ln (PI / IZR q)) by field.
      replace (- (0 / 2) * ln (PI / IZR q)) with 0 by field.
      replace (- 0 * ln (INR (S N))) with 0 by ring.
      rewrite !cos_0, !sin_0. unfold K; ring. }
    rewrite Hmaj_val in Hmaj_sc.
    replace (2 * K * radial_decay x N) with (2 * (K * radial_decay x N)) by ring.
    eapply (c_improper_int_pos_diff_bound _ _ _ _ _ _ HI Hpr Hmaj_sc).
    intros t Ht.
    replace (c_sub (mellin_theta0_integrand q phi (x, y) t)
                   (c_scale (/ t) (c_mul (theta0_partial q phi t N) (r_cpow t (s_half (x, y))))))
      with (c_scale (/ t) (c_mul (c_sub (theta0_val q phi t) (theta0_partial q phi t N)) (r_cpow t (s_half (x, y)))))
      by (unfold mellin_theta0_integrand; destruct (theta0_val q phi t), (theta0_partial q phi t N), (r_cpow t (s_half (x, y)));
          unfold c_scale, c_mul, c_sub; simpl; f_equal; ring).
    rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact Ht).
    pose proof (theta0_tail_bound q phi t N Hq Hprim Ht) as Htb.
    assert (Hg_eq : gauss_kernel (t / IZR q) (INR (S N)) = exp (- cN * t))
      by (unfold gauss_kernel, cN; f_equal; field; lra).
    rewrite Hg_eq in Htb.
    unfold c_scale, s_half; rewrite r_cpow_cartesian; cbn [fst snd].
    replace (0 / 2 * ln t) with 0 by field; rewrite cos_0, Rmult_1_r.
    pose proof (exp_pos (x / 2 * ln t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
    replace (/ t * (c_abs (c_sub (theta0_val q phi t) (theta0_partial q phi t N)) * exp (x / 2 * ln t)))
      with (c_abs (c_sub (theta0_val q phi t) (theta0_partial q phi t N)) * (/ t * exp (x / 2 * ln t))) by ring.
    eapply Rle_trans; [apply Rmult_le_compat_r; [nra | exact Htb] | unfold Rdiv; right; ring]. }
  assert (Hassoc_L : c_mul (pi_q_cpow_neg q (s_half (x, y))) (c_mul G L) = c_mul Cfac L)
    by (unfold Cfac; destruct (pi_q_cpow_neg q (s_half (x, y))), G, L; unfold c_mul; simpl; f_equal; ring).
  rewrite Hassoc_L, <- Heq; exact HI.
Qed.

Theorem mellin_theta1_identity : forall q phi s G L,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  0 < fst s ->
  c_improper_int_pos (gamma_integrand (s_odd_half s)) G ->
  c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L ->
  c_improper_int_pos (mellin_theta1_integrand q phi s)
    (c_mul (pi_q_cpow_neg q (s_odd_half s)) (c_mul G L)).
Proof.
  intros q phi [x y] G L Hq Hprim Hx HG HL; cbn [fst snd] in Hx.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  destruct (mellin_theta1_exists q phi (x, y) Hq Hprim Hx) as [[Ir Ii] HI].
  destruct (gamma_val_sig (s_odd_half (x, 0)) ltac:(unfold s_odd_half; simpl; lra)) as [[Gx1 Gx1i] HGx1_full].
  pose proof (gamma_real_nonneg ((x + 1) / 2) Gx1 Gx1i ltac:(lra)
                ltac:(unfold s_odd_half in HGx1_full; cbn [fst snd] in HGx1_full; replace (0 / 2) with 0 in HGx1_full by field; exact HGx1_full)) as HGx1_nn.
  destruct HGx1_full as [HGx1 HGx1i]; cbn [fst snd] in HGx1, HGx1i.
  destruct (gamma_val_sig (s_half (x, 0)) ltac:(unfold s_half; simpl; lra)) as [[Gx0 Gx0i] HGx0_full].
  pose proof (gamma_real_nonneg (x / 2) Gx0 Gx0i ltac:(lra)
                ltac:(unfold s_half in HGx0_full; cbn [fst snd] in HGx0_full; replace (0 / 2) with 0 in HGx0_full by field; exact HGx0_full)) as HGx0_nn.
  destruct HGx0_full as [HGx0 HGx0i]; cbn [fst snd] in HGx0, HGx0i.
  set (Cfac := c_mul (pi_q_cpow_neg q (s_odd_half (x, y))) G).
  set (K1 := 2 * IZR q * exp (- (x + 1) / 2 * ln (PI / IZR q)) * Gx1).
  set (K2 := 16 * IZR q * sqrt (IZR q / (2 * PI)) * exp (- x / 2 * ln (PI / IZR q)) * Gx0).
  assert (HK_nn : 0 <= K1 + K2).
  { unfold K1, K2; pose proof (exp_pos (- (x + 1) / 2 * ln (PI / IZR q)));
      pose proof (exp_pos (- x / 2 * ln (PI / IZR q))); pose proof (sqrt_pos (IZR q / (2 * PI)));
      apply Rplus_le_le_0_compat; repeat apply Rmult_le_pos; lra. }
  assert (Heq : (Ir, Ii) = c_mul Cfac L).
  { apply (c_lim_eq_of_radial_tail (dirichlet_L_partial (phase_char_cyl q phi) (x, y)) (Ir, Ii) Cfac L x (2 * (K1 + K2)) Hx ltac:(lra));
      [| exact HL].
    intros N.
    pose proof (mellin_theta1_partial_eq N q phi (x, y) G Hq HG) as Hpr.
    assert (Hassoc : c_mul (pi_q_cpow_neg q (s_odd_half (x, y))) (c_mul G (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N)) =
                     c_mul Cfac (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N))
      by (unfold Cfac; destruct (pi_q_cpow_neg q (s_odd_half (x, y))), G, (dirichlet_L_partial (phase_char_cyl q phi) (x, y) N);
          unfold c_mul; simpl; f_equal; ring).
    rewrite Hassoc in Hpr.
    set (cN := PI * INR (S N) * INR (S N) / IZR q).
    assert (HcN : 0 < cN) by (unfold cN; apply Rdiv_lt_0_compat; [pose proof (pos_INR N); rewrite S_INR; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra] | exact HqR]).
    pose proof (gamma_mellin_exp cN (s_odd_half (x, 0)) (Gx1, Gx1i) HcN (conj HGx1 HGx1i)) as [Hmaj1 _].
    pose proof (gamma_mellin_exp cN (s_half (x, 0)) (Gx0, Gx0i) HcN (conj HGx0 HGx0i)) as [Hmaj2 _].
    pose proof (improper_int_pos_scale (2 * IZR q * INR (S N)) _ _ Hmaj1) as Hm1.
    pose proof (improper_int_pos_scale (16 * IZR q * sqrt (IZR q / (2 * PI))) _ _ Hmaj2) as Hm2.
    pose proof (improper_int_pos_add _ _ _ _ Hm1 Hm2) as Hmaj_sum.
    assert (Hm1_val : 2 * IZR q * INR (S N) * fst (c_mul (r_cpow cN (- fst (s_odd_half (x, 0)), - snd (s_odd_half (x, 0)))) (Gx1, Gx1i)) =
                      K1 * radial_decay x N).
    { replace cN with ((PI / IZR q) * (INR (S N) * INR (S N))) by (unfold cN; field; lra).
      rewrite r_cpow_mul_base by (apply Rdiv_lt_0_compat; [assumption | assumption] || (pose proof (lt_0_INR (S N) ltac:(lia)); nra)).
      assert (Hmul_n : c_scale (INR (S N)) (c_mul (pi_q_cpow_neg q (s_odd_half (x, 0))) (r_cpow (INR (S N) * INR (S N)) (- fst (s_odd_half (x, 0)), - snd (s_odd_half (x, 0))))) =
                       c_mul (pi_q_cpow_neg q (s_odd_half (x, 0))) (nat_cpow_neg (S N) (x, 0))).
      { rewrite c_scale_mul_assoc, r_cpow_n2_odd_half by lia; reflexivity. }
      change (r_cpow (PI / IZR q) (- fst (s_odd_half (x, 0)), - snd (s_odd_half (x, 0))))
        with (pi_q_cpow_neg q (s_odd_half (x, 0))).
      replace (2 * IZR q * INR (S N) * fst (c_mul (c_mul (pi_q_cpow_neg q (s_odd_half (x, 0))) (r_cpow (INR (S N) * INR (S N)) (- fst (s_odd_half (x, 0)), - snd (s_odd_half (x, 0))))) (Gx1, Gx1i)))
        with (2 * IZR q * fst (c_mul (c_mul (pi_q_cpow_neg q (s_odd_half (x, 0))) (nat_cpow_neg (S N) (x, 0))) (Gx1, Gx1i)))
        by (rewrite <- Hmul_n; destruct (c_mul (pi_q_cpow_neg q (s_odd_half (x, 0))) (r_cpow (INR (S N) * INR (S N)) (- fst (s_odd_half (x, 0)), - snd (s_odd_half (x, 0)))));
            unfold c_scale, c_mul; simpl; ring).
      rewrite <- r_cpow_nat_neg by lia.
      unfold pi_q_cpow_neg, s_odd_half, radial_decay, c_mul; rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (- ((x + 1) / 2) * ln (PI / IZR q)) with (- (x + 1) / 2 * ln (PI / IZR q)) by field.
      replace (- (0 / 2) * ln (PI / IZR q)) with 0 by field.
      replace (- 0 * ln (INR (S N))) with 0 by ring.
      rewrite !cos_0, !sin_0. unfold K1; ring. }
    assert (Hm2_val : 16 * IZR q * sqrt (IZR q / (2 * PI)) * fst (c_mul (r_cpow cN (- fst (s_half (x, 0)), - snd (s_half (x, 0)))) (Gx0, Gx0i)) =
                      K2 * radial_decay x N).
    { replace cN with ((PI / IZR q) * (INR (S N) * INR (S N))) by (unfold cN; field; lra).
      rewrite r_cpow_mul_base by (apply Rdiv_lt_0_compat; [assumption | assumption] || (pose proof (lt_0_INR (S N) ltac:(lia)); nra)).
      rewrite r_cpow_n2_half, <- r_cpow_nat_neg by lia.
      unfold pi_q_cpow_neg, s_half, radial_decay, c_mul; rewrite !r_cpow_cartesian; cbn [fst snd].
      replace (- (x / 2) * ln (PI / IZR q)) with (- x / 2 * ln (PI / IZR q)) by field.
      replace (- (0 / 2) * ln (PI / IZR q)) with 0 by field.
      replace (- 0 * ln (INR (S N))) with 0 by ring.
      rewrite !cos_0, !sin_0. unfold K2; ring. }
    rewrite Hm1_val, Hm2_val in Hmaj_sum.
    replace (K1 * radial_decay x N + K2 * radial_decay x N) with ((K1 + K2) * radial_decay x N) in Hmaj_sum by ring.
    replace (2 * (K1 + K2) * radial_decay x N) with (2 * ((K1 + K2) * radial_decay x N)) by ring.
    eapply (c_improper_int_pos_diff_bound _ _ _ _ _ _ HI Hpr Hmaj_sum).
    intros t Ht.
    replace (c_sub (mellin_theta1_integrand q phi (x, y) t)
                   (c_scale (/ t) (c_mul (theta1_partial q phi t N) (r_cpow t (s_odd_half (x, y))))))
      with (c_scale (/ t) (c_mul (c_sub (theta1_val q phi t) (theta1_partial q phi t N)) (r_cpow t (s_odd_half (x, y)))))
      by (unfold mellin_theta1_integrand; destruct (theta1_val q phi t), (theta1_partial q phi t N), (r_cpow t (s_odd_half (x, y)));
          unfold c_scale, c_mul, c_sub; simpl; f_equal; ring).
    rewrite c_abs_scale, c_abs_mul, r_cpow_abs, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact Ht).
    pose proof (theta1_tail_bound q phi t N Hq Hprim Ht) as Htb.
    assert (Hg_eq : gauss_kernel (t / IZR q) (INR (S N)) = exp (- cN * t))
      by (unfold gauss_kernel, cN; f_equal; field; lra).
    rewrite Hg_eq in Htb.
    unfold c_scale, s_odd_half, s_half; rewrite !r_cpow_cartesian; cbn [fst snd].
    replace (0 / 2 * ln t) with 0 by field; rewrite !cos_0, !Rmult_1_r.
    assert (Hsq_pow : / sqrt t * exp ((x + 1) / 2 * ln t) = exp (x / 2 * ln t)).
    { rewrite sqrt_exp_half_ln, <- exp_Ropp, <- exp_plus by exact Ht.
      f_equal; field. }
    pose proof (exp_pos ((x + 1) / 2 * ln t)); assert (Hi : 0 < / t) by (apply Rinv_0_lt_compat; exact Ht).
    assert (H1 : c_abs (c_sub (theta1_val q phi t) (theta1_partial q phi t N)) * (/ t * exp ((x + 1) / 2 * ln t)) <=
                 (2 * IZR q * INR (S N) * exp (- cN * t) + 16 * IZR q * sqrt (IZR q / (2 * PI)) * (/ sqrt t) * exp (- cN * t)) *
                 (/ t * exp ((x + 1) / 2 * ln t)))
      by (apply Rmult_le_compat_r; [nra | exact Htb]).
    replace (/ t * (c_abs (c_sub (theta1_val q phi t) (theta1_partial q phi t N)) * exp ((x + 1) / 2 * ln t)))
      with (c_abs (c_sub (theta1_val q phi t) (theta1_partial q phi t N)) * (/ t * exp ((x + 1) / 2 * ln t))) by ring.
    eapply Rle_trans; [exact H1 |].
    replace ((2 * IZR q * INR (S N) * exp (- cN * t) + 16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t * exp (- cN * t)) *
             (/ t * exp ((x + 1) / 2 * ln t)))
      with (2 * IZR q * INR (S N) * (exp (- cN * t) / t * exp ((x + 1) / 2 * ln t)) +
            16 * IZR q * sqrt (IZR q / (2 * PI)) * (exp (- cN * t) / t * (/ sqrt t * exp ((x + 1) / 2 * ln t))))
      by (unfold Rdiv; ring).
    rewrite Hsq_pow. unfold Rdiv; lra. }
  assert (Hassoc_L : c_mul (pi_q_cpow_neg q (s_odd_half (x, y))) (c_mul G L) = c_mul Cfac L)
    by (unfold Cfac; destruct (pi_q_cpow_neg q (s_odd_half (x, y))), G, L; unfold c_mul; simpl; f_equal; ring).
  rewrite Hassoc_L, <- Heq; exact HI.
Qed.

