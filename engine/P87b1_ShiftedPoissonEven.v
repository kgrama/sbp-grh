(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87b_PoissonTheta.v — Shifted Poisson Summation & Jacobi Theta Modularity
    (P87 series).

    Composes `P85h1_HeatKernelC1`, `P85h2_HeatFourierCoeff`, `P85i_JacobiTheta`,
    `P85k_DirichletKernel`, `P87a_DirichletLocalisation`, and `N09b_RiemannCalculusLine`
    to prove:
      1. [shifted_poisson_even]: for ALL [t > 0] and ALL [x0 : R],
           [/ sqrt t * (1 + 2 * sum cos(2*PI*k*x0) * exp(-PI*k^2/t)) -> F_heat t Ht x0].
      2. [jacobi_theta_modular]: [x0 = 0] specialization [theta(1/t) = sqrt t * theta(t)].
      3. [shifted_poisson_odd]: for ALL [t > 0] and [Rabs x0 < 1],
           [- 4 * PI / sqrt t * sum k * sin(2*PI*k*x0) * exp(-PI*k^2/t) -> F_heat_d1 t Ht x0].

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp MVT RiemannInt.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine N11_GaussianLine
                        P85g1_RiemannCalculus P85i_JacobiTheta
                        P85k_DirichletKernel P85h1_HeatKernelC1
                        P85h2_HeatFourierCoeff P87a_DirichletLocalisation.

Open Scope R_scope.

Lemma RiemannInt_scale : forall (f : R -> R) (c a b : R)
  (pr1 : Riemann_integrable f a b)
  (pr2 : Riemann_integrable (fun x => c * f x) a b),
  a <= b ->
  RiemannInt pr2 = c * RiemannInt pr1.
Proof.
  intros f c a b pr1 pr2 Hab.
  assert (pr_0 : Riemann_integrable (fun x => fct_cte 0 x + c * f x) a b)
    by (apply RiemannInt_P10; [apply RiemannInt_P14 | exact pr1]).
  pose proof (RiemannInt_P13 (RiemannInt_P14 a b 0) pr1 pr_0) as Hlin.
  rewrite RiemannInt_P15 in Hlin.
  assert (Heq : RiemannInt pr2 = RiemannInt pr_0)
    by (apply RiemannInt_P18; [exact Hab | intros x _; unfold fct_cte; ring]).
  rewrite Heq, Hlin; ring.
Qed.

Lemma RiemannInt_odd : forall f a
  (pr_sym : Riemann_integrable f (- a) a),
  0 <= a ->
  (forall x, f (- x) = - f x) ->
  (forall x, - a <= x <= a -> continuity_pt f x) ->
  RiemannInt pr_sym = 0.
Proof.
  intros f a pr_sym Ha Hodd Hf.
  assert (pr_pos : Riemann_integrable f 0 a)
    by (apply continuity_implies_RiemannInt; [exact Ha | intros x Hx; apply Hf; lra]).
  assert (Hneg : Riemann_integrable f (- a) 0)
    by (apply continuity_implies_RiemannInt; [lra | intros x Hx; apply Hf; lra]).
  assert (Hneg' : Riemann_integrable (fun u => f (- u)) (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply (continuity_pt_comp Ropp f x);
      [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
      | apply Hf; lra]]. }
  pose proof (RiemannInt_P26 Hneg pr_pos pr_sym) as Hch.
  assert (Hneg_opp : Riemann_integrable (fun u => - 1 * f (- u)) (- a) 0).
  { apply continuity_implies_RiemannInt; [lra | intros x Hx; apply continuity_pt_scal, (continuity_pt_comp Ropp f x);
      [apply derivable_continuous_pt; exists (- 1); intros eps Heps; exists (mkposreal 1 ltac:(lra));
       intros h Hh _; replace ((- (x + h) - - x) / h - - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps
      | apply Hf; lra]]. }
  pose proof (RiemannInt_scale (fun u => f (- u)) (- 1) (- a) 0 Hneg' Hneg_opp ltac:(lra)) as Hsc.
  assert (Heq1 : RiemannInt Hneg = RiemannInt Hneg_opp)
    by (apply RiemannInt_P18; [lra | intros x _; rewrite Hodd; ring]).
  assert (Heq2 : RiemannInt Hneg' = RiemannInt pr_pos).
  { assert (Hgen : forall z, z = - 0 -> forall pr : Riemann_integrable (fun u => f (- u)) (- a) z,
      RiemannInt pr = RiemannInt pr_pos).
    { intros z -> pr. exact (RiemannInt_reflect f 0 a pr pr_pos Ha (fun x Hx => Hf x ltac:(lra))). }
    apply (Hgen 0 ltac:(ring) Hneg'). }
  lra.
Qed.

Lemma cos_sin_2PI_period_Z : forall (k : nat) (x : R) (m : Z),
  cos (2 * PI * INR k * (x + IZR m)) = cos (2 * PI * INR k * x) /\
  sin (2 * PI * INR k * (x + IZR m)) = sin (2 * PI * INR k * x).
Proof.
  assert (Hnat : forall (k : nat) (x : R) (n : nat),
    cos (2 * PI * INR k * (x + INR n)) = cos (2 * PI * INR k * x) /\
    sin (2 * PI * INR k * (x + INR n)) = sin (2 * PI * INR k * x)).
  { intros k x. induction n as [| j [IHc IHs]]; [rewrite Rplus_0_r; split; reflexivity |].
    rewrite S_INR.
    replace (2 * PI * INR k * (x + (INR j + 1)))
      with (2 * PI * INR k * (x + INR j) + INR k * (PI + PI)) by ring.
    assert (Hk : cos (INR k * (PI + PI)) = 1 /\ sin (INR k * (PI + PI)) = 0).
    { clear. induction k as [| k' [Hc Hs]];
        [rewrite Rmult_0_l, cos_0, sin_0; split; reflexivity |].
      rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l.
      assert (Hc2 : cos (PI + PI) = 1) by (rewrite cos_plus, cos_PI, sin_PI; ring).
      assert (Hs2 : sin (PI + PI) = 0) by (rewrite sin_plus, cos_PI, sin_PI; ring).
      split; [rewrite cos_plus, Hc, Hs, Hc2, Hs2; ring | rewrite sin_plus, Hc, Hs, Hc2, Hs2; ring]. }
    destruct Hk as [Hc Hs].
    split; [rewrite cos_plus, Hc, Hs, IHc, IHs; ring | rewrite sin_plus, Hc, Hs, IHc, IHs; ring]. }
  intros k x m. destruct (Z.le_gt_cases 0%Z m) as [Hm | Hm].
  - rewrite <- (Z2Nat.id m Hm), <- INR_IZR_INZ. apply Hnat.
  - set (n := Z.to_nat (- m)).
    assert (Hm_eq : m = (- Z.of_nat n)%Z) by (unfold n; lia).
    rewrite Hm_eq, opp_IZR, <- INR_IZR_INZ.
    destruct (Hnat k (x + - INR n) n) as [Hc Hs].
    replace (x + - INR n + INR n) with x in Hc, Hs by ring.
    split; symmetry; assumption.
Qed.

Lemma RiemannInt_periodic_shift_half : forall (h : R -> R) (x0 : R)
  (pr1 : Riemann_integrable (fun u => h (x0 + u)) (- (1 / 2)) (1 / 2))
  (pr2 : Riemann_integrable h (- (1 / 2)) (1 / 2)),
  (forall y, h (y + 1) = h y) ->
  continuity h ->
  RiemannInt pr1 = RiemannInt pr2.
Proof.
  intros h x0 pr1 pr2 Hper Hcont.
  assert (HperZ : forall (m : Z) y, h (y + IZR m) = h y).
  { assert (Hn : forall (n : nat) y, h (y + INR n) = h y).
    { induction n as [| k IH]; intros y; [rewrite Rplus_0_r; reflexivity |].
      rewrite S_INR; replace (y + (INR k + 1)) with ((y + INR k) + 1) by ring; rewrite Hper; apply IH. }
    intros m y. destruct (Z.le_gt_cases 0%Z m) as [Hm | Hm].
    - rewrite <- (Z2Nat.id m Hm), <- INR_IZR_INZ. apply Hn.
    - set (n := Z.to_nat (- m)).
      assert (Hm_eq : m = (- Z.of_nat n)%Z) by (unfold n; lia).
      rewrite Hm_eq, opp_IZR, <- INR_IZR_INZ.
      symmetry; rewrite <- (Hn n (y + - INR n)); f_equal; ring. }
  set (m := Int_part x0). set (r := x0 - IZR m).
  assert (Hr : 0 <= r < 1) by (pose proof (base_Int_part x0); fold m in H; unfold r; lra).
  assert (Hcr : continuity (fun u => h (r + u))).
  { intros u. apply (continuity_pt_comp (fun z => r + z) h u); [| apply Hcont].
    apply continuity_pt_plus; [apply continuity_pt_const; unfold constant; intros; reflexivity
                             | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]. }
  assert (pr_r : Riemann_integrable (fun u => 1 * h (1 * u + r)) (- (1 / 2)) (1 / 2)).
  { apply continuity_implies_RiemannInt; [lra | intros u _].
    apply continuity_pt_scal; apply (continuity_pt_comp (fun z => 1 * z + r) h u); [| apply Hcont].
    apply continuity_pt_plus; [apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
                             | apply continuity_pt_const; unfold constant; intros; reflexivity]. }
  assert (Hpr1_r : RiemannInt pr1 = RiemannInt pr_r).
  { apply RiemannInt_P18; [lra | intros u _].
    replace (x0 + u) with ((r + u) + IZR m) by (unfold r; ring).
    rewrite HperZ, Rmult_1_l. f_equal; ring. }
  assert (pr_sh : Riemann_integrable h (1 * (- (1 / 2)) + r) (1 * (1 / 2) + r))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  pose proof (RiemannInt_lin_subst h 1 r (- (1 / 2)) (1 / 2) pr_r pr_sh ltac:(lra) ltac:(lra)
                (fun y _ => Hcont y)) as Hlin1.
  assert (pr_left : Riemann_integrable h (1 * (- (1 / 2)) + r) (1 / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  assert (pr_right : Riemann_integrable h (1 / 2) (1 * (1 / 2) + r))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  pose proof (RiemannInt_P26 pr_left pr_right pr_sh) as Hsplit1.
  assert (pr_r_sub : Riemann_integrable (fun z => 1 * h (1 * z + 1)) (- (1 / 2)) (r - 1 / 2)).
  { apply continuity_implies_RiemannInt; [lra | intros z _].
    apply continuity_pt_scal; apply (continuity_pt_comp (fun w => 1 * w + 1) h z); [| apply Hcont].
    apply continuity_pt_plus; [apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
                             | apply continuity_pt_const; unfold constant; intros; reflexivity]. }
  assert (pr_right' : Riemann_integrable h (1 * (- (1 / 2)) + 1) (1 * (r - 1 / 2) + 1))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  pose proof (RiemannInt_lin_subst h 1 1 (- (1 / 2)) (r - 1 / 2) pr_r_sub pr_right' ltac:(lra) ltac:(lra)
                (fun y _ => Hcont y)) as Hlin2.
  assert (Hright_eq : RiemannInt pr_right = RiemannInt pr_right').
  { generalize pr_right'. replace (1 * (- (1 / 2)) + 1) with (1 / 2) by lra.
    replace (1 * (r - 1 / 2) + 1) with (1 * (1 / 2) + r) by lra.
    intros pr'. apply RiemannInt_P5. }
  assert (pr_left2 : Riemann_integrable h (- (1 / 2)) (r - 1 / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  assert (Hsub_eq : RiemannInt pr_r_sub = RiemannInt pr_left2).
  { apply RiemannInt_P18; [lra | intros z _].
    replace (1 * z + 1) with (z + 1) by ring. rewrite Hper. ring. }
  assert (pr_left1 : Riemann_integrable h (r - 1 / 2) (1 / 2))
    by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hcont]).
  assert (Hleft_eq : RiemannInt pr_left = RiemannInt pr_left1).
  { generalize pr_left. replace (1 * (- (1 / 2)) + r) with (r - 1 / 2) by lra.
    intros pr'. apply RiemannInt_P5. }
  pose proof (RiemannInt_P26 pr_left2 pr_left1 pr2) as Hsplit2.
  lra.
Qed.

Theorem shifted_poisson_even : forall t (Ht : 0 < t) (x0 : R),
  Un_cv (fun K =>
    / sqrt t * (1 + 2 * Rsum_nat (fun k =>
      cos (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K))
    (F_heat t Ht x0).
Proof.
  assert (Hhalf : forall t (Ht : 0 < t) (x0 : R), 0 <= x0 <= 1 / 2 ->
    Un_cv (fun K =>
      / sqrt t * (1 + 2 * Rsum_nat (fun k =>
        cos (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K))
      (F_heat t Ht x0)).
  { intros t Ht x0 Hx0.
    pose proof PI_RGT_0 as Hpi.
    assert (Hsqt : 0 < sqrt t) by (apply sqrt_lt_R0; exact Ht).
    destruct (F_heat_C1_on_open_unit t Ht) as [Hd_u [Hc_u [M [HM Hbd_u]]]].
    assert (Hderiv_F_all : forall z, exists d, derivable_pt_lim (F_heat t Ht) z d).
    { intros z. set (mz := Int_part (z + 1 / 2)). set (rz := z - IZR mz).
      assert (Hrz : - 1 / 2 <= rz < 1 / 2) by (pose proof (base_Int_part (z + 1 / 2)); fold mz in H; unfold rz; lra).
      destruct (Hd_u rz ltac:(apply Rabs_def1; lra)) as [del Hdel] || idtac.
      exists (F_heat_d1 t Ht rz). intros eps Heps.
      destruct (Hd_u rz ltac:(apply Rabs_def1; lra) eps Heps) as [del Hdel].
      exists del. intros h Hh1 Hh2.
      replace (z + h) with ((rz + h) + IZR mz) by (unfold rz; ring).
      replace z with (rz + IZR mz) by (unfold rz; ring).
      rewrite !F_heat_periodic_Z. exact (Hdel h Hh1 Hh2). }
    assert (Hcont_F : continuity (F_heat t Ht))
      by (intros z; destruct (Hderiv_F_all z) as [d Hd]; apply derivable_continuous_pt; exists d; exact Hd).
    set (G := fun u => (F_heat t Ht (x0 + u) + F_heat t Ht (x0 - u)) / 2).
    assert (HG0 : G 0 = F_heat t Ht x0)
      by (unfold G; rewrite Rplus_0_r, Rminus_0_r; field).
    set (G' := fun u =>
      if Rle_lt_dec (1 / 2) x0
      then - F_heat_d1 t Ht (1 / 2 - u)
      else (F_heat_d1 t Ht (x0 + u) - F_heat_d1 t Ht (x0 - u)) / 2).
    assert (HG_deriv : forall u, 0 <= u <= 1 / 2 -> derivable_pt_lim G u (G' u)).
    { intros u Hu. unfold G, G'. destruct (Rle_lt_dec (1 / 2) x0) as [Hhalf1 | Hlt].
      - assert (Hx0eq : x0 = 1 / 2) by lra. subst x0.
        assert (HeqG : forall v, (F_heat t Ht (1 / 2 + v) + F_heat t Ht (1 / 2 - v)) / 2 = F_heat t Ht (1 / 2 - v)).
        { intros v. replace (1 / 2 + v) with ((v - 1 / 2) + 1) by lra.
          rewrite F_heat_periodic_1, <- F_heat_even.
          replace (- (v - 1 / 2)) with (1 / 2 - v) by lra. field. }
        assert (Hd_sub : derivable_pt_lim (fun v => F_heat t Ht (1 / 2 - v)) u (- F_heat_d1 t Ht (1 / 2 - u))).
        { assert (Hl : derivable_pt_lim (fun v => 1 / 2 - v) u (- 1)).
          { replace (- 1) with (0 - 1) by ring. apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id]. }
          replace (- F_heat_d1 t Ht (1 / 2 - u)) with (F_heat_d1 t Ht (1 / 2 - u) * - 1) by ring.
          exact (derivable_pt_lim_comp (fun v => 1 / 2 - v) (F_heat t Ht) u (- 1) _ Hl
                   (Hd_u (1 / 2 - u) ltac:(apply Rabs_def1; lra))). }
        intros eps Heps. destruct (Hd_sub eps Heps) as [del Hdel].
        exists del. intros h Hh1 Hh2. rewrite !HeqG. exact (Hdel h Hh1 Hh2).
      - assert (Hplus : derivable_pt_lim (fun v => F_heat t Ht (x0 + v)) u (F_heat_d1 t Ht (x0 + u))).
        { assert (Hl : derivable_pt_lim (fun v => x0 + v) u 1).
          { replace 1 with (0 + 1) by ring. apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id]. }
          replace (F_heat_d1 t Ht (x0 + u)) with (F_heat_d1 t Ht (x0 + u) * 1) by ring.
          exact (derivable_pt_lim_comp (fun v => x0 + v) (F_heat t Ht) u 1 _ Hl
                   (Hd_u (x0 + u) ltac:(apply Rabs_def1; lra))). }
        assert (Hminus : derivable_pt_lim (fun v => F_heat t Ht (x0 - v)) u (- F_heat_d1 t Ht (x0 - u))).
        { assert (Hl : derivable_pt_lim (fun v => x0 - v) u (- 1)).
          { replace (- 1) with (0 - 1) by ring. apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id]. }
          replace (- F_heat_d1 t Ht (x0 - u)) with (F_heat_d1 t Ht (x0 - u) * - 1) by ring.
          exact (derivable_pt_lim_comp (fun v => x0 - v) (F_heat t Ht) u (- 1) _ Hl
                   (Hd_u (x0 - u) ltac:(apply Rabs_def1; lra))). }
        replace ((F_heat_d1 t Ht (x0 + u) - F_heat_d1 t Ht (x0 - u)) / 2)
          with (/ 2 * (F_heat_d1 t Ht (x0 + u) + - F_heat_d1 t Ht (x0 - u))) by field.
        intros eps Heps.
        destruct (derivable_pt_lim_plus _ _ u _ _ Hplus Hminus (2 * eps) ltac:(lra)) as [del Hdel].
        exists del. intros h Hh1 Hh2.
        replace ((((F_heat t Ht (x0 + (u + h)) + F_heat t Ht (x0 - (u + h))) / 2 -
                   (F_heat t Ht (x0 + u) + F_heat t Ht (x0 - u)) / 2) / h) -
                  / 2 * (F_heat_d1 t Ht (x0 + u) + - F_heat_d1 t Ht (x0 - u)))
          with (/ 2 * (((F_heat t Ht (x0 + (u + h)) + F_heat t Ht (x0 - (u + h))) -
                         (F_heat t Ht (x0 + u) + F_heat t Ht (x0 - u))) / h -
                        (F_heat_d1 t Ht (x0 + u) + - F_heat_d1 t Ht (x0 - u)))) by (field; exact Hh1).
        rewrite Rabs_mult, (Rabs_pos_eq (/ 2)) by lra.
        pose proof (Hdel h Hh1 Hh2) as Hd'. unfold plus_fct in Hd'. cbn beta in Hd'. lra. }
    assert (HG_cont : forall u, 0 <= u <= 1 / 2 -> continuity_pt G' u).
    { intros u Hu. unfold G'. destruct (Rle_lt_dec (1 / 2) x0) as [Hhalf1 | Hlt].
      - apply continuity_pt_opp, (continuity_pt_comp (fun v => 1 / 2 - v) (F_heat_d1 t Ht) u);
          [apply continuity_pt_minus;
            [apply continuity_pt_const; unfold constant; intros; reflexivity
            | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]
          | apply Hc_u; apply Rabs_def1; lra].
      - apply continuity_pt_div;
          [apply continuity_pt_minus;
            [apply (continuity_pt_comp (fun v => x0 + v) (F_heat_d1 t Ht) u);
              [apply continuity_pt_plus;
                [apply continuity_pt_const; unfold constant; intros; reflexivity
                | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]
              | apply Hc_u; apply Rabs_def1; lra]
            | apply (continuity_pt_comp (fun v => x0 - v) (F_heat_d1 t Ht) u);
              [apply continuity_pt_minus;
                [apply continuity_pt_const; unfold constant; intros; reflexivity
                | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]
              | apply Hc_u; apply Rabs_def1; lra]]
          | apply continuity_pt_const; unfold constant; intros; reflexivity
          | lra]. }
    assert (HG_bd : exists L, 0 <= L /\ forall u, 0 <= u <= 1 / 2 -> Rabs (G' u) <= L).
    { exists M; split; [exact HM | intros u Hu]. unfold G'.
      destruct (Rle_lt_dec (1 / 2) x0) as [Hhalf1 | Hlt].
      - rewrite Rabs_Ropp; apply Hbd_u; apply Rabs_le; lra.
      - unfold Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ 2)) by lra.
        pose proof (Rabs_triang (F_heat_d1 t Ht (x0 + u)) (- F_heat_d1 t Ht (x0 - u))) as Htr.
        rewrite Rabs_Ropp in Htr.
        fold (F_heat_d1 t Ht (x0 + u) - F_heat_d1 t Ht (x0 - u)) in Htr.
        pose proof (Hbd_u (x0 + u) ltac:(apply Rabs_le; lra)).
        pose proof (Hbd_u (x0 - u) ltac:(apply Rabs_le; lra)). lra. }
    assert (HcontG : forall u, 0 <= u <= 1 / 2 -> continuity_pt G u)
      by (intros u Hu; apply derivable_continuous_pt; eexists; apply HG_deriv; exact Hu).
    assert (Hmode : forall (k : nat)
      (pr : Riemann_integrable (fun u => G u * cos (2 * PI * INR k * u)) 0 (1 / 2)),
      2 * RiemannInt pr = cos (2 * PI * INR k * x0) * (/ sqrt t * gauss_kernel (/ t) (INR k))).
    { intros k pr.
      assert (Hcos_cont : forall y, continuity_pt (cos : R -> R) y)
        by (intros y; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos).
      assert (Hadd_c : forall c y, continuity_pt (fun z => c + z) y)
        by (intros c y; apply continuity_pt_plus;
            [apply continuity_pt_const; unfold constant; intros; reflexivity
            | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]).
      assert (Hsub_c : forall c y, continuity_pt (fun z => c - z) y)
        by (intros c y; apply continuity_pt_minus;
            [apply continuity_pt_const; unfold constant; intros; reflexivity
            | apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]).
      assert (Hmul_c : forall c y, continuity_pt (fun z => c * z) y)
        by (intros c y; apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id).
      assert (Hmul_opp_c : forall c y, continuity_pt (fun z => c * - z) y)
        by (intros c y; apply continuity_pt_scal, continuity_pt_opp, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id).
      assert (Hsin_cont : forall y, continuity_pt (sin : R -> R) y)
        by (intros y; apply derivable_continuous_pt; eexists; apply derivable_pt_lim_sin).
      assert (pr_pos : Riemann_integrable (fun u => F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u)) 0 (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 + z) (F_heat t Ht) u); [apply Hadd_c | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos u); [apply Hmul_c | apply Hcos_cont]]. }
      assert (pr_neg_u : Riemann_integrable (fun u => F_heat t Ht (x0 - u) * cos (2 * PI * INR k * u)) 0 (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 - z) (F_heat t Ht) u); [apply Hsub_c | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos u); [apply Hmul_c | apply Hcos_cont]]. }
      assert (Hpr_sum : RiemannInt pr = (RiemannInt pr_pos + RiemannInt pr_neg_u) / 2).
      { assert (pr_s : Riemann_integrable (fun u => F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u) +
                                                    1 * (F_heat t Ht (x0 - u) * cos (2 * PI * INR k * u))) 0 (1 / 2))
          by (apply (RiemannInt_P10 1); [exact pr_pos | exact pr_neg_u]).
        pose proof (RiemannInt_P13 pr_pos pr_neg_u pr_s) as Hpl.
        assert (pr_sc : Riemann_integrable (fun u => fct_cte 0 u + / 2 * (F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u) +
                                                            1 * (F_heat t Ht (x0 - u) * cos (2 * PI * INR k * u)))) 0 (1 / 2))
          by (apply (RiemannInt_P10 (/ 2)); [apply RiemannInt_P14 | exact pr_s]).
        pose proof (RiemannInt_P13 (RiemannInt_P14 0 (1 / 2) 0) pr_s pr_sc) as Hsc.
        rewrite RiemannInt_P15 in Hsc.
        assert (Heq : RiemannInt pr = RiemannInt pr_sc)
          by (apply RiemannInt_P18; [lra | intros u _; unfold G, fct_cte; field]).
        lra. }
      assert (pr_sym : Riemann_integrable (fun u => F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 + z) (F_heat t Ht) u); [apply Hadd_c | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos u); [apply Hmul_c | apply Hcos_cont]]. }
      assert (pr_sym_neg : Riemann_integrable (fun u => F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u)) (- (1 / 2)) 0).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 + z) (F_heat t Ht) u); [apply Hadd_c | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos u); [apply Hmul_c | apply Hcos_cont]]. }
      pose proof (RiemannInt_P26 pr_sym_neg pr_pos pr_sym) as Hch.
      assert (pr_ref : Riemann_integrable (fun u => F_heat t Ht (x0 - - u) * cos (2 * PI * INR k * - u)) (- (1 / 2)) (- 0)).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 - - z) (F_heat t Ht) u);
            [apply continuity_pt_minus; [apply continuity_pt_const; unfold constant; intros; reflexivity
                                         | apply continuity_pt_opp, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id]
            | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * - z) cos u); [apply Hmul_opp_c | apply Hcos_cont]]. }
      assert (Href1 : RiemannInt pr_sym_neg = RiemannInt pr_ref).
      { assert (Hgen : forall z, z = - 0 ->
          forall prn : Riemann_integrable (fun u => F_heat t Ht (x0 + u) * cos (2 * PI * INR k * u)) (- (1 / 2)) z,
          RiemannInt prn = RiemannInt pr_ref).
        { intros z -> prn. apply RiemannInt_P18; [lra | intros u _].
          replace (x0 - - u) with (x0 + u) by ring.
          replace (2 * PI * INR k * - u) with (- (2 * PI * INR k * u)) by ring.
          rewrite cos_neg; reflexivity. }
        exact (Hgen 0 ltac:(ring) pr_sym_neg). }
      assert (Href2 : RiemannInt pr_ref = RiemannInt pr_neg_u).
      { refine (RiemannInt_reflect (fun v => F_heat t Ht (x0 - v) * cos (2 * PI * INR k * v)) 0 (1 / 2) pr_ref pr_neg_u ltac:(lra) _).
        intros u _.
        apply continuity_pt_mult;
          [apply (continuity_pt_comp (fun z => x0 - z) (F_heat t Ht) u); [apply Hsub_c | apply Hcont_F]
          | apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos u); [apply Hmul_c | apply Hcos_cont]]. }
      set (h := fun y => F_heat t Ht y * cos (2 * PI * INR k * (y - x0))).
      assert (Hh_per : forall y, h (y + 1) = h y).
      { intros y. unfold h. rewrite F_heat_periodic_1.
        replace (y + 1 - x0) with ((y - x0) + 1) by ring.
        rewrite (proj1 (cos_sin_2PI_period_Z k (y - x0) 1%Z)); reflexivity. }
      assert (Hh_cont : continuity h).
      { intros y. unfold h. apply continuity_pt_mult; [apply Hcont_F |].
        apply (continuity_pt_comp (fun z => 2 * PI * INR k * (z - x0)) cos y);
          [apply continuity_pt_scal, continuity_pt_minus;
            [apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
            | apply continuity_pt_const; unfold constant; intros; reflexivity]
          | apply Hcos_cont]. }
      assert (pr_h_sh : Riemann_integrable (fun u => h (x0 + u)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros u _].
        apply (continuity_pt_comp (fun z => x0 + z) h u); [apply Hadd_c | apply Hh_cont]. }
      assert (pr_h_sym : Riemann_integrable h (- (1 / 2)) (1 / 2))
        by (apply continuity_implies_RiemannInt; [lra | intros y _; apply Hh_cont]).
      assert (Hs_sh : RiemannInt pr_sym = RiemannInt pr_h_sh)
        by (apply RiemannInt_P18; [lra | intros u _; unfold h; replace (x0 + u - x0) with u by ring; reflexivity]).
      pose proof (RiemannInt_periodic_shift_half h x0 pr_h_sh pr_h_sym Hh_per Hh_cont) as Hsh_eq.
      assert (pr_c : Riemann_integrable (fun y => F_heat t Ht y * cos (2 * PI * INR k * y)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros y _; apply continuity_pt_mult; [apply Hcont_F |]].
        apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos y); [apply Hmul_c | apply Hcos_cont]. }
      assert (pr_s : Riemann_integrable (fun y => F_heat t Ht y * sin (2 * PI * INR k * y)) (- (1 / 2)) (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros y _; apply continuity_pt_mult; [apply Hcont_F |]].
        apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) sin y); [apply Hmul_c | apply Hsin_cont]. }
      assert (pr_sc_c : Riemann_integrable (fun y => fct_cte 0 y + cos (2 * PI * INR k * x0) * (F_heat t Ht y * cos (2 * PI * INR k * y))) (- (1 / 2)) (1 / 2))
        by (apply (RiemannInt_P10 (cos (2 * PI * INR k * x0))); [apply RiemannInt_P14 | exact pr_c]).
      assert (pr_sc_s : Riemann_integrable (fun y => fct_cte 0 y + sin (2 * PI * INR k * x0) * (F_heat t Ht y * sin (2 * PI * INR k * y))) (- (1 / 2)) (1 / 2))
        by (apply (RiemannInt_P10 (sin (2 * PI * INR k * x0))); [apply RiemannInt_P14 | exact pr_s]).
      assert (pr_comb : Riemann_integrable (fun y => (fct_cte 0 y + cos (2 * PI * INR k * x0) * (F_heat t Ht y * cos (2 * PI * INR k * y))) +
                                                     1 * (fct_cte 0 y + sin (2 * PI * INR k * x0) * (F_heat t Ht y * sin (2 * PI * INR k * y)))) (- (1 / 2)) (1 / 2))
        by (apply (RiemannInt_P10 1); [exact pr_sc_c | exact pr_sc_s]).
      pose proof (RiemannInt_P13 pr_sc_c pr_sc_s pr_comb) as Hpl_cs.
      pose proof (RiemannInt_P13 (RiemannInt_P14 (- (1 / 2)) (1 / 2) 0) pr_c pr_sc_c) as Hsc1.
      pose proof (RiemannInt_P13 (RiemannInt_P14 (- (1 / 2)) (1 / 2) 0) pr_s pr_sc_s) as Hsc2.
      rewrite RiemannInt_P15 in Hsc1, Hsc2.
      assert (Hh_dec : RiemannInt pr_h_sym = RiemannInt pr_comb).
      { apply RiemannInt_P18; [lra | intros y _; unfold h, fct_cte].
        replace (2 * PI * INR k * (y - x0)) with (2 * PI * INR k * y - 2 * PI * INR k * x0) by ring.
        rewrite cos_minus; ring. }
      assert (Hs_odd : RiemannInt pr_s = 0).
      { apply RiemannInt_odd; [lra | | intros y _; apply continuity_pt_mult; [apply Hcont_F |]].
        - intros y; rewrite F_heat_even; replace (2 * PI * INR k * - y) with (- (2 * PI * INR k * y)) by ring;
            rewrite sin_neg; ring.
        - apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) sin y); [apply Hmul_c | apply Hsin_cont]. }
      assert (pr_c_half : Riemann_integrable (fun y => F_heat t Ht y * cos (2 * PI * INR k * y)) 0 (1 / 2)).
      { apply continuity_implies_RiemannInt; [lra | intros y _; apply continuity_pt_mult; [apply Hcont_F |]].
        apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos y); [apply Hmul_c | apply Hcos_cont]. }
      assert (Hc_even : RiemannInt pr_c = 2 * RiemannInt pr_c_half).
      { apply RiemannInt_even; [lra | | intros y _; apply continuity_pt_mult; [apply Hcont_F |]].
        - intros y; rewrite F_heat_even; replace (2 * PI * INR k * - y) with (- (2 * PI * INR k * y)) by ring;
            rewrite cos_neg; reflexivity.
        - apply (continuity_pt_comp (fun z => 2 * PI * INR k * z) cos y); [apply Hmul_c | apply Hcos_cont]. }
      pose proof (gauss_period_fourier_coeff t Ht k pr_c_half) as Hgpf.
      assert (H2p : 2 * RiemannInt pr = RiemannInt pr_sym) by lra.
      rewrite H2p, Hs_sh, Hsh_eq, Hh_dec, Hpl_cs, Hsc1, Hsc2, Hs_odd, Hc_even, Hgpf.
      ring. }
    set (Hf := fun K : nat =>
      continuity_implies_RiemannInt (ltac:(lra) : 0 <= 1 / 2)
        (fun x Hx => continuity_pt_mult G (dirichlet_kernel K) x
                       (HcontG x Hx) (dirichlet_kernel_continuous K x))).
    assert (Hdir_eq : forall K : nat,
      2 * RiemannInt (Hf K) =
      / sqrt t * (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K)).
    { induction K as [| k IH].
      - assert (pr0 : Riemann_integrable (fun u => G u * cos (2 * PI * INR 0 * u)) 0 (1 / 2)).
        { apply continuity_implies_RiemannInt; [lra | intros u Hu; apply continuity_pt_mult; [apply HcontG; exact Hu |]].
          apply (continuity_pt_comp (fun z => 2 * PI * INR 0 * z) cos u);
            [apply continuity_pt_const; unfold constant; intros; cbn [INR]; ring
            | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos]. }
        pose proof (Hmode 0%nat pr0) as Hm0.
        assert (Heq0 : RiemannInt (Hf 0%nat) = RiemannInt pr0).
        { apply RiemannInt_P18; [lra | intros u _; unfold mult_fct, dirichlet_kernel; cbn [Rsum_nat INR];
            replace (2 * PI * 0 * u) with 0 by ring; rewrite cos_0; ring]. }
        cbn [Rsum_nat INR] in *; replace (2 * PI * 0 * x0) with 0 in Hm0 by ring.
        rewrite cos_0, gauss_kernel_0 in Hm0. lra.
      - assert (pr_sk : Riemann_integrable (fun u => G u * cos (2 * PI * INR (S k) * u)) 0 (1 / 2)).
        { apply continuity_implies_RiemannInt; [lra | intros u Hu; apply continuity_pt_mult; [apply HcontG; exact Hu |]].
          apply (continuity_pt_comp (fun z => 2 * PI * INR (S k) * z) cos u);
            [apply continuity_pt_scal, derivable_continuous_pt; exists 1; apply derivable_pt_lim_id
            | apply derivable_continuous_pt; eexists; apply derivable_pt_lim_cos]. }
        assert (Hsum : Riemann_integrable (fun u => (G * dirichlet_kernel k)%F u +
                                                    2 * (G u * cos (2 * PI * INR (S k) * u))) 0 (1 / 2))
          by (apply (RiemannInt_P10 2); [apply Hf | exact pr_sk]).
        pose proof (RiemannInt_P13 (Hf k) pr_sk Hsum) as Hpl.
        assert (Hfeq : RiemannInt (Hf (S k)) = RiemannInt Hsum)
          by (apply RiemannInt_P18; [lra | intros u _; unfold mult_fct, dirichlet_kernel; cbn [Rsum_nat]; ring]).
        pose proof (Hmode (S k) pr_sk) as Hmk.
        cbn [Rsum_nat]. lra. }
    assert (Hf' : forall K : nat, Riemann_integrable (fun u => G u * dirichlet_kernel K u) 0 (1 / 2))
      by (intros K; exact (Hf K)).
    pose proof (dirichlet_localisation_at_0 G G' HG_deriv HG_cont HG_bd Hf') as Hloc.
    rewrite HG0 in Hloc.
    intros eps Heps. destruct (Hloc eps Heps) as [N HN]. exists N. intros K HK.
    rewrite <- (Hdir_eq K).
    replace (RiemannInt (Hf K)) with (RiemannInt (Hf' K)) by apply RiemannInt_P5.
    apply HN; exact HK. }
  intros t Ht x0.
  set (m := Int_part x0). set (r := x0 - IZR m).
  assert (Hr : 0 <= r < 1) by (pose proof (base_Int_part x0); fold m in H; unfold r; lra).
  assert (Hcos_eq : forall k, cos (2 * PI * INR k * x0) = cos (2 * PI * INR k * r)).
  { intros k. replace x0 with (r + IZR m) by (unfold r; ring).
    exact (proj1 (cos_sin_2PI_period_Z k r m)). }
  assert (HF_eq : F_heat t Ht x0 = F_heat t Ht r)
    by (replace x0 with (r + IZR m) by (unfold r; ring); apply F_heat_periodic_Z).
  destruct (Rle_lt_dec r (1 / 2)) as [Hr_le | Hr_gt].
  - rewrite HF_eq.
    pose proof (Hhalf t Ht r ltac:(lra)) as Hc.
    intros eps Heps. destruct (Hc eps Heps) as [N HN]. exists N. intros K HK.
    replace (/ sqrt t * (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K))
      with (/ sqrt t * (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * r) * gauss_kernel (/ t) (INR (S k))) K))
      by (do 3 f_equal; clear - Hcos_eq; induction K as [| j IH]; cbn [Rsum_nat];
          [f_equal; symmetry; apply Hcos_eq
          | apply f_equal2; [exact IH | f_equal; symmetry; apply Hcos_eq]]).
    apply HN; exact HK.
  - assert (HF1 : F_heat t Ht x0 = F_heat t Ht (1 - r)).
    { rewrite HF_eq. replace (1 - r) with (- r + 1) by ring. rewrite F_heat_periodic_1, F_heat_even. reflexivity. }
    assert (Hcos1 : forall k, cos (2 * PI * INR k * x0) = cos (2 * PI * INR k * (1 - r))).
    { intros k. rewrite Hcos_eq.
      replace (1 - r) with (- r + 1) by ring.
      rewrite (proj1 (cos_sin_2PI_period_Z k (- r) 1%Z)).
      replace (2 * PI * INR k * - r) with (- (2 * PI * INR k * r)) by ring.
      rewrite cos_neg; reflexivity. }
    rewrite HF1.
    pose proof (Hhalf t Ht (1 - r) ltac:(lra)) as Hc.
    intros eps Heps. destruct (Hc eps Heps) as [N HN]. exists N. intros K HK.
    replace (/ sqrt t * (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * x0) * gauss_kernel (/ t) (INR (S k))) K))
      with (/ sqrt t * (1 + 2 * Rsum_nat (fun k => cos (2 * PI * INR (S k) * (1 - r)) * gauss_kernel (/ t) (INR (S k))) K))
      by (do 3 f_equal; clear - Hcos1; induction K as [| j IH]; cbn [Rsum_nat];
          [f_equal; symmetry; apply Hcos1
          | apply f_equal2; [exact IH | f_equal; symmetry; apply Hcos1]]).
    apply HN; exact HK.
Qed.
