(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a0_ExpBoxBounds.v — Complex Exponential, Power-Difference, and
    Log-Weighted P-Series Convergence Bounds on Boxes (P87ap composed series).

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108+ imports. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09a_PrimeSieveLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85e_EulerSieve P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL P87n_DirichletStripCylinder
                        P87w_EulerLogDeriv
                        P87an1_ComplexPrimitiveCylCore
                        P87ao1a_FiniteComplexSums P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 0. SHARED EXPONENTIAL, POWER-DIFFERENCE & LOG-WEIGHTED SERIES BOUNDS      *)
(** ========================================================================= *)

Lemma c_exp_cyl_eval : forall rho theta : R,
  c_exp_cyl rho theta = (exp rho * cos theta, exp rho * sin theta).
Proof.
  intros rho theta. unfold c_exp_cyl, cyl_decode.
  destruct (ccx_0_1_eval rho theta) as [Hr Hi]. rewrite Hr, Hi. reflexivity.
Qed.

Lemma c_exp_cyl_0_0 : c_exp_cyl 0 0 = c_one.
Proof.
  rewrite c_exp_cyl_eval, exp_0, cos_0, sin_0.
  unfold c_one; f_equal; ring.
Qed.

Lemma c_exp_cyl_neg_add : forall x z h,
  c_exp_cyl (- fst (c_add z h) * ln x) (- snd (c_add z h) * ln x) =
  c_mul (c_exp_cyl (- fst z * ln x) (- snd z * ln x))
        (c_exp_cyl (- fst h * ln x) (- snd h * ln x)).
Proof.
  intros x [z1 z2] [h1 h2]. unfold c_add; cbn [fst snd].
  replace (- (z1 + h1) * ln x) with (cline_add 0 (- z1 * ln x) (- h1 * ln x))
    by (unfold cline_add; ring).
  replace (- (z2 + h2) * ln x) with (- z2 * ln x + - h2 * ln x) by ring.
  apply c_exp_cyl_add.
Qed.

Lemma c_mvt_interval : forall (G G' : R -> C) x1 x2 M,
  x1 < x2 -> 0 <= M ->
  (forall x, x1 <= x <= x2 ->
     derivable_pt_lim (fun u => fst (G u)) x (fst (G' x)) /\
     derivable_pt_lim (fun u => snd (G u)) x (snd (G' x))) ->
  (forall x, x1 <= x <= x2 -> c_abs (G' x) <= M) ->
  c_abs (c_sub (G x2) (G x1)) <= 2 * (x2 - x1) * M.
Proof.
  intros G G' x1 x2 M Hlt HM Hder Hbd.
  assert (Hre : Rabs (fst (c_sub (G x2) (G x1))) <= (x2 - x1) * M).
  { destruct (MVT_cor2 (fun u => fst (G u)) (fun u => fst (G' u))
                x1 x2 Hlt (fun c Hc => proj1 (Hder c ltac:(lra))))
      as [c0 [Hdiff [Hc1 Hc2]]].
    change (fst (c_sub (G x2) (G x1))) with (fst (G x2) - fst (G x1)).
    rewrite Hdiff, Rabs_mult, (Rabs_pos_eq (x2 - x1)) by lra.
    pose proof (Rle_trans _ _ _ (proj1 (c_abs_components (G' c0))) (Hbd c0 ltac:(lra))).
    rewrite Rmult_comm; apply Rmult_le_compat_l; lra. }
  assert (Him : Rabs (snd (c_sub (G x2) (G x1))) <= (x2 - x1) * M).
  { destruct (MVT_cor2 (fun u => snd (G u)) (fun u => snd (G' u))
                x1 x2 Hlt (fun c Hc => proj2 (Hder c ltac:(lra))))
      as [c0 [Hdiff [Hc1 Hc2]]].
    change (snd (c_sub (G x2) (G x1))) with (snd (G x2) - snd (G x1)).
    rewrite Hdiff, Rabs_mult, (Rabs_pos_eq (x2 - x1)) by lra.
    pose proof (Rle_trans _ _ _ (proj1 (proj2 (c_abs_components (G' c0)))) (Hbd c0 ltac:(lra))).
    rewrite Rmult_comm; apply Rmult_le_compat_l; lra. }
  eapply Rle_trans; [apply c_abs_le_re_im | lra].
Qed.

Lemma derivable_pt_lim_scal_r : forall k x : R,
  derivable_pt_lim (fun tau => tau * k) x k.
Proof.
  intros k x eps Heps; exists (mkposreal 1 Rlt_0_1); intros h Hh0 _; cbn [pos].
  replace (((x + h) * k - x * k) / h - k) with 0 by (field; exact Hh0).
  rewrite Rabs_R0; exact Heps.
Qed.

Lemma c_exp_cyl_deriv_ray : forall u v t : R,
  derivable_pt_lim (fun tau => fst (c_exp_cyl (tau * u) (tau * v))) t
    (fst (c_mul (u, v) (c_exp_cyl (t * u) (t * v)))) /\
  derivable_pt_lim (fun tau => snd (c_exp_cyl (tau * u) (tau * v))) t
    (snd (c_mul (u, v) (c_exp_cyl (t * u) (t * v)))).
Proof.
  intros u v t.
  assert (Hexp : derivable_pt_lim (fun tau => exp (tau * u)) t (exp (t * u) * u))
    by (apply (derivable_pt_lim_comp (fun tau => tau * u) exp t);
        [apply derivable_pt_lim_scal_r | apply derivable_pt_lim_exp]).
  assert (Hcos : derivable_pt_lim (fun tau => cos (tau * v)) t (- sin (t * v) * v))
    by (apply (derivable_pt_lim_comp (fun tau => tau * v) cos t);
        [apply derivable_pt_lim_scal_r | apply derivable_pt_lim_cos]).
  assert (Hsin : derivable_pt_lim (fun tau => sin (tau * v)) t (cos (t * v) * v))
    by (apply (derivable_pt_lim_comp (fun tau => tau * v) sin t);
        [apply derivable_pt_lim_scal_r | apply derivable_pt_lim_sin]).
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ t _ _ Hexp Hcos).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !c_exp_cyl_eval; unfold c_mul; cbn [fst snd].
    replace (u * (exp (t * u) * cos (t * v)) - v * (exp (t * u) * sin (t * v)))
      with (exp (t * u) * u * cos (t * v) + exp (t * u) * (- sin (t * v) * v)) by ring.
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ t _ _ Hexp Hsin).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !c_exp_cyl_eval; unfold c_mul; cbn [fst snd].
    replace (u * (exp (t * u) * sin (t * v)) + v * (exp (t * u) * cos (t * v)))
      with (exp (t * u) * u * sin (t * v) + exp (t * u) * (cos (t * v) * v)) by ring.
    apply Hdel; assumption.
Qed.

Lemma c_exp_cyl_lip_bound : forall u v : R,
  c_abs (c_sub (c_exp_cyl u v) c_one) <= 2 * exp (Rmax 0 u) * c_abs (u, v).
Proof.
  intros u v.
  replace (c_sub (c_exp_cyl u v) c_one)
    with (c_sub (c_exp_cyl (1 * u) (1 * v)) (c_exp_cyl (0 * u) (0 * v)))
    by (rewrite !Rmult_1_l, !Rmult_0_l, c_exp_cyl_0_0; reflexivity).
  replace (2 * exp (Rmax 0 u) * c_abs (u, v))
    with (2 * (1 - 0) * (exp (Rmax 0 u) * c_abs (u, v))) by ring.
  apply (c_mvt_interval (fun tau => c_exp_cyl (tau * u) (tau * v))
                        (fun tau => c_mul (u, v) (c_exp_cyl (tau * u) (tau * v)))
                        0 1 (exp (Rmax 0 u) * c_abs (u, v)) Rlt_0_1).
  - apply Rmult_le_pos; [left; apply exp_pos | apply c_abs_nonneg'].
  - intros c _; exact (c_exp_cyl_deriv_ray u v c).
  - intros c Hc. rewrite c_abs_mul, c_exp_cyl_abs.
    assert (Hexp_le : exp (c * u) <= exp (Rmax 0 u)).
    { destruct (Rle_lt_dec 0 u).
      - rewrite Rmax_right by lra.
        destruct (Rle_lt_or_eq (c * u) u ltac:(nra)) as [Hlt | ->];
          [left; apply exp_increasing; exact Hlt | lra].
      - rewrite Rmax_left by lra.
        destruct (Rle_lt_or_eq (c * u) 0 ltac:(nra)) as [Hlt | ->];
          [left; apply exp_increasing; exact Hlt | lra]. }
    rewrite Rmult_comm; apply Rmult_le_compat_r; [apply c_abs_nonneg' | exact Hexp_le].
Qed.

Lemma c_exp_cyl_quad_bound : forall u v : R,
  c_abs (c_sub (c_sub (c_exp_cyl u v) c_one) (u, v)) <=
  4 * exp (Rmax 0 u) * (c_abs (u, v) * c_abs (u, v)).
Proof.
  intros u v.
  set (G := fun tau => c_sub (c_exp_cyl (tau * u) (tau * v)) (tau * u, tau * v)).
  replace (c_sub (c_sub (c_exp_cyl u v) c_one) (u, v)) with (c_sub (G 1) (G 0))
    by (unfold G; rewrite !Rmult_1_l, !Rmult_0_l, c_exp_cyl_0_0;
        unfold c_sub, c_one; cbn [fst snd]; f_equal; ring).
  replace (4 * exp (Rmax 0 u) * (c_abs (u, v) * c_abs (u, v)))
    with (2 * (1 - 0) * (2 * exp (Rmax 0 u) * (c_abs (u, v) * c_abs (u, v)))) by ring.
  apply (c_mvt_interval G
          (fun tau => c_mul (u, v) (c_sub (c_exp_cyl (tau * u) (tau * v)) c_one))
          0 1 (2 * exp (Rmax 0 u) * (c_abs (u, v) * c_abs (u, v))) Rlt_0_1).
  - pose proof (exp_pos (Rmax 0 u)); pose proof (c_abs_nonneg' (u, v)); nra.
  - intros tau _. destruct (c_exp_cyl_deriv_ray u v tau) as [Hd1 Hd2].
    assert (Hxu : derivable_pt_lim (fun x => x * u) tau u) by apply derivable_pt_lim_scal_r.
    assert (Hxv : derivable_pt_lim (fun x => x * v) tau v) by apply derivable_pt_lim_scal_r.
    split.
    + replace (fst (c_mul (u, v) (c_sub (c_exp_cyl (tau * u) (tau * v)) c_one)))
        with (fst (c_mul (u, v) (c_exp_cyl (tau * u) (tau * v))) - u)
        by (destruct (c_exp_cyl (tau * u) (tau * v)); unfold c_mul, c_sub, c_one; cbn [fst snd]; ring).
      apply derivable_pt_lim_minus; assumption.
    + replace (snd (c_mul (u, v) (c_sub (c_exp_cyl (tau * u) (tau * v)) c_one)))
        with (snd (c_mul (u, v) (c_exp_cyl (tau * u) (tau * v))) - v)
        by (destruct (c_exp_cyl (tau * u) (tau * v)); unfold c_mul, c_sub, c_one; cbn [fst snd]; ring).
      apply derivable_pt_lim_minus; assumption.
  - intros c Hc. rewrite c_abs_mul.
    eapply Rle_trans; [apply Rmult_le_compat_l; [apply c_abs_nonneg' | apply c_exp_cyl_lip_bound] |].
    assert (Hexp_le : exp (Rmax 0 (c * u)) <= exp (Rmax 0 u)).
    { destruct (Rle_lt_dec 0 u).
      - rewrite (Rmax_right 0 u) by lra; rewrite (Rmax_right 0 (c * u)) by nra.
        destruct (Rle_lt_or_eq (c * u) u ltac:(nra)) as [Hlt | ->];
          [left; apply exp_increasing; exact Hlt | lra].
      - rewrite (Rmax_left 0 u) by lra; rewrite (Rmax_left 0 (c * u)) by nra; lra. }
    assert (Hcabs_c : c_abs (c * u, c * v) <= c_abs (u, v)).
    { replace (c * u, c * v) with (c_scale c (u, v)) by (unfold c_scale; cbn [fst snd]; reflexivity).
      rewrite c_abs_scale, Rabs_pos_eq by lra. pose proof (c_abs_nonneg' (u, v)); nra. }
    pose proof (c_abs_nonneg' (u, v)); pose proof (exp_pos (Rmax 0 (c * u))); pose proof (exp_pos (Rmax 0 u)).
    apply Rle_trans with (c_abs (u, v) * (2 * exp (Rmax 0 u) * c_abs (u, v)));
      [apply Rmult_le_compat_l; [apply c_abs_nonneg' |
         apply Rmult_le_compat; [try apply Rmult_le_pos; lra | apply c_abs_nonneg' | lra | exact Hcabs_c]] | right; ring].
Qed.

Lemma in_box_c_abs_bound : forall a b c d,
  a <= b -> c <= d ->
  let B := Rmax (Rabs a) (Rabs b) + Rmax (Rabs c) (Rabs d) + 1 in
  1 <= B /\ (forall z, in_box a b c d z -> c_abs z <= B).
Proof.
  intros a b c d _ _ B.
  assert (HB : 1 <= B).
  { unfold B. pose proof (Rabs_pos a); pose proof (Rabs_pos c);
    pose proof (Rmax_l (Rabs a) (Rabs b)); pose proof (Rmax_l (Rabs c) (Rabs d)); lra. }
  split; [exact HB |].
  intros [x y] [[Hx1 Hx2] [Hy1 Hy2]]. cbn [fst snd] in *.
  eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
  assert (Hax : Rabs x <= Rmax (Rabs a) (Rabs b)).
  { apply Rabs_le; pose proof (Rmax_l (Rabs a) (Rabs b)); pose proof (Rmax_r (Rabs a) (Rabs b)).
    split; [eapply Rle_trans; [| exact Hx1]; pose proof (Rle_abs (- a)); rewrite Rabs_Ropp in *; lra
           | eapply Rle_trans; [exact Hx2 |]; pose proof (Rle_abs b); lra]. }
  assert (Hay : Rabs y <= Rmax (Rabs c) (Rabs d)).
  { apply Rabs_le; pose proof (Rmax_l (Rabs c) (Rabs d)); pose proof (Rmax_r (Rabs c) (Rabs d)).
    split; [eapply Rle_trans; [| exact Hy1]; pose proof (Rle_abs (- c)); rewrite Rabs_Ropp in *; lra
           | eapply Rle_trans; [exact Hy2 |]; pose proof (Rle_abs d); lra]. }
  unfold B; lra.
Qed.

Lemma hol_box_nat_cpow_neg : forall n a b c d,
  (1 <= n)%nat -> a <= b -> c <= d ->
  let K := (4 * ln (INR n) * ln (INR n) + 2 * ln (INR n) + 1) * exp (Rmax 0 (- a) * ln (INR n)) in
  (forall z, in_box a b c d z ->
     c_abs (nat_cpow_neg n z) <= K /\
     c_abs (c_scale (- ln (INR n)) (nat_cpow_neg n z)) <= K) /\
  (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
     c_abs (c_sub (c_sub (nat_cpow_neg n (c_add z h)) (nat_cpow_neg n z))
                  (c_mul (c_scale (- ln (INR n)) (nat_cpow_neg n z)) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (c_scale (- ln (INR n)) (nat_cpow_neg n (c_add z h)))
                  (c_scale (- ln (INR n)) (nat_cpow_neg n z))) <= K * c_abs h).
Proof.
  intros n a b c d Hn Hab Hcd K.
  assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
  assert (Hln0 : 0 <= ln (INR n)) by (rewrite <- ln_1; destruct Hn1 as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
  assert (Habs_pt : forall z, in_box a b c d z -> c_abs (nat_cpow_neg n z) <= exp (Rmax 0 (- a) * ln (INR n))).
  { intros [x y] [[Hx1 _] _]. cbn [fst] in Hx1. rewrite nat_cpow_neg_abs; cbn [fst].
    assert (Hexp : - x * ln (INR n) <= Rmax 0 (- a) * ln (INR n)).
    { pose proof (Rmax_r 0 (- a)). apply Rmult_le_compat_r; [exact Hln0 | lra]. }
    destruct Hexp as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; lra]. }
  assert (Hexp_neg : forall u z, in_box a b c d z -> in_box a b c d (c_add z u) ->
    exp (- fst z * ln (INR n)) * exp (Rmax 0 (- fst u * ln (INR n))) <= exp (Rmax 0 (- a) * ln (INR n))).
  { intros u z [[Hx1 _] _] [[Hxh _] _]. rewrite <- exp_plus.
    assert (H1 : - fst z * ln (INR n) + Rmax 0 (- fst u * ln (INR n)) <= Rmax 0 (- a) * ln (INR n)).
    { pose proof (Rmax_r 0 (- a)). unfold Rmax at 1.
      destruct (Rle_dec 0 (- fst u * ln (INR n))).
      - replace (- fst z * ln (INR n) + - fst u * ln (INR n))
          with (- fst (c_add z u) * ln (INR n)) by (unfold c_add; cbn [fst]; ring).
        cbn [fst] in Hxh. apply Rmult_le_compat_r; [exact Hln0 | lra].
      - rewrite Rplus_0_r. apply Rmult_le_compat_r; [exact Hln0 | lra]. }
    destruct H1 as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | rewrite Heq; lra]. }
  split.
  - intros z Hz. split.
    + eapply Rle_trans; [apply (Habs_pt z Hz) |].
      pose proof (exp_pos (Rmax 0 (- a) * ln (INR n))). unfold K. nra.
    + rewrite c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0.
      eapply Rle_trans; [apply Rmult_le_compat_l; [exact Hln0 | apply (Habs_pt z Hz)] |].
      pose proof (exp_pos (Rmax 0 (- a) * ln (INR n))). unfold K. nra.
  - intros z h Hz Hzh.
    assert (Hmul_h : nat_cpow_neg n (c_add z h) =
      c_mul (nat_cpow_neg n z) (c_exp_cyl (- fst h * ln (INR n)) (- snd h * ln (INR n))))
      by (unfold nat_cpow_neg; apply c_exp_cyl_neg_add).
    set (E := c_exp_cyl (- fst h * ln (INR n)) (- snd h * ln (INR n))).
    assert (Hc_hln : (- fst h * ln (INR n), - snd h * ln (INR n)) = c_scale (- ln (INR n)) h)
      by (destruct h; unfold c_scale; cbn [fst snd]; f_equal; ring).
    assert (Habs_hln : c_abs (- fst h * ln (INR n), - snd h * ln (INR n)) = ln (INR n) * c_abs h)
      by (rewrite Hc_hln, c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0; reflexivity).
    split.
    + replace (c_sub (c_sub (nat_cpow_neg n (c_add z h)) (nat_cpow_neg n z))
                     (c_mul (c_scale (- ln (INR n)) (nat_cpow_neg n z)) h))
        with (c_mul (nat_cpow_neg n z)
                    (c_sub (c_sub E c_one) (- fst h * ln (INR n), - snd h * ln (INR n)))).
      * rewrite c_abs_mul, nat_cpow_neg_abs.
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [left; apply exp_pos | apply c_exp_cyl_quad_bound] |].
        rewrite Habs_hln.
        replace (exp (- fst z * ln (INR n)) * (4 * exp (Rmax 0 (- fst h * ln (INR n))) * ((ln (INR n) * c_abs h) * (ln (INR n) * c_abs h))))
          with (4 * ln (INR n) * ln (INR n) * (exp (- fst z * ln (INR n)) * exp (Rmax 0 (- fst h * ln (INR n)))) * (c_abs h * c_abs h)) by ring.
        pose proof (Hexp_neg h z Hz Hzh) as He1; pose proof (c_abs_nonneg' h) as Hh0.
        pose proof (exp_pos (- fst z * ln (INR n))); pose proof (exp_pos (Rmax 0 (- fst h * ln (INR n)))).
        pose proof (exp_pos (Rmax 0 (- a) * ln (INR n))).
        unfold K; apply Rmult_le_compat_r; [nra |].
        apply Rle_trans with ((4 * ln (INR n) * ln (INR n) + 2 * ln (INR n) + 1) *
                              (exp (- fst z * ln (INR n)) * exp (Rmax 0 (- fst h * ln (INR n)))));
          [apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; apply exp_pos | lra]
          | apply Rmult_le_compat_l; [pose proof (Rle_0_sqr (ln (INR n))); unfold Rsqr in *; lra | exact He1]].
      * rewrite Hmul_h. change (c_exp_cyl (- fst h * ln (INR n)) (- snd h * ln (INR n))) with E.
        destruct (nat_cpow_neg n z), E, h; unfold c_mul, c_sub, c_scale, c_one; cbn [fst snd]; f_equal; ring.
    + replace (c_sub (c_scale (- ln (INR n)) (nat_cpow_neg n (c_add z h)))
                     (c_scale (- ln (INR n)) (nat_cpow_neg n z)))
        with (c_scale (- ln (INR n)) (c_mul (nat_cpow_neg n z) (c_sub E c_one))).
      * rewrite c_abs_scale, c_abs_mul, nat_cpow_neg_abs, Rabs_Ropp, Rabs_pos_eq by exact Hln0.
        eapply Rle_trans;
          [apply Rmult_le_compat_l; [exact Hln0 | apply Rmult_le_compat_l; [left; apply exp_pos | apply c_exp_cyl_lip_bound]] |].
        rewrite Habs_hln.
        replace (ln (INR n) * (exp (- fst z * ln (INR n)) * (2 * exp (Rmax 0 (- fst h * ln (INR n))) * (ln (INR n) * c_abs h))))
          with (2 * ln (INR n) * ln (INR n) * (exp (- fst z * ln (INR n)) * exp (Rmax 0 (- fst h * ln (INR n)))) * c_abs h) by ring.
        pose proof (Hexp_neg h z Hz Hzh) as He1; pose proof (c_abs_nonneg' h) as Hh0.
        pose proof (exp_pos (- fst z * ln (INR n))); pose proof (exp_pos (Rmax 0 (- fst h * ln (INR n)))).
        pose proof (exp_pos (Rmax 0 (- a) * ln (INR n))).
        unfold K; apply Rmult_le_compat_r; [exact Hh0 |].
        apply Rle_trans with ((4 * ln (INR n) * ln (INR n) + 2 * ln (INR n) + 1) *
                              (exp (- fst z * ln (INR n)) * exp (Rmax 0 (- fst h * ln (INR n)))));
          [apply Rmult_le_compat_r; [left; apply Rmult_lt_0_compat; apply exp_pos | nra]
          | apply Rmult_le_compat_l; [pose proof (Rle_0_sqr (ln (INR n))); unfold Rsqr in *; lra | exact He1]].
      * rewrite Hmul_h. change (c_exp_cyl (- fst h * ln (INR n)) (- snd h * ln (INR n))) with E.
        destruct (nat_cpow_neg n z), E; unfold c_mul, c_sub, c_scale, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Theorem hol_halfplane_nat_cpow_neg : forall sig0 n,
  (1 <= n)%nat ->
  is_hol_halfplane sig0 (fun s => nat_cpow_neg n s) (fun s => c_scale (- ln (INR n)) (nat_cpow_neg n s)).
Proof.
  intros sig0 n Hn a b c d _ Hab Hcd.
  destruct (hol_box_nat_cpow_neg n a b c d Hn Hab Hcd) as [H1 H2].
  eexists. split; [| split; [exact H1 | exact H2]].
  assert (Hn1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hn).
  assert (Hln0 : 0 <= ln (INR n)) by (rewrite <- ln_1; destruct Hn1 as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
  pose proof (exp_pos (Rmax 0 (- a) * ln (INR n))). nra.
Qed.

Lemma cpow_neg_R_x_deriv : forall sg t x : R,
  0 < x ->
  derivable_pt_lim (fun u => fst (c_exp_cyl (- sg * ln u) (- t * ln u))) x
    (fst (c_scale (/ x) (c_mul (c_sub c_zero (sg, t)) (c_exp_cyl (- sg * ln x) (- t * ln x))))) /\
  derivable_pt_lim (fun u => snd (c_exp_cyl (- sg * ln u) (- t * ln u))) x
    (snd (c_scale (/ x) (c_mul (c_sub c_zero (sg, t)) (c_exp_cyl (- sg * ln x) (- t * ln x))))).
Proof.
  intros sg t x Hx.
  assert (Hexp : derivable_pt_lim (fun u => exp (- sg * ln u)) x (exp (- sg * ln x) * (- sg * / x)))
    by (apply (derivable_pt_lim_comp (fun u => - sg * ln u) exp x);
        [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_exp]).
  assert (Hcos : derivable_pt_lim (fun u => cos (- t * ln u)) x (- sin (- t * ln x) * (- t * / x)))
    by (apply (derivable_pt_lim_comp (fun u => - t * ln u) cos x);
        [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_cos]).
  assert (Hsin : derivable_pt_lim (fun u => sin (- t * ln u)) x (cos (- t * ln x) * (- t * / x)))
    by (apply (derivable_pt_lim_comp (fun u => - t * ln u) sin x);
        [apply derivable_pt_lim_scal, derivable_pt_lim_ln; exact Hx | apply derivable_pt_lim_sin]).
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hcos).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !c_exp_cyl_eval; cbn [fst snd].
    replace (fst (c_scale (/ x) (c_mul (c_sub c_zero (sg, t))
                                        (exp (- sg * ln x) * cos (- t * ln x),
                                         exp (- sg * ln x) * sin (- t * ln x)))))
      with (exp (- sg * ln x) * (- sg * / x) * cos (- t * ln x) +
            exp (- sg * ln x) * (- sin (- t * ln x) * (- t * / x)))
      by (unfold c_scale, c_mul, c_sub, c_zero; cbn [fst snd]; ring).
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hexp Hsin).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    rewrite !c_exp_cyl_eval; cbn [fst snd].
    replace (snd (c_scale (/ x) (c_mul (c_sub c_zero (sg, t))
                                        (exp (- sg * ln x) * cos (- t * ln x),
                                         exp (- sg * ln x) * sin (- t * ln x)))))
      with (exp (- sg * ln x) * (- sg * / x) * sin (- t * ln x) +
            exp (- sg * ln x) * (cos (- t * ln x) * (- t * / x)))
      by (unfold c_scale, c_mul, c_sub, c_zero; cbn [fst snd]; ring).
    apply Hdel; assumption.
Qed.

Lemma cpow_neg_R_x_ln_deriv : forall sg t x : R,
  0 < x ->
  derivable_pt_lim (fun u => fst (c_scale (- ln u) (c_exp_cyl (- sg * ln u) (- t * ln u)))) x
    (fst (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (sg, t)) c_one)
                                (c_exp_cyl (- sg * ln x) (- t * ln x))))) /\
  derivable_pt_lim (fun u => snd (c_scale (- ln u) (c_exp_cyl (- sg * ln u) (- t * ln u)))) x
    (snd (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (sg, t)) c_one)
                                (c_exp_cyl (- sg * ln x) (- t * ln x))))).
Proof.
  intros sg t x Hx.
  assert (Hln : derivable_pt_lim (fun u => - ln u) x (- / x))
    by (apply derivable_pt_lim_opp, derivable_pt_lim_ln; exact Hx).
  destruct (cpow_neg_R_x_deriv sg t x Hx) as [Hre Him].
  split.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hln Hre).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    unfold c_scale at 1 2; cbn [fst].
    replace (fst (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (sg, t)) c_one)
                                        (c_exp_cyl (- sg * ln x) (- t * ln x)))))
      with (- / x * fst (c_exp_cyl (- sg * ln x) (- t * ln x)) +
            - ln x * fst (c_scale (/ x) (c_mul (c_sub c_zero (sg, t))
                                               (c_exp_cyl (- sg * ln x) (- t * ln x)))))
      by (destruct (c_exp_cyl (- sg * ln x) (- t * ln x));
          unfold c_scale, c_mul, c_sub, c_one, c_zero; cbn [fst snd]; ring).
    apply Hdel; assumption.
  - assert (Hm := derivable_pt_lim_mult _ _ x _ _ Hln Him).
    intros eps Heps; destruct (Hm eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    unfold c_scale at 1 2; cbn [snd].
    replace (snd (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (sg, t)) c_one)
                                        (c_exp_cyl (- sg * ln x) (- t * ln x)))))
      with (- / x * snd (c_exp_cyl (- sg * ln x) (- t * ln x)) +
            - ln x * snd (c_scale (/ x) (c_mul (c_sub c_zero (sg, t))
                                               (c_exp_cyl (- sg * ln x) (- t * ln x)))))
      by (destruct (c_exp_cyl (- sg * ln x) (- t * ln x));
          unfold c_scale, c_mul, c_sub, c_one, c_zero; cbn [fst snd]; ring).
    apply Hdel; assumption.
Qed.

Lemma c_lin_comb_deriv : forall (f1 f2 f3 : R -> C) f1' f2' f3' c3 x,
  (derivable_pt_lim (fun u => fst (f1 u)) x (fst f1') /\
   derivable_pt_lim (fun u => snd (f1 u)) x (snd f1')) ->
  (derivable_pt_lim (fun u => fst (f2 u)) x (fst f2') /\
   derivable_pt_lim (fun u => snd (f2 u)) x (snd f2')) ->
  (derivable_pt_lim (fun u => fst (f3 u)) x (fst f3') /\
   derivable_pt_lim (fun u => snd (f3 u)) x (snd f3')) ->
  derivable_pt_lim (fun u => fst (c_sub (c_sub (f1 u) (f2 u)) (c_mul (f3 u) c3))) x
                   (fst (c_sub (c_sub f1' f2') (c_mul f3' c3))) /\
  derivable_pt_lim (fun u => snd (c_sub (c_sub (f1 u) (f2 u)) (c_mul (f3 u) c3))) x
                   (snd (c_sub (c_sub f1' f2') (c_mul f3' c3))).
Proof.
  intros f1 f2 f3 [r1 i1] [r2 i2] [r3 i3] [c3r c3i] x [H1r H1i] [H2r H2i] [H3r H3i].
  assert (Hm_re : derivable_pt_lim (fun u => fst (c_mul (f3 u) (c3r, c3i))) x
                    (c3r * r3 - c3i * i3)).
  { assert (Hext : derivable_pt_lim (fun u => c3r * fst (f3 u) - c3i * snd (f3 u)) x
                     (c3r * r3 - c3i * i3))
      by (apply derivable_pt_lim_minus; apply derivable_pt_lim_scal; assumption).
    intros eps Heps; destruct (Hext eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    replace (fst (c_mul (f3 (x + h)) (c3r, c3i)))
      with (c3r * fst (f3 (x + h)) - c3i * snd (f3 (x + h)))
      by (destruct (f3 (x + h)); unfold c_mul; cbn [fst snd]; ring).
    replace (fst (c_mul (f3 x) (c3r, c3i)))
      with (c3r * fst (f3 x) - c3i * snd (f3 x))
      by (destruct (f3 x); unfold c_mul; cbn [fst snd]; ring).
    apply Hdel; assumption. }
  assert (Hm_im : derivable_pt_lim (fun u => snd (c_mul (f3 u) (c3r, c3i))) x
                    (c3i * r3 + c3r * i3)).
  { assert (Hext : derivable_pt_lim (fun u => c3i * fst (f3 u) + c3r * snd (f3 u)) x
                     (c3i * r3 + c3r * i3))
      by (apply derivable_pt_lim_plus; apply derivable_pt_lim_scal; assumption).
    intros eps Heps; destruct (Hext eps Heps) as [del Hdel]; exists del; intros h Hh0 Hh1.
    replace (snd (c_mul (f3 (x + h)) (c3r, c3i)))
      with (c3i * fst (f3 (x + h)) + c3r * snd (f3 (x + h)))
      by (destruct (f3 (x + h)); unfold c_mul; cbn [fst snd]; ring).
    replace (snd (c_mul (f3 x) (c3r, c3i)))
      with (c3i * fst (f3 x) + c3r * snd (f3 x))
      by (destruct (f3 x); unfold c_mul; cbn [fst snd]; ring).
    apply Hdel; assumption. }
  split.
  - replace (fst (c_sub (c_sub (r1, i1) (r2, i2)) (c_mul (r3, i3) (c3r, c3i))))
      with ((r1 - r2) - (c3r * r3 - c3i * i3))
      by (unfold c_sub, c_mul; cbn [fst snd]; ring).
    apply derivable_pt_lim_minus; [apply derivable_pt_lim_minus; assumption | exact Hm_re].
  - replace (snd (c_sub (c_sub (r1, i1) (r2, i2)) (c_mul (r3, i3) (c3r, c3i))))
      with ((i1 - i2) - (c3i * r3 + c3r * i3))
      by (unfold c_sub, c_mul; cbn [fst snd]; ring).
    apply derivable_pt_lim_minus; [apply derivable_pt_lim_minus; assumption | exact Hm_im].
Qed.

Lemma cpow_neg_R_x_quad_diff_bound : forall a b c d,
  0 < a -> a <= b -> c <= d ->
  exists K : R, 0 <= K /\
  forall x1 x2 z h, 1 <= x1 -> x1 <= x2 ->
    in_box a b c d z -> in_box a b c d (c_add z h) ->
    let F := fun x s => c_exp_cyl (- fst s * ln x) (- snd s * ln x) in
    let F' := fun x s => c_scale (- ln x) (F x s) in
    let w := (x2 - x1) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) in
    c_abs (c_sub (F x1 z) (F x2 z)) <= K * w /\
    c_abs (c_sub (F' x2 z) (F' x1 z)) <= K * w /\
    c_abs (c_sub (c_sub (c_sub (F x2 (c_add z h)) (F x2 z)) (c_mul (F' x2 z) h))
                 (c_sub (c_sub (F x1 (c_add z h)) (F x1 z)) (c_mul (F' x1 z) h))) <=
      K * w * (c_abs h * c_abs h) /\
    c_abs (c_sub (c_sub (F' x2 (c_add z h)) (F' x2 z))
                 (c_sub (F' x1 (c_add z h)) (F' x1 z))) <=
      K * w * c_abs h.
Proof.
  intros a b c d Ha Hab Hcd.
  destruct (in_box_c_abs_bound a b c d Hab Hcd) as [HB1 HB].
  set (B := Rmax (Rabs a) (Rabs b) + Rmax (Rabs c) (Rabs d) + 1) in *.
  set (K := 16 * (B + 1)).
  assert (HK0 : 0 <= K) by (unfold K; lra).
  exists K; split; [exact HK0 |].
  intros x1 x2 z h Hx1 Hx12 Hz Hzh F F' w.
  assert (Hzer : forall y : C, c_sub y y = c_zero)
    by (intros [p q]; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
  destruct (Req_dec x1 x2) as [<- | Hxne].
  - assert (Hw0 : w = 0) by (unfold w; ring).
    rewrite Hw0, !Hzer, c_abs_zero; repeat split; try lra;
      apply Rmult_le_pos; try lra; apply Rmult_le_pos; apply c_abs_nonneg'.
  - assert (Hlt : x1 < x2) by lra.
    assert (Hln1_0 : 0 <= ln x1).
    { rewrite <- ln_1. destruct (Rle_lt_or_eq 1 x1 Hx1) as [H | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (Hln2_0 : 0 <= ln x2)
      by (eapply Rle_trans; [exact Hln1_0 | left; apply ln_increasing; lra]).
    assert (Hln_x : forall x, x1 <= x <= x2 ->
      0 <= ln x /\ ln x <= ln x2 /\ exp (- fst z * ln x) * / x <= exp (- (a + 1) * ln x1)).
    { intros x Hx.
      assert (Hlnx1 : ln x1 <= ln x)
        by (destruct (Rle_lt_or_eq x1 x (proj1 Hx)) as [H | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
      assert (Hlnx2 : ln x <= ln x2)
        by (destruct (Rle_lt_or_eq x x2 (proj2 Hx)) as [H | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
      assert (Hx_exp : / x = exp (- ln x)) by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
      assert (Hdec : exp (- fst z * ln x) * / x <= exp (- (a + 1) * ln x1)).
      { rewrite Hx_exp, <- exp_plus.
        replace (- fst z * ln x + - ln x) with (- (fst z + 1) * ln x) by ring.
        destruct Hz as [[Hza _] _].
        assert (Hpow : - (fst z + 1) * ln x <= - (a + 1) * ln x1) by nra.
        destruct Hpow as [H | ->]; [left; apply exp_increasing; exact H | lra]. }
      repeat split; [lra | exact Hlnx2 | exact Hdec]. }
    assert (Hdec_mix : forall x, x1 <= x <= x2 ->
      exp (- fst z * ln x) * / x * exp (Rmax 0 (- fst h * ln x)) <= exp (- (a + 1) * ln x1)).
    { intros x Hx. destruct (Hln_x x Hx) as [Hln0 [_ _]].
      assert (H1 : exp (- fst z * ln x) * / x = exp (- (fst z + 1) * ln x)).
      { replace (/ x) with (exp (- ln x)) by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
        rewrite <- exp_plus; f_equal; ring. }
      rewrite H1, <- exp_plus.
      assert (Hlnx1 : ln x1 <= ln x)
        by (destruct (Rle_lt_or_eq x1 x (proj1 Hx)) as [H | ->]; [left; apply ln_increasing; lra | right; reflexivity]).
      destruct Hz as [[Hza _] _], Hzh as [[Hzha _] _].
      assert (Hle : - (fst z + 1) * ln x + Rmax 0 (- fst h * ln x) <= - (a + 1) * ln x1).
      { unfold Rmax; destruct (Rle_dec 0 (- fst h * ln x)).
        - replace (- (fst z + 1) * ln x + - fst h * ln x) with (- (fst (c_add z h) + 1) * ln x)
            by (unfold c_add; cbn [fst]; ring). nra.
        - nra. }
      destruct Hle as [H | ->]; [left; apply exp_increasing; exact H | lra]. }
    pose proof (HB z Hz) as HzB.
    assert (Hw_nn : 0 <= ln x2 * ln x2 + 1) by nra.
    assert (Hexp_nn : 0 <= exp (- (a + 1) * ln x1)) by (left; apply exp_pos).
    assert (HF1 : c_abs (c_sub (F x1 z) (F x2 z)) <= K * w).
    { rewrite c_abs_sub_sym.
      apply Rle_trans with (2 * (x2 - x1) * (B * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1))).
      - apply (c_mvt_interval (fun u => F u z)
                (fun u => c_scale (/ u) (c_mul (c_sub c_zero z) (F u z)))
                x1 x2 (B * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1)) Hlt).
        + repeat apply Rmult_le_pos; lra.
        + intros x Hx. destruct z as [sg t]; apply cpow_neg_R_x_deriv; lra.
        + intros x Hx. destruct (Hln_x x Hx) as [_ [_ Hdec]].
          rewrite c_abs_scale, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
          rewrite c_abs_mul, c_abs_opp; unfold F; rewrite c_exp_cyl_abs.
          assert (Hstep1 : / x * (c_abs z * exp (- fst z * ln x)) <= B * exp (- (a + 1) * ln x1)).
          { replace (/ x * (c_abs z * exp (- fst z * ln x)))
              with (c_abs z * (exp (- fst z * ln x) * / x)) by ring.
            apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact HzB | exact Hdec]. }
          eapply Rle_trans; [exact Hstep1 |].
          assert (Hone : 1 <= ln x2 * ln x2 + 1) by nra.
          replace (B * exp (- (a + 1) * ln x1)) with (B * 1 * exp (- (a + 1) * ln x1)) by ring.
          apply Rmult_le_compat_r; [exact Hexp_nn | apply Rmult_le_compat_l; lra].
      - replace (2 * (x2 - x1) * (B * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1)))
          with ((2 * B) * w) by (unfold w; ring).
        apply Rmult_le_compat_r; [unfold w; repeat apply Rmult_le_pos; lra | unfold K; lra]. }
    assert (HF2 : c_abs (c_sub (F' x2 z) (F' x1 z)) <= K * w).
    { apply Rle_trans with (2 * (x2 - x1) * ((B + 1) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1))).
      - apply (c_mvt_interval (fun u => F' u z)
                (fun u => c_scale (/ u) (c_mul (c_sub (c_scale (ln u) z) c_one) (F u z)))
                x1 x2 ((B + 1) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1)) Hlt).
        + repeat apply Rmult_le_pos; lra.
        + intros x Hx. destruct z as [sg t]; apply cpow_neg_R_x_ln_deriv; lra.
        + intros x Hx. destruct (Hln_x x Hx) as [Hln0 [Hln2 Hdec]].
          rewrite c_abs_scale, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
          rewrite c_abs_mul; unfold F; rewrite c_exp_cyl_abs.
          assert (Hmul_le : c_abs (c_sub (c_scale (ln x) z) c_one) <= (B + 1) * (ln x2 * ln x2 + 1)).
          { eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_scale, c_abs_one, Rabs_pos_eq by exact Hln0].
            assert (H1 : ln x * c_abs z <= B * ln x2)
              by (rewrite Rmult_comm with (r1 := B); apply Rmult_le_compat; [exact Hln0 | apply c_abs_nonneg' | exact Hln2 | exact HzB]).
            assert (Hln_sq : ln x2 <= ln x2 * ln x2 + 1) by nra. nra. }
          replace (/ x * (c_abs (c_sub (c_scale (ln x) z) c_one) * exp (- fst z * ln x)))
            with (c_abs (c_sub (c_scale (ln x) z) c_one) * (exp (- fst z * ln x) * / x)) by ring.
          apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact Hmul_le | exact Hdec].
      - replace (2 * (x2 - x1) * ((B + 1) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1)))
          with ((2 * (B + 1)) * w) by (unfold w; ring).
        apply Rmult_le_compat_r; [unfold w; repeat apply Rmult_le_pos; lra | unfold K; lra]. }
    assert (HF3 : c_abs (c_sub (c_sub (c_sub (F x2 (c_add z h)) (F x2 z)) (c_mul (F' x2 z) h))
                               (c_sub (c_sub (F x1 (c_add z h)) (F x1 z)) (c_mul (F' x1 z) h))) <=
                  K * w * (c_abs h * c_abs h)).
    { set (G := fun u => c_sub (c_sub (F u (c_add z h)) (F u z)) (c_mul (F' u z) h)).
      set (G' := fun u =>
        let E := c_exp_cyl (- fst h * ln u) (- snd h * ln u) in
        c_scale (/ u) (c_mul (F u z)
          (c_sub (c_sub c_zero (c_mul z (c_sub (c_sub E c_one) (- fst h * ln u, - snd h * ln u))))
                 (c_mul h (c_sub E c_one))))).
      apply Rle_trans with (2 * (x2 - x1) * ((4 * B + 2) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * (c_abs h * c_abs h))).
      - apply (c_mvt_interval G G' x1 x2 ((4 * B + 2) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * (c_abs h * c_abs h)) Hlt).
        + repeat apply Rmult_le_pos; try apply c_abs_nonneg'; lra.
        + intros x Hx.
          assert (Hd1 : derivable_pt_lim (fun u => fst (F u (c_add z h))) x
                          (fst (c_scale (/ x) (c_mul (c_sub c_zero (c_add z h)) (F x (c_add z h))))) /\
                        derivable_pt_lim (fun u => snd (F u (c_add z h))) x
                          (snd (c_scale (/ x) (c_mul (c_sub c_zero (c_add z h)) (F x (c_add z h))))))
            by (destruct (c_add z h) as [sg1 t1]; apply cpow_neg_R_x_deriv; lra).
          assert (Hd2 : derivable_pt_lim (fun u => fst (F u z)) x
                          (fst (c_scale (/ x) (c_mul (c_sub c_zero z) (F x z)))) /\
                        derivable_pt_lim (fun u => snd (F u z)) x
                          (snd (c_scale (/ x) (c_mul (c_sub c_zero z) (F x z)))))
            by (destruct z as [sg0 t0]; apply cpow_neg_R_x_deriv; lra).
          assert (Hd3 : derivable_pt_lim (fun u => fst (F' u z)) x
                          (fst (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z)))) /\
                        derivable_pt_lim (fun u => snd (F' u z)) x
                          (snd (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z)))))
            by (destruct z as [sg0 t0]; apply cpow_neg_R_x_ln_deriv; lra).
          assert (Heq_alg :
            c_sub (c_sub (c_scale (/ x) (c_mul (c_sub c_zero (c_add z h)) (F x (c_add z h))))
                         (c_scale (/ x) (c_mul (c_sub c_zero z) (F x z))))
                  (c_mul (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z))) h) =
            G' x).
          { unfold G'. assert (Hmul : F x (c_add z h) = c_mul (F x z) (c_exp_cyl (- fst h * ln x) (- snd h * ln x)))
              by (unfold F; apply c_exp_cyl_neg_add).
            rewrite Hmul.
            destruct (F x z), (c_exp_cyl (- fst h * ln x) (- snd h * ln x)), z, h;
              unfold c_scale, c_mul, c_sub, c_add, c_one, c_zero; cbn [fst snd]; f_equal; ring. }
          rewrite <- Heq_alg. apply c_lin_comb_deriv; assumption.
        + intros x Hx. unfold G'. destruct (Hln_x x Hx) as [Hln0 [Hln2 _]].
          set (E := c_exp_cyl (- fst h * ln x) (- snd h * ln x)).
          rewrite c_abs_scale, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
          rewrite c_abs_mul; unfold F; rewrite c_exp_cyl_abs.
          assert (Hinner :
            c_abs (c_sub (c_sub c_zero (c_mul z (c_sub (c_sub E c_one) (- fst h * ln x, - snd h * ln x))))
                         (c_mul h (c_sub E c_one))) <=
            (4 * B * ln x * ln x + 2 * ln x) * exp (Rmax 0 (- fst h * ln x)) * (c_abs h * c_abs h)).
          { eapply Rle_trans; [apply c_abs_sub_triang |].
            rewrite c_abs_opp, !c_abs_mul.
            assert (Hq := c_exp_cyl_quad_bound (- fst h * ln x) (- snd h * ln x)).
            assert (Hl := c_exp_cyl_lip_bound (- fst h * ln x) (- snd h * ln x)).
            assert (Hc_hln : (- fst h * ln x, - snd h * ln x) = c_scale (- ln x) h)
              by (destruct h; unfold c_scale; cbn [fst snd]; f_equal; ring).
            assert (Habs_hln : c_abs (- fst h * ln x, - snd h * ln x) = ln x * c_abs h)
              by (rewrite Hc_hln, c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0; reflexivity).
            rewrite Habs_hln in Hq, Hl.
            change (c_exp_cyl (- fst h * ln x) (- snd h * ln x)) with E in Hq, Hl.
            assert (Ht1 : c_abs z * c_abs (c_sub (c_sub E c_one) (- fst h * ln x, - snd h * ln x)) <=
                          4 * B * ln x * ln x * exp (Rmax 0 (- fst h * ln x)) * (c_abs h * c_abs h)).
            { eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HzB | exact Hq] |].
              right; ring. }
            assert (Ht2 : c_abs h * c_abs (c_sub E c_one) <=
                          2 * ln x * exp (Rmax 0 (- fst h * ln x)) * (c_abs h * c_abs h)).
            { eapply Rle_trans; [apply Rmult_le_compat_l; [apply c_abs_nonneg' | exact Hl] |].
              right; ring. }
            lra. }
          replace (/ x * (exp (- fst z * ln x) *
                    c_abs (c_sub (c_sub c_zero (c_mul z (c_sub (c_sub E c_one) (- fst h * ln x, - snd h * ln x))))
                                 (c_mul h (c_sub E c_one)))))
            with (c_abs (c_sub (c_sub c_zero (c_mul z (c_sub (c_sub E c_one) (- fst h * ln x, - snd h * ln x))))
                               (c_mul h (c_sub E c_one))) *
                  (exp (- fst z * ln x) * / x)) by ring.
          eapply Rle_trans;
            [apply Rmult_le_compat_r;
              [left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact Hinner] |].
          replace ((4 * B * ln x * ln x + 2 * ln x) * exp (Rmax 0 (- fst h * ln x)) * (c_abs h * c_abs h) *
                   (exp (- fst z * ln x) * / x))
            with ((4 * B * ln x * ln x + 2 * ln x) *
                  (exp (- fst z * ln x) * / x * exp (Rmax 0 (- fst h * ln x))) * (c_abs h * c_abs h)) by ring.
          pose proof (Hdec_mix x Hx) as Hdm.
          assert (Hpoly : 4 * B * ln x * ln x + 2 * ln x <= (4 * B + 2) * (ln x2 * ln x2 + 1)).
          { assert (Hsq : ln x * ln x <= ln x2 * ln x2) by nra.
            assert (Hln_sq : ln x <= ln x2 * ln x2 + 1) by nra. nra. }
          assert (Hexp0 : 0 <= exp (- fst z * ln x) * / x * exp (Rmax 0 (- fst h * ln x)))
            by (repeat apply Rmult_le_pos; left; (apply exp_pos || apply Rinv_0_lt_compat; lra)).
          pose proof (c_abs_nonneg' h).
          apply Rmult_le_compat_r; [nra |].
          apply Rmult_le_compat; [nra | exact Hexp0 | exact Hpoly | exact Hdm].
      - pose proof (c_abs_nonneg' h).
        replace (2 * (x2 - x1) * ((4 * B + 2) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * (c_abs h * c_abs h)))
          with ((8 * B + 4) * (w * (c_abs h * c_abs h))) by (unfold w; ring).
        replace (K * w * (c_abs h * c_abs h)) with (K * (w * (c_abs h * c_abs h))) by ring.
        apply Rmult_le_compat_r; [unfold w; repeat apply Rmult_le_pos; lra | unfold K; lra]. }
    assert (HF4 : c_abs (c_sub (c_sub (F' x2 (c_add z h)) (F' x2 z))
                               (c_sub (F' x1 (c_add z h)) (F' x1 z))) <=
                  K * w * c_abs h).
    { replace (c_sub (c_sub (F' x2 (c_add z h)) (F' x2 z))
                     (c_sub (F' x1 (c_add z h)) (F' x1 z)))
        with (c_sub (c_sub (F' x2 (c_add z h)) (F' x2 z))
                    (c_sub (F' x1 (c_add z h)) (F' x1 z))) by reflexivity.
      set (G := fun u => c_sub (F' u (c_add z h)) (F' u z)).
      set (G' := fun u =>
        let E := c_exp_cyl (- fst h * ln u) (- snd h * ln u) in
        c_scale (/ u) (c_mul (F u z)
          (c_add (c_mul (c_sub (c_scale (ln u) z) c_one) (c_sub E c_one))
                 (c_mul (c_scale (ln u) h) E)))).
      apply Rle_trans with (2 * (x2 - x1) * ((2 * B + 3) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * c_abs h)).
      - apply (c_mvt_interval G G' x1 x2 ((2 * B + 3) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * c_abs h) Hlt).
        + repeat apply Rmult_le_pos; try apply c_abs_nonneg'; lra.
        + intros x Hx.
          assert (Hd1 : derivable_pt_lim (fun u => fst (F' u (c_add z h))) x
                          (fst (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (c_add z h)) c_one) (F x (c_add z h))))) /\
                        derivable_pt_lim (fun u => snd (F' u (c_add z h))) x
                          (snd (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (c_add z h)) c_one) (F x (c_add z h))))))
            by (destruct (c_add z h) as [sg1 t1]; apply cpow_neg_R_x_ln_deriv; lra).
          assert (Hd2 : derivable_pt_lim (fun u => fst (F' u z)) x
                          (fst (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z)))) /\
                        derivable_pt_lim (fun u => snd (F' u z)) x
                          (snd (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z)))))
            by (destruct z as [sg0 t0]; apply cpow_neg_R_x_ln_deriv; lra).
          assert (Heq_alg :
            c_sub (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) (c_add z h)) c_one) (F x (c_add z h))))
                  (c_scale (/ x) (c_mul (c_sub (c_scale (ln x) z) c_one) (F x z))) = G' x).
          { unfold G'. assert (Hmul : F x (c_add z h) = c_mul (F x z) (c_exp_cyl (- fst h * ln x) (- snd h * ln x)))
              by (unfold F; apply c_exp_cyl_neg_add).
            rewrite Hmul.
            destruct (F x z), (c_exp_cyl (- fst h * ln x) (- snd h * ln x)), z, h;
              unfold c_scale, c_mul, c_sub, c_add, c_one; cbn [fst snd]; f_equal; ring. }
          rewrite <- Heq_alg.
          split; apply derivable_pt_lim_minus; [exact (proj1 Hd1) | exact (proj1 Hd2) | exact (proj2 Hd1) | exact (proj2 Hd2)].
        + intros x Hx. unfold G'. destruct (Hln_x x Hx) as [Hln0 [Hln2 _]].
          set (E := c_exp_cyl (- fst h * ln x) (- snd h * ln x)).
          rewrite c_abs_scale, Rabs_pos_eq by (left; apply Rinv_0_lt_compat; lra).
          rewrite c_abs_mul; unfold F; rewrite c_exp_cyl_abs.
          assert (HE1 : c_abs E <= exp (Rmax 0 (- fst h * ln x))).
          { unfold E; rewrite c_exp_cyl_abs.
            destruct (Rle_lt_or_eq _ _ (Rmax_r 0 (- fst h * ln x))) as [Hlt0 | Heq0];
              [left; apply exp_increasing; exact Hlt0 | rewrite Heq0 at 1; lra]. }
          assert (Hinner :
            c_abs (c_add (c_mul (c_sub (c_scale (ln x) z) c_one) (c_sub E c_one))
                         (c_mul (c_scale (ln x) h) E)) <=
            (2 * (B * ln x + 1) * ln x + ln x) * exp (Rmax 0 (- fst h * ln x)) * c_abs h).
          { eapply Rle_trans; [apply c_abs_triang | rewrite !c_abs_mul].
            assert (Hl := c_exp_cyl_lip_bound (- fst h * ln x) (- snd h * ln x)).
            assert (Hc_hln : (- fst h * ln x, - snd h * ln x) = c_scale (- ln x) h)
              by (destruct h; unfold c_scale; cbn [fst snd]; f_equal; ring).
            assert (Habs_hln : c_abs (- fst h * ln x, - snd h * ln x) = ln x * c_abs h)
              by (rewrite Hc_hln, c_abs_scale, Rabs_Ropp, Rabs_pos_eq by exact Hln0; reflexivity).
            rewrite Habs_hln in Hl; change (c_exp_cyl (- fst h * ln x) (- snd h * ln x)) with E in Hl.
            assert (Hz1 : c_abs (c_sub (c_scale (ln x) z) c_one) <= B * ln x + 1).
            { eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_scale, c_abs_one, Rabs_pos_eq by exact Hln0].
              pose proof (Rmult_le_compat_l (ln x) (c_abs z) B Hln0 HzB). nra. }
            assert (Ht1 : c_abs (c_sub (c_scale (ln x) z) c_one) * c_abs (c_sub E c_one) <=
                          2 * (B * ln x + 1) * ln x * exp (Rmax 0 (- fst h * ln x)) * c_abs h).
            { eapply Rle_trans; [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact Hz1 | exact Hl] | right; ring]. }
            assert (Ht2 : c_abs (c_scale (ln x) h) * c_abs E <= ln x * exp (Rmax 0 (- fst h * ln x)) * c_abs h).
            { rewrite c_abs_scale, Rabs_pos_eq by exact Hln0.
              eapply Rle_trans; [apply Rmult_le_compat_l; [pose proof (c_abs_nonneg' h); nra | exact HE1] | right; ring]. }
            lra. }
          replace (/ x * (exp (- fst z * ln x) *
                    c_abs (c_add (c_mul (c_sub (c_scale (ln x) z) c_one) (c_sub E c_one))
                                 (c_mul (c_scale (ln x) h) E))))
            with (c_abs (c_add (c_mul (c_sub (c_scale (ln x) z) c_one) (c_sub E c_one))
                               (c_mul (c_scale (ln x) h) E)) *
                  (exp (- fst z * ln x) * / x)) by ring.
          eapply Rle_trans;
            [apply Rmult_le_compat_r;
              [left; apply Rmult_lt_0_compat; [apply exp_pos | apply Rinv_0_lt_compat; lra] | exact Hinner] |].
          replace ((2 * (B * ln x + 1) * ln x + ln x) * exp (Rmax 0 (- fst h * ln x)) * c_abs h *
                   (exp (- fst z * ln x) * / x))
            with ((2 * B * ln x * ln x + 3 * ln x) *
                  (exp (- fst z * ln x) * / x * exp (Rmax 0 (- fst h * ln x))) * c_abs h) by ring.
          pose proof (Hdec_mix x Hx) as Hdm.
          assert (Hpoly : 2 * B * ln x * ln x + 3 * ln x <= (2 * B + 3) * (ln x2 * ln x2 + 1))
            by (assert (Hsq : ln x * ln x <= ln x2 * ln x2) by nra;
                assert (Hln_sq : ln x <= ln x2 * ln x2 + 1) by nra; nra).
          assert (Hexp0 : 0 <= exp (- fst z * ln x) * / x * exp (Rmax 0 (- fst h * ln x)))
            by (repeat apply Rmult_le_pos; left; (apply exp_pos || apply Rinv_0_lt_compat; lra)).
          pose proof (c_abs_nonneg' h).
          apply Rmult_le_compat_r; [exact H |].
          apply Rmult_le_compat; [nra | exact Hexp0 | exact Hpoly | exact Hdm].
      - pose proof (c_abs_nonneg' h).
        replace (2 * (x2 - x1) * ((2 * B + 3) * (ln x2 * ln x2 + 1) * exp (- (a + 1) * ln x1) * c_abs h))
          with ((4 * B + 6) * (w * c_abs h)) by (unfold w; ring).
        replace (K * w * c_abs h) with (K * (w * c_abs h)) by ring.
        apply Rmult_le_compat_r; [unfold w; repeat apply Rmult_le_pos; lra | unfold K; lra]. }
    repeat split; assumption.
Qed.

Lemma ln_pow2_pseries_converges : forall sig_pos : R,
  0 < sig_pos ->
  exists S_lim : R,
    Un_cv (Rsum_nat (fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
                               exp (- (sig_pos + 1) * ln (INR (S k))))) S_lim /\
    (forall eps, 0 < eps -> exists C_m, 0 <= C_m /\
       forall k, (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
                 exp (- (sig_pos + 1) * ln (INR (S k))) <= C_m * radial_decay (1 + sig_pos / 2) k).
Proof.
  intros sig_pos Hsig.
  assert (Hbound_aux : forall eps, 0 < eps -> exists C_m, 0 <= C_m /\
    forall k, (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) *
              exp (- (sig_pos + 1) * ln (INR (S k))) <= C_m * radial_decay (1 + sig_pos - 2 * eps) k).
  { intros eps Heps.
    set (C_m := (4 * (/ eps * / eps) + 1) * exp (2 * eps * ln 2)).
    exists C_m; split; [unfold C_m; pose proof (exp_pos (2 * eps * ln 2)); nra |].
    intro k.
    assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hk2 : 1 <= INR (S (S k))) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
    assert (Hk_rel : INR (S (S k)) <= 2 * INR (S k)).
    { rewrite !S_INR. pose proof (pos_INR k). lra. }
    destruct (ln_le_exp_div_p85n eps (INR (S (S k))) Heps Hk2) as [Hln0 Hln_le].
    assert (Hln2 : ln (INR (S (S k))) * ln (INR (S (S k))) <=
                   (/ eps * / eps) * exp (2 * eps * ln (INR (S (S k))))).
    { apply Rle_trans with ((exp (eps * ln (INR (S (S k)))) / eps) * (exp (eps * ln (INR (S (S k)))) / eps));
        [apply Rmult_le_compat; lra |].
      replace (2 * eps * ln (INR (S (S k)))) with (eps * ln (INR (S (S k))) + eps * ln (INR (S (S k)))) by ring.
      rewrite exp_plus; unfold Rdiv; right; ring. }
    assert (Hln2_pos : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hexp2 : exp (2 * eps * ln (INR (S (S k)))) <=
                    exp (2 * eps * ln 2) * exp (2 * eps * ln (INR (S k)))).
    { rewrite <- exp_plus, <- Rmult_plus_distr_l, <- ln_mult by lra.
      assert (Hln_inc : ln (INR (S (S k))) <= ln (2 * INR (S k))).
      { destruct Hk_rel as [Hlt | ->]; [left; apply ln_increasing; lra | lra]. }
      assert (Hsc : 2 * eps * ln (INR (S (S k))) <= 2 * eps * ln (2 * INR (S k))) by nra.
      destruct Hsc as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | lra]. }
    assert (H1_le : 1 <= exp (2 * eps * ln 2) * exp (2 * eps * ln (INR (S k)))).
    { apply Rle_trans with (1 * 1); [lra | apply Rmult_le_compat; try lra].
      - rewrite <- exp_0. left; apply exp_increasing; nra.
      - rewrite <- exp_0.
        assert (Hln_k0 : 0 <= ln (INR (S k))) by (rewrite <- ln_1; destruct Hk1 as [Hlt | <-]; [left; apply ln_increasing; lra | lra]).
        destruct (Rle_lt_or_eq 0 (2 * eps * ln (INR (S k))) ltac:(nra)) as [Hlt | <-];
          [left; apply exp_increasing; exact Hlt | lra]. }
    assert (Hnum4 : ln (INR (S (S k))) * ln (INR (S (S k))) + 1 <=
                    C_m * exp (2 * eps * ln (INR (S k)))).
    { pose proof (Rinv_0_lt_compat eps Heps).
      assert (H00 : 0 <= / eps * / eps) by nra.
      pose proof (Rmult_le_compat_l (/ eps * / eps) _ _ H00 Hexp2).
      assert (Hsum : ln (INR (S (S k))) * ln (INR (S (S k))) + 1 <=
                     ((/ eps * / eps) + 1) * (exp (2 * eps * ln 2) * exp (2 * eps * ln (INR (S k))))) by lra.
      eapply Rle_trans; [exact Hsum |].
      rewrite <- Rmult_assoc.
      apply Rmult_le_compat_r; [left; apply exp_pos |].
      unfold C_m. apply Rmult_le_compat_r; [left; apply exp_pos | nra]. }
    unfold radial_decay.
    eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply exp_pos | exact Hnum4] |].
    rewrite Rmult_assoc, <- exp_plus.
    replace (2 * eps * ln (INR (S k)) + - (sig_pos + 1) * ln (INR (S k)))
      with (- (1 + sig_pos - 2 * eps) * ln (INR (S k))) by ring.
    lra. }
  destruct (Hbound_aux (sig_pos / 4) ltac:(lra)) as [C0 [HC0 Hbd0]].
  destruct (Rsum_nat_converges_of_pseries_dom
              (fun k => (ln (INR (S (S k))) * ln (INR (S (S k))) + 1) * exp (- (sig_pos + 1) * ln (INR (S k))))
              C0 (1 + sig_pos / 2) HC0 ltac:(lra)) as [S_lim HS_lim].
  { intro k. rewrite Rabs_pos_eq.
    - pose proof (Hbd0 k) as Hk. replace (1 + sig_pos - 2 * (sig_pos / 4)) with (1 + sig_pos / 2) in Hk by lra; exact Hk.
    - apply Rmult_le_pos; [pose proof (Rle_0_sqr (ln (INR (S (S k))))); unfold Rsqr in *; lra | left; apply exp_pos]. }
  exists S_lim; split; [exact HS_lim |].
  intros eps Heps.
  destruct (Hbound_aux (sig_pos / 4) ltac:(lra)) as [C1 [HC1 Hbd1]].
  exists C1; split; [exact HC1 |].
  intro k; pose proof (Hbd1 k) as Hk.
  replace (1 + sig_pos - 2 * (sig_pos / 4)) with (1 + sig_pos / 2) in Hk by lra; exact Hk.
Qed.
