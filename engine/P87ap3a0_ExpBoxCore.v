(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap3a0_ExpBoxCore.v — Complex Exponential Ray Derivatives, Box Bounds,
    and Holomorphicity of [n^{-s}] on Boxes and Right Half-Planes.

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
(** 1. COMPLEX EXPONENTIAL RAY DERIVATIVES & LIPSCHITZ / QUADRATIC BOUNDS     *)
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

(** ========================================================================= *)
(** 2. BOX MODULUS BOUND & HOLOMORPHICITY OF [nat_cpow_neg]                   *)
(** ========================================================================= *)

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
