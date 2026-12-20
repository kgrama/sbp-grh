(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2c_CauchyDiskFormula.v — Cauchy Integral Formula on Disks from
    Circle Homotopy (strictly below P108/P117).

    Re-exports [P87ap2b_CauchyHomotopy] and proves [cauchy_circle_formula].
    Zero [Admitted], zero custom [Axiom]/[Parameter], zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 RiemannInt RiemannInt_SF MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87d_EtaZeroMirror P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore.
From SBP Require Export P87ap2b_CauchyHomotopy.
Import ListNotations.

Open Scope R_scope.

Lemma c_abs_0_1 : c_abs (0, 1) = 1.
Proof.
  unfold c_abs, c_norm2; cbn [fst snd].
  replace (0 * 0 + 1 * 1) with 1 by ring; apply sqrt_1.
Qed.

Lemma local_lip_implies_continuous : forall (f : R -> R) a b K,
  0 <= K ->
  (forall x y, a - 1 <= x <= b + 1 -> a - 1 <= y <= b + 1 ->
     Rabs (f x - f y) <= K * Rabs (x - y)) ->
  forall x, a <= x <= b -> continuity_pt f x.
Proof.
  intros f a b K HK Hlip x Hx eps Heps.
  exists (Rmin 1 (eps / (K + 1))); split; [apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra] |].
  intros y [_ Hyd]. change (Rabs (y - x) < Rmin 1 (eps / (K + 1))) in Hyd.
  assert (Hy1 : Rabs (y - x) < 1) by (eapply Rlt_le_trans; [exact Hyd | apply Rmin_l]).
  apply Rabs_def2 in Hy1.
  apply Rle_lt_trans with (K * Rabs (y - x)); [apply Hlip; lra |].
  assert (Hyd2 : Rabs (y - x) < eps / (K + 1)) by (eapply Rlt_le_trans; [exact Hyd | apply Rmin_r]).
  assert (H1 : K * Rabs (y - x) <= K * (eps / (K + 1))) by (apply Rmult_le_compat_l; lra).
  assert (H2 : K * (eps / (K + 1)) < eps).
  { apply Rmult_lt_reg_r with (K + 1); [lra |].
    unfold Rdiv; replace (K * (eps * / (K + 1)) * (K + 1)) with (K * eps) by (field; lra); nra. }
  lra.
Qed.

Lemma local_lip_implies_RiemannInt : forall (f : R -> R) a b K,
  a <= b -> 0 <= K ->
  (forall x y, a - 1 <= x <= b + 1 -> a - 1 <= y <= b + 1 ->
     Rabs (f x - f y) <= K * Rabs (x - y)) ->
  Riemann_integrable f a b.
Proof.
  intros f a b K Hab HK Hlip.
  apply continuity_implies_RiemannInt; [exact Hab |].
  exact (local_lip_implies_continuous f a b K HK Hlip).
Qed.

Lemma c_sub_rot_bound : forall r1 r2 th1 th2 : R,
  0 <= r1 -> 0 <= r2 ->
  c_abs (c_sub (r1 * cos th1, r1 * sin th1) (r2 * cos th2, r2 * sin th2)) <=
  Rabs (r1 - r2) + r2 * (2 * Rabs (th1 - th2)).
Proof.
  intros r1 r2 th1 th2 Hr1 Hr2.
  replace (c_sub (r1 * cos th1, r1 * sin th1) (r2 * cos th2, r2 * sin th2))
    with (c_add ((r1 - r2) * cos th1, (r1 - r2) * sin th1)
                (r2 * (cos th1 - cos th2), r2 * (sin th1 - sin th2)))
    by (unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
  eapply Rle_trans; [apply c_abs_triang |].
  assert (H1 : c_abs ((r1 - r2) * cos th1, (r1 - r2) * sin th1) = Rabs (r1 - r2)).
  { replace ((r1 - r2) * cos th1, (r1 - r2) * sin th1) with (c_scale (r1 - r2) (cos th1, sin th1))
      by (unfold c_scale; cbn [fst snd]; f_equal; ring).
    rewrite c_abs_scale, c_abs_unit_rot, Rmult_1_r; reflexivity. }
  assert (H2 : c_abs (r2 * (cos th1 - cos th2), r2 * (sin th1 - sin th2)) <= r2 * (2 * Rabs (th1 - th2))).
  { eapply Rle_trans; [apply c_abs_le_re_im | cbn [fst snd]].
    rewrite !Rabs_mult, (Rabs_pos_eq r2) by exact Hr2.
    destruct (trig_lip th1 th2) as [Hc Hs].
    assert (r2 * Rabs (cos th1 - cos th2) <= r2 * Rabs (th1 - th2)) by (apply Rmult_le_compat_l; assumption).
    assert (r2 * Rabs (sin th1 - sin th2) <= r2 * Rabs (th1 - th2)) by (apply Rmult_le_compat_l; assumption).
    lra. }
  lra.
Qed.

Lemma c_sub_rot_same_r : forall r th1 th2 : R,
  0 <= r ->
  c_abs (c_sub (r * cos th1, r * sin th1) (r * cos th2, r * sin th2)) <=
  (2 * r) * Rabs (th1 - th2).
Proof.
  intros r th1 th2 Hr.
  eapply Rle_trans; [apply c_sub_rot_bound; exact Hr |].
  rewrite Rminus_diag_eq, Rabs_R0, Rplus_0_l by reflexivity. right; ring.
Qed.

Lemma rot_quad_rem_bound : forall r th d : R,
  0 <= r ->
  c_abs (c_sub (c_sub (r * cos (th + d), r * sin (th + d)) (r * cos th, r * sin th))
               (c_scale d (- r * sin th, r * cos th))) <= 2 * r * (d * d).
Proof.
  intros r th d Hr.
  eapply Rle_trans; [apply c_abs_le_re_im | unfold c_sub, c_scale; cbn [fst snd]].
  destruct (trig_quad_rem th d) as [Hc Hs].
  replace (r * cos (th + d) - r * cos th - d * (- r * sin th))
    with (r * (cos (th + d) - cos th + d * sin th)) by ring.
  replace (r * sin (th + d) - r * sin th - d * (r * cos th))
    with (r * (sin (th + d) - sin th - d * cos th)) by ring.
  rewrite !Rabs_mult, (Rabs_pos_eq r) by exact Hr.
  assert (r * Rabs (cos (th + d) - cos th + d * sin th) <= r * (d * d)) by (apply Rmult_le_compat_l; assumption).
  assert (r * Rabs (sin (th + d) - sin th - d * cos th) <= r * (d * d)) by (apply Rmult_le_compat_l; assumption).
  lra.
Qed.

Lemma c_homotopy_step_r :
  forall F F' sg0 sg1 t0 t1 z0 rad w K r_eps,
    0 < rad -> 0 < r_eps -> r_eps <= rad / 4 ->
    0 <= K ->
    (forall z, c_abs (c_sub z z0) <= rad -> in_box sg0 sg1 t0 t1 z) ->
    (forall z, in_box sg0 sg1 t0 t1 z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
    (forall z h, in_box sg0 sg1 t0 t1 z -> in_box sg0 sg1 t0 t1 (c_add z h) ->
       c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
       c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
    c_abs (c_sub w z0) <= rad / 2 ->
    let H1 := fun th => c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                                     (c_inv (c_sub (c_add z0 (rad * cos th, rad * sin th)) w)))
                              (- rad * sin th, rad * cos th) in
    exists pr1_re : Riemann_integrable (fun th => fst (H1 th)) 0 (2 * PI),
    exists pr1_im : Riemann_integrable (fun th => snd (H1 th)) 0 (2 * PI),
      c_abs (c_sub (RiemannInt pr1_re, RiemannInt pr1_im) (c_mul (0, 2 * PI) (F w))) <= 8 * PI * K * r_eps.
Proof.
  intros F F' sg0 sg1 t0 t1 z0 rad w K r_eps HR Hr_eps Hreps_bd HK Hdisk Hbd Hder Hw H1.
  set (G := fun u => c_mul (F u) (c_inv (c_sub u w))).
  set (G' := fun u => c_mul (c_sub (c_mul (F' u) (c_sub u w)) (F u))
                            (c_inv (c_mul (c_sub u w) (c_sub u w)))).
  set (rho := fun s => r_eps + s * (rad - r_eps)).
  set (z_hom := fun s th => c_add (c_add w (c_scale s (c_sub z0 w)))
                                  (rho s * cos th, rho s * sin th)).
  set (z_s := fun th => c_add (c_sub z0 w) ((rad - r_eps) * cos th, (rad - r_eps) * sin th)).
  set (z_th := fun s th => (- rho s * sin th, rho s * cos th)).
  set (z_sth := fun th => (- (rad - r_eps) * sin th, (rad - r_eps) * cos th)).
  set (z_thth := fun s th => (- rho s * cos th, - rho s * sin th)).
  set (H_hom := fun s th => c_mul (G (z_hom s th)) (z_th s th)).
  set (H_s_hom := fun s th => c_add (c_mul (c_mul (G' (z_hom s th)) (z_s th)) (z_th s th))
                                    (c_mul (G (z_hom s th)) (z_sth th))).
  set (K_hom := fun s th => c_mul (G (z_hom s th)) (z_s th)).
  assert (Hrho_bd : forall s, 0 <= s <= 1 -> r_eps <= rho s /\ rho s <= rad).
  { intros s Hs; unfold rho; nra. }
  assert (Hz_in_disk : forall s th, 0 <= s <= 1 -> c_abs (c_sub (z_hom s th) z0) <= rad).
  { intros s th Hs.
    replace (c_sub (z_hom s th) z0)
      with (c_add (c_scale (1 - s) (c_sub w z0)) (rho s * cos th, rho s * sin th))
      by (unfold z_hom; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang |].
    rewrite c_abs_scale, (Rabs_pos_eq (1 - s)) by lra.
    destruct (Hrho_bd s Hs) as [Hr_lo Hr_hi].
    rewrite c_abs_rot_scaled by lra.
    unfold rho; nra. }
  assert (Hz_in_box : forall s th, 0 <= s <= 1 -> in_box sg0 sg1 t0 t1 (z_hom s th))
    by (intros s th Hs; apply Hdisk, Hz_in_disk; exact Hs).
  assert (Hz_far_w : forall s th, 0 <= s <= 1 -> r_eps <= c_abs (c_sub (z_hom s th) w)).
  { intros s th Hs.
    replace (c_sub (z_hom s th) w)
      with (c_add (c_scale s (c_sub z0 w)) (rho s * cos th, rho s * sin th))
      by (unfold z_hom; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [| apply c_abs_sub_lower].
    destruct (Hrho_bd s Hs) as [Hr_lo _].
    rewrite c_abs_rot_scaled by lra.
    rewrite c_abs_scale, (Rabs_pos_eq s) by lra.
    rewrite c_abs_sub_rev in Hw.
    assert (s * c_abs (c_sub z0 w) <= s * (rad / 2)) by (apply Rmult_le_compat_l; lra).
    unfold rho; nra. }
  destruct (inv_shift_quad_bound F F' sg0 sg1 t0 t1 K w r_eps HK Hr_eps Hbd Hder) as [Kq [HKq Hq_spec]].
  destruct (inv_shift_G'_lip F F' sg0 sg1 t0 t1 K w r_eps HK Hr_eps Hbd Hder) as [Kg [HKg Hg_spec]].
  set (K_G := K / r_eps + Kq + Kg + 1).
  assert (HKre0 : 0 <= K / r_eps) by (unfold Rdiv; apply Rmult_le_pos; [exact HK | left; apply Rinv_0_lt_compat; exact Hr_eps]).
  assert (HKG0 : 0 <= K_G) by (unfold K_G; lra).
  assert (HG_univ : forall u1 u2,
    in_box sg0 sg1 t0 t1 u1 -> in_box sg0 sg1 t0 t1 u2 ->
    r_eps <= c_abs (c_sub u1 w) -> r_eps <= c_abs (c_sub u2 w) ->
    c_abs (G u1) <= K_G /\ c_abs (G' u1) <= K_G /\
    c_abs (c_sub (c_sub (G u2) (G u1)) (c_mul (G' u1) (c_sub u2 u1))) <=
      K_G * (c_abs (c_sub u2 u1) * c_abs (c_sub u2 u1)) /\
    c_abs (c_sub (G' u2) (G' u1)) <= K_G * c_abs (c_sub u2 u1)).
  { intros u1 u2 Hu1 Hu2 Hru1 Hru2.
    set (dh := c_sub u2 u1).
    assert (Hu1h : c_add u1 dh = u2)
      by (unfold dh; destruct u1, u2; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    pose proof (Hq_spec u1 dh Hu1 ltac:(rewrite Hu1h; exact Hu2) Hru1 ltac:(rewrite Hu1h; exact Hru2)) as [HG1 [Hqd _]].
    rewrite Hu1h in Hqd.
    pose proof (Hg_spec u1 u2 Hu1 Hu2 Hru1 Hru2) as [_ [HG'1 HG'lip]].
    repeat split.
    - unfold G in *; unfold K_G; lra.
    - unfold G' in *; unfold K_G; lra.
    - unfold G, G' in *. eapply Rle_trans; [exact Hqd |].
      apply Rmult_le_compat_r; [apply Rmult_le_pos; apply c_abs_nonneg' | unfold K_G; lra].
    - unfold G' in *. eapply Rle_trans; [exact HG'lip |].
      apply Rmult_le_compat_r; [apply c_abs_nonneg' | unfold K_G; lra]. }
  set (K_z := 4 * rad + 2).
  assert (HKz0 : 0 <= K_z) by (unfold K_z; lra).
  (* Step A: Fix s in [0, 1] -> th-integrability and K_hom derivative on [-1, 2*PI + 1] *)
  set (M_th := 2 * M_lip_quad K_G K_z).
  assert (HMth : 0 <= M_th) by (unfold M_th; pose proof (M_lip_quad_nonneg K_G K_z HKG0 HKz0); lra).
  assert (Hth_s : forall s, 0 <= s <= 1 ->
    (forall th1 th2, - 1 <= th1 <= 2 * PI + 1 -> - 1 <= th2 <= 2 * PI + 1 ->
       Rabs (fst (H_hom s th1) - fst (H_hom s th2)) <= M_th * Rabs (th1 - th2) /\
       Rabs (snd (H_hom s th1) - snd (H_hom s th2)) <= M_th * Rabs (th1 - th2) /\
       Rabs (fst (H_s_hom s th1) - fst (H_s_hom s th2)) <= M_th * Rabs (th1 - th2) /\
       Rabs (snd (H_s_hom s th1) - snd (H_s_hom s th2)) <= M_th * Rabs (th1 - th2)) /\
    (forall th, 0 <= th <= 2 * PI ->
       derivable_pt_lim (fun u => fst (K_hom s u)) th (fst (H_s_hom s th)) /\
       derivable_pt_lim (fun u => snd (K_hom s u)) th (snd (H_s_hom s th)))).
  { intros s Hs.
    destruct (Hrho_bd s Hs) as [Hr_lo Hr_hi].
    set (M1 := M_lip_quad K_G K_z).
    assert (HM1 : 0 <= M1) by (unfold M1; exact (M_lip_quad_nonneg K_G K_z HKG0 HKz0)).
    destruct (comp_mul_lip_and_quad G G' (z_hom s) (z_th s) (z_th s) (z_thth s) (-1) (2 * PI + 1) K_G K_z
                ltac:(pose proof PI_RGT_0; lra) HKG0 HKz0) as [Hlip1 [_ _]].
    - intros th _; pose proof (HG_univ (z_hom s th) (z_hom s th) (Hz_in_box s th Hs) (Hz_in_box s th Hs) (Hz_far_w s th Hs) (Hz_far_w s th Hs)) as [? [? _]]; split; assumption.
    - intros th1 th2 _ _; pose proof (HG_univ (z_hom s th1) (z_hom s th2) (Hz_in_box s th1 Hs) (Hz_in_box s th2 Hs) (Hz_far_w s th1 Hs) (Hz_far_w s th2 Hs)) as [_ [_ [? ?]]]; split; assumption.
    - intros th1 th2 _ _.
      replace (c_sub (z_hom s th2) (z_hom s th1))
        with (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1))
        by (unfold z_hom; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
      apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
    - intros th _; repeat split.
      + replace (z_th s th) with (c_scale (rho s) (- sin th, cos th))
          by (unfold z_th; unfold c_scale; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_scale, (Rabs_pos_eq (rho s)) by lra.
        replace (- sin th, cos th) with (c_mul (0, 1) (cos th, sin th))
          by (unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_unit_rot.
        replace (c_abs (0, 1)) with 1 by (unfold c_abs, c_norm2; cbn [fst snd]; replace (0*0+1*1) with 1 by ring; rewrite sqrt_1; reflexivity).
        unfold K_z; lra.
      + replace (z_th s th) with (c_scale (rho s) (- sin th, cos th))
          by (unfold z_th; unfold c_scale; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_scale, (Rabs_pos_eq (rho s)) by lra.
        replace (- sin th, cos th) with (c_mul (0, 1) (cos th, sin th))
          by (unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_unit_rot.
        replace (c_abs (0, 1)) with 1 by (unfold c_abs, c_norm2; cbn [fst snd]; replace (0*0+1*1) with 1 by ring; rewrite sqrt_1; reflexivity).
        unfold K_z; lra.
      + replace (z_thth s th) with (c_scale (- rho s) (cos th, sin th))
          by (unfold z_thth, c_scale; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_scale, c_abs_unit_rot, Rmult_1_r.
        rewrite Rabs_Ropp, Rabs_pos_eq by lra; unfold K_z; lra.
    - intros th1 th2 _ _; repeat split.
      + replace (c_sub (z_th s th2) (z_th s th1)) with (c_mul (0, 1) (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1)))
          by (unfold z_th, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_0_1, Rmult_1_l.
        eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
        apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
      + replace (c_sub (z_thth s th2) (z_thth s th1)) with (c_scale (-1) (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1)))
          by (unfold z_thth, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_scale, (Rabs_left (-1) ltac:(lra)), Rmult_1_l || (rewrite c_abs_scale; replace (Rabs (-1)) with 1 by (unfold Rabs; destruct (Rcase_abs (-1)); lra); rewrite Rmult_1_l).
        eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
        apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
      + replace (c_sub (z_th s th2) (z_th s th1)) with (c_mul (0, 1) (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1)))
          by (unfold z_th, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_0_1, Rmult_1_l.
        eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
        apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
    - intros th d _ _; split.
      + replace (c_sub (c_sub (z_hom s (th + d)) (z_hom s th)) (c_scale d (z_th s th)))
          with (c_sub (c_sub (rho s * cos (th + d), rho s * sin (th + d)) (rho s * cos th, rho s * sin th))
                      (c_scale d (- rho s * sin th, rho s * cos th)))
          by (unfold z_hom, z_th; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply rot_quad_rem_bound; lra |].
        apply Rmult_le_compat_r; [nra | unfold K_z; lra].
      + replace (c_sub (c_sub (z_th s (th + d)) (z_th s th)) (c_scale d (z_thth s th)))
          with (c_mul (0, 1) (c_sub (c_sub (rho s * cos (th + d), rho s * sin (th + d)) (rho s * cos th, rho s * sin th))
                                     (c_scale d (- rho s * sin th, rho s * cos th))))
          by (unfold z_th, z_thth, c_sub, c_scale, c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul.
        replace (c_abs (0, 1)) with 1 by (unfold c_abs, c_norm2; cbn [fst snd]; replace (0*0+1*1) with 1 by ring; rewrite sqrt_1; reflexivity).
        rewrite Rmult_1_l; eapply Rle_trans; [apply rot_quad_rem_bound; lra |].
        apply Rmult_le_compat_r; [nra | unfold K_z; lra].
    - set (M2 := M_lip_quad K_G K_z).
      assert (HM2 : 0 <= M2) by (unfold M2; exact (M_lip_quad_nonneg K_G K_z HKG0 HKz0)).
      destruct (comp_mul_lip_and_quad G G' (z_hom s) (z_th s) z_s z_sth (-1) (2 * PI + 1) K_G K_z
                  ltac:(pose proof PI_RGT_0; lra) HKG0 HKz0) as [Hlip2' [_ Hder2]].
      + intros th _; pose proof (HG_univ (z_hom s th) (z_hom s th) (Hz_in_box s th Hs) (Hz_in_box s th Hs) (Hz_far_w s th Hs) (Hz_far_w s th Hs)) as [? [? _]]; split; assumption.
      + intros th1 th2 _ _; pose proof (HG_univ (z_hom s th1) (z_hom s th2) (Hz_in_box s th1 Hs) (Hz_in_box s th2 Hs) (Hz_far_w s th1 Hs) (Hz_far_w s th2 Hs)) as [_ [_ [? ?]]]; split; assumption.
      + intros th1 th2 _ _.
        replace (c_sub (z_hom s th2) (z_hom s th1))
          with (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1))
          by (unfold z_hom; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
        eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
        apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
      + intros th _; repeat split.
        * replace (z_th s th) with (c_scale (rho s) (- sin th, cos th)) by (unfold z_th, c_scale; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_scale, (Rabs_pos_eq (rho s)) by lra.
          replace (- sin th, cos th) with (c_mul (0, 1) (cos th, sin th)) by (unfold c_mul; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_mul, c_abs_unit_rot.
          replace (c_abs (0, 1)) with 1 by (unfold c_abs, c_norm2; cbn [fst snd]; replace (0*0+1*1) with 1 by ring; rewrite sqrt_1; reflexivity).
          unfold K_z; lra.
        * unfold z_s; eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_rot_scaled, c_abs_sub_rev by lra; unfold K_z; lra].
        * replace (z_sth th) with (c_mul (0, 1) ((rad - r_eps) * cos th, (rad - r_eps) * sin th))
            by (unfold z_sth, c_mul; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_mul, c_abs_rot_scaled by lra.
          replace (c_abs (0, 1)) with 1 by (unfold c_abs, c_norm2; cbn [fst snd]; replace (0*0+1*1) with 1 by ring; rewrite sqrt_1; reflexivity).
          unfold K_z; lra.
      + intros th1 th2 _ _; repeat split.
        * replace (c_sub (z_s th2) (z_s th1))
            with (c_sub ((rad - r_eps) * cos th2, (rad - r_eps) * sin th2) ((rad - r_eps) * cos th1, (rad - r_eps) * sin th1))
            by (unfold z_s, c_add, c_sub; cbn [fst snd]; f_equal; ring).
          eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
          apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
        * replace (c_sub (z_sth th2) (z_sth th1))
            with (c_mul (0, 1) (c_sub ((rad - r_eps) * cos th2, (rad - r_eps) * sin th2) ((rad - r_eps) * cos th1, (rad - r_eps) * sin th1)))
            by (unfold z_sth, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_mul, c_abs_0_1, Rmult_1_l.
          eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
          apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
        * replace (c_sub (z_th s th2) (z_th s th1)) with (c_mul (0, 1) (c_sub (rho s * cos th2, rho s * sin th2) (rho s * cos th1, rho s * sin th1)))
            by (unfold z_th, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
          rewrite c_abs_mul, c_abs_0_1, Rmult_1_l.
          eapply Rle_trans; [apply c_sub_rot_same_r; lra |].
          apply Rmult_le_compat_r; [apply Rabs_pos | unfold K_z; lra].
      + intros th d _ _; split.
        * replace (c_sub (c_sub (z_hom s (th + d)) (z_hom s th)) (c_scale d (z_th s th)))
            with (c_sub (c_sub (rho s * cos (th + d), rho s * sin (th + d)) (rho s * cos th, rho s * sin th))
                        (c_scale d (- rho s * sin th, rho s * cos th)))
            by (unfold z_hom, z_th; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
          eapply Rle_trans; [apply rot_quad_rem_bound; lra |].
          apply Rmult_le_compat_r; [nra | unfold K_z; lra].
        * replace (c_sub (c_sub (z_s (th + d)) (z_s th)) (c_scale d (z_sth th)))
            with (c_sub (c_sub ((rad - r_eps) * cos (th + d), (rad - r_eps) * sin (th + d)) ((rad - r_eps) * cos th, (rad - r_eps) * sin th))
                        (c_scale d (- (rad - r_eps) * sin th, (rad - r_eps) * cos th)))
            by (unfold z_s, z_sth; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
          eapply Rle_trans; [apply rot_quad_rem_bound; lra |].
          apply Rmult_le_compat_r; [nra | unfold K_z; lra].
      + split.
        * intros th1 th2 H1in H2in.
          destruct (Hlip1 th1 th2 H1in H2in) as [Hla _].
          destruct (Hlip2' th1 th2 H1in H2in) as [_ Hlb].
          assert (Hswap : forall th,
            c_add (c_mul (c_mul (G' (z_hom s th)) (z_th s th)) (z_s th)) (c_mul (G (z_hom s th)) (z_sth th)) =
            H_s_hom s th).
          { intro th; unfold H_s_hom.
            destruct (G' (z_hom s th)), (z_th s th), (z_s th), (G (z_hom s th)), (z_sth th);
              unfold c_add, c_mul; cbn [fst snd]; f_equal; ring. }
          rewrite !Hswap in Hlb.
          rewrite c_abs_sub_rev, (Rabs_minus_sym th2 th1) in Hla, Hlb.
          fold M1 in Hla; fold M2 in Hlb.
          assert (HM_le1 : M1 <= M_th) by (unfold M1, M_th; pose proof (M_lip_quad_nonneg K_G K_z HKG0 HKz0); lra).
          assert (HM_le2 : M2 <= M_th) by (unfold M2, M_th; pose proof (M_lip_quad_nonneg K_G K_z HKG0 HKz0); lra).
          repeat split.
          -- eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds (c_sub (H_hom s th1) (H_hom s th2)))) |].
             unfold H_hom in *; eapply Rle_trans; [exact Hla | apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_le1]].
          -- eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds (c_sub (H_hom s th1) (H_hom s th2)))) |].
             unfold H_hom in *; eapply Rle_trans; [exact Hla | apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_le1]].
          -- eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds (c_sub (H_s_hom s th1) (H_s_hom s th2)))) |].
             eapply Rle_trans; [exact Hlb | apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_le2]].
          -- eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds (c_sub (H_s_hom s th1) (H_s_hom s th2)))) |].
             eapply Rle_trans; [exact Hlb | apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_le2]].
        * intros th Hth.
          destruct (Hder2 th ltac:(lra)) as [Hdr Hdi].
          assert (Hswap :
            c_add (c_mul (c_mul (G' (z_hom s th)) (z_th s th)) (z_s th)) (c_mul (G (z_hom s th)) (z_sth th)) =
            H_s_hom s th)
            by (unfold H_s_hom; destruct (G' (z_hom s th)), (z_th s th), (z_s th), (G (z_hom s th)), (z_sth th);
                unfold c_add, c_mul; cbn [fst snd]; f_equal; ring).
          rewrite Hswap in Hdr, Hdi. split; assumption. }
  (* Step B: Fix th -> uniform quadratic remainder and Lipschitz in s on [0, 1] *)
  assert (Hs_unif :
    exists M_s : R, 0 <= M_s /\
    forall th s1 s2 h, 0 <= s1 <= 1 -> 0 <= s2 <= 1 -> 0 <= s1 + h <= 1 ->
      Rabs (fst (H_hom s1 th) - fst (H_hom s2 th)) <= M_s * Rabs (s1 - s2) /\
      Rabs (snd (H_hom s1 th) - snd (H_hom s2 th)) <= M_s * Rabs (s1 - s2) /\
      Rabs (fst (H_hom (s1 + h) th) - fst (H_hom s1 th) - h * fst (H_s_hom s1 th)) <= M_s * (h * h) /\
      Rabs (snd (H_hom (s1 + h) th) - snd (H_hom s1 th) - h * snd (H_s_hom s1 th)) <= M_s * (h * h)).
  { set (M_s := M_lip_quad K_G K_z).
    assert (HMs0 : 0 <= M_s) by (unfold M_s; exact (M_lip_quad_nonneg K_G K_z HKG0 HKz0)).
    exists M_s; split; [exact HMs0 | intros th s1 s2 h Hs1 Hs2 Hs1h].
    destruct (comp_mul_lip_and_quad G G' (fun s => z_hom s th) (fun _ => z_s th)
                (fun s => z_th s th) (fun _ => z_sth th) 0 1 K_G K_z ltac:(lra) HKG0 HKz0)
      as [Hlip_loc [Hqd_loc _]].
    - intros s Hs; pose proof (HG_univ (z_hom s th) (z_hom s th) (Hz_in_box s th Hs) (Hz_in_box s th Hs) (Hz_far_w s th Hs) (Hz_far_w s th Hs)) as [? [? _]]; split; assumption.
    - intros s1' s2' Hs1' Hs2'; pose proof (HG_univ (z_hom s1' th) (z_hom s2' th) (Hz_in_box s1' th Hs1') (Hz_in_box s2' th Hs2') (Hz_far_w s1' th Hs1') (Hz_far_w s2' th Hs2')) as [_ [_ [? ?]]]; split; assumption.
    - intros s1' s2' _ _.
      replace (c_sub (z_hom s2' th) (z_hom s1' th)) with (c_scale (s2' - s1') (z_s th))
        by (unfold z_hom, z_s, rho; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
      rewrite c_abs_scale, Rmult_comm; apply Rmult_le_compat_r; [apply Rabs_pos |].
      unfold z_s; eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_rot_scaled, c_abs_sub_rev by lra; unfold K_z; lra].
    - intros s Hs; repeat split.
      + unfold z_s; eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_rot_scaled, c_abs_sub_rev by lra; unfold K_z; lra].
      + replace (z_th s th) with (c_mul (0, 1) (rho s * cos th, rho s * sin th))
          by (unfold z_th, c_mul; cbn [fst snd]; f_equal; ring).
        destruct (Hrho_bd s Hs) as [Hr_lo Hr_hi].
        rewrite c_abs_mul, c_abs_0_1, Rmult_1_l, c_abs_rot_scaled by lra. unfold K_z; lra.
      + replace (z_sth th) with (c_mul (0, 1) ((rad - r_eps) * cos th, (rad - r_eps) * sin th))
          by (unfold z_sth, c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_0_1, Rmult_1_l, c_abs_rot_scaled by lra. unfold K_z; lra.
    - intros s1' s2' _ _; repeat split.
      + replace (c_sub (z_th s2' th) (z_th s1' th)) with (c_scale (s2' - s1') (z_sth th))
          by (unfold z_th, z_sth, rho; unfold c_sub, c_scale; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_scale, Rmult_comm; apply Rmult_le_compat_r; [apply Rabs_pos |].
        replace (z_sth th) with (c_mul (0, 1) ((rad - r_eps) * cos th, (rad - r_eps) * sin th))
          by (unfold z_sth, c_mul; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_mul, c_abs_0_1, Rmult_1_l, c_abs_rot_scaled by lra. unfold K_z; lra.
      + replace (c_sub (z_sth th) (z_sth th)) with c_zero by (destruct (z_sth th); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_zero; apply Rmult_le_pos; [exact HKz0 | apply Rabs_pos].
      + replace (c_sub (z_s th) (z_s th)) with c_zero by (destruct (z_s th); unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_zero; apply Rmult_le_pos; [exact HKz0 | apply Rabs_pos].
    - intros s' h' _ _; split.
      + replace (c_sub (c_sub (z_hom (s' + h') th) (z_hom s' th)) (c_scale h' (z_s th))) with c_zero
          by (unfold z_hom, z_s, rho; destruct w, z0; unfold c_add, c_sub, c_scale, c_zero; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_zero; apply Rmult_le_pos; [exact HKz0 | nra].
      + replace (c_sub (c_sub (z_th (s' + h') th) (z_th s' th)) (c_scale h' (z_sth th))) with c_zero
          by (unfold z_th, z_sth, rho; unfold c_sub, c_scale, c_zero; cbn [fst snd]; f_equal; ring).
        rewrite c_abs_zero; apply Rmult_le_pos; [exact HKz0 | nra].
    - destruct (Hlip_loc s1 s2 Hs1 Hs2) as [Hl _].
      pose proof (Hqd_loc s1 h Hs1 Hs1h) as Hq.
      repeat split.
      + eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds (c_sub (H_hom s1 th) (H_hom s2 th)))) |].
        rewrite c_abs_sub_rev; unfold H_hom in *; rewrite (Rabs_minus_sym s1 s2); exact Hl.
      + eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds (c_sub (H_hom s1 th) (H_hom s2 th)))) |].
        rewrite c_abs_sub_rev; unfold H_hom in *; rewrite (Rabs_minus_sym s1 s2); exact Hl.
      + fold M_s in Hq; unfold H_hom, H_s_hom.
        replace (fst (c_mul (G (z_hom (s1 + h) th)) (z_th (s1 + h) th)) -
                 fst (c_mul (G (z_hom s1 th)) (z_th s1 th)) -
                 h * fst (c_add (c_mul (c_mul (G' (z_hom s1 th)) (z_s th)) (z_th s1 th))
                                (c_mul (G (z_hom s1 th)) (z_sth th))))
          with (fst (c_sub (c_sub (c_mul (G (z_hom (s1 + h) th)) (z_th (s1 + h) th))
                                  (c_mul (G (z_hom s1 th)) (z_th s1 th)))
                           (c_scale h (c_add (c_mul (c_mul (G' (z_hom s1 th)) (z_s th)) (z_th s1 th))
                                             (c_mul (G (z_hom s1 th)) (z_sth th))))))
          by (unfold c_sub, c_scale; cbn [fst snd]; ring).
        eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds _)) | exact Hq].
      + fold M_s in Hq; unfold H_hom, H_s_hom.
        replace (snd (c_mul (G (z_hom (s1 + h) th)) (z_th (s1 + h) th)) -
                 snd (c_mul (G (z_hom s1 th)) (z_th s1 th)) -
                 h * snd (c_add (c_mul (c_mul (G' (z_hom s1 th)) (z_s th)) (z_th s1 th))
                                (c_mul (G (z_hom s1 th)) (z_sth th))))
          with (snd (c_sub (c_sub (c_mul (G (z_hom (s1 + h) th)) (z_th (s1 + h) th))
                                  (c_mul (G (z_hom s1 th)) (z_th s1 th)))
                           (c_scale h (c_add (c_mul (c_mul (G' (z_hom s1 th)) (z_s th)) (z_th s1 th))
                                             (c_mul (G (z_hom s1 th)) (z_sth th))))))
          by (unfold c_sub, c_scale; cbn [fst snd]; ring).
        eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds _)) | exact Hq]. }
  destruct Hs_unif as [M_s [HMs0 Hs_prop]].
  assert (H2pi : 0 <= 2 * PI) by (pose proof PI_RGT_0; lra).
  assert (Hpr_H_re : forall s, 0 <= s <= 1 -> Riemann_integrable (fun th => fst (H_hom s th)) 0 (2 * PI)).
  { intros s Hs.
    apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; exact (proj1 (proj1 (Hth_s s Hs) th1 th2 ltac:(lra) ltac:(lra))). }
  assert (Hpr_H_im : forall s, 0 <= s <= 1 -> Riemann_integrable (fun th => snd (H_hom s th)) 0 (2 * PI)).
  { intros s Hs.
    apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; exact (proj1 (proj2 (proj1 (Hth_s s Hs) th1 th2 ltac:(lra) ltac:(lra)))). }
  assert (Hpr_Hs_re : forall s, 0 <= s <= 1 -> Riemann_integrable (fun th => fst (H_s_hom s th)) 0 (2 * PI)).
  { intros s Hs.
    apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; exact (proj1 (proj2 (proj2 (proj1 (Hth_s s Hs) th1 th2 ltac:(lra) ltac:(lra))))). }
  assert (Hpr_Hs_im : forall s, 0 <= s <= 1 -> Riemann_integrable (fun th => snd (H_s_hom s th)) 0 (2 * PI)).
  { intros s Hs.
    apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; exact (proj2 (proj2 (proj2 (proj1 (Hth_s s Hs) th1 th2 ltac:(lra) ltac:(lra))))). }
  (* Step C: d/ds I(s) = int H_s_hom = K(2*PI) - K(0) = 0 -> I(1) = I(0) *)
  assert (HK_per : forall s, K_hom s (2 * PI) = K_hom s 0).
  { intros s. unfold K_hom, G, z_hom, z_s.
    rewrite cos_2PI, sin_2PI, cos_0, sin_0; reflexivity. }
  assert (HInt_Hs_0 : forall s (Hs : 0 <= s <= 1),
    RiemannInt (Hpr_Hs_re s Hs) = 0 /\ RiemannInt (Hpr_Hs_im s Hs) = 0).
  { intros s Hs.
    destruct (Hth_s s Hs) as [Hlip HKder].
    split.
    - rewrite (RiemannInt_ftc _ (fun u => fst (K_hom s u)) 0 (2 * PI) (Hpr_Hs_re s Hs) H2pi).
      + rewrite HK_per; ring.
      + intros th Hth; exact (local_lip_implies_continuous _ 0 (2 * PI) M_th HMth
          (fun x y Hx Hy => proj1 (proj2 (proj2 (Hlip x y ltac:(lra) ltac:(lra))))) th Hth).
      + intros th Hth; exact (proj1 (HKder th Hth)).
    - rewrite (RiemannInt_ftc _ (fun u => snd (K_hom s u)) 0 (2 * PI) (Hpr_Hs_im s Hs) H2pi).
      + rewrite HK_per; ring.
      + intros th Hth; exact (local_lip_implies_continuous _ 0 (2 * PI) M_th HMth
          (fun x y Hx Hy => proj2 (proj2 (proj2 (Hlip x y ltac:(lra) ltac:(lra))))) th Hth).
      + intros th Hth; exact (proj2 (HKder th Hth)). }
  set (I_re := fun u => match Rle_dec 0 u, Rle_dec u 1 with
                        | left H1', left H2' => RiemannInt (Hpr_H_re u (conj H1' H2'))
                        | _, _ => 0 end).
  set (I_im := fun u => match Rle_dec 0 u, Rle_dec u 1 with
                        | left H1', left H2' => RiemannInt (Hpr_H_im u (conj H1' H2'))
                        | _, _ => 0 end).
  assert (HI_const_interior : forall d, 0 < d -> d < 1 / 2 ->
    I_re (1 - d) = I_re d /\ I_im (1 - d) = I_im d).
  { intros d Hd0 Hd12. split; apply deriv_zero_const; try lra; intros s Hs.
    - pose proof (RiemannInt_leibniz_lip (fun u th => fst (H_hom u th)) (fun u th => fst (H_s_hom u th))
                    0 1 0 (2 * PI) M_s ltac:(lra) H2pi HMs0
                    (fun u h th Hu Huh _ => proj1 (proj2 (proj2 (Hs_prop th u u h Hu Hu Huh))))
                    Hpr_H_re Hpr_Hs_re s ltac:(lra)) as Hdl.
      rewrite (RiemannInt_P5 _ (Hpr_Hs_re s ltac:(lra))), (proj1 (HInt_Hs_0 s ltac:(lra))) in Hdl.
      unfold I_re; exact Hdl.
    - pose proof (RiemannInt_leibniz_lip (fun u th => snd (H_hom u th)) (fun u th => snd (H_s_hom u th))
                    0 1 0 (2 * PI) M_s ltac:(lra) H2pi HMs0
                    (fun u h th Hu Huh _ => proj2 (proj2 (proj2 (Hs_prop th u u h Hu Hu Huh))))
                    Hpr_H_im Hpr_Hs_im s ltac:(lra)) as Hdl.
      rewrite (RiemannInt_P5 _ (Hpr_Hs_im s ltac:(lra))), (proj2 (HInt_Hs_0 s ltac:(lra))) in Hdl.
      unfold I_im; exact Hdl. }
  assert (HI_lip : forall s1 s2, 0 <= s1 <= 1 -> 0 <= s2 <= 1 ->
    Rabs (I_re s1 - I_re s2) <= (2 * PI) * M_s * Rabs (s1 - s2) /\
    Rabs (I_im s1 - I_im s2) <= (2 * PI) * M_s * Rabs (s1 - s2)).
  { intros s1 s2 Hs1 Hs2.
    assert (Ire1 : I_re s1 = RiemannInt (Hpr_H_re s1 Hs1)).
    { unfold I_re. destruct (Rle_dec 0 s1) as [H1' | H1']; [destruct (Rle_dec s1 1) as [H2' | H2']; [apply RiemannInt_P5 | exfalso; clear - H2' Hs1; lra] | exfalso; clear - H1' Hs1; lra]. }
    assert (Ire2 : I_re s2 = RiemannInt (Hpr_H_re s2 Hs2)).
    { unfold I_re. destruct (Rle_dec 0 s2) as [H1' | H1']; [destruct (Rle_dec s2 1) as [H2' | H2']; [apply RiemannInt_P5 | exfalso; clear - H2' Hs2; lra] | exfalso; clear - H1' Hs2; lra]. }
    assert (Iim1 : I_im s1 = RiemannInt (Hpr_H_im s1 Hs1)).
    { unfold I_im. destruct (Rle_dec 0 s1) as [H1' | H1']; [destruct (Rle_dec s1 1) as [H2' | H2']; [apply RiemannInt_P5 | exfalso; clear - H2' Hs1; lra] | exfalso; clear - H1' Hs1; lra]. }
    assert (Iim2 : I_im s2 = RiemannInt (Hpr_H_im s2 Hs2)).
    { unfold I_im. destruct (Rle_dec 0 s2) as [H1' | H1']; [destruct (Rle_dec s2 1) as [H2' | H2']; [apply RiemannInt_P5 | exfalso; clear - H2' Hs2; lra] | exfalso; clear - H1' Hs2; lra]. }
    split.
    - rewrite Ire1, Ire2.
      assert (Hdp : Riemann_integrable (fun th => fst (H_hom s1 th) + (-1) * fst (H_hom s2 th)) 0 (2 * PI))
        by (apply RiemannInt_P10; [exact (Hpr_H_re s1 Hs1) | exact (Hpr_H_re s2 Hs2)]).
      replace (RiemannInt (Hpr_H_re s1 Hs1) - RiemannInt (Hpr_H_re s2 Hs2)) with (RiemannInt Hdp)
        by (rewrite (RiemannInt_P13 (Hpr_H_re s1 Hs1) (Hpr_H_re s2 Hs2) Hdp); ring).
      replace (2 * PI * M_s * Rabs (s1 - s2)) with ((M_s * Rabs (s1 - s2)) * (2 * PI - 0)) by ring.
      apply RiemannInt_abs_bound; [exact H2pi | intros th _].
      replace (fst (H_hom s1 th) + -1 * fst (H_hom s2 th)) with (fst (H_hom s1 th) - fst (H_hom s2 th)) by ring.
      exact (proj1 (Hs_prop th s1 s2 0 Hs1 Hs2 ltac:(lra))).
    - rewrite Iim1, Iim2.
      assert (Hdp : Riemann_integrable (fun th => snd (H_hom s1 th) + (-1) * snd (H_hom s2 th)) 0 (2 * PI))
        by (apply RiemannInt_P10; [exact (Hpr_H_im s1 Hs1) | exact (Hpr_H_im s2 Hs2)]).
      replace (RiemannInt (Hpr_H_im s1 Hs1) - RiemannInt (Hpr_H_im s2 Hs2)) with (RiemannInt Hdp)
        by (rewrite (RiemannInt_P13 (Hpr_H_im s1 Hs1) (Hpr_H_im s2 Hs2) Hdp); ring).
      replace (2 * PI * M_s * Rabs (s1 - s2)) with ((M_s * Rabs (s1 - s2)) * (2 * PI - 0)) by ring.
      apply RiemannInt_abs_bound; [exact H2pi | intros th _].
      replace (snd (H_hom s1 th) + -1 * snd (H_hom s2 th)) with (snd (H_hom s1 th) - snd (H_hom s2 th)) by ring.
      exact (proj1 (proj2 (Hs_prop th s1 s2 0 Hs1 Hs2 ltac:(lra)))). }
  assert (HI10 : I_re 1 = I_re 0 /\ I_im 1 = I_im 0).
  { assert (Hgen : forall g : R -> R,
      (forall d, 0 < d -> d < 1 / 2 -> g (1 - d) = g d) ->
      (forall s1 s2, 0 <= s1 <= 1 -> 0 <= s2 <= 1 -> Rabs (g s1 - g s2) <= 2 * PI * M_s * Rabs (s1 - s2)) ->
      g 1 = g 0).
    { intros g Hc Hl. apply cond_eq; intros eps Heps.
      set (d := Rmin (1 / 4) (eps / (8 * PI * (M_s + 1) + 1))).
      assert (Hd0 : 0 < d) by (unfold d; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; [exact Heps | pose proof PI_RGT_0; nra]]).
      assert (Hd12 : d < 1 / 2) by (eapply Rle_lt_trans; [unfold d; apply Rmin_l | lra]).
      replace (g 1 - g 0) with ((g 1 - g (1 - d)) + (g d - g 0)) by (rewrite Hc by assumption; ring).
      eapply Rle_lt_trans; [apply Rabs_triang |].
      pose proof (Hl 1 (1 - d) ltac:(lra) ltac:(lra)) as Hl1.
      pose proof (Hl d 0 ltac:(lra) ltac:(lra)) as Hl0.
      rewrite (Rabs_pos_eq (1 - (1 - d))) in Hl1 by lra.
      rewrite (Rabs_pos_eq (d - 0)) in Hl0 by lra.
      assert (Hd_eps : d <= eps / (8 * PI * (M_s + 1) + 1)) by (unfold d; apply Rmin_r).
      assert (Hpi : 0 < 2 * PI * (M_s + 1)) by (pose proof PI_RGT_0; nra).
      assert (Hmul : 2 * PI * M_s * d <= 2 * PI * (M_s + 1) * (eps / (8 * PI * (M_s + 1) + 1))).
      { apply Rmult_le_compat; [pose proof PI_RGT_0; nra | lra | pose proof PI_RGT_0; nra | exact Hd_eps]. }
      assert (Hlt : 2 * PI * (M_s + 1) * (eps / (8 * PI * (M_s + 1) + 1)) < eps / 2).
      { apply Rmult_lt_reg_r with (8 * PI * (M_s + 1) + 1); [pose proof PI_RGT_0; nra |].
        unfold Rdiv; replace (2 * PI * (M_s + 1) * (eps * / (8 * PI * (M_s + 1) + 1)) * (8 * PI * (M_s + 1) + 1))
          with (2 * PI * (M_s + 1) * eps) by (field; pose proof PI_RGT_0; lra).
        replace (eps * / 2 * (8 * PI * (M_s + 1) + 1)) with (4 * PI * (M_s + 1) * eps + eps / 2) by field.
        pose proof PI_RGT_0; nra. }
      lra. }
    split; apply Hgen;
      [intros d Hd0 Hd12; exact (proj1 (HI_const_interior d Hd0 Hd12))
      | intros s1 s2 Hs1 Hs2; exact (proj1 (HI_lip s1 s2 Hs1 Hs2))
      | intros d Hd0 Hd12; exact (proj2 (HI_const_interior d Hd0 Hd12))
      | intros s1 s2 Hs1 Hs2; exact (proj2 (HI_lip s1 s2 Hs1 Hs2))]. }
  (* Step D: Evaluate H_hom at s = 0 and compare H_hom 1 with H1 *)
  assert (HH0_eq : forall th, H_hom 0 th = c_mul (0, 1) (F (z_hom 0 th))).
  { intro th. unfold H_hom, G.
    assert (Hu0 : c_sub (z_hom 0 th) w = (r_eps * cos th, r_eps * sin th))
      by (unfold z_hom, rho; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
    assert (Hth0 : z_th 0 th = c_mul (0, 1) (c_sub (z_hom 0 th) w))
      by (rewrite Hu0; unfold z_th, rho, c_mul; cbn [fst snd]; f_equal; ring).
    assert (Hnz : c_sub (z_hom 0 th) w <> c_zero) by (apply c_inv_nz; pose proof (Hz_far_w 0 th ltac:(lra)); lra).
    rewrite Hth0.
    replace (c_mul (c_mul (F (z_hom 0 th)) (c_inv (c_sub (z_hom 0 th) w))) (c_mul (0, 1) (c_sub (z_hom 0 th) w)))
      with (c_mul (c_mul (0, 1) (F (z_hom 0 th))) (c_mul (c_sub (z_hom 0 th) w) (c_inv (c_sub (z_hom 0 th) w))))
      by (destruct (F (z_hom 0 th)), (c_inv (c_sub (z_hom 0 th) w)), (c_sub (z_hom 0 th) w); unfold c_mul; cbn [fst snd]; f_equal; ring).
    rewrite c_mul_inv_cancel_l, c_mul_1_r by exact Hnz; reflexivity. }
  assert (HH0_bd : forall th, c_abs (c_sub (H_hom 0 th) (c_mul (0, 1) (F w))) <= 2 * K * r_eps).
  { intro th. rewrite HH0_eq.
    replace (c_sub (c_mul (0, 1) (F (z_hom 0 th))) (c_mul (0, 1) (F w)))
      with (c_mul (0, 1) (c_sub (F (z_hom 0 th)) (F w)))
      by (destruct (F (z_hom 0 th)), (F w); unfold c_sub, c_mul; cbn [fst snd]; f_equal; ring).
    rewrite c_abs_mul, c_abs_0_1, Rmult_1_l.
    set (dh := c_sub (z_hom 0 th) w).
    assert (Hwd : c_add w dh = z_hom 0 th)
      by (unfold dh; destruct (z_hom 0 th), w; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
    assert (Hwin : in_box sg0 sg1 t0 t1 w) by (apply Hdisk; lra).
    pose proof (hol_box_diff_lip F F' sg0 sg1 t0 t1 K HK Hbd Hder w dh Hwin ltac:(rewrite Hwd; apply Hz_in_box; lra)) as Hlf.
    rewrite Hwd in Hlf.
    assert (Hdh_eq : c_abs dh = r_eps).
    { unfold dh; replace (c_sub (z_hom 0 th) w) with (r_eps * cos th, r_eps * sin th)
        by (unfold z_hom, rho; destruct w, z0; unfold c_add, c_sub, c_scale; cbn [fst snd]; f_equal; ring).
      apply c_abs_rot_scaled; lra. }
    rewrite Hdh_eq in Hlf; exact Hlf. }
  assert (HH1_eq : forall th, H_hom 1 th = H1 th).
  { intro th. destruct z0, w.
    unfold H_hom, H1, G, z_hom, z_th, rho, c_add, c_sub, c_scale; cbn [fst snd].
    repeat f_equal; ring. }
  assert (Hpr1_re : Riemann_integrable (fun th => fst (H1 th)) 0 (2 * PI)).
  { apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; rewrite <- !HH1_eq; exact (proj1 (proj1 (Hth_s 1 ltac:(lra)) th1 th2 ltac:(lra) ltac:(lra))). }
  assert (Hpr1_im : Riemann_integrable (fun th => snd (H1 th)) 0 (2 * PI)).
  { apply (local_lip_implies_RiemannInt _ 0 (2 * PI) M_th H2pi HMth).
    intros th1 th2 H1in H2in; rewrite <- !HH1_eq; exact (proj1 (proj2 (proj1 (Hth_s 1 ltac:(lra)) th1 th2 ltac:(lra) ltac:(lra)))). }
  exists Hpr1_re, Hpr1_im.
  assert (HI1_re : RiemannInt Hpr1_re = I_re 0).
  { rewrite <- (proj1 HI10).
    unfold I_re; destruct (Rle_dec 0 1), (Rle_dec 1 1); try lra.
    apply RiemannInt_P18; [exact H2pi | intros th _; rewrite HH1_eq; reflexivity]. }
  assert (HI1_im : RiemannInt Hpr1_im = I_im 0).
  { rewrite <- (proj2 HI10).
    unfold I_im; destruct (Rle_dec 0 1), (Rle_dec 1 1); try lra.
    apply RiemannInt_P18; [exact H2pi | intros th _; rewrite HH1_eq; reflexivity]. }
  rewrite HI1_re, HI1_im.
  set (C0 := c_mul (0, 1) (F w)).
  assert (H2pi_C0 : c_mul (0, 2 * PI) (F w) = (fst C0 * (2 * PI - 0), snd C0 * (2 * PI - 0)))
    by (unfold C0; destruct (F w); unfold c_mul; cbn [fst snd]; f_equal; ring).
  rewrite H2pi_C0.
  assert (HI0_re_diff : Rabs (I_re 0 - fst C0 * (2 * PI - 0)) <= 4 * PI * K * r_eps).
  { unfold I_re; destruct (Rle_dec 0 0) as [Hl1 | Hl1], (Rle_dec 0 1) as [Hl2 | Hl2]; try lra.
    assert (Hconst : Riemann_integrable (fun _ => fst C0) 0 (2 * PI)) by apply RiemannInt_P14.
    assert (Hconst_eq : RiemannInt Hconst = fst C0 * (2 * PI - 0))
      by (rewrite (RiemannInt_P5 Hconst (RiemannInt_P14 _ _ _)); apply RiemannInt_P15).
    assert (Hdp : Riemann_integrable (fun th => fst (H_hom 0 th) + (-1) * fst C0) 0 (2 * PI))
      by (apply RiemannInt_P10; [exact (Hpr_H_re 0 (conj Hl1 Hl2)) | exact Hconst]).
    replace (RiemannInt (Hpr_H_re 0 (conj Hl1 Hl2)) - fst C0 * (2 * PI - 0)) with (RiemannInt Hdp)
      by (rewrite (RiemannInt_P13 (Hpr_H_re 0 (conj Hl1 Hl2)) Hconst Hdp), Hconst_eq; ring).
    replace (4 * PI * K * r_eps) with ((2 * K * r_eps) * (2 * PI - 0)) by ring.
    apply RiemannInt_abs_bound; [exact H2pi | intros th _].
    replace (fst (H_hom 0 th) + -1 * fst C0) with (fst (c_sub (H_hom 0 th) C0))
      by (unfold c_sub; cbn [fst snd]; ring).
    eapply Rle_trans; [exact (proj1 (c_abs_comp_bounds _)) | exact (HH0_bd th)]. }
  assert (HI0_im_diff : Rabs (I_im 0 - snd C0 * (2 * PI - 0)) <= 4 * PI * K * r_eps).
  { unfold I_im; destruct (Rle_dec 0 0) as [Hl1 | Hl1], (Rle_dec 0 1) as [Hl2 | Hl2]; try lra.
    assert (Hconst : Riemann_integrable (fun _ => snd C0) 0 (2 * PI)) by apply RiemannInt_P14.
    assert (Hconst_eq : RiemannInt Hconst = snd C0 * (2 * PI - 0))
      by (rewrite (RiemannInt_P5 Hconst (RiemannInt_P14 _ _ _)); apply RiemannInt_P15).
    assert (Hdp : Riemann_integrable (fun th => snd (H_hom 0 th) + (-1) * snd C0) 0 (2 * PI))
      by (apply RiemannInt_P10; [exact (Hpr_H_im 0 (conj Hl1 Hl2)) | exact Hconst]).
    replace (RiemannInt (Hpr_H_im 0 (conj Hl1 Hl2)) - snd C0 * (2 * PI - 0)) with (RiemannInt Hdp)
      by (rewrite (RiemannInt_P13 (Hpr_H_im 0 (conj Hl1 Hl2)) Hconst Hdp), Hconst_eq; ring).
    replace (4 * PI * K * r_eps) with ((2 * K * r_eps) * (2 * PI - 0)) by ring.
    apply RiemannInt_abs_bound; [exact H2pi | intros th _].
    replace (snd (H_hom 0 th) + -1 * snd C0) with (snd (c_sub (H_hom 0 th) C0))
      by (unfold c_sub; cbn [fst snd]; ring).
    eapply Rle_trans; [exact (proj2 (c_abs_comp_bounds _)) | exact (HH0_bd th)]. }
  eapply Rle_trans; [apply c_abs_le_re_im | unfold c_sub; cbn [fst snd]; lra].
Qed.

Theorem cauchy_circle_formula : forall F F' sg0 sg1 t0 t1 z0 rad w,
  0 < rad ->
  (forall z, c_abs (c_sub z z0) <= rad -> in_box sg0 sg1 t0 t1 z) ->
  is_hol_box F F' sg0 sg1 t0 t1 ->
  c_abs (c_sub w z0) <= rad / 2 ->
  exists pr_re : Riemann_integrable
    (fun th => fst (c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                                  (c_inv (c_sub (c_add z0 (rad * cos th, rad * sin th)) w)))
                           (- rad * sin th, rad * cos th))) 0 (2 * PI),
  exists pr_im : Riemann_integrable
    (fun th => snd (c_mul (c_mul (F (c_add z0 (rad * cos th, rad * sin th)))
                                  (c_inv (c_sub (c_add z0 (rad * cos th, rad * sin th)) w)))
                           (- rad * sin th, rad * cos th))) 0 (2 * PI),
    c_mul (0, 2 * PI) (F w) = (RiemannInt pr_re, RiemannInt pr_im).
Proof.
  intros F F' sg0 sg1 t0 t1 z0 rad w HR Hdisk [K [HK [Hbd Hder]]] Hw.
  destruct (c_homotopy_step_r F F' sg0 sg1 t0 t1 z0 rad w K (rad / 4) HR ltac:(lra) ltac:(lra) HK Hdisk Hbd Hder Hw)
    as [pr_re [pr_im _]].
  exists pr_re, pr_im.
  assert (Hsqueeze : forall a b : R,
    (forall r_eps, 0 < r_eps -> r_eps <= rad / 4 -> Rabs (a - b) <= 8 * PI * K * r_eps) ->
    a = b).
  { intros a b Hbd_r. apply cond_eq; intros eps Heps.
    set (r_eps := Rmin (rad / 4) (eps / (8 * PI * (K + 1) + 1))).
    assert (Hr0 : 0 < r_eps)
      by (unfold r_eps; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; [exact Heps | pose proof PI_RGT_0; nra]]).
    assert (Hr4 : r_eps <= rad / 4) by (unfold r_eps; apply Rmin_l).
    pose proof (Hbd_r r_eps Hr0 Hr4) as H1.
    assert (Hre_lt : r_eps <= eps / (8 * PI * (K + 1) + 1)) by (unfold r_eps; apply Rmin_r).
    assert (Hpi0 : 0 <= 8 * PI * K) by (pose proof PI_RGT_0; nra).
    eapply Rle_lt_trans; [exact H1 |].
    apply Rle_lt_trans with (8 * PI * K * (eps / (8 * PI * (K + 1) + 1))).
    - apply Rmult_le_compat_l; assumption.
    - apply Rmult_lt_reg_r with (8 * PI * (K + 1) + 1); [pose proof PI_RGT_0; nra |].
      unfold Rdiv; replace (8 * PI * K * (eps * / (8 * PI * (K + 1) + 1)) * (8 * PI * (K + 1) + 1))
        with (8 * PI * K * eps) by (field; pose proof PI_RGT_0; lra).
      pose proof PI_RGT_0; nra. }
  apply injective_projections; cbn [fst snd]; symmetry; apply Hsqueeze;
    intros r_eps Hr0 Hr4;
    destruct (c_homotopy_step_r F F' sg0 sg1 t0 t1 z0 rad w K r_eps HR Hr0 Hr4 HK Hdisk Hbd Hder Hw)
      as [pr1_re [pr1_im Hbd_eps]];
    rewrite (RiemannInt_P5 pr1_re pr_re), (RiemannInt_P5 pr1_im pr_im) in Hbd_eps;
    pose proof (c_abs_comp_bounds (c_sub (RiemannInt pr_re, RiemannInt pr_im) (c_mul (0, 2 * PI) (F w))))
      as [Hc1 Hc2];
    [eapply Rle_trans; [exact Hc1 | exact Hbd_eps] | eapply Rle_trans; [exact Hc2 | exact Hbd_eps]].
Qed.

