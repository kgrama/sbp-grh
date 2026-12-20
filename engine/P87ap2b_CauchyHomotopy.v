(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap2b_CauchyHomotopy.v — 1D Riemann Leibniz Rule & Cauchy Integral
    Formula on Disks via 1-Parameter Circle Homotopy (strictly below P108/P117).

    Zero [Admitted], zero custom [Axiom]/[Parameter], zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra Rseries SeqProp
                           Ranalysis1 RiemannInt RiemannInt_SF MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N09b_RiemannCalculusLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87d_EtaZeroMirror P87ao1a_FiniteComplexSums
                        P87ao2a_TwistedThetaCore.
From SBP Require Export P87ap2a_HolomorphicBoxCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LIPSCHITZ CONTINUITY, INTEGRAL BOUNDS & LEIBNIZ RULE                   *)
(** ========================================================================= *)

Lemma trig_lip : forall th1 th2 : R,
  Rabs (cos th1 - cos th2) <= Rabs (th1 - th2) /\
  Rabs (sin th1 - sin th2) <= Rabs (th1 - th2).
Proof.
  intros th1 th2.
  assert (Hcos : forall a b, a < b -> Rabs (cos b - cos a) <= b - a).
  { intros a b Hab.
    destruct (MVT_cor2 cos (fun x => - sin x) a b Hab) as [c [Hc _]].
    - intros x _; apply derivable_pt_lim_cos.
    - rewrite Hc, Rabs_mult, Rabs_Ropp.
      pose proof (SIN_bound c) as Hs.
      assert (Habs_s : Rabs (sin c) <= 1) by (apply Rabs_le; lra).
      rewrite Rabs_pos_eq with (x := b - a) by lra.
      rewrite <- (Rmult_1_l (b - a)) at 2; apply Rmult_le_compat_r; lra. }
  assert (Hsin : forall a b, a < b -> Rabs (sin b - sin a) <= b - a).
  { intros a b Hab.
    destruct (MVT_cor2 sin cos a b Hab) as [c [Hc _]].
    - intros x _; apply derivable_pt_lim_sin.
    - rewrite Hc, Rabs_mult.
      pose proof (COS_bound c) as Hc'.
      assert (Habs_c : Rabs (cos c) <= 1) by (apply Rabs_le; lra).
      rewrite Rabs_pos_eq with (x := b - a) by lra.
      rewrite <- (Rmult_1_l (b - a)) at 2; apply Rmult_le_compat_r; lra. }
  split; destruct (Rtotal_order th1 th2) as [Hlt | [-> | Hgt]].
  - rewrite (Rabs_minus_sym (cos th1) (cos th2)), (Rabs_minus_sym th1 th2), (Rabs_pos_eq (th2 - th1)) by lra.
    exact (Hcos _ _ Hlt).
  - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; apply Rabs_pos.
  - rewrite (Rabs_pos_eq (th1 - th2)) by lra. exact (Hcos _ _ Hgt).
  - rewrite (Rabs_minus_sym (sin th1) (sin th2)), (Rabs_minus_sym th1 th2), (Rabs_pos_eq (th2 - th1)) by lra.
    exact (Hsin _ _ Hlt).
  - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; apply Rabs_pos.
  - rewrite (Rabs_pos_eq (th1 - th2)) by lra. exact (Hsin _ _ Hgt).
Qed.

Lemma trig_quad_rem : forall th d : R,
  Rabs (cos (th + d) - cos th + d * sin th) <= d * d /\
  Rabs (sin (th + d) - sin th - d * cos th) <= d * d.
Proof.
  intros th d.
  destruct (Req_dec d 0) as [-> | Hd].
  - split; [replace (cos (th + 0) - cos th + 0 * sin th) with 0 by (rewrite Rplus_0_r; ring)
           | replace (sin (th + 0) - sin th - 0 * cos th) with 0 by (rewrite Rplus_0_r; ring)];
      rewrite Rabs_R0; lra.
  - split.
    + destruct (Rtotal_order 0 d) as [Hpos | [H0 | Hneg]]; [| exfalso; lra |].
      * destruct (MVT_cor2 cos (fun x => - sin x) th (th + d) ltac:(lra)) as [c [Hc Hc_in]].
        -- intros x _; apply derivable_pt_lim_cos.
        -- replace (th + d - th) with d in Hc by ring.
           replace (cos (th + d) - cos th + d * sin th) with (d * (sin th - sin c)) by (rewrite Hc; ring).
           rewrite Rabs_mult.
           assert (Hs : Rabs (sin th - sin c) <= Rabs d).
           { eapply Rle_trans; [exact (proj2 (trig_lip th c)) |].
             rewrite Rabs_minus_sym, Rabs_pos_eq by lra. rewrite Rabs_pos_eq by lra. lra. }
           apply Rle_trans with (Rabs d * Rabs d);
             [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hs]
             | right; rewrite Rabs_pos_eq; nra].
      * destruct (MVT_cor2 cos (fun x => - sin x) (th + d) th ltac:(lra)) as [c [Hc Hc_in]].
        -- intros x _; apply derivable_pt_lim_cos.
        -- replace (cos (th + d) - cos th) with (- (cos th - cos (th + d))) by ring.
           replace (th - (th + d)) with (- d) in Hc by ring.
           rewrite Hc.
           replace (- (- sin c * - d) + d * sin th) with (d * (sin th - sin c)) by ring.
           rewrite Rabs_mult.
           assert (Hs : Rabs (sin th - sin c) <= Rabs d).
           { eapply Rle_trans; [exact (proj2 (trig_lip th c)) |].
             rewrite (Rabs_pos_eq (th - c)) by lra.
             unfold Rabs; destruct (Rcase_abs d); lra. }
           apply Rle_trans with (Rabs d * Rabs d);
             [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hs]
             | unfold Rabs; destruct (Rcase_abs d); nra].
    + destruct (Rtotal_order 0 d) as [Hpos | [H0 | Hneg]]; [| exfalso; lra |].
      * destruct (MVT_cor2 sin cos th (th + d) ltac:(lra)) as [c [Hc Hc_in]].
        -- intros x _; apply derivable_pt_lim_sin.
        -- replace (th + d - th) with d in Hc by ring.
           replace (sin (th + d) - sin th - d * cos th) with (d * (cos c - cos th)) by (rewrite Hc; ring).
           rewrite Rabs_mult.
           assert (Hc2 : Rabs (cos c - cos th) <= Rabs d).
           { eapply Rle_trans; [exact (proj1 (trig_lip c th)) |].
             rewrite (Rabs_pos_eq (c - th)) by lra. rewrite (Rabs_pos_eq d) by lra. lra. }
           apply Rle_trans with (Rabs d * Rabs d);
             [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hc2] | rewrite Rabs_pos_eq by lra; right; ring].
      * destruct (MVT_cor2 sin cos (th + d) th ltac:(lra)) as [c [Hc Hc_in]].
        -- intros x _; apply derivable_pt_lim_sin.
        -- replace (sin (th + d) - sin th) with (- (sin th - sin (th + d))) by ring.
           replace (th - (th + d)) with (- d) in Hc by ring.
           rewrite Hc.
           replace (- (cos c * - d) - d * cos th) with (d * (cos c - cos th)) by ring.
           rewrite Rabs_mult.
           assert (Hc2 : Rabs (cos c - cos th) <= Rabs d).
           { eapply Rle_trans; [exact (proj1 (trig_lip c th)) |].
             rewrite Rabs_minus_sym, (Rabs_pos_eq (th - c)) by lra.
             unfold Rabs; destruct (Rcase_abs d); lra. }
           apply Rle_trans with (Rabs d * Rabs d);
             [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hc2] | unfold Rabs; destruct (Rcase_abs d); nra].
Qed.

Lemma global_lip_implies_RiemannInt : forall (f : R -> R) a b K,
  a <= b -> 0 <= K ->
  (forall x y, Rabs (f x - f y) <= K * Rabs (x - y)) ->
  Riemann_integrable f a b.
Proof.
  intros f a b K Hab HK Hlip.
  apply continuity_implies_RiemannInt; [exact Hab |].
  intros x _ eps Heps.
  exists (eps / (K + 1)); split; [apply Rdiv_lt_0_compat; lra |].
  intros y [_ Hyd]. change (Rabs (y - x) < eps / (K + 1)) in Hyd.
  apply Rle_lt_trans with (K * Rabs (y - x)); [apply Hlip |].
  assert (H1 : K * Rabs (y - x) <= K * (eps / (K + 1))) by (apply Rmult_le_compat_l; lra).
  assert (H2 : K * (eps / (K + 1)) < eps).
  { apply Rmult_lt_reg_r with (K + 1); [lra |].
    unfold Rdiv; replace (K * (eps * / (K + 1)) * (K + 1)) with (K * eps) by (field; lra); nra. }
  lra.
Qed.

Theorem RiemannInt_abs_bound : forall (f : R -> R) a b M (pr : Riemann_integrable f a b),
  a <= b ->
  (forall x, a <= x <= b -> Rabs (f x) <= M) ->
  Rabs (RiemannInt pr) <= M * (b - a).
Proof.
  intros f a b M pr Hab Hbd.
  assert (Habs_pr : Riemann_integrable (fun x => Rabs (f x)) a b) by (apply RiemannInt_P16; exact pr).
  eapply Rle_trans; [exact (RiemannInt_P17 pr Habs_pr Hab) |].
  eapply Rle_trans; [apply (RiemannInt_P19 Habs_pr (RiemannInt_P14 a b M) Hab); intros x Hx; apply Hbd; lra |].
  rewrite RiemannInt_P15; right; ring.
Qed.

Theorem RiemannInt_leibniz_lip : forall (f df : R -> R -> R) s0 s1 a b K,
  s0 < s1 -> a <= b -> 0 <= K ->
  (forall s h t, s0 <= s <= s1 -> s0 <= s + h <= s1 -> a <= t <= b ->
     Rabs (f (s + h) t - f s t - h * df s t) <= K * (h * h)) ->
  forall (pr : forall s, s0 <= s <= s1 -> Riemann_integrable (f s) a b)
         (dpr : forall s, s0 <= s <= s1 -> Riemann_integrable (df s) a b)
         s (Hs : s0 < s < s1),
    derivable_pt_lim
      (fun u => match Rle_dec s0 u, Rle_dec u s1 with
                | left H1, left H2 => RiemannInt (pr u (conj H1 H2))
                | _, _ => 0
                end)
      s (RiemannInt (dpr s (conj (Rlt_le _ _ (proj1 Hs)) (Rlt_le _ _ (proj2 Hs))))).
Proof.
  intros f df s0 s1 a b K Hs01 Hab HK Hquad pr dpr s Hs eps Heps.
  pose proof (proj1 Hs) as Hs0; pose proof (proj2 Hs) as Hs1.
  set (del := Rmin (Rmin (s - s0) (s1 - s)) (eps / (K * (b - a) + 1))).
  assert (Hdel : 0 < del).
  { unfold del. apply Rmin_pos; [apply Rmin_pos; lra | apply Rdiv_lt_0_compat; [exact Heps |]].
    assert (0 <= K * (b - a)) by (apply Rmult_le_pos; lra); lra. }
  exists (mkposreal del Hdel); intros h Hhnz Hhdel.
  assert (Hsh_in : s0 <= s + h <= s1).
  { assert (H1 : Rabs h < Rmin (s - s0) (s1 - s))
      by (eapply Rlt_le_trans; [exact Hhdel | unfold del; apply Rmin_l]).
    apply Rabs_def2 in H1.
    pose proof (Rmin_l (s - s0) (s1 - s)); pose proof (Rmin_r (s - s0) (s1 - s)); lra. }
  assert (Hs_in : s0 <= s <= s1) by lra.
  destruct (Rle_dec s0 (s + h)) as [Hsh1 | Hsh1]; [| exfalso; lra].
  destruct (Rle_dec (s + h) s1) as [Hsh2 | Hsh2]; [| exfalso; lra].
  destruct (Rle_dec s0 s) as [Hs1' | Hs1']; [| exfalso; lra].
  destruct (Rle_dec s s1) as [Hs2' | Hs2']; [| exfalso; lra].
  rewrite (RiemannInt_P5 (pr (s + h) (conj Hsh1 Hsh2)) (pr (s + h) Hsh_in)).
  rewrite (RiemannInt_P5 (pr s (conj Hs1' Hs2')) (pr s Hs_in)).
  rewrite (RiemannInt_P5 (dpr s (conj (Rlt_le s0 s (proj1 Hs)) (Rlt_le s s1 (proj2 Hs)))) (dpr s Hs_in)).
  assert (Hdiff_pr : Riemann_integrable (fun t => f (s + h) t + (- 1) * f s t) a b)
    by (apply RiemannInt_P10; [exact (pr (s + h) Hsh_in) | exact (pr s Hs_in)]).
  assert (Hrem_pr : Riemann_integrable (fun t => (f (s + h) t + (- 1) * f s t) + (- h) * df s t) a b)
    by (apply RiemannInt_P10; [exact Hdiff_pr | exact (dpr s Hs_in)]).
  assert (Hrem_val :
    RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in) - h * RiemannInt (dpr s Hs_in) =
    RiemannInt Hrem_pr).
  { rewrite (RiemannInt_P13 Hdiff_pr (dpr s Hs_in) Hrem_pr),
            (RiemannInt_P13 (pr (s + h) Hsh_in) (pr s Hs_in) Hdiff_pr). ring. }
  assert (Hrem_bd : Rabs (RiemannInt Hrem_pr) <= K * (b - a) * (h * h)).
  { replace (K * (b - a) * (h * h)) with ((K * (h * h)) * (b - a)) by ring.
    apply RiemannInt_abs_bound; [exact Hab | intros t Ht].
    replace (f (s + h) t + -1 * f s t + - h * df s t) with (f (s + h) t - f s t - h * df s t) by ring.
    apply Hquad; assumption. }
  assert (Hnum_bd : Rabs (RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in) - h * RiemannInt (dpr s Hs_in)) <=
                    K * (b - a) * (h * h)) by (rewrite Hrem_val; exact Hrem_bd).
  assert (Hquot : Rabs ((RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in)) / h - RiemannInt (dpr s Hs_in)) =
                  Rabs (RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in) - h * RiemannInt (dpr s Hs_in)) / Rabs h).
  { replace ((RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in)) / h - RiemannInt (dpr s Hs_in))
      with ((RiemannInt (pr (s + h) Hsh_in) - RiemannInt (pr s Hs_in) - h * RiemannInt (dpr s Hs_in)) / h)
      by (field; exact Hhnz).
    unfold Rdiv. rewrite Rabs_mult, Rabs_inv. reflexivity. }
  rewrite Hquot.
  assert (Habs_h_pos : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hhnz).
  apply (Rmult_lt_reg_r (Rabs h)); [exact Habs_h_pos |].
  unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  assert (Hh2 : h * h = Rabs h * Rabs h) by (unfold Rabs; destruct (Rcase_abs h); ring).
  rewrite Hh2 in Hnum_bd.
  eapply Rle_lt_trans; [exact Hnum_bd |].
  assert (Hh_eps : Rabs h < eps / (K * (b - a) + 1))
    by (eapply Rlt_le_trans; [exact Hhdel | unfold del; apply Rmin_r]).
  assert (HKba : 0 <= K * (b - a)) by (apply Rmult_le_pos; lra).
  assert (Hstep : K * (b - a) * Rabs h < eps).
  { apply Rle_lt_trans with (K * (b - a) * (eps / (K * (b - a) + 1)));
      [apply Rmult_le_compat_l; lra |].
    apply Rmult_lt_reg_r with (K * (b - a) + 1); [lra |].
    unfold Rdiv; replace (K * (b - a) * (eps * / (K * (b - a) + 1)) * (K * (b - a) + 1))
      with (K * (b - a) * eps) by (field; lra). nra. }
  rewrite <- Rmult_assoc.
  apply Rmult_lt_compat_r; [exact Habs_h_pos | exact Hstep].
Qed.

(** ========================================================================= *)
(** 2. COMPLEX HELPERS, CHAIN-PRODUCT ESTIMATE & HOMOTOPY INVARIANCE          *)
(** ========================================================================= *)

Lemma c_abs_sub_lower : forall a b : C,
  c_abs b - c_abs a <= c_abs (c_add a b).
Proof.
  intros a b.
  assert (Hb : b = c_add (c_add a b) (c_sub c_zero a))
    by (destruct a, b; unfold c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring).
  pose proof (c_abs_triang (c_add a b) (c_sub c_zero a)) as Htri.
  rewrite <- Hb, c_abs_opp in Htri; lra.
Qed.

Lemma c_abs_unit_rot : forall th : R,
  c_abs (cos th, sin th) = 1.
Proof.
  intro th. unfold c_abs, c_norm2; cbn [fst snd].
  pose proof (sin2_cos2 th) as Hsc; unfold Rsqr in Hsc.
  replace (cos th * cos th + sin th * sin th) with 1 by lra; apply sqrt_1.
Qed.

Lemma c_abs_rot_scaled : forall r th : R,
  0 <= r -> c_abs (r * cos th, r * sin th) = r.
Proof.
  intros r th Hr.
  replace (r * cos th, r * sin th) with (c_mul (r, 0) (cos th, sin th))
    by (unfold c_mul; cbn [fst snd]; f_equal; ring).
  rewrite c_abs_mul, c_abs_unit_rot, Rmult_1_r.
  unfold c_abs, c_norm2; cbn [fst snd].
  rewrite Rmult_0_l, Rplus_0_r, sqrt_square by exact Hr; reflexivity.
Qed.

Lemma c_abs_comp_bounds : forall z : C,
  Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z.
Proof.
  intros [x y]; unfold c_abs, c_norm2; cbn [fst snd].
  split; rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr;
    pose proof (Rle_0_sqr x); pose proof (Rle_0_sqr y); unfold Rsqr in *; nra.
Qed.

Lemma inv_shift_G'_lip : forall F F' a b c d K w r0,
  0 <= K -> 0 < r0 ->
  (forall z, in_box a b c d z -> c_abs (F z) <= K /\ c_abs (F' z) <= K) ->
  (forall z h, in_box a b c d z -> in_box a b c d (c_add z h) ->
     c_abs (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h)) <= K * (c_abs h * c_abs h) /\
     c_abs (c_sub (F' (c_add z h)) (F' z)) <= K * c_abs h) ->
  exists K_g : R, 0 <= K_g /\
  forall z1 z2,
    in_box a b c d z1 -> in_box a b c d z2 ->
    r0 <= c_abs (c_sub z1 w) -> r0 <= c_abs (c_sub z2 w) ->
    let G := fun u => c_mul (F u) (c_inv (c_sub u w)) in
    let G' := fun u => c_mul (c_sub (c_mul (F' u) (c_sub u w)) (F u))
                             (c_inv (c_mul (c_sub u w) (c_sub u w))) in
    c_abs (G z1) <= K_g /\
    c_abs (G' z1) <= K_g /\
    c_abs (c_sub (G' z2) (G' z1)) <= K_g * c_abs (c_sub z2 z1).
Proof.
  intros F F' a b c d K w r0 HK Hr0 Hbd Hder.
  destruct (hol_box_id a b c d) as [KB [HKB0 [HbdB _]]].
  set (Umax := KB + c_abs w + 1).
  assert (HUmax : 1 <= Umax) by (unfold Umax; pose proof (c_abs_nonneg' w); lra).
  set (K_F := 2 * K * Umax + 4 * K).
  set (K_inv2 := 2 * Umax / (r0 * r0 * r0 * r0)).
  set (K_num := K * Umax + K).
  set (K_g := K / r0 + K_num / (r0 * r0) + K_F / (r0 * r0) + K_num * K_inv2 + 1).
  assert (HKF : 0 <= K_F) by (unfold K_F; pose proof (Rmult_le_pos K Umax HK ltac:(lra)); lra).
  assert (HKnum : 0 <= K_num) by (unfold K_num; pose proof (Rmult_le_pos K Umax HK ltac:(lra)); lra).
  assert (HKinv2 : 0 <= K_inv2).
  { unfold K_inv2, Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; repeat apply Rmult_lt_0_compat; exact Hr0]. }
  assert (HKg : 0 <= K_g).
  { unfold K_g, Rdiv.
    repeat apply Rplus_le_le_0_compat; try lra;
      apply Rmult_le_pos; try lra; left; apply Rinv_0_lt_compat; try exact Hr0;
      repeat apply Rmult_lt_0_compat; exact Hr0. }
  exists K_g; split; [exact HKg |].
  intros z1 z2 Hz1 Hz2 Hr1 Hr2 G G'.
  assert (Hu1_bd : c_abs (c_sub z1 w) <= Umax).
  { eapply Rle_trans; [apply c_abs_sub_triang |]. pose proof (proj1 (HbdB z1 Hz1)); unfold Umax; lra. }
  assert (Hu2_bd : c_abs (c_sub z2 w) <= Umax).
  { eapply Rle_trans; [apply c_abs_sub_triang |]. pose proof (proj1 (HbdB z2 Hz2)); unfold Umax; lra. }
  assert (Hu1_nz : c_sub z1 w <> c_zero) by (apply c_inv_nz; lra).
  assert (Hu2_nz : c_sub z2 w <> c_zero) by (apply c_inv_nz; lra).
  destruct (Hbd z1 Hz1) as [HF1 HF'1], (Hbd z2 Hz2) as [HF2 HF'2].
  assert (HG1 : c_abs (G z1) <= K / r0).
  { unfold G; rewrite c_abs_mul, c_abs_inv_eq by exact Hu1_nz; unfold Rdiv.
    apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; lra | exact HF1
      | apply Rinv_le_contravar; [exact Hr0 | exact Hr1]]. }
  assert (HG'1 : c_abs (G' z1) <= K_num / (r0 * r0)).
  { unfold G'.
    assert (Huu1 : c_mul (c_sub z1 w) (c_sub z1 w) <> c_zero)
      by (intro H0; apply (proj1 (c_mul_zero_iff _ _)) in H0; destruct H0; contradiction).
    rewrite c_abs_mul, c_abs_inv_eq, c_abs_mul by exact Huu1.
    assert (Hn : c_abs (c_sub (c_mul (F' z1) (c_sub z1 w)) (F z1)) <= K_num).
    { eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_mul; unfold K_num].
      assert (c_abs (F' z1) * c_abs (c_sub z1 w) <= K * Umax)
        by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF'1 | exact Hu1_bd]). lra. }
    unfold K_num, Rdiv; apply Rmult_le_compat;
      [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; lra | exact Hn
      | apply Rinv_le_contravar; [apply Rmult_lt_0_compat; exact Hr0 | apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | exact Hr1 | exact Hr1]]]. }
  assert (HKr0 : 0 <= K / r0) by (unfold Rdiv; apply Rmult_le_pos; [exact HK | left; apply Rinv_0_lt_compat; exact Hr0]).
  assert (HKnr : 0 <= K_num / (r0 * r0)) by (unfold Rdiv; apply Rmult_le_pos; [exact HKnum | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; exact Hr0]).
  assert (HKFr : 0 <= K_F / (r0 * r0)) by (unfold Rdiv; apply Rmult_le_pos; [exact HKF | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; exact Hr0]).
  assert (HKninv : 0 <= K_num * K_inv2) by (apply Rmult_le_pos; [exact HKnum | exact HKinv2]).
  split; [unfold K_g; lra |].
  split; [unfold K_g; lra |].
  set (h := c_sub z2 z1).
  assert (Hz1h : c_add z1 h = z2)
    by (unfold h; destruct z1, z2; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
  pose proof (hol_box_diff_lip F F' a b c d K HK Hbd Hder z1 h Hz1 ltac:(rewrite Hz1h; exact Hz2)) as HlipF.
  pose proof (proj2 (Hder z1 h Hz1 ltac:(rewrite Hz1h; exact Hz2))) as HlipF'.
  rewrite Hz1h in HlipF, HlipF'.
  set (u1 := c_sub z1 w). set (u2 := c_sub z2 w).
  set (N1 := c_sub (c_mul (F' z1) u1) (F z1)).
  set (N2 := c_sub (c_mul (F' z2) u2) (F z2)).
  assert (Huu1 : c_mul u1 u1 <> c_zero)
    by (intro H0; apply (proj1 (c_mul_zero_iff _ _)) in H0; destruct H0; contradiction).
  assert (Huu2 : c_mul u2 u2 <> c_zero)
    by (intro H0; apply (proj1 (c_mul_zero_iff _ _)) in H0; destruct H0; contradiction).
  assert (Hsplit : c_sub (G' z2) (G' z1) =
    c_add (c_mul (c_sub N2 N1) (c_inv (c_mul u2 u2)))
          (c_mul N1 (c_sub (c_inv (c_mul u2 u2)) (c_inv (c_mul u1 u1))))).
  { unfold G'; fold u1 u2 N1 N2.
    destruct N1, N2, (c_inv (c_mul u1 u1)), (c_inv (c_mul u2 u2));
      unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring. }
  assert (HN_diff : c_abs (c_sub N2 N1) <= K_F * c_abs h).
  { replace (c_sub N2 N1) with
      (c_sub (c_add (c_mul (c_sub (F' z2) (F' z1)) u2) (c_mul (F' z1) h))
             (c_sub (F z2) (F z1)))
      by (unfold N1, N2, u1, u2, h;
          destruct (F' z2), (F' z1), (F z2), (F z1), z1, z2, w;
          unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
    eapply Rle_trans; [apply c_abs_sub_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_triang | rewrite !c_abs_mul].
    assert (H1 : c_abs (c_sub (F' z2) (F' z1)) * c_abs u2 <= K * c_abs h * Umax).
    { apply Rle_trans with ((K * c_abs h) * Umax);
        [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HlipF' | exact Hu2_bd] | right; ring]. }
    assert (H2 : c_abs (F' z1) * c_abs h <= K * c_abs h)
      by (apply Rmult_le_compat_r; [apply c_abs_nonneg' | exact HF'1]).
    assert (Hkm : 0 <= K * c_abs h * Umax)
      by (apply Rmult_le_pos; [apply Rmult_le_pos; [exact HK | apply c_abs_nonneg'] | lra]).
    assert (Hkh : 0 <= K * c_abs h) by (apply Rmult_le_pos; [exact HK | apply c_abs_nonneg']).
    unfold K_F; replace ((2 * K * Umax + 4 * K) * c_abs h) with (2 * (K * c_abs h * Umax) + 4 * (K * c_abs h)) by ring. lra. }
  assert (HI_diff : c_abs (c_sub (c_inv (c_mul u2 u2)) (c_inv (c_mul u1 u1))) <= K_inv2 * c_abs h).
  { assert (Hid : c_sub (c_inv (c_mul u2 u2)) (c_inv (c_mul u1 u1)) =
                  c_mul (c_mul (c_sub u1 u2) (c_add u1 u2))
                        (c_mul (c_inv (c_mul u1 u1)) (c_inv (c_mul u2 u2)))).
    { set (i1 := c_inv (c_mul u1 u1)). set (i2 := c_inv (c_mul u2 u2)).
      assert (Hc1 : c_mul (c_mul u1 u1) i1 = c_one) by (apply c_mul_inv_cancel_l; exact Huu1).
      assert (Hc2 : c_mul (c_mul u2 u2) i2 = c_one) by (apply c_mul_inv_cancel_l; exact Huu2).
      replace (c_sub i2 i1) with (c_sub (c_mul (c_mul u1 u1) (c_mul i1 i2))
                                       (c_mul (c_mul u2 u2) (c_mul i1 i2))).
      - rewrite c_mul_sub_distr_r. f_equal.
        destruct u1, u2; unfold c_sub, c_add, c_mul; cbn [fst snd]; f_equal; ring.
      - replace (c_mul (c_mul u1 u1) (c_mul i1 i2)) with (c_mul (c_mul (c_mul u1 u1) i1) i2)
          by (destruct u1, i1, i2; unfold c_mul; cbn [fst snd]; f_equal; ring).
        replace (c_mul (c_mul u2 u2) (c_mul i1 i2)) with (c_mul (c_mul (c_mul u2 u2) i2) i1)
          by (destruct u2, i1, i2; unfold c_mul; cbn [fst snd]; f_equal; ring).
        rewrite Hc1, Hc2, !c_mul_1_l; reflexivity. }
    rewrite Hid, !c_abs_mul, !c_abs_inv_eq, !c_abs_mul by assumption.
    replace (c_sub u1 u2) with (c_sub c_zero h)
      by (unfold u1, u2, h; destruct z1, z2, w; unfold c_sub, c_zero; cbn [fst snd]; f_equal; ring).
    rewrite c_abs_opp.
    assert (Hadd : c_abs (c_add u1 u2) <= 2 * Umax)
      by (eapply Rle_trans; [apply c_abs_triang | unfold u1, u2; lra]).
    assert (Hi1 : / (c_abs u1 * c_abs u1) <= / (r0 * r0))
      by (apply Rinv_le_contravar; [apply Rmult_lt_0_compat; exact Hr0 | apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | unfold u1; exact Hr1 | unfold u1; exact Hr1]]).
    assert (Hi2 : / (c_abs u2 * c_abs u2) <= / (r0 * r0))
      by (apply Rinv_le_contravar; [apply Rmult_lt_0_compat; exact Hr0 | apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | unfold u2; exact Hr2 | unfold u2; exact Hr2]]).
    assert (Hprod_inv : / (c_abs u1 * c_abs u1) * / (c_abs u2 * c_abs u2) <= / (r0 * r0 * r0 * r0)).
    { replace (/ (r0 * r0 * r0 * r0)) with (/ (r0 * r0) * / (r0 * r0))
        by (field; lra).
      apply Rmult_le_compat; [left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; unfold u1; lra
                             | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; unfold u2; lra
                             | exact Hi1 | exact Hi2]. }
    assert (Hh0 : 0 <= c_abs h) by apply c_abs_nonneg'.
    apply Rle_trans with ((c_abs h * (2 * Umax)) * / (r0 * r0 * r0 * r0)).
    - apply Rmult_le_compat;
        [apply Rmult_le_pos; apply c_abs_nonneg'
        | apply Rmult_le_pos; left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; [unfold u1; lra | unfold u1; lra | unfold u2; lra | unfold u2; lra]
        | apply Rmult_le_compat_l; [exact Hh0 | exact Hadd]
        | exact Hprod_inv].
    - unfold K_inv2, Rdiv; right; ring. }
  rewrite Hsplit; eapply Rle_trans; [apply c_abs_triang | rewrite !c_abs_mul].
  rewrite c_abs_inv_eq, c_abs_mul by exact Huu2.
  assert (HN1 : c_abs N1 <= K_num).
  { unfold N1; eapply Rle_trans; [apply c_abs_sub_triang | rewrite c_abs_mul; unfold K_num].
    assert (c_abs (F' z1) * c_abs u1 <= K * Umax)
      by (apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HF'1 | exact Hu1_bd]). lra. }
  assert (Hu2_inv : / (c_abs u2 * c_abs u2) <= / (r0 * r0))
    by (apply Rinv_le_contravar; [apply Rmult_lt_0_compat; exact Hr0 | apply Rmult_le_compat; [left; exact Hr0 | left; exact Hr0 | unfold u2; exact Hr2 | unfold u2; exact Hr2]]).
  assert (Ht1 : c_abs (c_sub N2 N1) * / (c_abs u2 * c_abs u2) <= (K_F / (r0 * r0)) * c_abs h).
  { apply Rle_trans with ((K_F * c_abs h) * / (r0 * r0));
      [apply Rmult_le_compat; [apply c_abs_nonneg' | left; apply Rinv_0_lt_compat; apply Rmult_lt_0_compat; unfold u2; lra | exact HN_diff | exact Hu2_inv]
      | unfold Rdiv; right; ring]. }
  assert (Ht2 : c_abs N1 * c_abs (c_sub (c_inv (c_mul u2 u2)) (c_inv (c_mul u1 u1))) <= (K_num * K_inv2) * c_abs h).
  { apply Rle_trans with (K_num * (K_inv2 * c_abs h));
      [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HN1 | exact HI_diff]
      | right; ring]. }
  assert (Hh0 : 0 <= c_abs h) by apply c_abs_nonneg'.
  assert (Hle_Kg : K_F / (r0 * r0) + K_num * K_inv2 <= K_g) by (unfold K_g; unfold Rdiv in *; lra).
  assert (Hmul : (K_F / (r0 * r0) + K_num * K_inv2) * c_abs h <= K_g * c_abs h)
    by (apply Rmult_le_compat_r; assumption).
  unfold h in *; lra.
Qed.

Definition M_lip_quad (K_G K_z : R) : R :=
  let K_G' := K_G * (K_z * K_z + K_z + 2) in
  8 * (K_G + K_G' + 1) * (K_z * K_z * K_z + K_z * K_z + K_z + 1) + 1.

Lemma M_lip_quad_nonneg : forall K_G K_z,
  0 <= K_G -> 0 <= K_z -> 0 <= M_lip_quad K_G K_z.
Proof.
  intros K_G K_z HKG HKz. unfold M_lip_quad.
  assert (0 <= K_G * (K_z * K_z + K_z + 2))
    by (apply Rmult_le_pos; [exact HKG | pose proof (Rle_0_sqr K_z); unfold Rsqr in *; nra]).
  assert (0 <= (K_G + K_G * (K_z * K_z + K_z + 2) + 1) * (K_z * K_z * K_z + K_z * K_z + K_z + 1))
    by (apply Rmult_le_pos; [lra | repeat apply Rplus_le_le_0_compat; try lra; repeat apply Rmult_le_pos; exact HKz]).
  lra.
Qed.

Lemma comp_mul_lip_and_quad :
  forall (G G' : C -> C) (z z' v v' : R -> C) (a b K_G K_z : R),
    a < b -> 0 <= K_G -> 0 <= K_z ->
    (forall x, a <= x <= b -> c_abs (G (z x)) <= K_G /\ c_abs (G' (z x)) <= K_G) ->
    (forall x y, a <= x <= b -> a <= y <= b ->
       c_abs (c_sub (c_sub (G (z y)) (G (z x))) (c_mul (G' (z x)) (c_sub (z y) (z x)))) <=
         K_G * (c_abs (c_sub (z y) (z x)) * c_abs (c_sub (z y) (z x))) /\
       c_abs (c_sub (G' (z y)) (G' (z x))) <= K_G * c_abs (c_sub (z y) (z x))) ->
    (forall x y, a <= x <= b -> a <= y <= b -> c_abs (c_sub (z y) (z x)) <= K_z * Rabs (y - x)) ->
    (forall x, a <= x <= b -> c_abs (z' x) <= K_z /\ c_abs (v x) <= K_z /\ c_abs (v' x) <= K_z) ->
    (forall x y, a <= x <= b -> a <= y <= b ->
                 c_abs (c_sub (v y) (v x)) <= K_z * Rabs (y - x) /\
                 c_abs (c_sub (v' y) (v' x)) <= K_z * Rabs (y - x) /\
                 c_abs (c_sub (z' y) (z' x)) <= K_z * Rabs (y - x)) ->
    (forall x h, a <= x <= b -> a <= x + h <= b ->
       c_abs (c_sub (c_sub (z (x + h)) (z x)) (c_scale h (z' x))) <= K_z * (h * h) /\
       c_abs (c_sub (c_sub (v (x + h)) (v x)) (c_scale h (v' x))) <= K_z * (h * h)) ->
    let M := M_lip_quad K_G K_z in
    let P := fun x => c_mul (G (z x)) (v x) in
    let P' := fun x => c_add (c_mul (c_mul (G' (z x)) (z' x)) (v x))
                             (c_mul (G (z x)) (v' x)) in
    (forall x y, a <= x <= b -> a <= y <= b ->
                 c_abs (c_sub (P y) (P x)) <= M * Rabs (y - x) /\
                 c_abs (c_sub (P' y) (P' x)) <= M * Rabs (y - x)) /\
    (forall x h, a <= x <= b -> a <= x + h <= b ->
       c_abs (c_sub (c_sub (P (x + h)) (P x)) (c_scale h (P' x))) <= M * (h * h)) /\
    (forall x, a < x < b ->
               derivable_pt_lim (fun u => fst (P u)) x (fst (P' x)) /\
               derivable_pt_lim (fun u => snd (P u)) x (snd (P' x))).
Proof.
  intros G G' z z' v v' a b K_G K_z Hab HKG HKz HG_bd HG_der Hz_lip Hbd_zv Hlip_zv Hquad_zv.
  set (K_G' := K_G * (K_z * K_z + K_z + 2)).
  assert (HKG' : 0 <= K_G')
    by (unfold K_G'; apply Rmult_le_pos; [exact HKG | pose proof (Rle_0_sqr K_z); unfold Rsqr in *; nra]).
  intros M P P'.
  assert (HM0 : 0 <= M) by (unfold M; exact (M_lip_quad_nonneg K_G K_z HKG HKz)).
  assert (HM_def : M = 8 * (K_G + K_G' + 1) * (K_z * K_z * K_z + K_z * K_z + K_z + 1) + 1)
    by (unfold M, M_lip_quad, K_G'; reflexivity).
  assert (HG_lip : forall x y, a <= x <= b -> a <= y <= b ->
    c_abs (c_sub (G (z y)) (G (z x))) <= K_G' * Rabs (y - x)).
  { intros x y Hx Hy.
    destruct (Rle_lt_dec (Rabs (y - x)) 1) as [Hle1 | Hgt1].
    - set (dz := c_sub (z y) (z x)).
      set (rG := c_sub (c_sub (G (z y)) (G (z x))) (c_mul (G' (z x)) dz)).
      replace (c_sub (G (z y)) (G (z x))) with (c_add rG (c_mul (G' (z x)) dz))
        by (unfold rG; destruct (G (z y)), (G (z x)), (G' (z x)), dz; unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang | rewrite c_abs_mul].
      pose proof (proj1 (HG_der x y Hx Hy)) as HrG. fold dz in HrG.
      pose proof (Hz_lip x y Hx Hy) as Hdz. fold dz in Hdz.
      assert (Hr1 : c_abs rG <= K_G * (K_z * K_z) * Rabs (y - x)).
      { apply Rle_trans with (K_G * ((K_z * Rabs (y - x)) * (K_z * Rabs (y - x)))).
        - eapply Rle_trans; [exact HrG |]. apply Rmult_le_compat_l; [exact HKG | apply Rmult_le_compat; try apply c_abs_nonneg'; exact Hdz].
        - replace (K_G * (K_z * Rabs (y - x) * (K_z * Rabs (y - x))))
            with (K_G * (K_z * K_z) * (Rabs (y - x) * Rabs (y - x))) by ring.
          apply Rmult_le_compat_l; [apply Rmult_le_pos; [exact HKG | apply Rmult_le_pos; exact HKz] |].
          rewrite <- (Rmult_1_l (Rabs (y - x))) at 3; apply Rmult_le_compat_r; [apply Rabs_pos | exact Hle1]. }
      assert (Hr2 : c_abs (G' (z x)) * c_abs dz <= K_G * K_z * Rabs (y - x)).
      { apply Rle_trans with (K_G * (K_z * Rabs (y - x)));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (proj2 (HG_bd x Hx)) | exact Hdz] | right; ring]. }
      assert (Hsum : K_G * (K_z * K_z) + K_G * K_z <= K_G')
        by (unfold K_G'; replace (K_G * (K_z * K_z + K_z + 2)) with (K_G * (K_z * K_z) + K_G * K_z + 2 * K_G) by ring; lra).
      eapply Rle_trans; [apply Rplus_le_compat; [exact Hr1 | exact Hr2] |].
      rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r; [apply Rabs_pos | exact Hsum].
    - eapply Rle_trans; [apply c_abs_sub_triang |].
      pose proof (proj1 (HG_bd y Hy)); pose proof (proj1 (HG_bd x Hx)).
      assert (H2k : 2 * K_G <= K_G') by (unfold K_G'; pose proof (Rle_0_sqr K_z); unfold Rsqr in *; nra).
      apply Rle_trans with K_G'; [lra |].
      rewrite <- (Rmult_1_r K_G') at 1.
      apply Rmult_le_compat_l; [exact HKG' | lra]. }
  assert (HM_ge1 : (K_G' * K_z + K_G * K_z <= M)).
  { rewrite HM_def.
    assert (Hnn1 : 0 <= K_G' * K_z) by (apply Rmult_le_pos; assumption).
    assert (Hnn2 : 0 <= K_G * K_z) by (apply Rmult_le_pos; assumption).
    assert (HK2 : 0 <= K_z * K_z) by (apply Rmult_le_pos; exact HKz).
    assert (HK3 : 0 <= K_z * K_z * K_z) by (apply Rmult_le_pos; assumption).
    nra. }
  assert (HM_ge2 : (K_G * K_z * K_z * K_z + K_G * K_z * K_z + K_G * K_z * K_z + K_G' * K_z + K_G * K_z <= M)).
  { rewrite HM_def.
    assert (HK2 : 0 <= K_z * K_z) by (apply Rmult_le_pos; exact HKz).
    assert (HK3 : 0 <= K_z * K_z * K_z) by (apply Rmult_le_pos; assumption).
    nra. }
  assert (HM_ge3 : (K_G * K_z * K_z * K_z + 2 * K_G * K_z * K_z + K_G * K_z <= M)).
  { rewrite HM_def.
    assert (HK2 : 0 <= K_z * K_z) by (apply Rmult_le_pos; exact HKz).
    assert (HK3 : 0 <= K_z * K_z * K_z) by (apply Rmult_le_pos; assumption).
    nra. }
  assert (Hquad : forall x h, a <= x <= b -> a <= x + h <= b ->
    c_abs (c_sub (c_sub (P (x + h)) (P x)) (c_scale h (P' x))) <= M * (h * h)).
  { intros x h Hx Hxh.
    set (dz := c_sub (z (x + h)) (z x)).
    set (rz := c_sub dz (c_scale h (z' x))).
    set (rG := c_sub (c_sub (G (z (x + h))) (G (z x))) (c_mul (G' (z x)) dz)).
    set (dv := c_sub (v (x + h)) (v x)).
    set (rv := c_sub dv (c_scale h (v' x))).
    assert (Hid : c_sub (c_sub (P (x + h)) (P x)) (c_scale h (P' x)) =
      c_add (c_add (c_mul rG (v (x + h)))
                   (c_mul (c_mul (G' (z x)) rz) (v (x + h))))
            (c_add (c_mul (c_mul (G' (z x)) (c_scale h (z' x))) dv)
                   (c_mul (G (z x)) rv))).
    { unfold P, P', rG, rz, rv, dz, dv.
      destruct (G (z (x + h))), (G (z x)), (G' (z x)), (z (x + h)), (z x), (z' x), (v (x + h)), (v x), (v' x);
        unfold c_add, c_sub, c_mul, c_scale; cbn [fst snd]; f_equal; ring. }
    rewrite Hid.
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat; apply c_abs_triang |].
    rewrite !c_abs_mul, c_abs_scale.
    pose proof (proj1 (HG_der x (x + h) Hx Hxh)) as HrG. fold dz in HrG.
    pose proof (Hz_lip x (x + h) Hx Hxh) as Hdz. fold dz in Hdz.
    replace (x + h - x) with h in Hdz by ring.
    pose proof (Hquad_zv x h Hx Hxh) as [Hrz Hrv]. fold dz in Hrz. fold dv in Hrv.
    destruct (Hbd_zv x Hx) as [Hz'x [Hvx _]], (Hbd_zv (x + h) Hxh) as [_ [Hvxh _]].
    pose proof (proj1 (Hlip_zv x (x + h) Hx Hxh)) as Hdv. fold dv in Hdv.
    replace (x + h - x) with h in Hdv by ring.
    assert (Hh2 : Rabs h * Rabs h = h * h) by (unfold Rabs; destruct (Rcase_abs h); ring).
    assert (H1 : c_abs rG * c_abs (v (x + h)) <= K_G * K_z * K_z * K_z * (h * h)).
    { apply Rle_trans with ((K_G * (K_z * Rabs h * (K_z * Rabs h))) * K_z).
      - apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | | exact Hvxh].
        eapply Rle_trans; [exact HrG |]. apply Rmult_le_compat_l; [exact HKG | apply Rmult_le_compat; try apply c_abs_nonneg'; exact Hdz].
      - rewrite <- Hh2; right; ring. }
    assert (H2 : c_abs (G' (z x)) * c_abs rz * c_abs (v (x + h)) <= K_G * K_z * K_z * (h * h)).
    { apply Rle_trans with ((K_G * (K_z * (h * h))) * K_z);
        [apply Rmult_le_compat; [apply Rmult_le_pos; apply c_abs_nonneg' | apply c_abs_nonneg'
          | apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (proj2 (HG_bd x Hx)) | exact Hrz]
          | exact Hvxh]
        | right; ring]. }
    assert (H3 : c_abs (G' (z x)) * (Rabs h * c_abs (z' x)) * c_abs dv <= K_G * K_z * K_z * (h * h)).
    { apply Rle_trans with ((K_G * (Rabs h * K_z)) * (K_z * Rabs h)).
      - apply Rmult_le_compat; [apply Rmult_le_pos; [apply c_abs_nonneg' | apply Rmult_le_pos; [apply Rabs_pos | apply c_abs_nonneg']]
                               | apply c_abs_nonneg' | | exact Hdv].
        apply Rmult_le_compat; [apply c_abs_nonneg' | apply Rmult_le_pos; [apply Rabs_pos | apply c_abs_nonneg']
                               | exact (proj2 (HG_bd x Hx)) | apply Rmult_le_compat_l; [apply Rabs_pos | exact Hz'x]].
      - rewrite <- Hh2; right; ring. }
    assert (H4 : c_abs (G (z x)) * c_abs rv <= K_G * K_z * (h * h)).
    { apply Rle_trans with (K_G * (K_z * (h * h)));
        [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (proj1 (HG_bd x Hx)) | exact Hrv]
        | right; ring]. }
    assert (Hh2_0 : 0 <= h * h) by nra.
    assert (H4le : (K_G * K_z * K_z * K_z + 2 * K_G * K_z * K_z + K_G * K_z) * (h * h) <= M * (h * h))
      by (apply Rmult_le_compat_r; assumption).
    lra. }
  split; [| split].
  - intros xx yy Hx Hy; split.
    + replace (c_sub (P yy) (P xx)) with
        (c_add (c_mul (c_sub (G (z yy)) (G (z xx))) (v yy)) (c_mul (G (z xx)) (c_sub (v yy) (v xx))))
        by (unfold P; destruct (G (z yy)), (G (z xx)), (v yy), (v xx); unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang | rewrite !c_abs_mul].
      assert (H1 : c_abs (c_sub (G (z yy)) (G (z xx))) * c_abs (v yy) <= K_G' * K_z * Rabs (yy - xx)).
      { apply Rle_trans with ((K_G' * Rabs (yy - xx)) * K_z);
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (HG_lip xx yy Hx Hy) | exact (proj1 (proj2 (Hbd_zv yy Hy)))] | right; ring]. }
      assert (H2 : c_abs (G (z xx)) * c_abs (c_sub (v yy) (v xx)) <= K_G * K_z * Rabs (yy - xx)).
      { apply Rle_trans with (K_G * (K_z * Rabs (yy - xx)));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (proj1 (HG_bd xx Hx)) | exact (proj1 (Hlip_zv xx yy Hx Hy))] | right; ring]. }
      assert (H3 : (K_G' * K_z + K_G * K_z) * Rabs (yy - xx) <= M * Rabs (yy - xx))
        by (apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_ge1]).
      lra.
    + replace (c_sub (P' yy) (P' xx)) with
        (c_add (c_add (c_mul (c_mul (c_sub (G' (z yy)) (G' (z xx))) (z' yy)) (v yy))
                      (c_add (c_mul (c_mul (G' (z xx)) (c_sub (z' yy) (z' xx))) (v yy))
                             (c_mul (c_mul (G' (z xx)) (z' xx)) (c_sub (v yy) (v xx)))))
               (c_add (c_mul (c_sub (G (z yy)) (G (z xx))) (v' yy))
                      (c_mul (G (z xx)) (c_sub (v' yy) (v' xx)))))
        by (unfold P'; destruct (G' (z yy)), (G' (z xx)), (G (z yy)), (G (z xx)), (z' yy), (z' xx), (v yy), (v xx), (v' yy), (v' xx);
            unfold c_add, c_sub, c_mul; cbn [fst snd]; f_equal; ring).
      eapply Rle_trans; [apply c_abs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat; [apply c_abs_triang | apply c_abs_triang] |].
      eapply Rle_trans; [apply Rplus_le_compat_r; apply Rplus_le_compat_l; apply c_abs_triang |].
      rewrite !c_abs_mul.
      destruct (Hbd_zv xx Hx) as [Hz'x [Hvx _]], (Hbd_zv yy Hy) as [Hz'y [Hvy Hv'y]].
      destruct (HG_bd xx Hx) as [HGx HG'x].
      destruct (Hlip_zv xx yy Hx Hy) as [Hlv [Hlv' Hlz']].
      pose proof (proj2 (HG_der xx yy Hx Hy)) as HG'lip.
      pose proof (Hz_lip xx yy Hx Hy) as Hdz.
      assert (Ha : c_abs (c_sub (G' (z yy)) (G' (z xx))) * c_abs (z' yy) * c_abs (v yy) <= K_G * K_z * K_z * K_z * Rabs (yy - xx)).
      { apply Rle_trans with ((K_G * (K_z * Rabs (yy - xx)) * K_z) * K_z).
        - apply Rmult_le_compat; [apply Rmult_le_pos; apply c_abs_nonneg' | apply c_abs_nonneg' | | exact Hvy].
          apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | | exact Hz'y].
          eapply Rle_trans; [exact HG'lip |]. apply Rmult_le_compat_l; assumption.
        - right; ring. }
      assert (Hb : c_abs (G' (z xx)) * c_abs (c_sub (z' yy) (z' xx)) * c_abs (v yy) <= K_G * K_z * K_z * Rabs (yy - xx)).
      { apply Rle_trans with ((K_G * (K_z * Rabs (yy - xx))) * K_z);
          [apply Rmult_le_compat; [apply Rmult_le_pos; apply c_abs_nonneg' | apply c_abs_nonneg'
            | apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HG'x | exact Hlz'] | exact Hvy] | right; ring]. }
      assert (Hc : c_abs (G' (z xx)) * c_abs (z' xx) * c_abs (c_sub (v yy) (v xx)) <= K_G * K_z * K_z * Rabs (yy - xx)).
      { apply Rle_trans with ((K_G * K_z) * (K_z * Rabs (yy - xx)));
          [apply Rmult_le_compat; [apply Rmult_le_pos; apply c_abs_nonneg' | apply c_abs_nonneg'
            | apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HG'x | exact Hz'x] | exact Hlv] | right; ring]. }
      assert (Hd : c_abs (c_sub (G (z yy)) (G (z xx))) * c_abs (v' yy) <= K_G' * K_z * Rabs (yy - xx)).
      { apply Rle_trans with ((K_G' * Rabs (yy - xx)) * K_z);
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact (HG_lip xx yy Hx Hy) | exact Hv'y] | right; ring]. }
      assert (He : c_abs (G (z xx)) * c_abs (c_sub (v' yy) (v' xx)) <= K_G * K_z * Rabs (yy - xx)).
      { apply Rle_trans with (K_G * (K_z * Rabs (yy - xx)));
          [apply Rmult_le_compat; [apply c_abs_nonneg' | apply c_abs_nonneg' | exact HGx | exact Hlv'] | right; ring]. }
      assert (Hf : (K_G * K_z * K_z * K_z + K_G * K_z * K_z + K_G * K_z * K_z + K_G' * K_z + K_G * K_z) * Rabs (yy - xx) <= M * Rabs (yy - xx))
        by (apply Rmult_le_compat_r; [apply Rabs_pos | exact HM_ge2]).
      lra.
  - exact Hquad.
  - intros x [Hax Hxb].
    assert (Hcomp_lim : forall (proj : C -> R),
      (forall z1 z2, proj (c_sub z1 z2) = proj z1 - proj z2) ->
      (forall r z1, proj (c_scale r z1) = r * proj z1) ->
      (forall z1, Rabs (proj z1) <= c_abs z1) ->
      derivable_pt_lim (fun u => proj (P u)) x (proj (P' x))).
    { intros proj Hsub Hsc Hle eps Heps.
      set (del := Rmin (Rmin (x - a) (b - x)) (eps / (M + 1))).
      assert (Hdel : 0 < del) by (unfold del; apply Rmin_pos; [apply Rmin_pos; lra | apply Rdiv_lt_0_compat; lra]).
      exists (mkposreal del Hdel); intros h Hh Hhd.
      assert (Hxh : a <= x + h <= b).
      { assert (H1 : Rabs h < Rmin (x - a) (b - x))
          by (eapply Rlt_le_trans; [exact Hhd | unfold del; apply Rmin_l]).
        apply Rabs_def2 in H1. pose proof (Rmin_l (x - a) (b - x)); pose proof (Rmin_r (x - a) (b - x)); lra. }
      pose proof (Hquad x h ltac:(lra) Hxh) as Hq.
      assert (Habs_r : Rabs (proj (P (x + h)) - proj (P x) - h * proj (P' x)) <= M * (h * h)).
      { eapply Rle_trans; [| exact Hq].
        rewrite <- (Hsc h (P' x)), <- Hsub, <- Hsub. apply Hle. }
      replace ((proj (P (x + h)) - proj (P x)) / h - proj (P' x))
        with ((proj (P (x + h)) - proj (P x) - h * proj (P' x)) / h) by (field; exact Hh).
      unfold Rdiv; rewrite Rabs_mult, Rabs_inv.
      assert (Hhp : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh).
      apply (Rmult_lt_reg_r (Rabs h)); [exact Hhp |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
      assert (Hh2 : h * h = Rabs h * Rabs h) by (unfold Rabs; destruct (Rcase_abs h); ring).
      rewrite Hh2 in Habs_r.
      eapply Rle_lt_trans; [exact Habs_r |].
      rewrite <- Rmult_assoc. apply Rmult_lt_compat_r; [exact Hhp |].
      assert (Hh_eps : Rabs h < eps / (M + 1))
        by (eapply Rlt_le_trans; [exact Hhd | unfold del; apply Rmin_r]).
      apply Rle_lt_trans with (M * (eps / (M + 1))); [apply Rmult_le_compat_l; lra |].
      apply Rmult_lt_reg_r with (M + 1); [lra |].
      unfold Rdiv; replace (M * (eps * / (M + 1)) * (M + 1)) with (M * eps) by (field; lra); nra. }
    split; apply Hcomp_lim; intros;
      try (destruct z1, z2; unfold c_sub; cbn [fst snd]; ring);
      try (destruct z1; unfold c_scale; cbn [fst snd]; ring);
      apply c_abs_comp_bounds.
Qed.
