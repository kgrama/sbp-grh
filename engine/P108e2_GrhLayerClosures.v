(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108e2_GrhLayerClosures.v — Memristor-CNN Structural-Match Closures
 *
 *  Discharges Layers 3, 4, and 1 endpoint-only ray barriers factored out of
 *  [P108e_GrhLayerContracts], re-exporting [P108e1_GrhLayerCore].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia Ranalysis1.
From SBP Require Import N05_ContinuousLine N11_GaussianLine N13_SignedCFLine
                        N15_VonMangoldtLine N21_EisensteinLine N25_LogDerivRayLine
                        P00P_SbpLogHeights P00R_CylinderEquivalence P00R1_StarHeightSandwich
                        P00T_ArakelovDivisor P00V_SelmerCylinder
                        P00W_HeterodyneSeesaw P01_BaseVariantCylinder
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P03e_HalfSpacePolyhedron
                        P85f_ComplexDirichlet P85n_PrimeRemainderAbel
                        P87c_PsiEtaModular P87d_EtaZeroMirror P87j_BoundaryNonVanishing
                        P87k_DirichletCylinderL P87l_LandauCylinderCriterion
                        P87o_QuadraticDirichletCylinder
                        P87t_RamanujanCFError P87u_AllOddPrimePeriodZero
                        P87ab1_QuadLogDerivLandau P87ab2_RealPoleCFBridge
                        P87ac_VonMangoldtHetCF
                        P87ad1_GraySpectralPinpoint P87ad2_PolyhedronRelaxFejer
                        P87ae_EulerRamanujanKuttaka P87am_DirichletRamanujanKuttaka
                        P108a_RiemannStripEta P108c_GrhGapContract
                        P108d_GrhPolyhedronHetCF.
From SBP Require P102a_ScaleFilterCore.
From SBP Require Export P108e1_GrhLayerCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 7. MEMRISTOR-CNN STRUCTURAL-MATCH CLOSURES (LAYERS 3, 4 & 1)              *)
(** ========================================================================= *)

(** Full unconditional discharge of [Layer3_ChainedThetaLiftContract]
    (upgrading the partial [layer3_seesaw_and_chain_discharged] by also
    discharging [l3_theorem_A_petersson] at scale [m = exp (ln X / 2)] via
    [P108d1.grh_polyhedron_unconditional_above_half] + [P03e.grh_polyhedron_4_to_cylinders]). *)
Theorem layer3_chained_theta_lift_discharged :
  forall (A B C_sp : Type)
         (xs : list A) (ys : list B) (zs : list C_sp)
         (K1 : A -> B -> R) (K2 : B -> C_sp -> R)
         (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 < phi_q ->
    Layer3_ChainedThetaLiftContract A B C_sp xs ys zs K1 K2 d q phi_q c_q eps C0.
Proof.
  intros A B C_sp xs ys zs K1 K2 d q phi_q c_q eps C0 Hphi.
  apply mk_layer3_chained_theta_lift.
  - intros f g. apply heterodyne_seesaw_exact.
  - intros f z. apply heterodyne_lift_chain_exact.
  - intros X HX.
    destruct (grh_polyhedron_unconditional_above_half d q phi_q c_q 1 Hphi ltac:(lra))
      as [C1 [_ Hpoly]].
    destruct (Hpoly X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
    destruct (grh_polyhedron_4_to_cylinders
                (C1 * exp ((1 / 2 + 1) * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
                (prime_remainder d q X phi_q c_q)
                h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
      as [_ [HP _]].
    exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_hi, 1, 0.
    split; [lra | exact HP].
Qed.

(** Full unconditional discharge of [Layer4_TwistDeterminantContract] at
    exponent [1 / 2 + eps] and scale [m = exp (ln X / 2)], strictly upgrading
    [layer4_chebyshev_scale_witness] from [m = 1] to [m = sqrt X]. *)
Theorem layer4_unconditional_above_half_discharged :
  forall (d : Z) (q : nat) (phi_q c_q eps : R),
    0 < phi_q -> 0 < eps ->
    exists C0,
      Layer4_TwistDeterminantContract
        unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
        d q phi_q c_q (1 / 2 + eps) C0.
Proof.
  intros d q phi_q c_q eps Hphi Heps.
  destruct (grh_polyhedron_unconditional_above_half d q phi_q c_q eps Hphi Heps)
    as [C0 [HC0 Hpoly]].
  exists C0. apply mk_layer4_twist_determinant; [exact HC0 |].
  intros X HX.
  destruct (Hpoly X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
  destruct (grh_polyhedron_4_to_cylinders
              (C0 * exp ((1 / 2 + eps) * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
              (prime_remainder d q X phi_q c_q)
              h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
    as [HS [HP [Hbud _]]].
  exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
  split; [lra | split; [exact Hbud | split; [exact HS | exact HP]]].
Qed.

(** Exact Layer-4 equivalence matching Memristor-CNN top hit
    [grh_polyhedron_eps_iff_prime_remainder_decay]:
    a [Layer4_TwistDeterminantContract] at exponent [eps] exists IF AND ONLY IF
    [grh_polyhedron_eps_conjecture d q phi_q c_q eps] holds. *)
Theorem layer4_iff_grh_polyhedron_eps :
  forall (d : Z) (q : nat) (phi_q c_q eps : R),
    0 <= eps ->
    (exists C0,
       Layer4_TwistDeterminantContract
         unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
         d q phi_q c_q eps C0) <->
    grh_polyhedron_eps_conjecture d q phi_q c_q eps.
Proof.
  intros d q phi_q c_q eps Heps. split.
  - intros [C0 L4].
    apply (proj2 (grh_polyhedron_eps_iff_prime_remainder_decay d q phi_q c_q eps Heps)).
    exists C0. split; [exact (l4_C0_nonneg _ _ _ _ _ _ _ _ _ _ L4) |].
    intros X HX.
    destruct (l4_theorems_BC_collision_ready _ _ _ _ _ _ _ _ _ _ L4 X HX)
      as (m & h_main & V & delta & rowDim & err_lo & err_hi & diag & off_diag & Hm & Hbud & HS & HP).
    assert (HXpos : 0 < INR X) by (apply lt_0_INR; lia).
    eapply grh_gaps_imply_prime_remainder_decay.
    eapply mk_grh_global_gaps;
      [exact HXpos | exact (l4_C0_nonneg _ _ _ _ _ _ _ _ _ _ L4)
      | exact Hm | exact Hbud | exact HS | exact HP].
  - intros [C0 [HC0 Hpoly]].
    exists C0. apply mk_layer4_twist_determinant; [exact HC0 |].
    intros X HX.
    destruct (Hpoly X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
    destruct (grh_polyhedron_4_to_cylinders
                (C0 * exp (eps * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
                (prime_remainder d q X phi_q c_q)
                h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
      as [HS [HP [Hbud _]]].
    exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
    split; [lra | split; [exact Hbud | split; [exact HS | exact HP]]].
Qed.

(** Wires CNN structural matches #01/#02
    ([grh_polyhedron_of_poincare_gray_pinpoint], [grh_polyhedron_of_gray_spectral_pinpoint])
    directly into [Layer4_TwistDeterminantContract]. *)
Theorem layer4_of_poincare_gray_pinpoint :
  forall (d : Z) (q : nat) (phi_q c_q eps : R),
    0 <= eps ->
    grh_poincare_gray_pinpoint d q phi_q c_q ->
    exists C0,
      Layer4_TwistDeterminantContract
        unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
        d q phi_q c_q eps C0.
Proof.
  intros d q phi_q c_q eps Heps Hpin.
  apply (proj2 (layer4_iff_grh_polyhedron_eps d q phi_q c_q eps Heps)).
  exact (grh_polyhedron_of_poincare_gray_pinpoint d q phi_q c_q eps Heps Hpin).
Qed.

Corollary layer4_of_gray_spectral_pinpoint :
  forall (d : Z) (q : nat) (phi_q c_q eps : R),
    0 <= eps ->
    grh_gray_spectral_pinpoint d q phi_q c_q ->
    exists C0,
      Layer4_TwistDeterminantContract
        unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
        d q phi_q c_q eps C0.
Proof.
  intros d q phi_q c_q eps Heps Hpin.
  apply (proj2 (layer4_iff_grh_polyhedron_eps d q phi_q c_q eps Heps)).
  exact (grh_polyhedron_of_gray_spectral_pinpoint d q phi_q c_q eps Heps Hpin).
Qed.

(** Wires CNN match [grh_polyhedron_of_cancelled_sums] into
    [Layer4_TwistDeterminantContract]. *)
Theorem layer4_of_cancelled_sums_uniform :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R) (B_main B_twist : nat -> R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       prime_main_sum q X - ln (INR X) / phi_q - c_q <= B_main X /\
       - Rsum_l (map (fun k => (/ INR k - / INR (S k)) * prime_twist_cum d q k) (seq 1 (X - 1))) <= B_twist X /\
       exp (ln (INR X) / 2) * (B_main X + B_twist X) + 1 <= C0 * exp (eps * ln (INR X))) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps C0.
Proof.
  intros d q phi_q c_q eps C0 B_main B_twist Heps HC0 Hbd.
  apply mk_layer4_twist_determinant; [exact HC0 |].
  intros X HX.
  destruct (Hbd X HX) as [Hm [Ht Hbud]].
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
  destruct (grh_polyhedron_of_cancelled_sums
              d q X phi_q c_q eps C0 (exp (ln (INR X) / 2)) 1 0 (B_main X) (B_twist X)
              HX HC0 (Rle_refl _) ltac:(lra) Hoff Hm Ht Hbud)
    as [[h_main [V_norm [err_lo [err_hi Hp]]]] _].
  destruct (grh_polyhedron_4_to_cylinders
              (C0 * exp (eps * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
              (prime_remainder d q X phi_q c_q)
              h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
    as [HS [HP [Hbud_cyl _]]].
  exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
  split; [lra | split; [exact Hbud_cyl | split; [exact HS | exact HP]]].
Qed.

(** Unconditional non-vanishing of [eta(s)] on [Re(s) > 1], composed from
    [eta_zeta_limit_relation] ([zeta_eta_agree_re_gt_1]),
    [zeta_nonzero_re_gt_1], and [|2^(1-s)| < 1]. *)
Lemma eta_nonzero_re_gt_1 : forall s E,
  1 < fst s ->
  c_lim (eta_partial s) E ->
  E <> c_zero.
Proof.
  intros [sg t] E Hsg HE. cbn [fst] in Hsg.
  assert (Hef_nz : eta_factor (sg, t) <> c_zero).
  { intro Heq. unfold eta_factor in Heq.
    assert (Habs_eq : c_abs (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) = 1).
    { generalize Heq. destruct (nat_cpow_neg 2%nat (sg, t)) as [zr zi]. intro Heq0.
      unfold c_sub, c_scale, c_one, c_zero, c_abs, c_norm2 in *; cbn [fst snd] in *.
      injection Heq0 as Hre Him.
      replace (2 * zr) with 1 by lra.
      replace (2 * zi) with 0 by lra.
      replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1. }
    assert (Hsc : c_abs (c_scale 2 (nat_cpow_neg 2%nat (sg, t))) =
                  2 * c_abs (nat_cpow_neg 2%nat (sg, t))).
    { destruct (nat_cpow_neg 2%nat (sg, t)) as [zr zi].
      unfold c_abs, c_norm2, c_scale; cbn [fst snd].
      replace (2 * zr * (2 * zr) + 2 * zi * (2 * zi))
        with ((2 * 2) * (zr * zr + zi * zi)) by ring.
      rewrite sqrt_mult by nra.
      replace (2 * 2) with (Rsqr 2) by reflexivity.
      rewrite sqrt_Rsqr by lra. reflexivity. }
    rewrite Hsc, nat_cpow_neg_abs in Habs_eq; cbn [fst] in Habs_eq.
    replace (INR 2) with 2 in Habs_eq by (simpl; ring).
    assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hexp_lt : exp (- sg * ln 2) < / 2).
    { replace (/ 2) with (exp (- ln 2))
        by (rewrite exp_Ropp, exp_ln by lra; reflexivity).
      apply exp_increasing; nra. }
    lra. }
  destruct (zeta_eta_agree_re_gt_1 (sg, t) Hsg) as [E0 [Z [HE0 [HZ HE_eq]]]].
  pose proof (c_lim_unique _ _ _ HE HE0) as HE_u.
  pose proof (zeta_nonzero_re_gt_1 (sg, t) Z Hsg HZ) as HZ_nz.
  assert (HZ_ne : Z <> c_zero) by (intro Hz; apply HZ_nz; exact Hz).
  assert (Hn2_ef : 0 < c_norm2 (eta_factor (sg, t)))
    by (apply c_norm2_pos_of_neq_zero; exact Hef_nz).
  assert (Hn2_Z : 0 < c_norm2 Z)
    by (apply c_norm2_pos_of_neq_zero; exact HZ_ne).
  assert (Hn2_E : 0 < c_norm2 E).
  { rewrite HE_u, HE_eq.
    replace (c_norm2 (c_mul (eta_factor (sg, t)) Z))
      with (c_norm2 (eta_factor (sg, t)) * c_norm2 Z).
    - apply Rmult_lt_0_compat; assumption.
    - destruct (eta_factor (sg, t)) as [ar ai], Z as [br bi].
      unfold c_norm2, c_mul; cbn [fst snd]; ring. }
  intro Heq0. rewrite Heq0 in Hn2_E.
  unfold c_norm2, c_zero in Hn2_E; cbn [fst snd] in Hn2_E; lra.
Qed.

(** Horizontal componentwise differentiability of [eta(u + i t)] on [(0, inf)]
    extracted directly from [P108a3.eta_holomorphic_re_pos]. *)
Lemma eta_horiz_derivable_pt_lim :
  forall (E D : R -> C) (t u : R),
    0 < u ->
    (forall v, 0 < v -> c_lim (eta_partial (v, t)) (E v)) ->
    c_lim (eta_deriv_partial (u, t)) (D u) ->
    derivable_pt_lim (fun x => fst (E x)) u (fst (D u)) /\
    derivable_pt_lim (fun x => snd (E x)) u (snd (D u)).
Proof.
  intros E D t u Hu HE HDu.
  destruct (eta_holomorphic_re_pos u t Hu)
    as [E0 [D0 [_ [HE0 [HD0 [_ [_ Hdiff]]]]]]].
  pose proof (c_lim_unique _ _ _ HE0 (HE u Hu)) as HEu.
  pose proof (c_lim_unique _ _ _ HD0 HDu) as HDeq.
  rewrite HEu, HDeq in Hdiff.
  assert (Hcabs_h : forall h : R, c_abs (h, 0) = Rabs h).
  { intro h. unfold c_abs, c_norm2; cbn [fst snd].
    rewrite Rmult_0_l, Rplus_0_r.
    replace (h * h) with (Rsqr h) by reflexivity.
    apply sqrt_Rsqr_abs. }
  assert (Hcomp_le : forall w : C, Rabs (fst w) <= c_abs w /\ Rabs (snd w) <= c_abs w).
  { intros [wr wi]; unfold c_abs, c_norm2; cbn [fst snd].
    split; rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra. }
  split; intros eps Heps;
    destruct (Hdiff (eps / 2) ltac:(lra)) as [d1 [Hd1 Hd1_spec]];
    assert (Hdmin : 0 < Rmin d1 (u / 2)) by (apply Rmin_pos; lra);
    exists (mkposreal (Rmin d1 (u / 2)) Hdmin); intros h Hh0 Hh;
    assert (Hh1 : Rabs h < d1) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_l]);
    assert (Hh2 : Rabs h < u / 2) by (eapply Rlt_le_trans; [exact Hh | apply Rmin_r]);
    assert (Huh : 0 < u + h) by (apply Rabs_def2 in Hh2; lra);
    assert (Hcadd : c_add (u, t) (h, 0) = (u + h, t))
      by (unfold c_add; cbn [fst snd]; f_equal; ring);
    assert (Hspec : c_abs (c_sub (c_sub (E (u + h)) (E u)) (c_mul (D u) (h, 0))) <=
                    (eps / 2) * Rabs h)
      by (rewrite <- (Hcabs_h h); apply Hd1_spec;
          [rewrite Hcabs_h; exact Hh1 | rewrite Hcadd; exact (HE (u + h) Huh)]);
    pose proof (Hcomp_le (c_sub (c_sub (E (u + h)) (E u)) (c_mul (D u) (h, 0))))
      as [Hre_le Him_le];
    assert (Habs_pos : 0 < Rabs h) by (apply Rabs_pos_lt; exact Hh0);
    unfold c_sub, c_mul in Hre_le, Him_le; cbn [fst snd] in Hre_le, Him_le.
  - replace ((fst (E (u + h)) - fst (E u)) / h - fst (D u))
      with ((fst (E (u + h)) - fst (E u) - (fst (D u) * h - snd (D u) * 0)) / h)
      by (field; exact Hh0).
    unfold Rdiv; rewrite Rabs_mult, Rabs_inv.
    apply Rle_lt_trans with (((eps / 2) * Rabs h) * / Rabs h).
    + apply Rmult_le_compat_r;
        [left; apply Rinv_0_lt_compat; exact Habs_pos
        | eapply Rle_trans; [exact Hre_le | exact Hspec]].
    + replace (((eps / 2) * Rabs h) * / Rabs h) with (eps / 2) by (field; lra). lra.
  - replace ((snd (E (u + h)) - snd (E u)) / h - snd (D u))
      with ((snd (E (u + h)) - snd (E u) - (fst (D u) * 0 + snd (D u) * h)) / h)
      by (field; exact Hh0).
    unfold Rdiv; rewrite Rabs_mult, Rabs_inv.
    apply Rle_lt_trans with (((eps / 2) * Rabs h) * / Rabs h).
    + apply Rmult_le_compat_r;
        [left; apply Rinv_0_lt_compat; exact Habs_pos
        | eapply Rle_trans; [exact Him_le | exact Hspec]].
    + replace (((eps / 2) * Rabs h) * / Rabs h) with (eps / 2) by (field; lra). lra.
Qed.

(** Layer 1 [N25] + [P87ab2] endpoint-only ray barrier for [eta]:
    any horizontal log-derivative ODE [eta' = -V * eta] with [Re(V) >= -M]
    on every compact ray [[a, 2]] ([1/2 < a < 1]) propagates non-vanishing from
    [Re(s) = 2] across [(1/2, 1)] and forces [riemann_hypothesis]. *)
Theorem eta_ray_ode_forces_riemann_hypothesis :
  forall (E D V : R -> R -> C),
    (forall sg t, 0 < sg -> c_lim (eta_partial (sg, t)) (E sg t)) ->
    (forall sg t, 0 < sg -> c_lim (eta_deriv_partial (sg, t)) (D sg t)) ->
    (forall sg t, 1 / 2 < sg <= 2 -> D sg t = c_sub c_zero (c_mul (V sg t) (E sg t))) ->
    (forall a t, 1 / 2 < a < 1 -> exists M, forall u, a <= u <= 2 -> - M <= fst (V u t)) ->
    riemann_hypothesis.
Proof.
  intros E D V HE HD Hode HM.
  apply riemann_of_right_half_strip_zero_free.
  intros sg t Hsg [E0 [HE0 Hz0]].
  destruct (HM sg t Hsg) as [M HMu].
  assert (HE2_nz : E 2 t <> c_zero)
    by (exact (eta_nonzero_re_gt_1 (2, t) (E 2 t) ltac:(cbn [fst]; lra) (HE 2 t ltac:(lra)))).
  assert (Hder : forall u, sg <= u <= 2 ->
    derivable_pt_lim (fun x => fst (E x t)) u (fst (D u t)) /\
    derivable_pt_lim (fun x => snd (E x t)) u (snd (D u t))).
  { intros u Hu. apply (eta_horiz_derivable_pt_lim (fun x => E x t) (fun x => D x t) t u);
      [lra | intros v Hv; exact (HE v t Hv) | exact (HD u t ltac:(lra))]. }
  destruct (dirichlet_ode_ray_zero_free_from_endpoint
              (fun x => E x t) (fun x => D x t) (fun x => V x t)
              sg 2 M ltac:(lra) Hder
              (fun u Hu => Hode u t ltac:(lra))
              HMu HE2_nz sg ltac:(lra))
    as [_ [_ Hnz]].
  pose proof (c_lim_unique _ _ _ HE0 (HE sg t ltac:(lra))) as HE_u.
  apply Hnz. rewrite <- HE_u. unfold c_is_zero in Hz0; exact Hz0.
Qed.

(** Layer 1 [N25] + [P87ab2] endpoint-only ray barrier for every odd prime
    quadratic Dirichlet [L(s, chi_p)]: propagates non-vanishing from [Re(s) = 2]
    ([qleg_L_nonzero_re_gt_1]) across all of [Re(s) > 1/2]. *)
Theorem qleg_ray_ode_zero_free_right_half :
  forall (p : Z) (L L' V : R -> R -> C),
    Z.prime p -> (2 < p)%Z ->
    (forall sg t, 0 < sg -> c_lim (dirichlet_L_partial (qleg_cyl p) (sg, t)) (L sg t)) ->
    (forall sg t, 1 / 2 < sg <= 2 ->
       derivable_pt_lim (fun x => fst (L x t)) sg (fst (L' sg t)) /\
       derivable_pt_lim (fun x => snd (L x t)) sg (snd (L' sg t))) ->
    (forall sg t, 1 / 2 < sg <= 2 -> L' sg t = c_sub c_zero (c_mul (V sg t) (L sg t))) ->
    (forall a t, 1 / 2 < a <= 2 -> exists M, forall u, a <= u <= 2 -> - M <= fst (V u t)) ->
    forall s L0, 1 / 2 < fst s ->
      c_lim (dirichlet_L_partial (qleg_cyl p) s) L0 ->
      ~ c_is_zero L0.
Proof.
  intros p L L' V Hp Hp2 HL Hder Hode HM [sg t] L0 Hsg HL0 Hz0.
  cbn [fst] in Hsg.
  destruct (Rle_lt_dec sg 2) as [Hle2 | Hgt2].
  - destruct (HM sg t (conj Hsg Hle2)) as [M HMu].
    assert (HL2_nz : L 2 t <> c_zero).
    { pose proof (qleg_L_nonzero_re_gt_1 p (2, t) (L 2 t) Hp Hp2 ltac:(cbn [fst]; lra) (HL 2 t ltac:(lra))) as Hnz.
      intro Hz. apply Hnz. exact Hz. }
    destruct (dirichlet_ode_ray_zero_free_from_endpoint
                (fun x => L x t) (fun x => L' x t) (fun x => V x t)
                sg 2 M Hle2
                (fun u Hu => Hder u t ltac:(lra))
                (fun u Hu => Hode u t ltac:(lra))
                HMu HL2_nz sg (conj (Rle_refl sg) Hle2))
      as [_ [_ Hnz]].
    pose proof (c_lim_unique _ _ _ HL0 (HL sg t ltac:(lra))) as HL_u.
    apply Hnz. rewrite <- HL_u. exact Hz0.
  - assert (Hgt1 : 1 < fst (sg, t)) by (cbn [fst]; lra).
    exact (qleg_L_nonzero_re_gt_1 p (sg, t) L0 Hp Hp2 Hgt1 HL0 Hz0).
Qed.

(** Two-sided force-polyhedron & [Layer4_TwistDeterminantContract] closure at
    scale [m = exp (ln X / 2)] directly from [Rabs (prime_remainder ...)]. *)
Theorem layer4_2sided_force_polyhedron_closure :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       exp (ln (INR X) / 2) * Rabs (prime_remainder d q X phi_q c_q) + 1 <=
       C0 * exp (eps * ln (INR X))) ->
    (forall X, (1 <= X)%nat ->
       exists h_main V_norm err_lo err_hi,
         in_polyhedron
           (grh_force_polyhedron_2sided
              (C0 * exp (eps * ln (INR X)))
              (exp (ln (INR X) / 2))
              1
              (prime_remainder d q X phi_q c_q))
           [h_main; V_norm; err_lo; err_hi]) /\
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps C0.
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hbd. split.
  - intros X HX.
    apply (proj2 (grh_force_polyhedron_2sided_feasible_iff _ _ _ _ (exp_pos _))).
    exact (Hbd X HX).
  - apply mk_layer4_twist_determinant; [exact HC0 |].
    intros X HX.
    pose proof (Hbd X HX) as Hx.
    assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
    pose proof (Rle_abs (prime_remainder d q X phi_q c_q)) as Habs.
    assert (Hfeas : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q + 1 <=
                    C0 * exp (eps * ln (INR X))) by nra.
    destruct (proj2 (grh_polyhedron_4_feasible_iff
                       (C0 * exp (eps * ln (INR X)))
                       (exp (ln (INR X) / 2))
                       1
                       (prime_remainder d q X phi_q c_q)) Hfeas)
      as [h_main [V_norm [err_lo [err_hi Hp]]]].
    assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
    destruct (grh_polyhedron_4_to_cylinders
                (C0 * exp (eps * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
                (prime_remainder d q X phi_q c_q)
                h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
      as [HS [HP [Hbud _]]].
    exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
    split; [lra | split; [exact Hbud | split; [exact HS | exact HP]]].
Qed.
