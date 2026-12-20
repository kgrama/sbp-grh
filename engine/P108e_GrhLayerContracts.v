(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108e_GrhLayerContracts.v — Typed Layer 1–4 GRH Contracts & Rebase-Zoom
 *   Equivalence Facade
 *
 *  Re-exports [P108e1_GrhLayerCore] and [P108e2_GrhLayerClosures], and proves
 *  Section 8: Rebase-zoom = chained lift equivalence, K-step asymmetric
 *  rebase-zoom ladders, and CF / Kuttaka halving-driven zooms for Layer 4.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith List Reals Rseries Lra Lia.
From SBP Require Import N13_SignedCFLine N13c_RamanujanExpPadeLine
                        P00R_CylinderEquivalence
                        P00W_HeterodyneSeesaw P01_BaseVariantCylinder
                        P03e_HalfSpacePolyhedron
                        P85n_PrimeRemainderAbel
                        P87t_RamanujanCFError
                        P108d_GrhPolyhedronHetCF.
From SBP Require P102a_ScaleFilterCore.
From SBP Require Export P108e1_GrhLayerCore P108e2_GrhLayerClosures.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 8. REBASE-ZOOM = CHAINED LIFT EQUIVALENCE ON LAYERS 3 & 4                 *)
(** ========================================================================= *)

(** Exact equivalence between chained [P00W_HeterodyneSeesaw] lifts
    [het_lift] / [het_kernel_comp] and composed [P01_BaseVariantCylinder]
    rebase-zoom [bvcyl_rebase], preserving [bvcyl_decode] and commuting
    with the virtual mirror [bvcyl_mirror]. *)
Theorem het_lift_scale_eq_bvcyl_rebase :
  forall (p : bvcyl) (lnB2 lnB3 : R),
    lnB2 <> 0 -> lnB3 <> 0 ->
    let K1 : R -> R -> R := fun _ _ => bv_lnB p / lnB2 in
    let K2 : R -> R -> R := fun _ _ => lnB2 / lnB3 in
    het_lift [0] K1 (fun _ => bv_rho p) 0 = bv_rho (bvcyl_rebase lnB2 p) /\
    het_lift [0] K2 (het_lift [0] K1 (fun _ => bv_rho p)) 0 =
      bv_rho (bvcyl_rebase lnB3 p) /\
    het_lift [0] (het_kernel_comp [0] K1 K2) (fun _ => bv_rho p) 0 =
      bv_rho (bvcyl_rebase lnB3 (bvcyl_rebase lnB2 p)) /\
    bvcyl_decode (bvcyl_rebase lnB3 (bvcyl_rebase lnB2 p)) = bvcyl_decode p /\
    bvcyl_mirror (bvcyl_rebase lnB3 p) = bvcyl_rebase lnB3 (bvcyl_mirror p).
Proof.
  intros p lnB2 lnB3 H2 H3 K1 K2.
  split; [unfold het_lift, inner_sum, bvcyl_rebase, K1; cbn [bv_rho bv_theta bv_lnB]; ring |].
  split; [unfold het_lift, inner_sum, bvcyl_rebase, K1, K2; cbn [bv_rho bv_theta bv_lnB];
          field; split; assumption |].
  split.
  - rewrite <- heterodyne_lift_chain_exact, bvcyl_rebase_compose by assumption.
    unfold het_lift, inner_sum, bvcyl_rebase, K1, K2; cbn [bv_rho bv_theta bv_lnB].
    field; split; assumption.
  - split.
    + rewrite !bvcyl_rebase_preserves_decode by assumption; reflexivity.
    + apply bvcyl_mirror_commutes_rebase.
Qed.

(** Symmetric rebase-zoom invariance on [P03e.grh_polyhedron_4]:
    uniformly zooming the budget, modulus [m], diagonal [diag], and
    coordinates by [z > 0] preserves feasibility equivalently and keeps the
    intercept ratio [(B - diag) / m] invariant. *)
Theorem grh_polyhedron_rebase_zoom_invar :
  forall B m diag rem z h_main V_norm err_lo err_hi,
    0 < z -> 0 < m ->
    (in_polyhedron (grh_polyhedron_4 B m diag rem)
                   [h_main; V_norm; err_lo; err_hi] <->
     in_polyhedron (grh_polyhedron_4 (z * B) (z * m) (z * diag) rem)
                   [z * h_main; z * V_norm; z * err_lo; z * err_hi]) /\
    (z * B - z * diag) / (z * m) = (B - diag) / m.
Proof.
  intros B m diag rem z h_main V_norm err_lo err_hi Hz Hm. split.
  - split; intros Hp;
      (unfold in_polyhedron, grh_polyhedron_4 in Hp;
       inversion Hp as [| ? ? H1 Hp1]; subst;
       inversion Hp1 as [| ? ? H2 Hp2]; subst;
       inversion Hp2 as [| ? ? H3 _]; subst;
       unfold in_halfspace in H1, H2, H3; cbn [hs_normal hs_rhs rdot] in H1, H2, H3;
       unfold in_polyhedron, grh_polyhedron_4;
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor).
  - field; split; lra.
Qed.

(** K-step asymmetric rebase-zoom ladder in [bvcyl_unit_frame] coordinates:
    any chain of [K] zoom steps reducing the polyhedron exponent by
    [delta_step] per step with [1 / 2 <= INR K * delta_step] pulls a
    [1 / 2 + eps] polyhedron witness down to [Layer4_TwistDeterminantContract]
    at exponent [eps]. *)
Theorem layer4_of_asymmetric_rebase_zoom_chain :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 delta_step : R) (K : nat),
    0 <= eps -> 0 <= C0 -> 0 <= delta_step ->
    1 / 2 <= INR K * delta_step ->
    (forall k, (k < K)%nat ->
       let a_cur := (1 / 2 + eps) - INR k * delta_step in
       let a_nxt := (1 / 2 + eps) - INR (S k) * delta_step in
       (forall X, (1 <= X)%nat ->
          exists h_main V_norm err_lo err_hi,
            in_polyhedron
              (grh_polyhedron_4 (C0 * exp (bv_rho (bvcyl_unit_frame (INR X) a_cur) * ln (INR X)))
                                (exp (ln (INR X) / 2)) 1
                                (prime_remainder d q X phi_q c_q))
              [h_main; V_norm; err_lo; err_hi]) ->
       (forall X, (1 <= X)%nat ->
          exists h_main V_norm err_lo err_hi,
            in_polyhedron
              (grh_polyhedron_4 (C0 * exp (bv_rho (bvcyl_unit_frame (INR X) a_nxt) * ln (INR X)))
                                (exp (ln (INR X) / 2)) 1
                                (prime_remainder d q X phi_q c_q))
              [h_main; V_norm; err_lo; err_hi])) ->
    (forall X, (1 <= X)%nat ->
       exists h_main V_norm err_lo err_hi,
         in_polyhedron
           (grh_polyhedron_4 (C0 * exp ((1 / 2 + eps) * ln (INR X)))
                             (exp (ln (INR X) / 2)) 1
                             (prime_remainder d q X phi_q c_q))
           [h_main; V_norm; err_lo; err_hi]) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps C0.
Proof.
  intros d q phi_q c_q eps C0 delta_step K Heps HC0 Hdel Hcov Hstep Hbase.
  assert (Hchain : forall k, (k <= K)%nat ->
    let ak := (1 / 2 + eps) - INR k * delta_step in
    forall X, (1 <= X)%nat ->
      exists h_main V_norm err_lo err_hi,
        in_polyhedron
          (grh_polyhedron_4 (C0 * exp (bv_rho (bvcyl_unit_frame (INR X) ak) * ln (INR X)))
                            (exp (ln (INR X) / 2)) 1
                            (prime_remainder d q X phi_q c_q))
          [h_main; V_norm; err_lo; err_hi]).
  { induction k as [| k' IH]; intros Hk ak X HX.
    - unfold ak, bvcyl_unit_frame; cbn [bv_rho INR].
      replace (1 / 2 + eps - 0 * delta_step) with (1 / 2 + eps) by ring.
      exact (Hbase X HX).
    - exact (Hstep k' ltac:(lia) (IH ltac:(lia)) X HX). }
  apply mk_layer4_twist_determinant; [exact HC0 |].
  intros X HX.
  destruct (Hchain K (le_n K) X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
  set (aK := (1 / 2 + eps) - INR K * delta_step) in *.
  unfold bvcyl_unit_frame in Hp; cbn [bv_rho] in Hp.
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
  destruct (grh_polyhedron_4_to_cylinders
              (C0 * exp (aK * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
              (prime_remainder d q X phi_q c_q)
              h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
    as [HS [HP [Hbud _]]].
  assert (HXR : 1 <= INR X)
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (HaK_le : aK <= eps) by (unfold aK; lra).
  assert (Hexp_le : exp (aK * ln (INR X)) <= exp (eps * ln (INR X))).
  { assert (Harg : aK * ln (INR X) <= eps * ln (INR X)) by nra.
    destruct Harg as [Hl | Heq]; [left; apply exp_increasing; exact Hl | rewrite Heq; right; reflexivity]. }
  assert (Hbud_eps : err_lo + err_hi <= C0 * exp (eps * ln (INR X))) by nra.
  exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
  split; [lra | split; [exact Hbud_eps | split; [exact HS | exact HP]]].
Qed.

(** Automatically plugs the unconditional [1 / 2 + eps] polyhedron witness
    ([grh_polyhedron_unconditional_above_half]) into the base of
    [layer4_of_asymmetric_rebase_zoom_chain]. *)
Corollary layer4_of_unconditional_base_plus_zoom_chain :
  forall (d : Z) (q : nat) (phi_q c_q eps delta_step : R) (K : nat),
    0 < phi_q -> 0 < eps -> 0 <= delta_step ->
    1 / 2 <= INR K * delta_step ->
    exists C0, 0 <= C0 /\
      ((forall k, (k < K)%nat ->
          let a_cur := (1 / 2 + eps) - INR k * delta_step in
          let a_nxt := (1 / 2 + eps) - INR (S k) * delta_step in
          (forall X, (1 <= X)%nat ->
             exists h_main V_norm err_lo err_hi,
               in_polyhedron
                 (grh_polyhedron_4 (C0 * exp (bv_rho (bvcyl_unit_frame (INR X) a_cur) * ln (INR X)))
                                   (exp (ln (INR X) / 2)) 1
                                   (prime_remainder d q X phi_q c_q))
                 [h_main; V_norm; err_lo; err_hi]) ->
          (forall X, (1 <= X)%nat ->
             exists h_main V_norm err_lo err_hi,
               in_polyhedron
                 (grh_polyhedron_4 (C0 * exp (bv_rho (bvcyl_unit_frame (INR X) a_nxt) * ln (INR X)))
                                   (exp (ln (INR X) / 2)) 1
                                   (prime_remainder d q X phi_q c_q))
                 [h_main; V_norm; err_lo; err_hi])) ->
       Layer4_TwistDeterminantContract
         unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
         d q phi_q c_q eps C0).
Proof.
  intros d q phi_q c_q eps delta_step K Hphi Heps Hdel Hcov.
  destruct (grh_polyhedron_unconditional_above_half d q phi_q c_q eps Hphi Heps)
    as [C0 [HC0 Hbase]].
  exists C0; split; [exact HC0 |].
  intros Hstep.
  exact (layer4_of_asymmetric_rebase_zoom_chain
           d q phi_q c_q eps C0 delta_step K ltac:(lra) HC0 Hdel Hcov Hstep Hbase).
Qed.

(** [P102a_ScaleFilterCore] coarse rebase-zoom contraction + unit-frame
    exponent gap between [1 / 2 + eps] and [eps]. *)
Lemma p102_coarse_zoom_step_contracts :
  forall (S Q d : Z) (x eps : R),
    (0 <= S <= Q)%Z -> (0 < Q)%Z -> (0 <= d)%Z ->
    (P102a_ScaleFilterCore.rebase_scale S Q d <= d)%Z /\
    bv_rho (bvcyl_unit_frame x (1 / 2 + eps)) - bv_rho (bvcyl_unit_frame x eps) = 1 / 2.
Proof.
  intros S Q d x eps HS HQ Hd.
  split.
  - exact (P102a_ScaleFilterCore.coarse_zoom_magnitude_bounded S Q d HS HQ Hd).
  - unfold bvcyl_unit_frame; cbn [bv_rho]; ring.
Qed.

Lemma layer4_of_half_mul_bound :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q <= C0 * exp (eps * ln (INR X))) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps (C0 + 1).
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hmul.
  apply mk_layer4_twist_determinant; [lra |].
  intros X HX.
  assert (HXR : 1 <= INR X)
    by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX).
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. destruct HXR as [Hl | <-]; [left; apply ln_increasing; lra | right; reflexivity]. }
  assert (He1 : 1 <= exp (eps * ln (INR X))).
  { rewrite <- exp_0. assert (H0 : 0 <= eps * ln (INR X)) by nra.
    destruct H0 as [Hl | <-]; [left; apply exp_increasing; exact Hl | right; reflexivity]. }
  pose proof (Hmul X HX) as Hmx.
  assert (Hfeas : exp (ln (INR X) / 2) * prime_remainder d q X phi_q c_q + 1 <=
                  (C0 + 1) * exp (eps * ln (INR X))) by nra.
  destruct (proj2 (grh_polyhedron_4_feasible_iff
                     ((C0 + 1) * exp (eps * ln (INR X))) (exp (ln (INR X) / 2)) 1
                     (prime_remainder d q X phi_q c_q)) Hfeas)
    as [h_main [V_norm [err_lo [err_hi Hp]]]].
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  assert (Hoff : Rabs 0 <= 1 / 2) by (rewrite Rabs_R0; lra).
  destruct (grh_polyhedron_4_to_cylinders
              ((C0 + 1) * exp (eps * ln (INR X))) (exp (ln (INR X) / 2)) 1 0
              (prime_remainder d q X phi_q c_q)
              h_main V_norm err_lo err_hi Hm_pos ltac:(lra) Hoff Hp)
    as [HS [HP [Hbud _]]].
  exists (exp (ln (INR X) / 2)), h_main, V_norm, 0, 1, err_lo, err_hi, 1, 0.
  split; [lra | split; [exact Hbud | split; [exact HS | exact HP]]].
Qed.

(** CF-driven asymmetric zoom: any positive continued fraction whose convergent
    step error bounds [prime_remainder], with denominator product
    [>= exp (ln X / 2)] and numerator product [<= C0 * X^eps], closes
    [Layer4_TwistDeterminantContract] at exponent [eps]. *)
Theorem layer4_of_cf_asymmetric_zoom :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       exists (a b : nat -> R) (K : nat),
         (forall j, (1 <= j)%nat -> 0 < a j) /\
         (forall j, (1 <= j)%nat -> 0 < b j) /\
         prime_remainder d q X phi_q c_q <=
           Rabs (gcf_p a b (S K) / gcf_q a b (S K) - gcf_p a b K / gcf_q a b K) /\
         exp (ln (INR X) / 2) <= Rprod_from1 b K * Rprod_from1 b (S K) /\
         Rprod_from1 a (S K) <= C0 * exp (eps * ln (INR X))) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps (C0 + 1).
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hcf.
  apply layer4_of_half_mul_bound; [exact Heps | exact HC0 |].
  intros X HX.
  destruct (Hcf X HX) as (a & b & K & Ha & Hb & Hrem & Hden & Hnum).
  pose proof (ramanujan_exp_cf_error a b K Ha Hb) as Hcf_err.
  assert (Hpb0 : 0 < Rprod_from1 b K) by (apply Rprod_from1_pos; exact Hb).
  assert (Hpb1 : 0 < Rprod_from1 b (S K)) by (apply Rprod_from1_pos; exact Hb).
  assert (Hden_pos : 0 < Rprod_from1 b K * Rprod_from1 b (S K)) by nra.
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  destruct (Rle_lt_dec 0 (prime_remainder d q X phi_q c_q)) as [Hnn | Hneg].
  - assert (Hmul_den : Rprod_from1 b K * Rprod_from1 b (S K) * prime_remainder d q X phi_q c_q <=
                       Rprod_from1 a (S K)).
    { eapply Rle_trans.
      - apply Rmult_le_compat_l; [lra | eapply Rle_trans; [exact Hrem | exact Hcf_err]].
      - replace (Rprod_from1 b K * Rprod_from1 b (S K) *
                 (Rprod_from1 a (S K) / (Rprod_from1 b K * Rprod_from1 b (S K))))
          with (Rprod_from1 a (S K)) by (field; lra).
        lra. }
    nra.
  - pose proof (exp_pos (eps * ln (INR X))). nra.
Qed.

(** Kuttaka halving-driven asymmetric zoom ([N13_SignedCFLine.kuttaka_halving]):
    any signed Euclidean state [(aX, bX)] iterated [kX] steps with remainder
    bounding [prime_remainder], [exp (ln X / 2) <= 2^kX], and [|bX| <= C0 * X^eps]
    closes [Layer4_TwistDeterminantContract] at exponent [eps]. *)
Theorem layer4_of_kuttaka_halving_zoom :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       exists (aX bX : Z) (kX : nat),
         prime_remainder d q X phi_q c_q <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))) /\
         exp (ln (INR X) / 2) <= IZR (2 ^ Z.of_nat kX) /\
         IZR (Z.abs bX) <= C0 * exp (eps * ln (INR X))) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps (C0 + 1).
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hkut.
  apply layer4_of_half_mul_bound; [exact Heps | exact HC0 |].
  intros X HX.
  destruct (Hkut X HX) as (aX & bX & kX & Hrem & Hpow & Hbd).
  pose proof (IZR_le _ _ (kuttaka_halving kX aX bX)) as Hhalv.
  rewrite mult_IZR in Hhalv.
  assert (Habs_nn : 0 <= IZR (Z.abs (snd (kuttaka_iter kX aX bX))))
    by (replace 0 with (IZR 0) by reflexivity; apply IZR_le, Z.abs_nonneg).
  assert (Hm_pos : 0 < exp (ln (INR X) / 2)) by apply exp_pos.
  nra.
Qed.

(** Two-sided rebase-zoom invariance on [P03e.grh_force_polyhedron_2sided]. *)
Theorem grh_force_polyhedron_2sided_rebase_zoom_invar :
  forall B m diag rem z h_main V_norm err_lo err_hi,
    0 < z -> 0 < m ->
    (in_polyhedron (grh_force_polyhedron_2sided B m diag rem)
                   [h_main; V_norm; err_lo; err_hi] <->
     in_polyhedron (grh_force_polyhedron_2sided (z * B) (z * m) (z * diag) rem)
                   [z * h_main; z * V_norm; z * err_lo; z * err_hi]) /\
    (z * B - z * diag) / (z * m) = (B - diag) / m.
Proof.
  intros B m diag rem z h_main V_norm err_lo err_hi Hz Hm. split.
  - split; intros Hp;
      (unfold in_polyhedron, grh_force_polyhedron_2sided in Hp;
       inversion Hp as [| ? ? H1 Hp1]; subst;
       inversion Hp1 as [| ? ? H2 Hp2]; subst;
       inversion Hp2 as [| ? ? H3 Hp3]; subst;
       inversion Hp3 as [| ? ? H4 _]; subst;
       unfold in_halfspace in H1, H2, H3, H4; cbn [hs_normal hs_rhs rdot] in H1, H2, H3, H4;
       unfold in_polyhedron, grh_force_polyhedron_2sided;
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; nra |];
       constructor).
  - field; split; lra.
Qed.

(** CF-driven asymmetric zoom paired with unconditional [Un_cv] convergence of
    the Ramanujan Mobius continued fraction [ram_exp_mobius]. *)
Theorem layer4_of_cf_asymmetric_zoom_with_ram_exp_cv :
  forall (d : Z) (q : nat) (phi_q c_q eps C0 : R),
    0 <= eps -> 0 <= C0 ->
    (forall X, (1 <= X)%nat ->
       exists (a b : nat -> R) (K : nat),
         (forall j, (1 <= j)%nat -> 0 < a j) /\
         (forall j, (1 <= j)%nat -> 0 < b j) /\
         prime_remainder d q X phi_q c_q <=
           Rabs (gcf_p a b (S K) / gcf_q a b (S K) - gcf_p a b K / gcf_q a b K) /\
         exp (ln (INR X) / 2) <= Rprod_from1 b K * Rprod_from1 b (S K) /\
         Rprod_from1 a (S K) <= C0 * exp (eps * ln (INR X))) ->
    Layer4_TwistDeterminantContract
      unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
      d q phi_q c_q eps (C0 + 1) /\
    (forall s : R, Un_cv (ram_exp_mobius s) (exp s)).
Proof.
  intros d q phi_q c_q eps C0 Heps HC0 Hcf.
  split; [exact (layer4_of_cf_asymmetric_zoom d q phi_q c_q eps C0 Heps HC0 Hcf) |].
  exact ram_exp_mobius_cv_exp.
Qed.
