(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ab2_RealPoleCFBridgeCore.v — Structural 3-4-1 Width, Unconditional
 *   Pole Bound, Critical-Strip Zero-Free Region & Dirichlet Ray Propagation
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia Rseries SeqProp RiemannInt.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N12_QuadraticLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        N25_LogDerivRayLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85g3_ImproperPosIntegral P85n_PrimeRemainderAbel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87l_LandauCylinderCriterion P87n_DirichletStripCylinder
                        P87q_PolarLogDerivPole
                        P87v_QuadraticL1NonZero P87w_EulerLogDeriv
                        P87ab1_QuadLogDerivLandau.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. STRUCTURAL 3-4-1 ZERO-FREE WIDTH (FROM P87w.von_mangoldt_341_nonneg)   *)
(** ========================================================================= *)

(** Conditional algebraic zero-repulsion from [P87w_EulerLogDeriv.von_mangoldt_341_nonneg]:
    given [0 < B_t], [0 <= delta], and the explicit Hadamard-product upper bound
    hypothesis [3*Re V0 + 4*Re V1 + Re V2 <= 3/(sg - 1) - 4/(sg - 1 + delta) + B_t]
    at [sg = 1 + / (8 * B_t)], deduces [0 < 7 / (200 * B_t) <= delta].
    (The Hadamard-product upper bound itself is NOT proved here; this is a
    conditional interface.) *)
Theorem structural_341_zero_free_width :
  forall t B_t delta V0 V1 V2,
  0 < B_t -> 0 <= delta ->
  let sg := 1 + / (8 * B_t) in
  c_lim (von_mangoldt_partial (sg, 0)) V0 ->
  c_lim (von_mangoldt_partial (sg, t)) V1 ->
  c_lim (von_mangoldt_partial (sg, 2 * t)) V2 ->
  3 * fst V0 + 4 * fst V1 + fst V2 <= 3 / (sg - 1) - 4 / (sg - 1 + delta) + B_t ->
  0 < 7 / (200 * B_t) /\ 7 / (200 * B_t) <= delta.
Proof.
  intros t B_t delta V0 V1 V2 HB Hdel sg HV0 HV1 HV2 Hbd.
  assert (Hinv8 : 0 < / (8 * B_t)) by (apply Rinv_0_lt_compat; lra).
  assert (Hsg1 : 1 < sg) by (unfold sg; lra).
  pose proof (von_mangoldt_341_nonneg sg t V0 V1 V2 Hsg1 HV0 HV1 HV2) as H341.
  assert (Hden_pos : 0 < sg - 1 + delta) by (unfold sg; lra).
  assert (Hineq : 4 / (sg - 1 + delta) <= 3 / (sg - 1) + B_t) by lra.
  assert (Hrhs : 3 / (sg - 1) + B_t = 25 * B_t) by (unfold sg; field; lra).
  rewrite Hrhs in Hineq.
  assert (Hmul : 4 <= (25 * B_t) * (sg - 1 + delta)).
  { pose proof (Rmult_le_compat_r (sg - 1 + delta) (4 / (sg - 1 + delta)) (25 * B_t)
                  ltac:(lra) Hineq) as Hm.
    replace (4 / (sg - 1 + delta) * (sg - 1 + delta)) with 4 in Hm by (field; lra).
    lra. }
  assert (Hexp : (25 * B_t) * (sg - 1 + delta) = 25 / 8 + 25 * B_t * delta)
    by (unfold sg; field; lra).
  rewrite Hexp in Hmul.
  split.
  - apply Rdiv_lt_0_compat; lra.
  - apply Rmult_le_reg_r with (r := 200 * B_t); [lra |].
    replace (7 / (200 * B_t) * (200 * B_t)) with 7 by (field; lra).
    lra.
Qed.

(** ========================================================================= *)
(** 5. UNCONDITIONAL POLE BOUND & CRITICAL-STRIP ZERO-FREE REGION             *)
(** ========================================================================= *)

From SBP Require P87j_BoundaryNonVanishing.

Lemma Rsum1_eq_chebyshev_psi : forall N,
  Rsum1 von_mangoldt N = chebyshev_psi N.
Proof.
  induction N as [| N' IH]; unfold chebyshev_psi in *.
  - reflexivity.
  - cbn [Rsum1].
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + N')%nat with (S N') by lia.
    rewrite IH; ring.
Qed.

Lemma Rsum1_one_eq_INR : forall N,
  Rsum1 (fun _ => 1) N = INR N.
Proof.
  intro N. rewrite Rsum1_const. ring.
Qed.

Lemma Rsum1_abel_parts : forall (b w : nat -> R) (N : nat),
  Rsum1 (fun n => b n * w n) (S N) =
  Rsum1 b (S N) * w (S N) +
  Rsum1 (fun k => Rsum1 b k * (w k - w (S k))) N.
Proof.
  intros b w N.
  pose proof (abel_sum_1 b w (S N) ltac:(lia)) as H.
  replace (S N - 1)%nat with N in H by lia.
  exact H.
Qed.

Lemma von_mangoldt_partial_le_chebyshev_zeta : forall sg N,
  1 < sg ->
  0 <= fst (von_mangoldt_partial (sg, 0) N) /\
  fst (von_mangoldt_partial (sg, 0) N) <= (2 * ln 2) * fst (zeta_partial (sg, 0) N).
Proof.
  intros sg N Hsg.
  set (w := fun n : nat => exp (- sg * ln (INR n))).
  assert (Hvm_eq : fst (von_mangoldt_partial (sg, 0) N) =
                   Rsum1 (fun n => von_mangoldt n * w n) N).
  { unfold von_mangoldt_partial. rewrite real_dirichlet_pos_fst. reflexivity. }
  assert (Hz_eq : fst (zeta_partial (sg, 0) N) =
                  Rsum1 (fun n => 1 * w n) N).
  { rewrite Csum1_eq_zeta, Csum1_fst; apply Rsum1_ext; intros a _.
    unfold nat_cpow_neg, c_exp_cyl, cyl_decode, c_mul, c_one, w; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR a)) (- 0 * ln (INR a))) as [Hr Hi].
    rewrite Hr, Hi; replace (- 0 * ln (INR a)) with 0 by ring; rewrite cos_0, sin_0; ring. }
  rewrite Hvm_eq, Hz_eq.
  split.
  - rewrite <- (Rmult_0_r (INR N)), <- Rsum1_const.
    apply Rsum1_le; intros k _.
    apply Rmult_le_pos; [apply von_mangoldt_nonneg | unfold w; left; apply exp_pos].
  - destruct N as [| N'].
    + cbn [Rsum1]; lra.
    + rewrite (Rsum1_abel_parts von_mangoldt w N').
      rewrite (Rsum1_abel_parts (fun _ => 1) w N').
      rewrite Rmult_plus_distr_l, <- Rsum1_scale.
      assert (Hpsi_le : forall m, Rsum1 von_mangoldt m <= (2 * ln 2) * Rsum1 (fun _ => 1) m).
      { intro m. rewrite Rsum1_eq_chebyshev_psi, Rsum1_one_eq_INR.
        apply chebyshev_psi_upper. }
      assert (Hhead : Rsum1 von_mangoldt (S N') * w (S N') <=
                      (2 * ln 2) * (Rsum1 (fun _ => 1) (S N') * w (S N'))).
      { rewrite <- Rmult_assoc. apply Rmult_le_compat_r.
        - unfold w; left; apply exp_pos.
        - apply Hpsi_le. }
      assert (Htail : Rsum1 (fun k => Rsum1 von_mangoldt k * (w k - w (S k))) N' <=
                      Rsum1 (fun k => (2 * ln 2) * (Rsum1 (fun _ => 1) k * (w k - w (S k)))) N').
      { apply Rsum1_le; intros k [Hk1 Hk2].
        rewrite <- Rmult_assoc.
        apply Rmult_le_compat_r; [| apply Hpsi_le].
        assert (Hw_dec : w (S k) < w k).
        { unfold w. apply exp_increasing.
          assert (Hk0 : 0 < INR k) by (apply lt_0_INR; lia).
          assert (Hklt : INR k < INR (S k)) by (apply lt_INR; lia).
          assert (Hln : ln (INR k) < ln (INR (S k))) by (apply ln_increasing; lra).
          nra. }
        lra. }
      lra.
Qed.

Theorem von_mangoldt_real_pole_chebyshev_bound :
  forall sg V0,
    1 < sg <= 2 ->
    c_lim (von_mangoldt_partial (sg, 0)) V0 ->
    0 <= fst V0 /\ fst V0 <= (4 * ln 2) / (sg - 1).
Proof.
  intros sg V0 [Hsg1 Hsg2] [HV0_re _].
  destruct (zeta_converges_re_gt_1 (sg, 0) ltac:(cbn [fst]; lra)) as [Z0 HZ0].
  pose proof (P87j_BoundaryNonVanishing.zeta_real_pole_bound sg Z0 (conj Hsg1 Hsg2) HZ0) as HZ0_bd.
  destruct HZ0 as [HZ0_re _].
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HV0_nonneg : 0 <= fst V0).
  { destruct (Rle_lt_dec 0 (fst V0)) as [Hok | Hlt]; [exact Hok | exfalso].
    destruct (HV0_re (- fst V0 / 2) ltac:(lra)) as [N HN].
    pose proof (HN N ltac:(lia)) as Hd. unfold R_dist in Hd.
    apply Rabs_def2 in Hd.
    pose proof (proj1 (von_mangoldt_partial_le_chebyshev_zeta sg N Hsg1)) as Hnn.
    lra. }
  split; [exact HV0_nonneg |].
  assert (HV_le_Z : fst V0 <= (2 * ln 2) * fst Z0).
  { destruct (Rle_lt_dec (fst V0) ((2 * ln 2) * fst Z0)) as [Hok | Hgt]; [exact Hok | exfalso].
    set (d := fst V0 - (2 * ln 2) * fst Z0).
    assert (Hd : 0 < d) by (unfold d; lra).
    destruct (HV0_re (d / 3) ltac:(lra)) as [N1 HN1].
    destruct (HZ0_re (d / (3 * (2 * ln 2 + 1))) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2].
    set (N := Nat.max N1 N2).
    pose proof (HN1 N ltac:(unfold N; lia)) as H1.
    pose proof (HN2 N ltac:(unfold N; lia)) as H2.
    unfold R_dist in H1, H2.
    apply Rabs_def2 in H1. apply Rabs_def2 in H2.
    pose proof (proj2 (von_mangoldt_partial_le_chebyshev_zeta sg N Hsg1)) as HleN.
    assert (Hmul : (2 * ln 2) * fst (zeta_partial (sg, 0) N) <
                   (2 * ln 2) * (fst Z0 + d / (3 * (2 * ln 2 + 1)))).
    { apply Rmult_lt_compat_l; lra. }
    rewrite Rmult_plus_distr_l in Hmul.
    assert (Hfrac : (2 * ln 2) * (d / (3 * (2 * ln 2 + 1))) <= d / 3).
    { apply (Rmult_le_reg_r (3 * (2 * ln 2 + 1))); [lra |].
      replace ((2 * ln 2) * (d / (3 * (2 * ln 2 + 1))) * (3 * (2 * ln 2 + 1)))
        with ((2 * ln 2) * d) by (field; lra).
      replace (d / 3 * (3 * (2 * ln 2 + 1)))
        with ((2 * ln 2 + 1) * d) by (field; lra).
      nra. }
    unfold d in *; lra. }
  pose proof (proj1 (c_abs_components Z0)) as Hre_abs.
  pose proof (Rle_abs (fst Z0)) as Hle_abs.
  assert (HZ0_re_bd : fst Z0 <= 2 / (sg - 1)) by lra.
  assert (Hprod : (2 * ln 2) * fst Z0 <= (2 * ln 2) * (2 / (sg - 1))).
  { apply Rmult_le_compat_l; lra. }
  replace ((4 * ln 2) / (sg - 1)) with ((2 * ln 2) * (2 / (sg - 1))) by (field; lra).
  lra.
Qed.

Theorem unconditional_341_critical_strip_zero_free_region :
  (forall sg V0, 1 < sg <= 2 -> c_lim (von_mangoldt_partial (sg, 0)) V0 ->
     0 <= fst V0 /\ fst V0 <= (4 * ln 2) / (sg - 1)) /\
  (forall t : R, t <> 0 ->
     exists delta_zfr : R,
       0 < delta_zfr /\ delta_zfr <= 1 / 8 /\
       (forall sg, 1 - delta_zfr < sg <= 1 ->
          ~ (exists Z_em, c_lim (P87j_BoundaryNonVanishing.zeta_em_partial (sg, t)) Z_em /\ c_is_zero Z_em)) /\
       (forall sg, 1 - delta_zfr < sg < 1 ->
          ~ (exists E, c_lim (eta_partial (sg, t)) E /\ c_is_zero E))).
Proof.
  split.
  - exact von_mangoldt_real_pole_chebyshev_bound.
  - exact P87j_BoundaryNonVanishing.unconditional_critical_strip_zero_free_region.
Qed.

(** ========================================================================= *)
(** DIRICHLET HORIZONTAL & ODE RAY ZERO-FREE PROPAGATION                      *)
(** ========================================================================= *)

Theorem nonprincipal_dirichlet_horiz_zero_free_closure :
  forall (M : nat) (chi : nat -> cyl_val) (L L' : R -> C) a b b' t M_bd,
  is_dirichlet_cyl M chi ->
  char_sum chi M = c_zero ->
  a < b -> b < b' -> 0 <= M_bd ->
  (forall u, a <= u <= b' -> c_lim (dirichlet_L_partial chi (u, t)) (L u)) ->
  (forall eps, 0 < eps -> exists N0, forall N, (N0 <= N)%nat ->
     forall u, a <= u <= b' ->
       Rabs (fst (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (cyl_decode (chi n))) (u, t) N) - fst (L' u)) < eps /\
       Rabs (snd (dirichlet_partial (fun n => c_mul (- ln (INR n), 0) (cyl_decode (chi n))) (u, t) N) - snd (L' u)) < eps) ->
  (forall u, a < u <= b -> continuity_pt (fun v => fst (L' v)) u /\ continuity_pt (fun v => snd (L' v)) u) ->
  (forall u, a < u <= b -> L u <> c_zero) ->
  (forall u, a < u <= b -> fst (c_mul (L' u) (c_inv (L u))) <= M_bd) ->
  (forall s, 0 < fst s -> exists Lv : C, c_lim (dirichlet_L_partial chi s) Lv) /\
  (forall u, a < u <= b ->
     0 < exp (ln (c_abs (L b)) - M_bd * (b - a)) /\
     exp (ln (c_abs (L b)) - M_bd * (b - a)) <= c_abs (L u)) /\
  (continuity_pt (fun v => fst (L v)) a ->
   continuity_pt (fun v => snd (L v)) a ->
   L a <> c_zero).
Proof.
  intros M chi L L' a b b' t M_bd Hchi Hzero Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd.
  split.
  - intros s Hs. exact (dirichlet_L_converges_re_pos M chi s Hchi Hzero Hs).
  - exact (dirichlet_horiz_deriv_blocks_zero
             (fun n => cyl_decode (chi n)) L L' a b b' t M_bd
             Hab Hbb' HM Hcv Hucv Hcont' Hnz Hbd).
Qed.

(** Unconditional horizontal ODE zero-free propagation from the single right
    endpoint [b] (backed by [N25_LogDerivRayLine.ray_linear_ode_no_zero_from_endpoint]):
    if [L'(u) = - V(u) * L(u)] with [Re(V u) >= - M] on [[a, b]] and [L(b) <> 0],
    then [|L(u)| >= |L(b)| * exp(-M * (b - u)) > 0] and [L(u) <> 0] for ALL
    [u] in [[a, b]], with no prior non-vanishing assumption on [[a, b)]. *)
Theorem dirichlet_ode_ray_zero_free_from_endpoint :
  forall (L L' V : R -> C) (a b M : R),
    a <= b ->
    (forall u, a <= u <= b ->
      derivable_pt_lim (fun x => fst (L x)) u (fst (L' u)) /\
      derivable_pt_lim (fun x => snd (L x)) u (snd (L' u))) ->
    (forall u, a <= u <= b -> L' u = c_sub c_zero (c_mul (V u) (L u))) ->
    (forall u, a <= u <= b -> - M <= fst (V u)) ->
    L b <> c_zero ->
    forall u, a <= u <= b ->
      0 < c_abs (L b) * exp (- M * (b - u)) /\
      c_abs (L b) * exp (- M * (b - u)) <= c_abs (L u) /\
      L u <> c_zero.
Proof.
  intros L L' V a b M Hab Hder Hode HV Hb u Hu.
  assert (Hnorm2_b : 0 < ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b).
  { pose proof (c_norm2_pos_of_neq_zero (L b) Hb) as Hn2b.
    unfold ray_norm2, c_norm2 in *. exact Hn2b. }
  assert (Hode_comp :
    forall x, a <= x <= b ->
      fst (L' x) = - (fst (V x) * fst (L x) - snd (V x) * snd (L x)) /\
      snd (L' x) = - (fst (V x) * snd (L x) + snd (V x) * fst (L x))).
  { intros x Hx.
    pose proof (Hode x Hx) as Hxeq.
    destruct (L x) as [lx ly], (L' x) as [lx' ly'], (V x) as [vx vy].
    unfold c_sub, c_zero, c_mul in Hxeq. cbn [fst snd] in *.
    injection Hxeq as Hre Him. split; lra. }
  destruct (ray_linear_ode_no_zero_from_endpoint
              (fun x => fst (L x)) (fun x => snd (L x))
              (fun x => fst (L' x)) (fun x => snd (L' x))
              (fun x => fst (V x)) (fun x => snd (V x))
              a b M Hab Hnorm2_b Hder Hode_comp HV u Hu)
    as [_ [Hlb Hnz]].
  assert (Habs_b_pos : 0 < c_abs (L b))
    by (unfold c_abs; apply sqrt_lt_R0, c_norm2_pos_of_neq_zero; exact Hb).
  assert (Habs_prod_pos : 0 < c_abs (L b) * exp (- M * (b - u)))
    by (apply Rmult_lt_0_compat; [exact Habs_b_pos | apply exp_pos]).
  repeat split.
  - exact Habs_prod_pos.
  - replace (c_abs (L b) * exp (- M * (b - u)))
      with (sqrt (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b * exp (- 2 * M * (b - u)))).
    + unfold c_abs.
      replace (c_norm2 (L u))
        with (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) u)
        by (unfold ray_norm2, c_norm2; reflexivity).
      apply sqrt_le_1_alt. exact Hlb.
    + rewrite sqrt_mult by (unfold ray_norm2, c_norm2 in *; nra || apply Rlt_le, exp_pos).
      replace (ray_norm2 (fun x => fst (L x)) (fun x => snd (L x)) b) with (c_norm2 (L b))
        by (unfold ray_norm2, c_norm2; reflexivity).
      replace (- 2 * M * (b - u)) with (- M * (b - u) + - M * (b - u)) by ring.
      rewrite exp_plus, sqrt_square by (apply Rlt_le, exp_pos).
      unfold c_abs. reflexivity.
  - intros Heq. rewrite Heq in Hnz. unfold c_zero in Hnz. cbn [fst snd] in Hnz.
    destruct Hnz; contradiction.
Qed.
