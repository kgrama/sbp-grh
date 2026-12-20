(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00X_TensorGeometryCylinder.v — SBP Tensor Geometry Cylinder.
 *
 *  Composes [N07_ComplexLine], [N28_HyperbolicLine], [N33_TensorGeometryLine],
 *  [P00J_PolarMirrorCylinder], [P00M_RebaseCylinder], [P00N_CompositeHyperplane],
 *  and [P00R_CylinderEquivalence] into a unified Riemannian & Tensor Cylinder:
 *    1. Polar / Complex-Line Tensor Cylinder ([N07] + [P00R]):
 *       exact pullback metric [exp(2*rho)*(d rho^2 + d theta^2)] of [P00R.cyl_decode],
 *       flat curvature (K = 0, R = 0, R_{ijkl} = 0), isometric [N07] phase
 *       symmetries (conj, neg, imag, rot90), conformal radial mirror inversion
 *       (isometry on |z| = 1), and discrete complex-word metric preservation.
 *    2. Compact Sphere Cylinder ([P00R.cs_to_S2]):
 *       exact R^3 first fundamental form [4*exp(2*rho)/(exp(2*rho)+1)^2*(d rho^2 + d theta^2)],
 *       exact equatorial mirror isometry (rho |-> -rho, Z |-> -Z), and constant
 *       positive curvature K = +1, R = +2, Ric = g.
 *    3. Rebased Tensor Cylinder Carrier ([TensorCyl]) & Exact Equivalence:
 *       [tcyl_equiv_iff_decode_eq] extending [P00R.cyl_equiv_iff_decode_eq], plus
 *       exact invariance of positive-definiteness, contraction, Hilbert-Schmidt
 *       norm, and conformal angles under every SBP rebase [tcyl_rebase].
 *    4. Hyperbolic H^2 Cylinder (K = -1, affine scaling isometry) and [P00N]
 *       product manifold S^1 x S^2 geometry (R = 2, 3D Einstein trace tr G = -1,
 *       equatorial mirror invariance).
 *
 *  Pure [P00*] cylinder layer (ZERO P02* / P85+ / P1xx / P2xx imports,
 *  zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]). Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
Import ListNotations.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N01_SignMirrorLine N02_RadialLogLine N03_PhaseCircleLine
                        N05_ContinuousLine N06_RebaseLine N07_ComplexLine
                        N13a_KuttakaSolverLine N21_EisensteinLine
                        N27_RebaseIntegralLine N28_HyperbolicLine
                        N33_TensorGeometryLine
                        P00J_PolarMirrorCylinder P00M_RebaseCylinder
                        P00N_CompositeHyperplane P00R_CylinderEquivalence.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. POLAR / COMPLEX-LINE TENSOR CYLINDER ([N07] + [P00R])                  *)
(** ========================================================================= *)

Definition euclid_metric2 : Metric2 := mk_metric2 1 0 1.

Lemma euclid_metric2_pos_def : m2_pos_def euclid_metric2.
Proof.
  unfold m2_pos_def, m2_det, euclid_metric2; cbn [g11 g12 g22]; lra.
Qed.

(** Exact Jacobian matrix of [P00R.cyl_decode (cyl_finite rho theta)]:
      d/d(rho, theta) (e^rho cos theta, e^rho sin theta). *)
Definition cyl_decode_jac (rho theta : R) : rmat2 :=
  mk_rmat2 (exp rho * cos theta) (- exp rho * sin theta)
           (exp rho * sin theta) (exp rho * cos theta).

Lemma cyl_decode_jac_det : forall rho theta,
  rmat2_det (cyl_decode_jac rho theta) = exp (2 * rho).
Proof.
  intros rho theta.
  unfold rmat2_det, cyl_decode_jac; cbn [rm11 rm12 rm21 rm22].
  pose proof (sin2_cos2 theta) as Hsc; unfold Rsqr in Hsc.
  rewrite exp_2_rho.
  replace (exp rho * cos theta * (exp rho * cos theta) -
           - exp rho * sin theta * (exp rho * sin theta))
    with (exp rho * exp rho * (sin theta * sin theta + cos theta * cos theta)) by ring.
  rewrite Hsc; ring.
Qed.

Theorem cyl_decode_pullback_euclid : forall rho theta,
  m2_pullback (cyl_decode_jac rho theta) euclid_metric2 =
    cf_metric polar_cyl_cf rho theta.
Proof.
  intros rho theta.
  pose proof (sin2_cos2 theta) as Hsc; unfold Rsqr in Hsc.
  unfold m2_pullback, euclid_metric2, cyl_decode_jac, rmat2_pullback,
         rmat2_trans, rmat2_mul, m2_to_rmat2, cf_metric, polar_cyl_cf; simpl.
  rewrite exp_2_rho.
  f_equal.
  - replace (exp rho * cos theta * (1 * (exp rho * cos theta) + 0 * (exp rho * sin theta)) +
             exp rho * sin theta * (0 * (exp rho * cos theta) + 1 * (exp rho * sin theta)))
      with (exp rho * exp rho * (sin theta * sin theta + cos theta * cos theta)) by ring.
    rewrite Hsc; ring.
  - ring.
  - replace (- exp rho * sin theta * (1 * (- exp rho * sin theta) + 0 * (exp rho * cos theta)) +
             exp rho * cos theta * (0 * (- exp rho * sin theta) + 1 * (exp rho * cos theta)))
      with (exp rho * exp rho * (sin theta * sin theta + cos theta * cos theta)) by ring.
    rewrite Hsc; ring.
Qed.

Theorem cyl_decode_metric_flat : forall rho theta i j k l,
  m2_pos_def (m2_pullback (cyl_decode_jac rho theta) euclid_metric2) /\
  cf_gauss_K polar_cyl_cf rho theta = 0 /\
  cf_scalar polar_cyl_cf rho theta = 0 /\
  cf_riemann_cov polar_cyl_cf rho theta i j k l = 0.
Proof.
  intros rho theta i j k l.
  rewrite cyl_decode_pullback_euclid.
  destruct (polar_cyl_curvature_zero rho theta i j k l) as [_ [HK [HS HR]]].
  split; [apply cf_metric_pos_def | split; [exact HK | split; [exact HS | exact HR]]].
Qed.

(** [N07] Angular Symmetries (conj, neg, imag, rot90) act isometrically on
    the polar cylinder metric; radial inversion (recip/rad) scales conformally
    by exp(-4*rho) and is an exact isometry on the unit-circle mirror rho = 0. *)
Definition polar_phase_flip_jac : rmat2 := mk_rmat2 1 0 0 (-1).
Definition polar_phase_shift_jac : rmat2 := rmat2_id.
Definition polar_rad_mirror_jac : rmat2 := mk_rmat2 (-1) 0 0 1.

Theorem polar_cyl_phase_sym_isometry : forall rho theta,
  m2_pullback polar_phase_flip_jac (cf_metric polar_cyl_cf rho (- theta)) =
    cf_metric polar_cyl_cf rho theta /\
  m2_pullback polar_phase_shift_jac (cf_metric polar_cyl_cf rho (theta + PI)) =
    cf_metric polar_cyl_cf rho theta /\
  m2_pullback polar_phase_flip_jac (cf_metric polar_cyl_cf rho (PI - theta)) =
    cf_metric polar_cyl_cf rho theta /\
  m2_pullback polar_phase_shift_jac (cf_metric polar_cyl_cf rho (theta + PI / 2)) =
    cf_metric polar_cyl_cf rho theta.
Proof.
  intros rho theta.
  unfold m2_pullback, polar_phase_flip_jac, polar_phase_shift_jac, rmat2_id,
         rmat2_pullback, rmat2_trans, rmat2_mul, m2_to_rmat2, cf_metric, polar_cyl_cf;
    simpl.
  repeat split; f_equal; ring.
Qed.

Theorem polar_cyl_mirror_inv_conformal_and_unit_isometry : forall rho theta,
  m2_pullback polar_rad_mirror_jac (cf_metric polar_cyl_cf (- rho) theta) =
    m2_conformal (exp (- 4 * rho)) (cf_metric polar_cyl_cf rho theta) /\
  m2_pullback polar_rad_mirror_jac (cf_metric polar_cyl_cf (- 0) theta) =
    cf_metric polar_cyl_cf 0 theta.
Proof.
  intros rho theta.
  unfold m2_pullback, polar_rad_mirror_jac, m2_conformal, rmat2_pullback,
         rmat2_trans, rmat2_mul, m2_to_rmat2, cf_metric, polar_cyl_cf; simpl.
  split.
  - assert (Hexp : exp (2 * - rho) = exp (- 4 * rho) * exp (2 * rho)).
    { rewrite <- exp_plus; f_equal; ring. }
    rewrite Hexp; f_equal; ring.
  - f_equal; replace (2 * - 0) with (2 * 0) by ring; ring.
Qed.

(** Discrete [N07_ComplexLine] Word Lifting onto the Polar Tensor Cylinder. *)
Definition cx_word_cyl_rho (Q lnB : R) (Wr Wt w : Z) : R :=
  lnB * (IZR (cx_rho Wt w - Hr Wr) + / 2) / Q.

Definition cx_word_metric (Q lnB : R) (Wr Wt w : Z) : Metric2 :=
  cf_metric polar_cyl_cf (cx_word_cyl_rho Q lnB Wr Wt w) (cx_ang Wt w).

Theorem discrete_cx_word_metric_symmetries : forall Q lnB Wr Wt w,
  (3 <= Wr)%Z -> (2 <= Wt)%Z -> is_cx_code Wr Wt w ->
  cx_word_metric Q lnB Wr Wt (cx_conj Wt w) = cx_word_metric Q lnB Wr Wt w /\
  cx_word_metric Q lnB Wr Wt (cx_neg Wt w) = cx_word_metric Q lnB Wr Wt w /\
  cx_word_metric Q lnB Wr Wt (cx_imag Wt w) = cx_word_metric Q lnB Wr Wt w /\
  cx_word_metric Q lnB Wr Wt (cx_rot90 Wt w) = cx_word_metric Q lnB Wr Wt w.
Proof.
  intros Q lnB Wr Wt w HWr HWt Hw.
  destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw)
    as (_ & [Hcr _] & _ & [Hnr _] & [Hir _]).
  assert (Hrot_r : cx_rho Wt (cx_rot90 Wt w) = cx_rho Wt w).
  { assert (HFt : (0 < Ft Wt)%Z) by (pose proof (Qt_pos Wt HWt); pose proof (Ft_is_4Qt Wt HWt); lia).
    assert (Hb : (0 <= phase_rot90 Wt (cx_theta Wt w) < Ft Wt)%Z)
      by (unfold phase_rot90; apply Z.mod_pos_bound; exact HFt).
    exact (proj1 (cx_word_roundtrip Wt HWt (cx_rho Wt w) _ Hb)). }
  unfold cx_word_metric, cx_word_cyl_rho, cf_metric, polar_cyl_cf; simpl.
  rewrite Hcr, Hnr, Hir, Hrot_r.
  repeat split; reflexivity.
Qed.

Theorem discrete_cx_word_rad_mirror_rho : forall Q lnB Wr Wt w,
  0 < Q ->
  (3 <= Wr)%Z -> (2 <= Wt)%Z -> is_cx_code Wr Wt w ->
  cx_word_cyl_rho Q lnB Wr Wt (cx_rad Wr Wt w) = - cx_word_cyl_rho Q lnB Wr Wt w /\
  cx_word_cyl_rho Q lnB Wr Wt (cx_recip Wr Wt w) = - cx_word_cyl_rho Q lnB Wr Wt w.
Proof.
  intros Q lnB Wr Wt w HQ HWr HWt Hw.
  destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw)
    as ([Hrec _] & _ & [Hrad _] & _).
  destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [Hr_c _].
  assert (Hnot : not_sign Wr (cx_rho Wt w) = (2 * Hr Wr - 1 - cx_rho Wt w)%Z).
  { unfold not_sign.
    rewrite sbp_not_is_complement by (unfold is_rad_code, Fr in Hr_c; lia).
    assert (H2 : (2 ^ Wr = 2 * Hr Wr)%Z) by (pose proof (Fr_is_full_Hr Wr HWr); unfold Fr, full in *; exact H).
    rewrite H2; ring. }
  unfold cx_word_cyl_rho.
  rewrite Hrad, Hrec, Hnot.
  rewrite !minus_IZR, !mult_IZR.
  split; field; lra.
Qed.

(** ========================================================================= *)
(** 2. COMPACT SPHERE CYLINDER [P00R.cs_to_S2] = EXACT K = +1 METRIC          *)
(** ========================================================================= *)

(** Tangent vectors d/d rho and d/d theta of [P00R.cs_to_S2 (cs_finite rho theta)]. *)
Definition s2_d_rho (rho theta : R) : R * R * R :=
  let r := exp rho in
  let r2 := exp (2 * rho) in
  let d := (r2 + 1) * (r2 + 1) in
  (2 * r * (1 - r2) * cos theta / d,
   2 * r * (1 - r2) * sin theta / d,
   4 * r2 / d).

Definition s2_d_theta (rho theta : R) : R * R * R :=
  let r := exp rho in
  let r2 := exp (2 * rho) in
  let d := r2 + 1 in
  (- 2 * r * sin theta / d,
   2 * r * cos theta / d,
   0).

Definition r3_dot (u v : R * R * R) : R :=
  let '(u1, u2, u3) := u in
  let '(v1, v2, v3) := v in
  u1 * v1 + u2 * v2 + u3 * v3.

Definition cs_to_S2_induced_metric (rho theta : R) : Metric2 :=
  mk_metric2
    (r3_dot (s2_d_rho rho theta) (s2_d_rho rho theta))
    (r3_dot (s2_d_rho rho theta) (s2_d_theta rho theta))
    (r3_dot (s2_d_theta rho theta) (s2_d_theta rho theta)).

Theorem cs_to_S2_induced_metric_eq : forall rho theta,
  cs_to_S2_induced_metric rho theta = cf_metric sphere_mercator_cf rho theta.
Proof.
  intros rho theta.
  pose proof (exp_pos rho) as Hr.
  pose proof (exp_pos (2 * rho)) as Hr2.
  pose proof (sin2_cos2 theta) as Hsc; unfold Rsqr in Hsc.
  pose proof (exp_2_rho rho) as He2.
  destruct (sphere_mercator_curvature_pos1 rho theta) as [Hcf _].
  rewrite Hcf.
  unfold cs_to_S2_induced_metric, r3_dot, s2_d_rho, s2_d_theta.
  set (r := exp rho) in *.
  set (r2 := exp (2 * rho)) in *.
  assert (Hden1 : r2 + 1 <> 0) by lra.
  assert (Hden2 : (r2 + 1) * (r2 + 1) <> 0) by nra.
  f_equal.
  - replace (2 * r * (1 - r2) * cos theta / ((r2 + 1) * (r2 + 1)) *
             (2 * r * (1 - r2) * cos theta / ((r2 + 1) * (r2 + 1))) +
             2 * r * (1 - r2) * sin theta / ((r2 + 1) * (r2 + 1)) *
             (2 * r * (1 - r2) * sin theta / ((r2 + 1) * (r2 + 1))) +
             4 * r2 / ((r2 + 1) * (r2 + 1)) * (4 * r2 / ((r2 + 1) * (r2 + 1))))
      with ((4 * (r * r) * (1 - r2) * (1 - r2) * (sin theta * sin theta + cos theta * cos theta) +
             16 * (r2 * r2)) / ((r2 + 1) * (r2 + 1) * (r2 + 1) * (r2 + 1)))
      by (field; exact Hden1).
    rewrite Hsc, <- He2. field; exact Hden1.
  - field; exact Hden1.
  - replace (- 2 * r * sin theta / (r2 + 1) * (- 2 * r * sin theta / (r2 + 1)) +
             2 * r * cos theta / (r2 + 1) * (2 * r * cos theta / (r2 + 1)) + 0 * 0)
      with (4 * (r * r) * (sin theta * sin theta + cos theta * cos theta) / ((r2 + 1) * (r2 + 1)))
      by (field; exact Hden1).
    rewrite Hsc, <- He2. field; exact Hden1.
Qed.

Theorem cs_to_S2_equatorial_mirror_isometry : forall rho theta,
  m2_pullback polar_rad_mirror_jac (cs_to_S2_induced_metric (- rho) theta) =
    cs_to_S2_induced_metric rho theta.
Proof.
  intros rho theta.
  rewrite !cs_to_S2_induced_metric_eq.
  destruct (sphere_mercator_curvature_pos1 rho theta) as [Hm1 _].
  destruct (sphere_mercator_curvature_pos1 (- rho) theta) as [Hm2 _].
  rewrite Hm1, Hm2.
  unfold m2_pullback, polar_rad_mirror_jac, rmat2_pullback, rmat2_trans,
         rmat2_mul, m2_to_rmat2; simpl.
  replace (2 * - rho) with (- (2 * rho)) by ring.
  rewrite exp_Ropp.
  pose proof (exp_pos (2 * rho)) as He.
  set (e2 := exp (2 * rho)) in *.
  assert (Hinv : 0 < / e2) by (apply Rinv_0_lt_compat; exact He).
  assert (Heq : 4 * / e2 / ((/ e2 + 1) * (/ e2 + 1)) =
                4 * e2 / ((e2 + 1) * (e2 + 1)))
    by (field; split; lra).
  f_equal; lra || exact Heq || ring.
Qed.

Theorem cs_to_S2_constant_curvature_pos1 : forall rho theta,
  m2_pos_def (cs_to_S2_induced_metric rho theta) /\
  cf_gauss_K sphere_mercator_cf rho theta = 1 /\
  cf_scalar sphere_mercator_cf rho theta = 2 /\
  (forall j k, cf_ricci sphere_mercator_cf rho theta j k =
               m2_at (cs_to_S2_induced_metric rho theta) j k).
Proof.
  intros rho theta.
  rewrite !cs_to_S2_induced_metric_eq.
  destruct (sphere_mercator_curvature_pos1 rho theta) as [_ [HK [HS HR]]].
  split; [apply cf_metric_pos_def | split; [exact HK | split; [exact HS | exact HR]]].
Qed.

(** ========================================================================= *)
(** 3. REBASED TENSOR CYLINDER CARRIER & EXACT EQUIVALENCE ([P00R] + [P00M])  *)
(** ========================================================================= *)

Record TensorCyl : Type := mk_tcyl {
  tc_base   : cyl_val;
  tc_metric : Metric2;
  tc_tensor : rmat2
}.

Definition tcyl_equiv (u v : TensorCyl) : Prop :=
  cyl_equiv (tc_base u) (tc_base v) /\
  tc_metric u = tc_metric v /\
  tc_tensor u = tc_tensor v.

Theorem tcyl_equiv_iff_decode_eq : forall u v,
  tcyl_equiv u v <->
  (cyl_decode (tc_base u) = cyl_decode (tc_base v) /\
   tc_metric u = tc_metric v /\
   tc_tensor u = tc_tensor v).
Proof.
  intros u v; unfold tcyl_equiv.
  rewrite cyl_equiv_iff_decode_eq.
  reflexivity.
Qed.

Definition tcyl_rebase (Qb lnBb Mb b1 b2 : R) (u : TensorCyl) : TensorCyl :=
  let J := rebase_jac_mat Qb lnBb Mb b1 b2 in
  mk_tcyl (tc_base u)
          (m2_pullback J (tc_metric u))
          (rmat2_pullback J (tc_tensor u)).

Theorem tcyl_rebase_preserves_invariants : forall Qb lnBb Mb b1 b2 u,
  0 < Qb ->
  m2_pos_def (tc_metric u) ->
  m2_pos_def (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u)) /\
  m2_contract (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u))
              (tc_tensor (tcyl_rebase Qb lnBb Mb b1 b2 u)) =
    m2_contract (tc_metric u) (tc_tensor u) /\
  m2_tensor_norm2 (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u))
                  (tc_tensor (tcyl_rebase Qb lnBb Mb b1 b2 u)) =
    m2_tensor_norm2 (tc_metric u) (tc_tensor u) /\
  (forall v1 v2,
     0 < m2_eval (tc_metric u) v1 v1 ->
     0 < m2_eval (tc_metric u) v2 v2 ->
     m2_eval (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u)) v1 v2 /
       (sqrt (m2_eval (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u)) v1 v1) *
        sqrt (m2_eval (tc_metric (tcyl_rebase Qb lnBb Mb b1 b2 u)) v2 v2)) =
     m2_eval (tc_metric u) v1 v2 /
       (sqrt (m2_eval (tc_metric u) v1 v1) * sqrt (m2_eval (tc_metric u) v2 v2))).
Proof.
  intros Qb lnBb Mb b1 b2 u HQ Hpd.
  pose proof (rebase_jac_pos Qb lnBb Mb b1 b2 HQ) as Hc.
  pose proof (rebase_jac_mat_det Qb lnBb Mb b1 b2 HQ) as HdetJ.
  destruct Hpd as [Hg11 Hdetg].
  unfold tcyl_rebase; cbn [tc_metric tc_tensor].
  split; [apply m2_pullback_pos_def; [lra | exact (conj Hg11 Hdetg)] |].
  split; [apply m2_contract_coord_invariant; lra |].
  split; [apply m2_tensor_norm2_coord_invariant; lra |].
  intros v1 v2 Hv1 Hv2.
  rewrite m2_rebase_is_conformal.
  apply conformal_angle_invariant; [nra | exact Hv1 | exact Hv2].
Qed.

(** ========================================================================= *)
(** 4. HYPERBOLIC H^2 CYLINDER (K = -1) & [P00N] S^1 x S^2 PRODUCT GEOMETRY   *)
(** ========================================================================= *)

Definition uhp_scale_jac (lam : R) : rmat2 := mk_rmat2 lam 0 0 lam.

Theorem uhp_cylinder_scaling_isometry : forall lam b x y,
  0 < lam -> 0 < y ->
  m2_pullback (uhp_scale_jac lam) (cf_metric hyperbolic_uhp_cf (lam * x + b) (lam * y)) =
    cf_metric hyperbolic_uhp_cf x y /\
  cf_gauss_K hyperbolic_uhp_cf x y = -1 /\
  cf_scalar hyperbolic_uhp_cf x y = -2.
Proof.
  intros lam b x y Hlam Hy.
  assert (Hly : 0 < lam * y) by nra.
  destruct (hyperbolic_uhp_curvature_neg1 x y Hy) as [Hm1 [HK [HS _]]].
  destruct (hyperbolic_uhp_curvature_neg1 (lam * x + b) (lam * y) Hly) as [Hm2 _].
  split; [| exact (conj HK HS)].
  rewrite Hm1, Hm2.
  unfold m2_pullback, uhp_scale_jac, rmat2_pullback, rmat2_trans,
         rmat2_mul, m2_to_rmat2; simpl.
  f_equal; field; lra.
Qed.

(** 3D Riemannian Product Metric on [P00N] S^1 x S^2:
      ds^2 = du^2 + (4 e^{2 rho} / (e^{2 rho} + 1)^2) (d rho^2 + d theta^2). *)
Definition s1_s2_metric (rho : R) (i : Idx3) : R :=
  let e2 := exp (2 * rho) in
  let s2_factor := 4 * e2 / ((e2 + 1) * (e2 + 1)) in
  match i with
  | j0 => 1
  | j1 => s2_factor
  | j2 => s2_factor
  end.

Definition s1_s2_ricci (rho : R) (i j : Idx3) : R :=
  match i, j with
  | j1, j1 => s1_s2_metric rho j1
  | j2, j2 => s1_s2_metric rho j2
  | _, _ => 0
  end.

Theorem s1_s2_product_geometry : forall rho,
  (forall i : Idx3, 0 < s1_s2_metric rho i) /\
  trace3 (s1_s2_metric rho) (s1_s2_ricci rho) = 2 /\
  trace3 (s1_s2_metric rho) (einstein3 (s1_s2_metric rho) (s1_s2_ricci rho)) = -1 /\
  (forall i : Idx3, s1_s2_metric (- rho) i = s1_s2_metric rho i).
Proof.
  intro rho.
  pose proof (exp_pos (2 * rho)) as He.
  set (e2 := exp (2 * rho)) in *.
  assert (Hpos_f : 0 < 4 * e2 / ((e2 + 1) * (e2 + 1))).
  { apply Rdiv_lt_0_compat; nra. }
  assert (Hnz : forall i : Idx3, s1_s2_metric rho i <> 0).
  { intros []; unfold s1_s2_metric; fold e2; lra. }
  assert (Htr : trace3 (s1_s2_metric rho) (s1_s2_ricci rho) = 2).
  { unfold trace3, sum_idx3, s1_s2_ricci, s1_s2_metric; fold e2; field; nra. }
  split; [intros []; unfold s1_s2_metric; fold e2; lra |].
  split; [exact Htr |].
  split.
  - rewrite (einstein_3d_trace (s1_s2_metric rho) (s1_s2_ricci rho) Hnz), Htr; field.
  - intros []; unfold s1_s2_metric; [reflexivity | |];
      replace (2 * - rho) with (- (2 * rho)) by ring;
      rewrite exp_Ropp; fold e2; field; split; lra.
Qed.

