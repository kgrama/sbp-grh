(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120g_UniversalWitness_TensorGeometry.v — Universal 4-Piece SBP Solver
 *   Instantiations, Metric-Tensor Half-Space Polyhedra, Riemannian Fejer
 *   Projection, Heterodyne Hessian Bridge & Master Tensor Geometry Witness.
 *
 *  Bridges [N33_TensorGeometryLine] and [P00X_TensorGeometryCylinder] to:
 *    1. [P03e_HalfSpacePolyhedron] vector algebra ([tvec_dot = rdot], etc.).
 *    2. Metric-Tensor Half-Space Projection ([m2_proj_halfspace]) via the
 *       musical sharp isomorphism [sharp2 g], Riemannian Fejer monotonicity
 *       ([m2_proj_halfspace_fejer_monotone]), exact GL(2, R) coordinate
 *       covariance ([m2_proj_halfspace_coord_covariant]), and specialization
 *       to [P03e1.proj_halfspace] for the Euclidean metric.
 *    3. [P85_LogNoExpAddSub] heterodyne wave-interference Hessian tensor:
 *       rank-1 null vector [(ln_B, ln_A)], det = 0, trace = [hessian_trace],
 *       and add-branch non-negativity + sub-quarter trace ceiling.
 *    4. Unconditional [P120.DomainAffineWitness] closures + [P03e]/[P03e1]
 *       polyhedron Fejer/relaxation witnesses for:
 *         - 2D Metric Cauchy-Schwarz ([usb_witness_closes_tensor_cauchy_schwarz]),
 *         - Trace-free / trace orthogonal splitting + GL(2, R) invariance
 *           ([usb_witness_closes_tensor_tracefree_split]),
 *         - Canonical cylinder curvature pinching K in [K_min, K_max] across
 *           flat polar (K = 0), hyperbolic H^2 (K = -1), and [P00R.cs_to_S2]
 *           sphere (K = +1) ([usb_witness_closes_canonical_cylinder_curvatures]).
 *    5. Master zero-hypothesis Tensor Geometry Witness Bundle
 *       ([usb_tensor_geometry_master_witness]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat Bool ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N13a_KuttakaSolverLine
                        N27_RebaseIntegralLine N28_HyperbolicLine N33_TensorGeometryLine
                        P00R_CylinderEquivalence P00X_TensorGeometryCylinder
                        P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P85_LogNoExpAddSub
                        P120_UniversalSolverWitness P120f_ConcreteCylinderCarriers.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. P03e VECTOR EQUIVALENCE FOR N33 GENERAL (0,2)-TENSOR ALGEBRA           *)
(** ========================================================================= *)

Theorem tvec_dot_eq_rdot : forall a x : list R,
  tvec_dot a x = rdot a x.
Proof.
  induction a as [| ai ar IH]; intros [| xi xr]; simpl; [reflexivity | reflexivity | reflexivity |].
  rewrite IH; reflexivity.
Qed.

Theorem tvec_add_eq_rvec_add : forall x y : list R,
  tvec_add x y = rvec_add x y.
Proof.
  induction x as [| xi xr IH]; intros [| yi yr]; simpl; [reflexivity | reflexivity | reflexivity |].
  rewrite IH; reflexivity.
Qed.

Theorem tvec_scale_eq_rvec_scale : forall c x,
  tvec_scale c x = rvec_scale c x.
Proof.
  intros c x; induction x as [| xi xr IH]; simpl; [reflexivity |].
  rewrite IH; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. METRIC-TENSOR HALF-SPACE PROJECTION & RIEMANNIAN FEJER MONOTONICITY    *)
(** ========================================================================= *)

Definition m2_in_hs (a : R * R) (b : R) (x : R * R) : Prop :=
  fst a * fst x + snd a * snd x <= b.

Definition m2_hs_defect (a : R * R) (b : R) (x : R * R) : R :=
  Rmax 0 (fst a * fst x + snd a * snd x - b).

(** g-orthogonal half-space projection using the musical isomorphism [sharp2 g a]:
    moves from [x] along [- sharp2 g a] to the hyperplane [a(x') = b]. *)
Definition m2_proj_halfspace (g : Metric2) (a : R * R) (b : R) (x : R * R) : R * R :=
  if Rle_dec (fst a * fst x + snd a * snd x) b then x
  else
    let t := (fst a * fst x + snd a * snd x - b) / m2_eval (m2_inv g) a a in
    let sh := sharp2 g a in
    (fst x - t * fst sh, snd x - t * snd sh).

Lemma m2_inv_eval_pos_of_nonzero : forall g a,
  m2_pos_def g -> (fst a <> 0 \/ snd a <> 0) -> 0 < m2_eval (m2_inv g) a a.
Proof.
  intros g a Hpd Ha.
  apply m2_pos_def_quad_pos; [apply m2_inv_pos_def; exact Hpd | exact Ha].
Qed.

Lemma m2_inv_pullback_eval_eq : forall J g a,
  m2_det g <> 0 -> rmat2_det J <> 0 ->
  m2_eval (m2_inv (m2_pullback J g)) (rmat2_vec (rmat2_trans J) a) (rmat2_vec (rmat2_trans J) a) =
    m2_eval (m2_inv g) a a.
Proof.
  intros [j11 j12 j21 j22] [ga gb gc] [a1 a2] Hdetg HdetJ.
  assert (HdetP : m2_det (m2_pullback (mk_rmat2 j11 j12 j21 j22) (mk_metric2 ga gb gc)) <> 0).
  { rewrite m2_pullback_det; repeat apply Rmult_integral_contrapositive_currified; assumption. }
  unfold m2_eval, m2_inv, m2_pullback, rmat2_vec, rmat2_trans,
         rmat2_pullback, rmat2_mul, m2_to_rmat2, m2_det, rmat2_det in *;
    simpl in *.
  field; split; [exact Hdetg | exact HdetP].
Qed.

Theorem m2_proj_halfspace_feasible : forall g a b x,
  m2_pos_def g -> (fst a <> 0 \/ snd a <> 0) ->
  m2_in_hs a b (m2_proj_halfspace g a b x).
Proof.
  intros [ga gb gc] [a1 a2] b [x1 x2] Hpd Ha.
  pose proof (m2_inv_eval_pos_of_nonzero (mk_metric2 ga gb gc) (a1, a2) Hpd Ha) as Haa.
  set (g := mk_metric2 ga gb gc) in *.
  set (aa := m2_eval (m2_inv g) (a1, a2) (a1, a2)) in *.
  assert (Hpair : a1 * fst (sharp2 g (a1, a2)) + a2 * snd (sharp2 g (a1, a2)) = aa).
  { unfold aa, sharp2, m2_eval, m2_inv; cbn [g11 g12 g22 fst snd]; ring. }
  unfold m2_proj_halfspace, m2_in_hs; cbv zeta; cbn [fst snd].
  destruct (Rle_dec (a1 * x1 + a2 * x2) b) as [Hle | Hgt]; [exact Hle |].
  cbv zeta; cbn [fst snd].
  fold aa.
  replace (a1 * (x1 - (a1 * x1 + a2 * x2 - b) / aa * fst (sharp2 g (a1, a2))) +
           a2 * (x2 - (a1 * x1 + a2 * x2 - b) / aa * snd (sharp2 g (a1, a2))))
    with ((a1 * x1 + a2 * x2) - ((a1 * x1 + a2 * x2 - b) / aa) *
          (a1 * fst (sharp2 g (a1, a2)) + a2 * snd (sharp2 g (a1, a2)))) by ring.
  rewrite Hpair.
  replace (a1 * x1 + a2 * x2 - (a1 * x1 + a2 * x2 - b) / aa * aa) with b by (field; lra).
  lra.
Qed.

Theorem m2_proj_halfspace_fejer_monotone : forall g a b x x_star,
  m2_pos_def g -> (fst a <> 0 \/ snd a <> 0) ->
  m2_in_hs a b x_star ->
  let p := m2_proj_halfspace g a b x in
  let d1 := (fst p - fst x_star, snd p - snd x_star) in
  let d0 := (fst x - fst x_star, snd x - snd x_star) in
  m2_eval g d1 d1 <=
    m2_eval g d0 d0 - (m2_hs_defect a b x * m2_hs_defect a b x) / m2_eval (m2_inv g) a a.
Proof.
  intros [ga gb gc] [a1 a2] b [x1 x2] [s1 s2] Hpd Ha Hstar p d1 d0.
  pose proof (m2_inv_eval_pos_of_nonzero (mk_metric2 ga gb gc) (a1, a2) Hpd Ha) as Haa.
  destruct Hpd as [Hg11 Hdet].
  set (g := mk_metric2 ga gb gc) in *.
  unfold d1, d0, p, m2_proj_halfspace, m2_hs_defect, m2_in_hs in *;
    cbv zeta in *; cbn [fst snd] in *.
  destruct (Rle_dec (a1 * x1 + a2 * x2) b) as [Hle | Hgt].
  - rewrite Rmax_left by lra.
    unfold Rdiv; rewrite !Rmult_0_l, Rminus_0_r; apply Rle_refl.
  - rewrite Rmax_right by lra.
    cbv zeta; cbn [fst snd].
    set (aa := m2_eval (m2_inv g) (a1, a2) (a1, a2)) in *.
    set (t := (a1 * x1 + a2 * x2 - b) / aa) in *.
    assert (Ht0 : 0 < t) by (unfold t; apply Rdiv_lt_0_compat; lra).
    assert (Hge : a1 * x1 + a2 * x2 - b <= a1 * (x1 - s1) + a2 * (x2 - s2)) by lra.
    assert (Hsh_pair : forall v1 v2,
      m2_eval g (sharp2 g (a1, a2)) (v1, v2) = a1 * v1 + a2 * v2).
    { intros v1 v2; unfold g, m2_eval, sharp2, m2_inv, m2_det in *;
        cbn [g11 g12 g22 fst snd] in *; field; lra. }
    assert (Hsh_norm : m2_eval g (sharp2 g (a1, a2)) (sharp2 g (a1, a2)) = aa).
    { unfold aa, g, m2_eval, sharp2, m2_inv, m2_det in *;
        cbn [g11 g12 g22 fst snd] in *; field; lra. }
    assert (Hquad_lin : forall u1 u2 w1 w2 c : R,
      m2_eval g (u1 - c * w1, u2 - c * w2) (u1 - c * w1, u2 - c * w2) =
      m2_eval g (u1, u2) (u1, u2) - 2 * c * m2_eval g (w1, w2) (u1, u2) +
      c * c * m2_eval g (w1, w2) (w1, w2)).
    { intros u1 u2 w1 w2 c; unfold m2_eval; cbn [fst snd]; ring. }
    replace (x1 - t * fst (sharp2 g (a1, a2)) - s1)
      with ((x1 - s1) - t * fst (sharp2 g (a1, a2))) by ring.
    replace (x2 - t * snd (sharp2 g (a1, a2)) - s2)
      with ((x2 - s2) - t * snd (sharp2 g (a1, a2))) by ring.
    rewrite (Hquad_lin (x1 - s1) (x2 - s2) (fst (sharp2 g (a1, a2))) (snd (sharp2 g (a1, a2))) t).
    rewrite <- surjective_pairing in *.
    rewrite Hsh_pair, Hsh_norm.
    assert (H2t : - 2 * t * (a1 * (x1 - s1) + a2 * (x2 - s2)) <=
                  - 2 * t * (a1 * x1 + a2 * x2 - b)) by nra.
    assert (Hrhs_eq : - 2 * t * (a1 * x1 + a2 * x2 - b) + t * t * aa =
                      - ((a1 * x1 + a2 * x2 - b) * (a1 * x1 + a2 * x2 - b)) / aa).
    { unfold t; field; lra. }
    lra.
Qed.

Lemma sharp2_pullback_covariant : forall J g a,
  m2_det g <> 0 -> rmat2_det J <> 0 ->
  rmat2_vec J (sharp2 (m2_pullback J g) (rmat2_vec (rmat2_trans J) a)) = sharp2 g a.
Proof.
  intros [j11 j12 j21 j22] [ga gb gc] [a1 a2] Hdetg HdetJ.
  assert (HdetP : m2_det (m2_pullback (mk_rmat2 j11 j12 j21 j22) (mk_metric2 ga gb gc)) <> 0).
  { rewrite m2_pullback_det; repeat apply Rmult_integral_contrapositive_currified; assumption. }
  unfold rmat2_vec, rmat2_trans, sharp2, m2_inv, m2_pullback, rmat2_pullback,
         rmat2_mul, m2_to_rmat2, m2_det, rmat2_det in *; simpl in *.
  f_equal; field; split; assumption.
Qed.

Theorem m2_proj_halfspace_coord_covariant : forall J g a b x,
  m2_det g <> 0 -> rmat2_det J <> 0 ->
  let a' := rmat2_vec (rmat2_trans J) a in
  rmat2_vec J (m2_proj_halfspace (m2_pullback J g) a' b x) =
    m2_proj_halfspace g a b (rmat2_vec J x).
Proof.
  intros J g a b x Hdetg HdetJ a'.
  pose proof (m2_inv_pullback_eval_eq J g a Hdetg HdetJ) as Haa_eq.
  pose proof (sharp2_pullback_covariant J g a Hdetg HdetJ) as Hsh_eq.
  fold a' in Haa_eq, Hsh_eq.
  assert (Hpair : fst a' * fst x + snd a' * snd x =
                  fst a * fst (rmat2_vec J x) + snd a * snd (rmat2_vec J x)).
  { destruct J, a, x; unfold a', rmat2_vec, rmat2_trans; simpl; ring. }
  unfold m2_proj_halfspace; cbv zeta; cbn [fst snd].
  rewrite Hpair, Haa_eq.
  destruct (Rle_dec (fst a * fst (rmat2_vec J x) + snd a * snd (rmat2_vec J x)) b);
    [reflexivity |].
  set (t := (fst a * fst (rmat2_vec J x) + snd a * snd (rmat2_vec J x) - b) /
            m2_eval (m2_inv g) a a).
  rewrite <- Hsh_eq.
  destruct J as [j11 j12 j21 j22], x as [x1 x2].
  destruct (sharp2 (m2_pullback (mk_rmat2 j11 j12 j21 j22) g) a') as [s1 s2].
  unfold rmat2_vec; simpl; f_equal; ring.
Qed.

Corollary m2_proj_halfspace_pos_def_covariant : forall J g a b x,
  m2_pos_def g -> rmat2_det J <> 0 -> (fst a <> 0 \/ snd a <> 0) ->
  let a' := rmat2_vec (rmat2_trans J) a in
  rmat2_vec J (m2_proj_halfspace (m2_pullback J g) a' b x) =
    m2_proj_halfspace g a b (rmat2_vec J x).
Proof.
  intros J g a b x Hpd HdetJ _.
  apply m2_proj_halfspace_coord_covariant; [destruct Hpd; lra | exact HdetJ].
Qed.

Theorem m2_proj_halfspace_euclid_matches_p03e1 : forall a1 a2 b x1 x2,
  let '(px, py) := m2_proj_halfspace euclid_metric2 (a1, a2) b (x1, x2) in
  [px; py] = proj_halfspace (mk_halfspace [a1; a2] b) [x1; x2].
Proof.
  intros a1 a2 b x1 x2.
  unfold m2_proj_halfspace, proj_halfspace, euclid_metric2, sharp2,
         m2_eval, m2_inv, m2_det, rdot, rvec_add, rvec_scale; simpl.
  replace (a1 * x1 + (a2 * x2 + 0)) with (a1 * x1 + a2 * x2) by ring.
  destruct (Rle_dec (a1 * x1 + a2 * x2) b) as [Hle | Hgt]; [reflexivity |].
  destruct (Req_dec (a1 * a1 + a2 * a2) 0) as [Hd0 | Hd_nz].
  - assert (Hs1 := Rle_0_sqr a1); assert (Hs2 := Rle_0_sqr a2); unfold Rsqr in *.
    assert (Ha1 : a1 = 0) by nra.
    assert (Ha2 : a2 = 0) by nra.
    subst a1 a2.
    unfold Rdiv; repeat (rewrite ?Rmult_0_l, ?Rmult_0_r, ?Rplus_0_l, ?Rplus_0_r, ?Rminus_0_r); reflexivity.
  - set (d := a1 * a1 + a2 * a2) in *.
    f_equal; [| f_equal].
    + replace (a1 * a1 + (a2 * a2 + 0)) with d by (unfold d; ring).
      replace (1 / (1 * 1 - 0 * 0) * a1 * a1 + - 0 / (1 * 1 - 0 * 0) * (a1 * a2 + a2 * a1) +
               1 / (1 * 1 - 0 * 0) * a2 * a2) with d by (unfold d; field).
      unfold d; field; exact Hd_nz.
    + replace (a1 * a1 + (a2 * a2 + 0)) with d by (unfold d; ring).
      replace (1 / (1 * 1 - 0 * 0) * a1 * a1 + - 0 / (1 * 1 - 0 * 0) * (a1 * a2 + a2 * a1) +
               1 / (1 * 1 - 0 * 0) * a2 * a2) with d by (unfold d; field).
      unfold d; field; exact Hd_nz.
Qed.

(** ========================================================================= *)
(** 3. BRIDGE TO P85 HETERODYNE WAVE-INTERFERENCE HESSIAN TENSOR              *)
(** ========================================================================= *)

Definition het_hessian_metric (ln_A ln_B H_core : R) : Metric2 :=
  mk_metric2 (H_core * (ln_A * ln_A))
             (- H_core * ln_A * ln_B)
             (H_core * (ln_B * ln_B)).

Theorem het_hessian_matches_p85 : forall ln_A ln_B H_core da db,
  m2_det (het_hessian_metric ln_A ln_B H_core) = hessian_det ln_A ln_B H_core /\
  m2_det (het_hessian_metric ln_A ln_B H_core) = 0 /\
  m2_tr (het_hessian_metric ln_A ln_B H_core) = hessian_trace ln_A ln_B H_core /\
  m2_eval (het_hessian_metric ln_A ln_B H_core) (da, db) (da, db) =
    heterodyne_curvature_form da db ln_A ln_B H_core /\
  flat2 (het_hessian_metric ln_A ln_B H_core) (ln_B, ln_A) = (0, 0).
Proof.
  intros ln_A ln_B H_core da db.
  unfold m2_det, m2_tr, m2_eval, flat2, het_hessian_metric,
         hessian_det, hessian_trace, heterodyne_curvature_form; simpl.
  repeat split; try ring; f_equal; ring.
Qed.

Theorem het_hessian_add_branch_bounds : forall psi ln_A ln_B da db,
  let H := het_hessian_metric ln_A ln_B (H_add psi) in
  0 <= m2_eval H (da, db) (da, db) /\
  m2_tr H <= (1 / 4) * (ln_A * ln_A + ln_B * ln_B).
Proof.
  intros psi ln_A ln_B da db H.
  pose proof (h_add_pos psi) as Hpos.
  pose proof (h_add_le_quarter psi) as Hq.
  destruct (het_hessian_matches_p85 ln_A ln_B (H_add psi) da db) as [_ [_ [Htr [Hev _]]]].
  split.
  - unfold H; rewrite Hev; unfold heterodyne_curvature_form.
    assert (Hsq := Rle_0_sqr (da * ln_A - db * ln_B)); unfold Rsqr in Hsq; nra.
  - unfold H; rewrite Htr, hessian_trace_val.
    assert (Hss : 0 <= ln_A * ln_A + ln_B * ln_B).
    { assert (Ha := Rle_0_sqr ln_A); assert (Hb := Rle_0_sqr ln_B); unfold Rsqr in *; lra. }
    nra.
Qed.

(** ========================================================================= *)
(** 4. TENSOR POLYHEDRA & UNCONDITIONAL P120 DomainAffineWitness CLOSURES     *)
(** ========================================================================= *)

(** 4A. Metric Cauchy-Schwarz Witness *)
Definition tensor_cs_usb : UniversalSolverBase :=
  mk_std_usb
    (Metric2 * (R * R) * (R * R))
    (fun '(g, u, v) => cyl_finite (m2_eval g u u) (m2_eval g v v))
    (fun '(g, u, v) => m2_eval g u v * m2_eval g u v)
    (fun p => pos_guard (let '(g, u, v) := p in m2_eval g u u * m2_eval g v v))
    (pos_guard_nondeg (Metric2 * (R * R) * (R * R))
       (fun '(g, u, v) => m2_eval g u v * m2_eval g u v)
       (fun '(g, u, v) => m2_eval g u u * m2_eval g v v)).

Theorem usb_witness_closes_tensor_cauchy_schwarz :
  let adm := fun '(g, u, v) =>
    m2_pos_def g /\ (fst u <> 0 \/ snd u <> 0) /\ (fst v <> 0 \/ snd v <> 0) in
  DomainAffineWitness tensor_cs_usb adm /\
  (forall g u v, adm (g, u, v) ->
     m2_eval g u v * m2_eval g u v <= m2_eval g u u * m2_eval g v v).
Proof.
  intro adm.
  assert (W : DomainAffineWitness tensor_cs_usb adm).
  { apply daw_of_le; intros [[g u] v] [Hpd [Hu Hv]].
    pose proof (m2_pos_def_quad_pos g u Hpd Hu) as Huu.
    pose proof (m2_pos_def_quad_pos g v Hpd Hv) as Hvv.
    assert (Hprod : 0 < m2_eval g u u * m2_eval g v v) by (apply Rmult_lt_0_compat; assumption).
    cbn [usb_P usb_Q_den tensor_cs_usb mk_std_usb].
    rewrite pos_guard_eq by exact Hprod.
    repeat match goal with |- _ /\ _ => split end.
    - assert (Hsq := Rle_0_sqr (m2_eval g u v)); unfold Rsqr in Hsq; exact Hsq.
    - exact Hprod.
    - apply m2_cauchy_schwarz; exact Hpd. }
  split; [exact W |].
  intros g u v Hadm.
  destruct (usb_affine_witness_le tensor_cs_usb adm W (g, u, v) Hadm) as [_ [Hle _]].
  cbn [usb_P usb_Q_den tensor_cs_usb mk_std_usb] in Hle.
  destruct Hadm as [Hpd [Hu Hv]].
  pose proof (m2_pos_def_quad_pos g u Hpd Hu).
  pose proof (m2_pos_def_quad_pos g v Hpd Hv).
  rewrite pos_guard_eq in Hle by (apply Rmult_lt_0_compat; assumption).
  exact Hle.
Qed.

(** 4B. Trace-Free / Trace Tensor Splitting + P03e/P03e1 Polyhedron Witness *)
Definition tensor_tracefree_usb : UniversalSolverBase :=
  mk_std_usb
    (Metric2 * rmat2)
    (fun '(g, T) => cyl_finite (m2_tensor_norm2 g T) (m2_contract g T))
    (fun '(g, T) => m2_tensor_norm2 g (m2_tracefree g T))
    (fun p => pos_guard (let '(g, T) := p in m2_tensor_norm2 g T))
    (pos_guard_nondeg (Metric2 * rmat2)
       (fun '(g, T) => m2_tensor_norm2 g (m2_tracefree g T))
       (fun '(g, T) => m2_tensor_norm2 g T)).

Definition tensor_split_polyhedron (norm_tf tr_val norm_T : R) : list HalfSpace :=
  [ mk_halfspace [1; 1] norm_T;
    mk_halfspace [-1; -1] (- norm_T);
    mk_halfspace [1; 0] norm_tf;
    mk_halfspace [-1; 0] (- norm_tf);
    mk_halfspace [0; 1] (tr_val * tr_val / 2);
    mk_halfspace [0; -1] (- (tr_val * tr_val / 2)) ].

Theorem tensor_split_polyhedron_feasible_iff : forall norm_tf tr_val norm_T,
  (exists u_tf u_tr,
     in_polyhedron (tensor_split_polyhedron norm_tf tr_val norm_T) [u_tf; u_tr]) <->
  norm_T = norm_tf + tr_val * tr_val / 2.
Proof.
  intros norm_tf tr_val norm_T; split.
  - intros [u_tf [u_tr Hp]].
    unfold tensor_split_polyhedron, in_polyhedron in Hp.
    repeat (match goal with
      | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
    end); unfold in_halfspace in *; cbn [hs_normal hs_rhs rdot] in *.
    lra.
  - intro Heq.
    exists norm_tf, (tr_val * tr_val / 2).
    unfold tensor_split_polyhedron, in_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor.
Qed.

Theorem usb_witness_closes_tensor_tracefree_split :
  let adm := fun '(g, T) => m2_pos_def g /\ T <> mk_rmat2 0 0 0 0 in
  DomainAffineWitness tensor_tracefree_usb adm /\
  (forall g T, adm (g, T) ->
     m2_tensor_norm2 g (m2_tracefree g T) <= m2_tensor_norm2 g T /\
     in_polyhedron
       (tensor_split_polyhedron (m2_tensor_norm2 g (m2_tracefree g T))
                                (m2_contract g T)
                                (m2_tensor_norm2 g T))
       [m2_tensor_norm2 g (m2_tracefree g T); m2_contract g T * m2_contract g T / 2] /\
     (forall J, rmat2_det J <> 0 ->
        m2_tensor_norm2 (m2_pullback J g) (m2_tracefree (m2_pullback J g) (rmat2_pullback J T)) =
          m2_tensor_norm2 g (m2_tracefree g T))).
Proof.
  intro adm.
  assert (W : DomainAffineWitness tensor_tracefree_usb adm).
  { apply daw_of_le; intros [g T] [Hpd Hnz].
    pose proof (m2_tensor_norm2_nonneg g (m2_tracefree g T) Hpd) as Htf_nn.
    pose proof (m2_tensor_norm2_nonneg g T Hpd) as HT_nn.
    assert (HT_pos : 0 < m2_tensor_norm2 g T).
    { destruct HT_nn as [| Heq]; [assumption |].
      exfalso; apply Hnz; apply (proj1 (m2_tensor_norm2_zero_iff g T Hpd)); symmetry; exact Heq. }
    pose proof (m2_tensor_norm2_pythagoras g T ltac:(destruct Hpd; lra)) as Hpy.
    assert (Htr_nn : 0 <= (m2_contract g T * m2_contract g T) / 2).
    { assert (Hsq := Rle_0_sqr (m2_contract g T)); unfold Rsqr in Hsq; lra. }
    cbn [usb_P usb_Q_den tensor_tracefree_usb mk_std_usb].
    rewrite pos_guard_eq by exact HT_pos.
    repeat split; lra. }
  split; [exact W |].
  intros g T [Hpd Hnz].
  destruct (usb_affine_witness_le tensor_tracefree_usb adm W (g, T) (conj Hpd Hnz)) as [_ [Hle _]].
  cbn [usb_P usb_Q_den tensor_tracefree_usb mk_std_usb] in Hle.
  assert (HT_pos : 0 < m2_tensor_norm2 g T).
  { pose proof (m2_tensor_norm2_nonneg g T Hpd) as [| Heq]; [assumption |].
    exfalso; apply Hnz; apply (proj1 (m2_tensor_norm2_zero_iff g T Hpd)); symmetry; exact Heq. }
  rewrite pos_guard_eq in Hle by exact HT_pos.
  split; [exact Hle |].
  pose proof (m2_tensor_norm2_pythagoras g T ltac:(destruct Hpd; lra)) as Hpy.
  split.
  - unfold tensor_split_polyhedron, in_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor.
  - intros J HdetJ.
    pose proof (m2_pullback_pos_def J g HdetJ Hpd) as HpdJ.
    pose proof (m2_tensor_norm2_pythagoras (m2_pullback J g) (rmat2_pullback J T)
                  ltac:(destruct HpdJ; lra)) as HpyJ.
    rewrite m2_tensor_norm2_coord_invariant, m2_contract_coord_invariant in HpyJ
      by (try destruct Hpd; lra || exact HdetJ).
    lra.
Qed.

(** 4C. Curvature Pinching Polyhedron ([P03e] + [P03e1]) & Canonical Cylinders *)
Definition curvature_pinch_polyhedron (K K_min K_max : R) : list HalfSpace :=
  [ mk_halfspace [1] K_max;
    mk_halfspace [-1] (- K_min);
    mk_halfspace [1] K;
    mk_halfspace [-1] (- K) ].

Theorem curvature_pinch_polyhedron_feasible_iff : forall K K_min K_max,
  (exists u, in_polyhedron (curvature_pinch_polyhedron K K_min K_max) [u]) <->
  K_min <= K /\ K <= K_max.
Proof.
  intros K K_min K_max; split.
  - intros [u Hp].
    unfold curvature_pinch_polyhedron, in_polyhedron in Hp.
    repeat (match goal with
      | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
    end); unfold in_halfspace in *; cbn [hs_normal hs_rhs rdot] in *.
    lra.
  - intros [Hlo Hhi].
    exists K; unfold curvature_pinch_polyhedron, in_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor.
Qed.

Definition curvature_pinch_usb (K_fn : ConfField2 * R * R -> R) (K_min K_max : R) : UniversalSolverBase :=
  mk_std_usb
    (ConfField2 * R * R)
    (fun '(F, x, y) => cyl_finite (cf_gauss_K F x y) (cf_scalar F x y))
    (fun p => exp (K_fn p - K_min))
    (fun _ => pos_guard (exp (K_max - K_min)))
    (pos_guard_nondeg (ConfField2 * R * R)
       (fun p => exp (K_fn p - K_min))
       (fun _ => exp (K_max - K_min))).

Theorem usb_witness_closes_canonical_cylinder_curvatures :
  let K_of := fun '(F, x, y) => cf_gauss_K F x y in
  let adm := fun '(F, x, y) =>
    (F = polar_cyl_cf) \/
    (F = hyperbolic_uhp_cf /\ 0 < y) \/
    (F = sphere_mercator_cf) in
  DomainAffineWitness (curvature_pinch_usb K_of (-1) 1) adm /\
  (forall F x y, adm (F, x, y) ->
     -1 <= cf_gauss_K F x y /\ cf_gauss_K F x y <= 1 /\
     in_polyhedron (curvature_pinch_polyhedron (cf_gauss_K F x y) (-1) 1) [cf_gauss_K F x y] /\
     (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 1%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter c [cf_gauss_K F x y] pt0 k) <=
          pow (1 - c) k * hs_defect hs pt0)
          (curvature_pinch_polyhedron (cf_gauss_K F x y) (-1) 1))).
Proof.
  intros K_of adm.
  assert (Hbounds : forall F x y, adm (F, x, y) -> -1 <= cf_gauss_K F x y /\ cf_gauss_K F x y <= 1).
  { intros F x y [-> | [[-> Hy] | ->]].
    - destruct (polar_cyl_curvature_zero x y i0 i0 i0 i0) as [_ [HK _]]; rewrite HK; lra.
    - destruct (hyperbolic_uhp_curvature_neg1 x y Hy) as [_ [HK _]]; rewrite HK; lra.
    - destruct (sphere_mercator_curvature_pos1 x y) as [_ [HK _]]; rewrite HK; lra. }
  assert (W : DomainAffineWitness (curvature_pinch_usb K_of (-1) 1) adm).
  { apply daw_of_le; intros [[F x] y] Hadm.
    destruct (Hbounds F x y Hadm) as [Hlo Hhi].
    cbn [usb_P usb_Q_den curvature_pinch_usb mk_std_usb K_of].
    rewrite pos_guard_eq by apply exp_pos.
    repeat split; [left; apply exp_pos | apply exp_pos |].
    destruct (Rle_lt_dec (cf_gauss_K F x y) 1); [| lra].
    destruct r as [Hlt | Heq].
    - left; apply exp_increasing; lra.
    - rewrite Heq; right; reflexivity. }
  split; [exact W |].
  intros F x y Hadm.
  destruct (Hbounds F x y Hadm) as [Hlo Hhi].
  assert (Hpin : in_polyhedron (curvature_pinch_polyhedron (cf_gauss_K F x y) (-1) 1) [cf_gauss_K F x y]).
  { unfold curvature_pinch_polyhedron, in_polyhedron.
    repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor. }
  split; [exact Hlo | split; [exact Hhi | split; [exact Hpin |]]].
  intros pt0 c Hc0 Hc1 Hlen.
  exact (proj1 (proj1 (polyhedron_relax_and_fejer_universal
                         (curvature_pinch_polyhedron (cf_gauss_K F x y) (-1) 1)
                         [cf_gauss_K F x y] Hpin) pt0 c Hc0 Hc1 Hlen)).
Qed.

(** ========================================================================= *)
(** 5. MASTER ZERO-HYPOTHESIS TENSOR GEOMETRY WITNESS BUNDLE                  *)
(** ========================================================================= *)

Theorem usb_tensor_geometry_master_witness :
  (* (a) Polar / Complex-Line cylinder flat metric & N07 discrete symmetries *)
  (forall rho theta i j k l,
     m2_pullback (cyl_decode_jac rho theta) euclid_metric2 = cf_metric polar_cyl_cf rho theta /\
     cf_gauss_K polar_cyl_cf rho theta = 0 /\
     cf_riemann_cov polar_cyl_cf rho theta i j k l = 0) /\
  (* (b) Compact P00R.cs_to_S2 sphere K = +1 & equatorial mirror isometry *)
  (forall rho theta,
     cs_to_S2_induced_metric rho theta = cf_metric sphere_mercator_cf rho theta /\
     m2_pullback polar_rad_mirror_jac (cs_to_S2_induced_metric (- rho) theta) =
       cs_to_S2_induced_metric rho theta /\
     cf_gauss_K sphere_mercator_cf rho theta = 1) /\
  (* (c) Hyperbolic H^2 (K = -1) & P00N S^1 x S^2 3D product Einstein trace *)
  ((forall lam b x y, 0 < lam -> 0 < y ->
      m2_pullback (uhp_scale_jac lam) (cf_metric hyperbolic_uhp_cf (lam * x + b) (lam * y)) =
        cf_metric hyperbolic_uhp_cf x y /\
      cf_gauss_K hyperbolic_uhp_cf x y = -1) /\
   (forall rho,
      trace3 (s1_s2_metric rho) (einstein3 (s1_s2_metric rho) (s1_s2_ricci rho)) = -1)) /\
  (* (d) SO+(1,1) Lorentz boost Minkowski invariance & GL(2, R) / 4D Einstein laws *)
  ((forall x, m2_pullback (hyp_boost_mat x) minkowski_metric = minkowski_metric) /\
   (forall g Ric T_stress Lambda kappa,
      (forall i, g i <> 0) ->
      (forall i j, einstein4 g Ric i j + Lambda * diag4 g i j = kappa * T_stress i j) ->
      - trace4 g Ric + 4 * Lambda = kappa * trace4 g T_stress)) /\
  (* (e) Metric-tensor half-space projection, Riemannian Fejer monotonicity & GL(2,R) covariance *)
  ((forall g a b x x_star,
      m2_pos_def g -> (fst a <> 0 \/ snd a <> 0) -> m2_in_hs a b x_star ->
      m2_in_hs a b (m2_proj_halfspace g a b x) /\
      let p := m2_proj_halfspace g a b x in
      m2_eval g (fst p - fst x_star, snd p - snd x_star) (fst p - fst x_star, snd p - snd x_star) <=
        m2_eval g (fst x - fst x_star, snd x - snd x_star) (fst x - fst x_star, snd x - snd x_star) -
        (m2_hs_defect a b x * m2_hs_defect a b x) / m2_eval (m2_inv g) a a) /\
   (forall J g a b x,
      m2_pos_def g -> rmat2_det J <> 0 -> (fst a <> 0 \/ snd a <> 0) ->
      rmat2_vec J (m2_proj_halfspace (m2_pullback J g) (rmat2_vec (rmat2_trans J) a) b x) =
        m2_proj_halfspace g a b (rmat2_vec J x))) /\
  (* (f) P85 heterodyne Hessian rank-1 collapse & add-branch trace bound *)
  (forall psi ln_A ln_B da db,
     m2_det (het_hessian_metric ln_A ln_B (H_add psi)) = 0 /\
     flat2 (het_hessian_metric ln_A ln_B (H_add psi)) (ln_B, ln_A) = (0, 0) /\
     0 <= m2_eval (het_hessian_metric ln_A ln_B (H_add psi)) (da, db) (da, db) /\
     m2_tr (het_hessian_metric ln_A ln_B (H_add psi)) <= (1 / 4) * (ln_A * ln_A + ln_B * ln_B)) /\
  (* (g) Unconditional DomainAffineWitness closures across Cauchy-Schwarz, trace-free split, & curvature pinch *)
  (DomainAffineWitness tensor_cs_usb
     (fun '(g, u, v) => m2_pos_def g /\ (fst u <> 0 \/ snd u <> 0) /\ (fst v <> 0 \/ snd v <> 0)) /\
   DomainAffineWitness tensor_tracefree_usb
     (fun '(g, T) => m2_pos_def g /\ T <> mk_rmat2 0 0 0 0) /\
   DomainAffineWitness (curvature_pinch_usb (fun '(F, x, y) => cf_gauss_K F x y) (-1) 1)
     (fun '(F, x, y) => (F = polar_cyl_cf) \/ (F = hyperbolic_uhp_cf /\ 0 < y) \/ (F = sphere_mercator_cf))).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros rho theta i j k l; repeat split.
    + exact (cyl_decode_pullback_euclid rho theta).
    + exact (proj1 (proj2 (polar_cyl_curvature_zero rho theta i j k l))).
    + exact (proj2 (proj2 (proj2 (polar_cyl_curvature_zero rho theta i j k l)))).
  - intros rho theta; repeat split.
    + exact (cs_to_S2_induced_metric_eq rho theta).
    + exact (cs_to_S2_equatorial_mirror_isometry rho theta).
    + exact (proj1 (proj2 (cs_to_S2_constant_curvature_pos1 rho theta))).
  - intros lam b x y Hlam Hy; repeat split.
    + exact (proj1 (uhp_cylinder_scaling_isometry lam b x y Hlam Hy)).
    + exact (proj1 (proj2 (uhp_cylinder_scaling_isometry lam b x y Hlam Hy))).
  - intros rho; exact (proj1 (proj2 (proj2 (s1_s2_product_geometry rho)))).
  - exact minkowski_boost_invariant.
  - exact einstein_4d_cosmological_trace.
  - intros g a b x x_star Hpd Ha Hstar; split.
    + exact (m2_proj_halfspace_feasible g a b x Hpd Ha).
    + exact (m2_proj_halfspace_fejer_monotone g a b x x_star Hpd Ha Hstar).
  - intros J g a b x Hpd HdetJ Ha; exact (m2_proj_halfspace_pos_def_covariant J g a b x Hpd HdetJ Ha).
  - intros psi ln_A ln_B da db; repeat split.
    + exact (proj1 (proj2 (het_hessian_matches_p85 ln_A ln_B (H_add psi) da db))).
    + exact (proj2 (proj2 (proj2 (proj2 (het_hessian_matches_p85 ln_A ln_B (H_add psi) da db))))).
    + exact (proj1 (het_hessian_add_branch_bounds psi ln_A ln_B da db)).
    + exact (proj2 (het_hessian_add_branch_bounds psi ln_A ln_B da db)).
  - exact (proj1 usb_witness_closes_tensor_cauchy_schwarz).
  - exact (proj1 usb_witness_closes_tensor_tracefree_split).
  - exact (proj1 usb_witness_closes_canonical_cylinder_curvatures).
Qed.
