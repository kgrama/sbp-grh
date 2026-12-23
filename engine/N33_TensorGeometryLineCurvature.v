(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N33_TensorGeometryLineCurvature.v — Levi-Civita Connection, Geodesic
 *   Energy Conservation, 2D Conformal Curvature & 3D/4D Einstein Trace Laws.
 *
 *  Part 3 of [N33_TensorGeometryLine]:
 *    1. Levi-Civita connection (Christoffel symbols of 1st & 2nd kind), torsion
 *       symmetry, exact metric compatibility [nabla g = 0], geodesic energy
 *       conservation, 2D conformal Riemann/Ricci/scalar/Einstein curvature (all
 *       Riemann symmetries, first Bianchi identity, Ric = K*g, R = 2*K, G = 0),
 *       canonical constant-curvature models (K = 0, K = -1, K = +1), and 2D
 *       conformal Ricci flow signs.
 *    2. Higher-dimensional (3D & 4D) diagonal metric Einstein trace laws
 *       ([tr G = -(1/2) R] in 3D, [tr G = -R] in 4D, and 4D cosmological trace).
 *
 *  Strictly 1D N-series layer (zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import N33_TensorGeometryLineCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. LEVI-CIVITA CONNECTION, GEODESIC ENERGY & 2D CONFORMAL CURVATURE       *)
(** ========================================================================= *)

Inductive Idx2 : Type := i0 | i1.
Inductive Idx3 : Type := j0 | j1 | j2.
Inductive Idx4 : Type := k0 | k1 | k2 | k3.

Definition sum_idx2 (f : Idx2 -> R) : R := f i0 + f i1.
Definition sum_idx3 (f : Idx3 -> R) : R := f j0 + f j1 + f j2.
Definition sum_idx4 (f : Idx4 -> R) : R := f k0 + f k1 + f k2 + f k3.

Definition m2_at (g : Metric2) (i j : Idx2) : R :=
  match i, j with
  | i0, i0 => g11 g
  | i0, i1 => g12 g
  | i1, i0 => g12 g
  | i1, i1 => g22 g
  end.

Lemma m2_at_sym : forall g i j, m2_at g i j = m2_at g j i.
Proof. intros g [] []; reflexivity. Qed.

Record MetricField1 : Type := mk_mf1 {
  mf_g   : R -> R -> Metric2;
  mf_dg1 : R -> R -> Metric2;
  mf_dg2 : R -> R -> Metric2
}.

Definition mf_dg (mf : MetricField1) (x y : R) (k i j : Idx2) : R :=
  match k with
  | i0 => m2_at (mf_dg1 mf x y) i j
  | i1 => m2_at (mf_dg2 mf x y) i j
  end.

Definition christoffel1 (mf : MetricField1) (x y : R) (k i j : Idx2) : R :=
  (mf_dg mf x y i j k + mf_dg mf x y j i k - mf_dg mf x y k i j) / 2.

Definition christoffel2 (mf : MetricField1) (x y : R) (m i j : Idx2) : R :=
  sum_idx2 (fun k => m2_at (m2_inv (mf_g mf x y)) m k * christoffel1 mf x y k i j).

Lemma christoffel1_sym : forall mf x y k i j,
  christoffel1 mf x y k i j = christoffel1 mf x y k j i.
Proof.
  intros mf x y k i j; unfold christoffel1, mf_dg, m2_at.
  destruct k, i, j; field.
Qed.

Lemma christoffel2_sym : forall mf x y m i j,
  christoffel2 mf x y m i j = christoffel2 mf x y m j i.
Proof.
  intros mf x y m i j; unfold christoffel2, sum_idx2.
  rewrite (christoffel1_sym mf x y i0 i j), (christoffel1_sym mf x y i1 i j); ring.
Qed.

Theorem levi_civita_metric_compatible_1 : forall mf x y k i j,
  mf_dg mf x y k i j - christoffel1 mf x y i k j - christoffel1 mf x y j k i = 0.
Proof.
  intros mf x y [] [] []; unfold christoffel1, mf_dg, m2_at; field.
Qed.

Theorem levi_civita_metric_compatible_2 : forall mf x y k i j,
  m2_det (mf_g mf x y) <> 0 ->
  mf_dg mf x y k i j =
    sum_idx2 (fun m => m2_at (mf_g mf x y) i m * christoffel2 mf x y m k j +
                       m2_at (mf_g mf x y) j m * christoffel2 mf x y m k i).
Proof.
  intros mf x y k i j Hdet.
  destruct (mf_g mf x y) as [a b c] eqn:Hg.
  destruct (mf_dg1 mf x y) as [a1 b1 c1] eqn:Hd1.
  destruct (mf_dg2 mf x y) as [a2 b2 c2] eqn:Hd2.
  unfold christoffel2, christoffel1, mf_dg, m2_inv, m2_det, m2_at, sum_idx2 in *.
  rewrite Hg, Hd1, Hd2 in *; simpl in *.
  destruct k, i, j; simpl; field; exact Hdet.
Qed.

Definition idx2_vec (v : R * R) (i : Idx2) : R :=
  match i with i0 => fst v | i1 => snd v end.

(** Exact geodesic energy conservation: along any curve satisfying the
    geodesic equation [a^m + Gamma^m_{ij} v^i v^j = 0], the kinetic-energy
    derivative [(1/2)(dg_k g_{ij}) v^k v^i v^j + g_{ij} a^i v^j] vanishes. *)
Theorem geodesic_energy_conservation : forall mf x y (v acc : R * R),
  m2_det (mf_g mf x y) <> 0 ->
  fst acc + sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i0 i j * idx2_vec v i * idx2_vec v j)) = 0 ->
  snd acc + sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i1 i j * idx2_vec v i * idx2_vec v j)) = 0 ->
  (1 / 2) * sum_idx2 (fun k => sum_idx2 (fun i => sum_idx2 (fun j =>
    mf_dg mf x y k i j * idx2_vec v k * idx2_vec v i * idx2_vec v j))) +
  m2_eval (mf_g mf x y) acc v = 0.
Proof.
  intros mf x y [v1 v2] [a1 a2] Hdet Ha1 Ha2.
  cbn [fst snd] in Ha1, Ha2.
  set (G0 := sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i0 i j * idx2_vec (v1, v2) i * idx2_vec (v1, v2) j))) in *.
  set (G1 := sum_idx2 (fun i => sum_idx2 (fun j =>
    christoffel2 mf x y i1 i j * idx2_vec (v1, v2) i * idx2_vec (v1, v2) j))) in *.
  replace a1 with (- G0) by lra.
  replace a2 with (- G1) by lra.
  subst G0 G1.
  destruct (mf_g mf x y) as [ga gb gc] eqn:Hg.
  destruct (mf_dg1 mf x y) as [da1 db1 dc1] eqn:Hd1.
  destruct (mf_dg2 mf x y) as [da2 db2 dc2] eqn:Hd2.
  unfold christoffel2, christoffel1, mf_dg, m2_inv, m2_det, m2_eval,
         m2_at, idx2_vec, sum_idx2 in *.
  rewrite Hg, Hd1, Hd2 in *; simpl in *.
  field; exact Hdet.
Qed.

(** 2D Conformal / Isothermal Metric Field: g = exp(2 * phi) * (dx^2 + dy^2). *)
Record ConfField2 : Type := mk_cf2 {
  cf_phi : R -> R -> R;
  cf_px  : R -> R -> R;
  cf_py  : R -> R -> R;
  cf_pxx : R -> R -> R;
  cf_pxy : R -> R -> R;
  cf_pyy : R -> R -> R
}.

Definition cf_metric (F : ConfField2) (x y : R) : Metric2 :=
  let e2 := exp (2 * cf_phi F x y) in
  mk_metric2 e2 0 e2.

Lemma cf_metric_pos_def : forall F x y, m2_pos_def (cf_metric F x y).
Proof.
  intros F x y; unfold m2_pos_def, m2_det, cf_metric; cbn [g11 g12 g22].
  pose proof (exp_pos (2 * cf_phi F x y)). nra.
Qed.

Definition cf_metric_field (F : ConfField2) : MetricField1 :=
  mk_mf1
    (cf_metric F)
    (fun x y =>
       let e2 := exp (2 * cf_phi F x y) in
       let dx := 2 * cf_px F x y * e2 in
       mk_metric2 dx 0 dx)
    (fun x y =>
       let e2 := exp (2 * cf_phi F x y) in
       let dy := 2 * cf_py F x y * e2 in
       mk_metric2 dy 0 dy).

Definition cf_gamma (F : ConfField2) (x y : R) (m i j : Idx2) : R :=
  match m, i, j with
  | i0, i0, i0 => cf_px F x y
  | i0, i0, i1 => cf_py F x y
  | i0, i1, i0 => cf_py F x y
  | i0, i1, i1 => - cf_px F x y
  | i1, i0, i0 => - cf_py F x y
  | i1, i0, i1 => cf_px F x y
  | i1, i1, i0 => cf_px F x y
  | i1, i1, i1 => cf_py F x y
  end.

Theorem cf_christoffel_eq : forall F x y m i j,
  christoffel2 (cf_metric_field F) x y m i j = cf_gamma F x y m i j.
Proof.
  intros F x y m i j.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold christoffel2, christoffel1, cf_metric_field, cf_metric, cf_gamma,
         mf_dg, m2_inv, m2_det, m2_at, sum_idx2; cbn [mf_g mf_dg1 mf_dg2 g11 g12 g22].
  destruct m, i, j; field; lra.
Qed.

Definition cf_lap (F : ConfField2) (x y : R) : R :=
  cf_pxx F x y + cf_pyy F x y.

Definition cf_gauss_K (F : ConfField2) (x y : R) : R :=
  - exp (- 2 * cf_phi F x y) * cf_lap F x y.

Definition cf_riemann_cov (F : ConfField2) (x y : R) (i j k l : Idx2) : R :=
  let r0101 := - exp (2 * cf_phi F x y) * cf_lap F x y in
  match i, j, k, l with
  | i0, i1, i0, i1 => r0101
  | i1, i0, i0, i1 => - r0101
  | i0, i1, i1, i0 => - r0101
  | i1, i0, i1, i0 => r0101
  | _, _, _, _ => 0
  end.

Lemma cf_riemann_0101_gauss_K : forall F x y,
  cf_riemann_cov F x y i0 i1 i0 i1 =
    exp (2 * cf_phi F x y) * exp (2 * cf_phi F x y) * cf_gauss_K F x y.
Proof.
  intros F x y; unfold cf_riemann_cov, cf_gauss_K.
  replace (- 2 * cf_phi F x y) with (- (2 * cf_phi F x y)) by ring.
  rewrite exp_Ropp.
  pose proof (exp_pos (2 * cf_phi F x y)).
  field; lra.
Qed.

Theorem cf_riemann_antisym_12 : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = - cf_riemann_cov F x y j i k l.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_antisym_34 : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = - cf_riemann_cov F x y i j l k.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_pair_sym : forall F x y i j k l,
  cf_riemann_cov F x y i j k l = cf_riemann_cov F x y k l i j.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Theorem cf_riemann_first_bianchi : forall F x y i j k l,
  cf_riemann_cov F x y i j k l +
  cf_riemann_cov F x y i k l j +
  cf_riemann_cov F x y i l j k = 0.
Proof.
  intros F x y [] [] [] []; unfold cf_riemann_cov; ring.
Qed.

Definition cf_ricci (F : ConfField2) (x y : R) (j k : Idx2) : R :=
  sum_idx2 (fun i => sum_idx2 (fun l =>
    m2_at (m2_inv (cf_metric F x y)) i l * cf_riemann_cov F x y i j l k)).

Definition cf_scalar (F : ConfField2) (x y : R) : R :=
  sum_idx2 (fun j => sum_idx2 (fun k =>
    m2_at (m2_inv (cf_metric F x y)) j k * cf_ricci F x y j k)).

Definition cf_einstein (F : ConfField2) (x y : R) (j k : Idx2) : R :=
  cf_ricci F x y j k - (1 / 2) * cf_scalar F x y * m2_at (cf_metric F x y) j k.

Theorem cf_ricci_sym : forall F x y j k,
  cf_ricci F x y j k = cf_ricci F x y k j.
Proof.
  intros F x y [] []; unfold cf_ricci, sum_idx2, m2_at, m2_inv, cf_metric, cf_riemann_cov;
    cbn [g11 g12 g22]; ring.
Qed.

Theorem cf_ricci_eq_K_metric : forall F x y j k,
  cf_ricci F x y j k = cf_gauss_K F x y * m2_at (cf_metric F x y) j k.
Proof.
  intros F x y j k.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold cf_ricci, cf_gauss_K, sum_idx2, m2_at, m2_inv, m2_det, cf_metric, cf_riemann_cov;
    cbn [g11 g12 g22].
  replace (- 2 * cf_phi F x y) with (- (2 * cf_phi F x y)) by ring.
  rewrite exp_Ropp.
  destruct j, k; field; lra.
Qed.

Theorem cf_scalar_eq_2K : forall F x y,
  cf_scalar F x y = 2 * cf_gauss_K F x y.
Proof.
  intros F x y.
  pose proof (exp_pos (2 * cf_phi F x y)) as He.
  unfold cf_scalar, sum_idx2.
  rewrite !cf_ricci_eq_K_metric.
  unfold m2_at, m2_inv, m2_det, cf_metric; cbn [g11 g12 g22].
  field; lra.
Qed.

Theorem cf_einstein_2d_vanishes : forall F x y j k,
  cf_einstein F x y j k = 0.
Proof.
  intros F x y j k.
  unfold cf_einstein.
  rewrite cf_ricci_eq_K_metric, cf_scalar_eq_2K.
  field.
Qed.

(** Canonical Constant-Curvature 2D Models: K = 0, K = -1, K = +1. *)

Definition flat_euclid_cf : ConfField2 :=
  mk_cf2 (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0).

Definition polar_cyl_cf : ConfField2 :=
  mk_cf2 (fun rho _ => rho) (fun _ _ => 1) (fun _ _ => 0)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0).

Definition hyperbolic_uhp_cf : ConfField2 :=
  mk_cf2 (fun _ y => - ln y)
         (fun _ _ => 0) (fun _ y => - / y)
         (fun _ _ => 0) (fun _ _ => 0) (fun _ y => / (y * y)).

Definition sphere_mercator_cf : ConfField2 :=
  mk_cf2 (fun rho _ => ln 2 + rho - ln (exp (2 * rho) + 1))
         (fun rho _ => 1 - 2 * exp (2 * rho) / (exp (2 * rho) + 1))
         (fun _ _ => 0)
         (fun rho _ => - 4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1)))
         (fun _ _ => 0)
         (fun _ _ => 0).

Theorem flat_euclid_curvature_zero : forall x y i j k l,
  cf_metric flat_euclid_cf x y = mk_metric2 1 0 1 /\
  cf_gauss_K flat_euclid_cf x y = 0 /\
  cf_scalar flat_euclid_cf x y = 0 /\
  cf_riemann_cov flat_euclid_cf x y i j k l = 0.
Proof.
  intros x y i j k l; repeat split.
  - unfold cf_metric, flat_euclid_cf; simpl; replace (2 * 0) with 0 by ring; rewrite exp_0; reflexivity.
  - unfold cf_gauss_K, cf_lap, flat_euclid_cf; simpl; ring.
  - rewrite cf_scalar_eq_2K; unfold cf_gauss_K, cf_lap, flat_euclid_cf; simpl; ring.
  - destruct i, j, k, l; unfold cf_riemann_cov, cf_lap, flat_euclid_cf; simpl; ring.
Qed.

Theorem polar_cyl_curvature_zero : forall rho theta i j k l,
  cf_metric polar_cyl_cf rho theta = mk_metric2 (exp (2 * rho)) 0 (exp (2 * rho)) /\
  cf_gauss_K polar_cyl_cf rho theta = 0 /\
  cf_scalar polar_cyl_cf rho theta = 0 /\
  cf_riemann_cov polar_cyl_cf rho theta i j k l = 0.
Proof.
  intros rho theta i j k l; repeat split.
  - unfold cf_gauss_K, cf_lap, polar_cyl_cf; simpl; ring.
  - rewrite cf_scalar_eq_2K; unfold cf_gauss_K, cf_lap, polar_cyl_cf; simpl; ring.
  - destruct i, j, k, l; unfold cf_riemann_cov, cf_lap, polar_cyl_cf; simpl; ring.
Qed.

Theorem hyperbolic_uhp_curvature_neg1 : forall x y,
  0 < y ->
  cf_metric hyperbolic_uhp_cf x y = mk_metric2 (/ (y * y)) 0 (/ (y * y)) /\
  cf_gauss_K hyperbolic_uhp_cf x y = -1 /\
  cf_scalar hyperbolic_uhp_cf x y = -2 /\
  (forall j k, cf_ricci hyperbolic_uhp_cf x y j k = - m2_at (cf_metric hyperbolic_uhp_cf x y) j k).
Proof.
  intros x y Hy.
  assert (Hexp : exp (2 * - ln y) = / (y * y)).
  { replace (2 * - ln y) with (- (ln y + ln y)) by ring.
    rewrite exp_Ropp, exp_plus, exp_ln by exact Hy. reflexivity. }
  assert (Hexp_neg : exp (- 2 * - ln y) = y * y).
  { replace (- 2 * - ln y) with (ln y + ln y) by ring.
    rewrite exp_plus, exp_ln by exact Hy. reflexivity. }
  split; [unfold cf_metric, hyperbolic_uhp_cf; simpl; rewrite Hexp; reflexivity |].
  assert (HK : cf_gauss_K hyperbolic_uhp_cf x y = -1).
  { unfold cf_gauss_K, cf_lap, hyperbolic_uhp_cf; simpl.
    rewrite Hexp_neg; field; lra. }
  split; [exact HK | split].
  - rewrite cf_scalar_eq_2K, HK; ring.
  - intros j k; rewrite cf_ricci_eq_K_metric, HK; ring.
Qed.

Theorem sphere_mercator_curvature_pos1 : forall rho theta,
  cf_metric sphere_mercator_cf rho theta =
    mk_metric2 (4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1))) 0
               (4 * exp (2 * rho) / ((exp (2 * rho) + 1) * (exp (2 * rho) + 1))) /\
  cf_gauss_K sphere_mercator_cf rho theta = 1 /\
  cf_scalar sphere_mercator_cf rho theta = 2 /\
  (forall j k, cf_ricci sphere_mercator_cf rho theta j k = m2_at (cf_metric sphere_mercator_cf rho theta) j k).
Proof.
  intros rho theta.
  pose proof (exp_pos rho) as Her.
  pose proof (exp_pos (2 * rho)) as He2r.
  set (e2 := exp (2 * rho)) in *.
  assert (Hden : 0 < e2 + 1) by lra.
  assert (Hphi_exp : exp (2 * (ln 2 + rho - ln (e2 + 1))) = 4 * e2 / ((e2 + 1) * (e2 + 1))).
  { replace (2 * (ln 2 + rho - ln (e2 + 1))) with ((ln 2 + ln 2) + 2 * rho + - (ln (e2 + 1) + ln (e2 + 1))) by ring.
    rewrite !exp_plus, exp_Ropp, exp_plus, !exp_ln by lra.
    fold e2; field; lra. }
  assert (Hphi_neg : exp (- 2 * (ln 2 + rho - ln (e2 + 1))) = ((e2 + 1) * (e2 + 1)) / (4 * e2)).
  { replace (- 2 * (ln 2 + rho - ln (e2 + 1))) with (- (2 * (ln 2 + rho - ln (e2 + 1)))) by ring.
    rewrite exp_Ropp, Hphi_exp. field; lra. }
  split; [unfold cf_metric, sphere_mercator_cf; simpl; fold e2; rewrite Hphi_exp; reflexivity |].
  assert (HK : cf_gauss_K sphere_mercator_cf rho theta = 1).
  { unfold cf_gauss_K, cf_lap, sphere_mercator_cf; simpl; fold e2; rewrite Hphi_neg; field; lra. }
  split; [exact HK | split].
  - rewrite cf_scalar_eq_2K, HK; ring.
  - intros j k; rewrite cf_ricci_eq_K_metric, HK; ring.
Qed.

(** 2D Conformal Ricci flow: d/dt phi = - K (so d/dt g_{ij} = -2 R_{ij} = -2 K g_{ij}). *)
Definition ricci_flow_phi_deriv (F : ConfField2) (x y : R) : R :=
  - cf_gauss_K F x y.

Theorem ricci_flow_2d_signs : forall F x y,
  (0 < cf_gauss_K F x y -> ricci_flow_phi_deriv F x y < 0) /\
  (cf_gauss_K F x y = 0 -> ricci_flow_phi_deriv F x y = 0) /\
  (cf_gauss_K F x y < 0 -> 0 < ricci_flow_phi_deriv F x y).
Proof.
  intros F x y; unfold ricci_flow_phi_deriv; repeat split; lra.
Qed.

(** ========================================================================= *)
(** 2. HIGHER-DIMENSIONAL (3D & 4D) EINSTEIN TENSOR TRACE & COSMOLOGICAL LAWS *)
(** ========================================================================= *)

Definition diag3 (g : Idx3 -> R) (i j : Idx3) : R :=
  match i, j with
  | j0, j0 => g j0 | j1, j1 => g j1 | j2, j2 => g j2 | _, _ => 0
  end.

Definition trace3 (g : Idx3 -> R) (T : Idx3 -> Idx3 -> R) : R :=
  sum_idx3 (fun i => (/ g i) * T i i).

Definition einstein3 (g : Idx3 -> R) (Ric : Idx3 -> Idx3 -> R) (i j : Idx3) : R :=
  Ric i j - (1 / 2) * trace3 g Ric * diag3 g i j.

Theorem einstein_3d_trace : forall (g : Idx3 -> R) (Ric : Idx3 -> Idx3 -> R),
  (forall i, g i <> 0) ->
  trace3 g (einstein3 g Ric) = - (1 / 2) * trace3 g Ric.
Proof.
  intros g Ric Hg.
  unfold einstein3, trace3, diag3, sum_idx3.
  pose proof (Hg j0); pose proof (Hg j1); pose proof (Hg j2).
  field; repeat split; assumption.
Qed.

Definition diag4 (g : Idx4 -> R) (i j : Idx4) : R :=
  match i, j with
  | k0, k0 => g k0 | k1, k1 => g k1 | k2, k2 => g k2 | k3, k3 => g k3 | _, _ => 0
  end.

Definition trace4 (g : Idx4 -> R) (T : Idx4 -> Idx4 -> R) : R :=
  sum_idx4 (fun i => (/ g i) * T i i).

Definition einstein4 (g : Idx4 -> R) (Ric : Idx4 -> Idx4 -> R) (i j : Idx4) : R :=
  Ric i j - (1 / 2) * trace4 g Ric * diag4 g i j.

Theorem einstein_4d_trace : forall (g : Idx4 -> R) (Ric : Idx4 -> Idx4 -> R),
  (forall i, g i <> 0) ->
  trace4 g (einstein4 g Ric) = - trace4 g Ric.
Proof.
  intros g Ric Hg.
  unfold einstein4, trace4, diag4, sum_idx4.
  pose proof (Hg k0); pose proof (Hg k1); pose proof (Hg k2); pose proof (Hg k3).
  field; repeat split; assumption.
Qed.

Theorem einstein_4d_cosmological_trace :
  forall (g : Idx4 -> R) (Ric T_stress : Idx4 -> Idx4 -> R) (Lambda kappa : R),
  (forall i, g i <> 0) ->
  (forall i j, einstein4 g Ric i j + Lambda * diag4 g i j = kappa * T_stress i j) ->
  - trace4 g Ric + 4 * Lambda = kappa * trace4 g T_stress.
Proof.
  intros g Ric T_stress Lambda kappa Hg Hfe.
  assert (Htr : trace4 g (fun i j => einstein4 g Ric i j + Lambda * diag4 g i j) =
                trace4 g (fun i j => kappa * T_stress i j)).
  { unfold trace4, sum_idx4; rewrite !(Hfe k0 k0), !(Hfe k1 k1), !(Hfe k2 k2), !(Hfe k3 k3); reflexivity. }
  assert (Hlhs : trace4 g (fun i j => einstein4 g Ric i j + Lambda * diag4 g i j) =
                 trace4 g (einstein4 g Ric) + 4 * Lambda).
  { unfold einstein4, trace4, diag4, sum_idx4.
    pose proof (Hg k0); pose proof (Hg k1); pose proof (Hg k2); pose proof (Hg k3).
    field; repeat split; assumption. }
  assert (Hrhs : trace4 g (fun i j => kappa * T_stress i j) = kappa * trace4 g T_stress).
  { unfold trace4, sum_idx4; ring. }
  rewrite Hlhs, Hrhs, (einstein_4d_trace g Ric Hg) in Htr.
  exact Htr.
Qed.
