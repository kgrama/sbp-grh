(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N35_TQOrbitLine.v — Pure 1D Height (T-Line) & Conductor (Q-Line) Orbits:
 *   Cylinder Intersection vs. S^2 Sphere Disjointness.
 *
 *  Pure N-series layer (imports only Stdlib + N05/N07; ZERO P* imports,
 *  zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute]).
 *
 *  Geometry:
 *    - Cylinder coordinates: `(rho, theta) in R x R` with mirror ring `rho = 0`
 *      and real-axis seam `sin theta = 0, cos theta = 1`.
 *    - `T_line`: height axis `t |-> (0, t)` on the mirror ring `rho = 0`.
 *    - `Q_line`: conductor/modulus axis `q |-> (ln q, 0)` for `q >= 1`
 *      (and nontrivial `Q_line_gt1` for `q >= 2`).
 *    - Stereographic sphere lift `cyl_to_S2 : (R * R) -> (R * R * R)` onto
 *      the unit 2-sphere `S^2` (`X^2 + Y^2 + Z^2 = 1`).
 *
 *  Main results:
 *    1. `t_line_intersects_q_line_cyl` & `t_line_intersects_q_line_cyl_unique`:
 *       on the cylinder, `T_line` and `Q_line` intersect uniquely at `(0, 0)`
 *       (`t = 0, q = 1`, mod `2 * PI` in angle).
 *    2. `cyl_to_S2_unit_sphere`: the stereographic lift lands identically on `S^2`.
 *    3. `t_line_S2_on_equator`: `T_line` lifts to the equator `Z = 0`.
 *    4. `q_line_S2_gt1_northern_hemisphere`: every nontrivial modulus `q >= 2`
 *       lifts strictly into the open northern hemisphere `0 < Z < 1`.
 *    5. `q_line_S2_Z_strictly_increasing` & `q_line_S2_latitude_rings_disjoint`:
 *       distinct moduli `1 <= q1 < q2` occupy strictly disjoint latitude rings
 *       on `S^2`, approaching the north pole `(0, 0, 1)` as `q -> +oo`.
 *    6. `t_line_and_nontrivial_q_orbits_disjoint_on_S2`: the entire `T_line`
 *       equator and every nontrivial `Q`-orbit (`q >= 2`, any angle `theta`)
 *       are strictly disjoint on `S^2`.
 *    7. `tq_cylinder_cross_vs_sphere_separation`: unified summary contrasting
 *       the cylinder crossing at `(0, 0)` with strict `S^2` separation for
 *       all `q >= 2`.
 *
 *  Note: this module formalizes coordinate geometry on the cylinder and `S^2`;
 *  it does not by itself eliminate `(T, q)` from the analytic zero-free region
 *  of `L(s, chi_q)`.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N07_ComplexLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. T-LINE, Q-LINE, AND CYLINDER INTERSECTION                              *)
(** ========================================================================= *)

Definition t_line_cyl (t : R) : R * R := (0, t).

Definition q_line_cyl (q : Z) : R * R := (ln (IZR q), 0).

Definition q_orbit_cyl (q : Z) (theta : R) : R * R := (ln (IZR q), theta).

Definition on_t_line_cyl (p : R * R) : Prop :=
  fst p = 0.

Definition on_q_line_cyl (p : R * R) : Prop :=
  exists q : Z, (1 <= q)%Z /\ fst p = ln (IZR q) /\
    cos (snd p) = 1 /\ sin (snd p) = 0.

Lemma exp_2_mul : forall x : R, exp (2 * x) = exp x * exp x.
Proof.
  intros x. replace (2 * x) with (x + x) by ring.
  exact (exp_plus x x).
Qed.

Lemma ln_IZR_eq_0_iff : forall q : Z,
  (1 <= q)%Z -> (ln (IZR q) = 0 <-> q = 1%Z).
Proof.
  intros q Hq.
  assert (Hq_pos : 0 < IZR q) by (apply IZR_lt; lia).
  split.
  - intros Hln.
    assert (He : IZR q = 1).
    { rewrite <- (exp_ln (IZR q) Hq_pos), Hln, exp_0. reflexivity. }
    exact (eq_IZR q 1%Z He).
  - intros ->. exact ln_1.
Qed.

Lemma ln_IZR_pos_of_ge_2 : forall q : Z,
  (2 <= q)%Z -> 0 < ln (IZR q).
Proof.
  intros q Hq.
  rewrite <- ln_1.
  apply ln_increasing; [lra |].
  change 1 with (IZR 1). apply IZR_lt; lia.
Qed.

(** On the cylinder, `T_line` and `Q_line` intersect at `(0, 0)` (`t = 0, q = 1`). *)
Theorem t_line_intersects_q_line_cyl :
  on_t_line_cyl (0, 0) /\
  on_q_line_cyl (0, 0) /\
  t_line_cyl 0 = (0, 0) /\
  q_line_cyl 1%Z = (0, 0).
Proof.
  split; [reflexivity |].
  split.
  - exists 1%Z. repeat split; [lia | cbn [fst]; symmetry; exact ln_1 | exact cos_0 | exact sin_0].
  - unfold t_line_cyl, q_line_cyl. rewrite ln_1. split; reflexivity.
Qed.

(** The cylinder intersection is unique: `rho = 0`, `q = 1`, and `theta = 0` mod `2*PI`. *)
Theorem t_line_intersects_q_line_cyl_unique : forall p : R * R,
  on_t_line_cyl p ->
  on_q_line_cyl p ->
  fst p = 0 /\ cos (snd p) = 1 /\ sin (snd p) = 0.
Proof.
  intros p Ht [_ [_ [_ [Hc Hs]]]].
  repeat split; assumption.
Qed.

Theorem t_line_eq_q_line_cyl_implies_q1 : forall (t : R) (q : Z),
  (1 <= q)%Z ->
  t_line_cyl t = q_line_cyl q ->
  q = 1%Z /\ t = 0.
Proof.
  intros t q Hq Heq.
  unfold t_line_cyl, q_line_cyl in Heq.
  injection Heq as Hrho Ht.
  split; [| exact Ht].
  apply (proj1 (ln_IZR_eq_0_iff q Hq)). symmetry; exact Hrho.
Qed.

(** For nontrivial moduli `q >= 2`, `Q_line` is already off the mirror ring `rho = 0`. *)
Theorem t_line_q_line_gt1_disjoint_cyl : forall (t : R) (q : Z),
  (2 <= q)%Z ->
  t_line_cyl t <> q_line_cyl q.
Proof.
  intros t q Hq Heq.
  pose proof (t_line_eq_q_line_cyl_implies_q1 t q ltac:(lia) Heq) as [Hq1 _].
  lia.
Qed.

(** ========================================================================= *)
(** 2. STEREOGRAPHIC LIFT TO THE UNIT 2-SPHERE `S^2`                          *)
(** ========================================================================= *)

Definition cyl_to_S2 (p : R * R) : R * R * R :=
  let rho := fst p in
  let theta := snd p in
  let x := ccx_re 0 1 rho theta in
  let y := ccx_im 0 1 rho theta in
  let r2 := exp (2 * rho) in
  (2 * x / (r2 + 1), 2 * y / (r2 + 1), (r2 - 1) / (r2 + 1)).

Definition S2_Z (v : R * R * R) : R := snd v.

Lemma ccx_unit_eval : forall rho theta : R,
  ccx_re 0 1 rho theta = exp rho * cos theta /\
  ccx_im 0 1 rho theta = exp rho * sin theta.
Proof.
  intros rho theta. unfold ccx_re, ccx_im, cval_exp.
  replace ((rho - 0) / 1) with rho by field.
  split; reflexivity.
Qed.

Lemma cyl_to_S2_unit_sphere : forall p : R * R,
  let '(X, Y, Z) := cyl_to_S2 p in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros [rho theta]. unfold cyl_to_S2; cbn [fst snd].
  destruct (ccx_unit_eval rho theta) as [Hx Hy].
  rewrite Hx, Hy.
  set (r := exp rho).
  pose proof (exp_pos rho) as Hr.
  replace (exp (2 * rho)) with (r * r) by (unfold r; exact (eq_sym (exp_2_mul rho))).
  assert (Hsc : cos theta * cos theta + sin theta * sin theta = 1)
    by (rewrite Rplus_comm; exact (sin2_cos2 theta)).
  assert (Hden : r * r + 1 <> 0) by nra.
  replace (2 * (r * cos theta) / (r * r + 1) * (2 * (r * cos theta) / (r * r + 1)) +
           2 * (r * sin theta) / (r * r + 1) * (2 * (r * sin theta) / (r * r + 1)) +
           (r * r - 1) / (r * r + 1) * ((r * r - 1) / (r * r + 1)))
    with ((4 * r * r * (cos theta * cos theta + sin theta * sin theta) +
           (r * r - 1) * (r * r - 1)) / ((r * r + 1) * (r * r + 1)))
    by (field; exact Hden).
  rewrite Hsc. field; exact Hden.
Qed.

(** Explicit sphere coordinates of `T_line`, `Q_line`, and `Q`-orbit latitude rings. *)
Definition t_line_S2 (t : R) : R * R * R := cyl_to_S2 (t_line_cyl t).
Definition q_line_S2 (q : Z) : R * R * R := cyl_to_S2 (q_line_cyl q).
Definition q_orbit_S2 (q : Z) (theta : R) : R * R * R := cyl_to_S2 (q_orbit_cyl q theta).

Theorem t_line_S2_on_equator : forall t : R,
  t_line_S2 t = (cos t, sin t, 0) /\
  S2_Z (t_line_S2 t) = 0.
Proof.
  intros t. unfold t_line_S2, t_line_cyl, cyl_to_S2, S2_Z; cbn [fst snd].
  destruct (ccx_unit_eval 0 t) as [Hx Hy].
  rewrite Hx, Hy, exp_0, Rmult_0_r, exp_0.
  split; [f_equal; [f_equal |] |]; field.
Qed.

Theorem q_orbit_S2_explicit : forall (q : Z) (theta : R),
  (1 <= q)%Z ->
  let rq := IZR q in
  q_orbit_S2 q theta =
    (2 * rq * cos theta / (rq * rq + 1),
     2 * rq * sin theta / (rq * rq + 1),
     (rq * rq - 1) / (rq * rq + 1)).
Proof.
  intros q theta Hq rq.
  assert (Hrq : 0 < rq) by (unfold rq; apply IZR_lt; lia).
  unfold q_orbit_S2, q_orbit_cyl, cyl_to_S2; cbn [fst snd].
  fold rq.
  destruct (ccx_unit_eval (ln rq) theta) as [Hx Hy].
  rewrite Hx, Hy, exp_2_mul, (exp_ln rq Hrq).
  f_equal; f_equal; field; nra.
Qed.

Corollary q_line_S2_explicit : forall q : Z,
  (1 <= q)%Z ->
  let rq := IZR q in
  q_line_S2 q = (2 * rq / (rq * rq + 1), 0, (rq * rq - 1) / (rq * rq + 1)).
Proof.
  intros q Hq rq.
  change (q_line_S2 q) with (q_orbit_S2 q 0).
  rewrite (q_orbit_S2_explicit q 0 Hq), cos_0, sin_0.
  rewrite Rmult_1_r, Rmult_0_r. unfold Rdiv. rewrite Rmult_0_l. reflexivity.
Qed.

(** Every nontrivial modulus `q >= 2` lifts strictly into the open northern hemisphere `0 < Z < 1`. *)
Theorem q_orbit_S2_gt1_northern_hemisphere : forall (q : Z) (theta : R),
  (2 <= q)%Z ->
  0 < S2_Z (q_orbit_S2 q theta) /\ S2_Z (q_orbit_S2 q theta) < 1.
Proof.
  intros q theta Hq.
  rewrite (q_orbit_S2_explicit q theta ltac:(lia)).
  unfold S2_Z; cbn [snd].
  set (rq := IZR q).
  assert (Hrq : 2 <= rq) by (unfold rq; change 2 with (IZR 2); apply IZR_le; lia).
  assert (Hd : 0 < rq * rq + 1) by nra.
  split.
  - apply Rdiv_lt_0_compat; nra.
  - apply (Rmult_lt_reg_r (rq * rq + 1)); [exact Hd |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra.
    nra.
Qed.

Corollary q_line_S2_gt1_northern_hemisphere : forall q : Z,
  (2 <= q)%Z ->
  0 < S2_Z (q_line_S2 q) /\ S2_Z (q_line_S2 q) < 1.
Proof.
  intros q Hq.
  exact (q_orbit_S2_gt1_northern_hemisphere q 0 Hq).
Qed.

(** Distinct moduli `1 <= q1 < q2` occupy strictly higher latitude rings on `S^2`. *)
Theorem q_orbit_S2_Z_strictly_increasing : forall (q1 q2 : Z) (th1 th2 : R),
  (1 <= q1)%Z -> (q1 < q2)%Z ->
  S2_Z (q_orbit_S2 q1 th1) < S2_Z (q_orbit_S2 q2 th2).
Proof.
  intros q1 q2 th1 th2 Hq1 Hlt.
  rewrite (q_orbit_S2_explicit q1 th1 Hq1).
  rewrite (q_orbit_S2_explicit q2 th2 ltac:(lia)).
  unfold S2_Z; cbn [snd].
  set (r1 := IZR q1). set (r2 := IZR q2).
  assert (Hr1 : 1 <= r1) by (unfold r1; change 1 with (IZR 1); apply IZR_le; lia).
  assert (Hr12 : r1 < r2) by (unfold r1, r2; apply IZR_lt; lia).
  assert (Hd1 : 0 < r1 * r1 + 1) by nra.
  assert (Hd2 : 0 < r2 * r2 + 1) by nra.
  apply (Rmult_lt_reg_r ((r1 * r1 + 1) * (r2 * r2 + 1))); [nra |].
  replace ((r1 * r1 - 1) / (r1 * r1 + 1) * ((r1 * r1 + 1) * (r2 * r2 + 1)))
    with ((r1 * r1 - 1) * (r2 * r2 + 1)) by (field; lra).
  replace ((r2 * r2 - 1) / (r2 * r2 + 1) * ((r1 * r1 + 1) * (r2 * r2 + 1)))
    with ((r2 * r2 - 1) * (r1 * r1 + 1)) by (field; lra).
  nra.
Qed.

Corollary q_line_S2_latitude_rings_disjoint : forall (q1 q2 : Z) (th1 th2 : R),
  (1 <= q1)%Z -> (1 <= q2)%Z -> q1 <> q2 ->
  q_orbit_S2 q1 th1 <> q_orbit_S2 q2 th2.
Proof.
  intros q1 q2 th1 th2 H1 H2 Hne Heq.
  destruct (Z.lt_trichotomy q1 q2) as [Hlt | [Heq12 | Hgt]].
  - pose proof (q_orbit_S2_Z_strictly_increasing q1 q2 th1 th2 H1 Hlt) as Hz.
    rewrite Heq in Hz; lra.
  - contradiction.
  - pose proof (q_orbit_S2_Z_strictly_increasing q2 q1 th2 th1 H2 Hgt) as Hz.
    rewrite Heq in Hz; lra.
Qed.

(** ========================================================================= *)
(** 3. STRICT DISJOINTNESS OF T-LINE & NONTRIVIAL Q-ORBITS ON S^2             *)
(** ========================================================================= *)

Theorem t_line_and_nontrivial_q_orbits_disjoint_on_S2 :
  forall (t theta : R) (q : Z),
    (2 <= q)%Z ->
    t_line_S2 t <> q_orbit_S2 q theta.
Proof.
  intros t theta q Hq Heq.
  pose proof (proj2 (t_line_S2_on_equator t)) as Hz0.
  pose proof (proj1 (q_orbit_S2_gt1_northern_hemisphere q theta Hq)) as Hz_pos.
  rewrite Heq in Hz0; lra.
Qed.

(** Unified contrast theorem:
    - On the cylinder, `T_line` and `Q_line` intersect uniquely at `(0, 0)` (`t = 0, q = 1`).
    - On `S^2`, `T_line` lies on the equator `Z = 0`, every nontrivial `Q`-orbit (`q >= 2`)
      lies strictly in `0 < Z < 1`, distinct moduli occupy disjoint latitude rings, and
      no point of `T_line` can intersect any nontrivial `Q`-orbit. *)
Theorem tq_cylinder_cross_vs_sphere_separation :
  (* Cylinder crossing at (0, 0) *)
  (on_t_line_cyl (0, 0) /\ on_q_line_cyl (0, 0)) /\
  (* Unit sphere membership *)
  (forall p : R * R, let '(X, Y, Z) := cyl_to_S2 p in X * X + Y * Y + Z * Z = 1) /\
  (* Equator vs. open northern hemisphere disjointness *)
  (forall t : R, S2_Z (t_line_S2 t) = 0) /\
  (forall (q : Z) (theta : R), (2 <= q)%Z ->
     0 < S2_Z (q_orbit_S2 q theta) /\ S2_Z (q_orbit_S2 q theta) < 1) /\
  (forall (t theta : R) (q : Z), (2 <= q)%Z -> t_line_S2 t <> q_orbit_S2 q theta) /\
  (* Distinct Q latitude rings are strictly disjoint *)
  (forall (q1 q2 : Z) (th1 th2 : R),
     (1 <= q1)%Z -> (1 <= q2)%Z -> q1 <> q2 ->
     q_orbit_S2 q1 th1 <> q_orbit_S2 q2 th2).
Proof.
  split; [split; [exact (proj1 t_line_intersects_q_line_cyl) |
                    exact (proj1 (proj2 t_line_intersects_q_line_cyl))] |].
  split; [exact cyl_to_S2_unit_sphere |].
  split; [intros t; exact (proj2 (t_line_S2_on_equator t)) |].
  split; [exact q_orbit_S2_gt1_northern_hemisphere |].
  split; [exact t_line_and_nontrivial_q_orbits_disjoint_on_S2 |].
  exact q_line_S2_latitude_rings_disjoint.
Qed.
