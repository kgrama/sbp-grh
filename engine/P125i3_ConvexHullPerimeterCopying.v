(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125i3_ConvexHullPerimeterCopying.v — Minimal K8 Bridges from
 *   ordinary-rh-v2.pdf (§6.2-6.3, eq. 34-36, Ex. 29):
 *     1. Three-site quadratic copying identities over [Z] (axiom-free,
 *        [Closed under the global context]).
 *     2. Euclidean 2D distance [dist_R2] via [P00X.euclid_metric2], triangle
 *        half-perimeter [W_tri], and zero-cost collinear copying via [N05a.cline_lerp].
 *     3. Support function [support_fn K dir], invariance under convex combinations
 *        (free copying inside [conv K]), and direct bridge to [P03e.HalfSpace] /
 *        [P03e.polyhedron_convex].
 *     4. Section 6.3 distant-endpoint upper bound [<= |x|^2 / (2R)] and
 *        Example 29 intermediate-site copying advantage ([5 < (9 + 10 - sqrt 73)/2]).
 *
 *  Directly reuses [N05a_ContinuousCore], [N33_TensorGeometryLine],
 *  [P00X_TensorGeometryCylinder], [P03e_HalfSpacePolyhedron], and [P120g].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05a_ContinuousCore
                        N33_TensorGeometryLine
                        P00X_TensorGeometryCylinder
                        P03e_HalfSpacePolyhedron
                        P120g_UniversalWitness_TensorGeometry.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. THREE-SITE QUADRATIC COPYING IDENTITIES (§6.2, P. 42 — AXIOM-FREE)     *)
(** ========================================================================= *)

Theorem sec62_three_site_sum_identity :
  forall i j k : Z,
    ((i + j - k) * (i + j - k) =
     (i * i - 2 * i * k) + (j * j + 2 * i * j) + (k * k - 2 * j * k))%Z.
Proof.
  intros i j k; ring.
Qed.

Theorem sec62_three_site_copy_iff :
  forall M h u v g : Z,
    ((M - 1 - h) + (M - 1 - u) + v + g = 2 * (M - 1))%Z ->
    ((- h * h - 2 * h * u) + 2 * h * v + g * g = (g - h) * (g - h))%Z /\
    (((- h * h - 2 * h * u) + 2 * h * v + g * g = 0)%Z <-> g = h /\ u = v).
Proof.
  intros M h u v g HE.
  assert (Hlin : (g - h = u - v)%Z) by lia.
  assert (Hsq : ((- h * h - 2 * h * u) + 2 * h * v + g * g = (g - h) * (g - h))%Z).
  { replace (u - v)%Z with (g - h)%Z in * by lia; nia. }
  split; [exact Hsq |].
  rewrite Hsq; split.
  - intro Hz; assert (Hgh : g = h) by nia; split; lia.
  - intros [-> ->]; ring.
Qed.

(** ========================================================================= *)
(** 2. EUCLIDEAN 2D DISTANCE & ZERO-COST COLLINEAR TRIANGLE HALF-PERIMETER    *)
(** ========================================================================= *)

Definition dist_R2 (p q : R * R) : R :=
  sqrt (m2_eval euclid_metric2 (fst p - fst q, snd p - snd q) (fst p - fst q, snd p - snd q)).

Lemma dist_R2_eq : forall p q : R * R,
  dist_R2 p q = sqrt ((fst p - fst q) * (fst p - fst q) + (snd p - snd q) * (snd p - snd q)).
Proof.
  intros [x1 y1] [x2 y2]; unfold dist_R2, m2_eval, euclid_metric2; cbn [g11 g12 g22 fst snd].
  f_equal; ring.
Qed.

Definition W_tri (a b c : R * R) : R :=
  (dist_R2 a b + dist_R2 b c + dist_R2 c a) / 2.

(** Section 6.3 (p. 42): inserting [c] on the segment [ab] via [N05a.cline_lerp]
    adds zero half-perimeter cost ([W_tri a b c - dist_R2 a b = 0]). *)
Theorem W_tri_collinear_on_segment_zero_cost :
  forall (a b : R * R) (t : R),
    0 <= t <= 1 ->
    let c : R * R := (cline_lerp t (fst a) (fst b), cline_lerp t (snd a) (snd b)) in
    dist_R2 a c = t * dist_R2 a b /\
    dist_R2 c b = (1 - t) * dist_R2 a b /\
    W_tri a b c - dist_R2 a b = 0.
Proof.
  intros [ax ay] [bx by_] t [Ht0 Ht1] c.
  assert (Hac : dist_R2 (ax, ay) c = t * dist_R2 (ax, ay) (bx, by_)).
  { unfold c, cline_lerp; rewrite !dist_R2_eq; cbn [fst snd].
    set (d2 := (ax - bx) * (ax - bx) + (ay - by_) * (ay - by_)).
    assert (Hd2_nn : 0 <= d2)
      by (unfold d2; pose proof (Rle_0_sqr (ax - bx)); pose proof (Rle_0_sqr (ay - by_)); unfold Rsqr in *; lra).
    replace ((ax - ((1 - t) * ax + t * bx)) * (ax - ((1 - t) * ax + t * bx)) +
             (ay - ((1 - t) * ay + t * by_)) * (ay - ((1 - t) * ay + t * by_)))
      with (t * t * d2) by (unfold d2; ring).
    rewrite (sqrt_mult (t * t) d2 ltac:(nra) Hd2_nn).
    rewrite sqrt_square by exact Ht0; reflexivity. }
  assert (Hcb : dist_R2 c (bx, by_) = (1 - t) * dist_R2 (ax, ay) (bx, by_)).
  { unfold c, cline_lerp; rewrite !dist_R2_eq; cbn [fst snd].
    set (d2 := (ax - bx) * (ax - bx) + (ay - by_) * (ay - by_)).
    assert (Hd2_nn : 0 <= d2)
      by (unfold d2; pose proof (Rle_0_sqr (ax - bx)); pose proof (Rle_0_sqr (ay - by_)); unfold Rsqr in *; lra).
    replace (((1 - t) * ax + t * bx - bx) * ((1 - t) * ax + t * bx - bx) +
             ((1 - t) * ay + t * by_ - by_) * ((1 - t) * ay + t * by_ - by_))
      with ((1 - t) * (1 - t) * d2) by (unfold d2; ring).
    rewrite (sqrt_mult ((1 - t) * (1 - t)) d2 ltac:(nra) Hd2_nn).
    rewrite sqrt_square by lra; reflexivity. }
  assert (Hsym : dist_R2 c (ax, ay) = dist_R2 (ax, ay) c).
  { rewrite !dist_R2_eq; f_equal; ring. }
  assert (Hsym2 : dist_R2 (bx, by_) c = dist_R2 c (bx, by_)).
  { rewrite !dist_R2_eq; f_equal; ring. }
  split; [exact Hac | split; [exact Hcb |]].
  unfold W_tri; rewrite Hsym, Hsym2, Hac, Hcb; field.
Qed.

(** ========================================================================= *)
(** 3. SUPPORT FUNCTION, CONVEX INVARIANCE & P03e HALF-SPACE BRIDGE           *)
(** ========================================================================= *)

Fixpoint support_fn (K : list (R * R)) (dir : R * R) : R :=
  match K with
  | [] => 0
  | [x] => fst x * fst dir + snd x * snd dir
  | x :: xr => Rmax (fst x * fst dir + snd x * snd dir) (support_fn xr dir)
  end.

Lemma support_fn_ge_in :
  forall (K : list (R * R)) (dir x : R * R),
    In x K -> fst x * fst dir + snd x * snd dir <= support_fn K dir.
Proof.
  induction K as [| y yr IH]; intros dir x Hin; [contradiction |].
  destruct yr as [| z zr].
  - destruct Hin as [-> | []]; cbn [support_fn]; lra.
  - cbn [support_fn] in *.
    destruct Hin as [-> | Htail].
    + apply Rmax_l.
    + eapply Rle_trans; [exact (IH dir x Htail) | apply Rmax_r].
Qed.

(** Adding any convex combination of existing points leaves [support_fn] unchanged. *)
Theorem support_fn_convex_invariant :
  forall (K : list (R * R)) (dir a b : R * R) (t : R),
    K <> [] ->
    In a K -> In b K ->
    0 <= t <= 1 ->
    let c : R * R := (cline_lerp t (fst a) (fst b), cline_lerp t (snd a) (snd b)) in
    support_fn (c :: K) dir = support_fn K dir.
Proof.
  intros K dir a b t Hne Ha Hb [Ht0 Ht1] c.
  destruct K as [| y yr]; [contradiction |].
  change (support_fn (c :: y :: yr) dir)
    with (Rmax (fst c * fst dir + snd c * snd dir) (support_fn (y :: yr) dir)).
  pose proof (support_fn_ge_in (y :: yr) dir a Ha) as Hla.
  pose proof (support_fn_ge_in (y :: yr) dir b Hb) as Hlb.
  apply Rmax_right.
  unfold c, cline_lerp; cbn [fst snd].
  nra.
Qed.

(** Direct reuse of [P03e.HalfSpace] and [P03e.polyhedron_convex]:
    [support_fn K dir] defines a valid supporting half-space containing all of
    [K] and every convex combination of points in [K]. *)
Theorem support_fn_defines_supporting_halfspace :
  forall (K : list (R * R)) (dir a b : R * R) (t : R),
    K <> [] ->
    In a K -> In b K ->
    0 <= t <= 1 ->
    let H := mk_halfspace [fst dir; snd dir] (support_fn K dir) in
    (forall x : R * R, In x K -> in_halfspace H [fst x; snd x]) /\
    in_polyhedron [H] (rvec_add (rvec_scale (1 - t) [fst a; snd a])
                                (rvec_scale t [fst b; snd b])).
Proof.
  intros K dir a b t _ Ha Hb Ht H.
  assert (Hall : forall x : R * R, In x K -> in_halfspace H [fst x; snd x]).
  { intros x Hx; unfold in_halfspace, H; cbn [hs_normal hs_rhs rdot].
    pose proof (support_fn_ge_in K dir x Hx); lra. }
  split; [exact Hall |].
  apply (polyhedron_convex [H] [fst a; snd a] [fst b; snd b] t eq_refl Ht);
    constructor; [exact (Hall a Ha) | constructor | exact (Hall b Hb) | constructor].
Qed.

(** ========================================================================= *)
(** 4. §6.3 DISTANT-ENDPOINT UPPER BOUND & EXAMPLE 29                         *)
(** ========================================================================= *)

(** Section 6.3 (p. 43): for any [R_rad > 0] and [x in R^2],
    [(|x - (R, 0)| + |x + (R, 0)|) / 2 - R <= |x|^2 / (2R)]. *)
Theorem sec63_distant_endpoints_upper_bound :
  forall (R_rad : R) (x : R * R),
    0 < R_rad ->
    (dist_R2 x (R_rad, 0) + dist_R2 x (- R_rad, 0)) / 2 - R_rad <=
      (fst x * fst x + snd x * snd x) / (2 * R_rad).
Proof.
  intros R_rad [x1 x2] HR.
  rewrite !dist_R2_eq; cbn [fst snd].
  set (u := sqrt ((x1 - R_rad) * (x1 - R_rad) + (x2 - 0) * (x2 - 0))).
  set (v := sqrt ((x1 - - R_rad) * (x1 - - R_rad) + (x2 - 0) * (x2 - 0))).
  assert (Hu_nn : 0 <= u) by apply sqrt_pos.
  assert (Hv_nn : 0 <= v) by apply sqrt_pos.
  assert (Hu2 : u * u = (x1 - R_rad) * (x1 - R_rad) + x2 * x2).
  { unfold u; rewrite sqrt_sqrt; [ring |].
    pose proof (Rle_0_sqr (x1 - R_rad)); pose proof (Rle_0_sqr (x2 - 0)); unfold Rsqr in *; lra. }
  assert (Hv2 : v * v = (x1 + R_rad) * (x1 + R_rad) + x2 * x2).
  { unfold v; rewrite sqrt_sqrt; [ring |].
    pose proof (Rle_0_sqr (x1 - - R_rad)); pose proof (Rle_0_sqr (x2 - 0)); unfold Rsqr in *; lra. }
  assert (Hsum_sq : ((u + v) / 2) * ((u + v) / 2) <= R_rad * R_rad + x1 * x1 + x2 * x2).
  { assert (H2uv : (u + v) * (u + v) <= 2 * (u * u + v * v))
      by (replace (2 * (u * u + v * v)) with ((u + v) * (u + v) + (u - v) * (u - v)) by ring;
          pose proof (Rle_0_sqr (u - v)); unfold Rsqr in *; lra).
    rewrite Hu2, Hv2 in H2uv.
    replace (((u + v) / 2) * ((u + v) / 2)) with ((u + v) * (u + v) / 4) by field.
    lra. }
  set (rhs := R_rad + (x1 * x1 + x2 * x2) / (2 * R_rad)).
  assert (Hrhs_nn : 0 <= rhs)
    by (unfold rhs; assert (0 <= (x1 * x1 + x2 * x2) / (2 * R_rad))
          by (apply Rmult_le_pos;
              [pose proof (Rle_0_sqr x1); pose proof (Rle_0_sqr x2); unfold Rsqr in *; lra
              | apply Rlt_le, Rinv_0_lt_compat; lra]); lra).
  assert (Hrhs_sq : R_rad * R_rad + x1 * x1 + x2 * x2 <= rhs * rhs).
  { unfold rhs.
    pose proof (Rle_0_sqr ((x1 * x1 + x2 * x2) / (2 * R_rad))) as Hq_nn; unfold Rsqr in Hq_nn.
    replace ((R_rad + (x1 * x1 + x2 * x2) / (2 * R_rad)) *
             (R_rad + (x1 * x1 + x2 * x2) / (2 * R_rad)))
      with (R_rad * R_rad + x1 * x1 + x2 * x2 +
            ((x1 * x1 + x2 * x2) / (2 * R_rad)) * ((x1 * x1 + x2 * x2) / (2 * R_rad)))
      by (field; lra).
    lra. }
  assert (Huv_le : (u + v) / 2 <= rhs) by nra.
  unfold rhs in Huv_le; lra.
Qed.

(** Example 29 (p. 44): inserting intermediate site [A] lowers the copying
    upper bound strictly below the direct [O, D] bound ([5 < (9 + 10 - sqrt 73)/2]). *)
Theorem ex29_intermediate_site_beats_direct :
  (3 + 4 - 5) / 2 + (6 + 10 - 8) / 2 = 5 /\
  5 < (9 + 10 - sqrt 73) / 2.
Proof.
  split; [field |].
  pose proof (sqrt_sqrt 73 ltac:(lra)) as Hs73.
  assert (Hs73_pos : 0 < sqrt 73) by (apply sqrt_lt_R0; lra).
  assert (sqrt 73 < 9) by nra.
  lra.
Qed.
