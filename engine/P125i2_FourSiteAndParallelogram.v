(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125i2_FourSiteAndParallelogram.v — Minimal K3/K4/K6/K7 Bridges from
 *   ordinary-rh-v2.pdf (§5.2-5.3, §5.5.2, §5.6):
 *     1. 1D line pairing-sum gap vanishes (eq. 20-21 impossibility on R,
 *        paired with [P125e3.crossing_tensor_1d_ordering_obstruction]).
 *     2. Four-site excess-length pigeonhole & three strict triangle margins
 *        (§5.3, pp. 29-30).
 *     3. Wire pressure [f_press(t) := -P85d.corr_diff t] & [wire_pressure d a]
 *        (positivity, homogeneity, scaling) reusing [P85d_HeterodyneDifference].
 *     4. Weighted coordinate change, double-counting symmetry
 *        [e^{-x} + e^{-y} >= 1], exact [N33.Metric2] variance & parallelogram
 *        law, and Example 27 refuting the [L_inf] max-norm (§5.6, pp. 37-39).
 *
 *  Directly reuses [N33_TensorGeometryLine], [P00X_TensorGeometryCylinder],
 *  [P85d_HeterodyneDifference], [P125e3_SbpTensorFacade], and [P125i1].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N33_TensorGeometryLine
                        P00X_TensorGeometryCylinder
                        P85d_HeterodyneDifference
                        P125e3_SbpTensorFacade
                        P125i1_MidpointAndChordGeometry.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. FOUR-SITE PAIRING GAP & NONDEGENERATE TRIANGLE (§5.2-5.3)              *)
(** ========================================================================= *)

(** Section 5.2 (p. 28): for any four ordered points on a 1D line, the two
    largest pairing sums coincide, so eq. (20)-(21) with [G0 > 0] is impossible
    in 1D (complements [P125e3.crossing_tensor_1d_ordering_obstruction]). *)
Theorem sec52_1d_line_pairing_gap_zero :
  forall (a b c d : R),
    a <= b -> b <= c -> c <= d ->
    (c - a) + (d - b) = (d - a) + (c - b) /\
    Rabs (c - a) + Rabs (d - b) <=
      Rmax (Rabs (b - a) + Rabs (d - c)) (Rabs (d - a) + Rabs (c - b)).
Proof.
  intros a b c d Hab Hbc Hcd.
  split; [ring |].
  rewrite (Rabs_pos_eq (c - a)) by lra.
  rewrite (Rabs_pos_eq (d - b)) by lra.
  rewrite (Rabs_pos_eq (d - a)) by lra.
  rewrite (Rabs_pos_eq (c - b)) by lra.
  eapply Rle_trans; [| apply Rmax_r]; lra.
Qed.

(** Section 5.3 (pp. 29-30): given a 4-site gap [4*g] and a point [O] on [s0 s2]
    with [0 <= delta_21 - delta_01 <= 2*g], one of [s1, s3] has both excesses [>= g]. *)
Theorem sec53_four_site_excess_triangle :
  forall {Site : Type} (M : SitePseudometric Site) (s0 s1 s2 s3 O : Site) (g : R),
    0 < g ->
    sp_dist M s0 O + sp_dist M O s2 = sp_dist M s0 s2 ->
    sp_dist M s0 s2 + sp_dist M s1 s3 >=
      Rmax (sp_dist M s0 s1 + sp_dist M s2 s3) (sp_dist M s0 s3 + sp_dist M s2 s1) + 4 * g ->
    let delta i l := sp_dist M i O + sp_dist M O l - sp_dist M i l in
    0 <= delta s2 s1 - delta s0 s1 <= 2 * g ->
    delta s0 s1 + delta s2 s3 >= 4 * g /\
    delta s2 s1 + delta s0 s3 >= 4 * g /\
    exists Z : Site, (Z = s1 \/ Z = s3) /\ delta s0 Z >= g /\ delta s2 Z >= g.
Proof.
  intros Site M s0 s1 s2 s3 O g Hg Hline Hgap delta [Hdiff_lo Hdiff_hi].
  assert (Hmax1 : sp_dist M s0 s1 + sp_dist M s2 s3 <=
                  Rmax (sp_dist M s0 s1 + sp_dist M s2 s3) (sp_dist M s0 s3 + sp_dist M s2 s1))
    by apply Rmax_l.
  assert (Hmax2 : sp_dist M s0 s3 + sp_dist M s2 s1 <=
                  Rmax (sp_dist M s0 s1 + sp_dist M s2 s3) (sp_dist M s0 s3 + sp_dist M s2 s1))
    by apply Rmax_r.
  pose proof (sp_tri M s1 O s3) as Htri13.
  rewrite (sp_sym M s1 O) in Htri13.
  assert (Hs1 : delta s0 s1 + delta s2 s3 >= 4 * g) by (unfold delta; rewrite (sp_sym M s2 O); lra).
  assert (Hs2 : delta s2 s1 + delta s0 s3 >= 4 * g) by (unfold delta; rewrite (sp_sym M s2 O); lra).
  split; [exact Hs1 | split; [exact Hs2 |]].
  destruct (Rge_dec (delta s0 s1) g) as [H01 | H01].
  - exists s1; split; [left; reflexivity | split; lra].
  - exists s3; split; [right; reflexivity | split; lra].
Qed.

(** Section 5.3 (p. 30): the three strict triangle margins [>= g] follow from
    the two excess inequalities and the division convexity bound [(a+v)b <= vc+ae]. *)
Theorem sec53_three_triangle_margins :
  forall (a v b c e g : R),
    0 < v ->
    0 <= g ->
    v <= a ->
    a + v <= c + e ->
    a + b - c >= g ->
    v + b - e >= g ->
    (a + v) * b <= v * c + a * e ->
    a + b - c >= g /\ b + c - a >= g /\ a + c - b >= g.
Proof.
  intros a v b c e g Hv Hg Hva Hsum Habc Hvbe Hconv.
  split; [exact Habc | split; [lra |]].
  assert (Hmul : v * (a + c - b) >= v * g).
  { assert (H1 : v * (a + c - b) >= a * (v + b - e)) by nra.
    assert (H2 : a * (v + b - e) >= a * g) by nra.
    nra. }
  nra.
Qed.

(** ========================================================================= *)
(** 2. WIRE PRESSURE FUNCTION (REUSING P85d.corr_diff)                        *)
(** ========================================================================= *)

Definition f_press (t : R) : R := - corr_diff t.

Definition wire_pressure (d a : R) : R :=
  if Rlt_dec 0 d then d * f_press (a / d) else 0.

Theorem wire_pressure_pos_and_scaling :
  forall (d a s : R),
    0 < d -> 0 < a -> 0 < s ->
    0 < wire_pressure d a /\
    wire_pressure (s * d) (s * a) = s * wire_pressure d a.
Proof.
  intros d a s Hd Ha Hs.
  unfold wire_pressure, f_press, corr_diff.
  assert (Hsd : 0 < s * d) by nra.
  destruct (Rlt_dec 0 d) as [_ | Hno]; [| lra].
  destruct (Rlt_dec 0 (s * d)) as [_ | Hno]; [| lra].
  split.
  - assert (Hneg : - (a / d) < 0) by (assert (0 < a / d) by (apply Rdiv_lt_0_compat; lra); lra).
    assert (He_lt1 : exp (- (a / d)) < 1) by (rewrite <- exp_0; apply exp_increasing; exact Hneg).
    assert (He_pos : 0 < exp (- (a / d))) by apply exp_pos.
    assert (Hln_neg : ln (1 - exp (- (a / d))) < 0)
      by (rewrite <- ln_1; apply ln_increasing; lra).
    nra.
  - replace (s * a / (s * d)) with (a / d) by (field; lra).
    ring.
Qed.

(** ========================================================================= *)
(** 3. §5.6 COORDINATE CHANGE, DOUBLE-COUNT SYMMETRY & PARALLELOGRAM LAW      *)
(** ========================================================================= *)

(** Section 5.6 (p. 37): weighted linear-form & score-conservation identities. *)
Theorem sec56_coord_change_identities :
  forall (p q x y a b : R),
    let m  := p + q in
    let gx := p * x + q * y in
    let hx := x - y in
    let r  := a + q * b in
    let s  := a - p * b in
    a * gx + p * q * b * hx = p * r * x + q * s * y /\
    m * (a * a + p * q * b * b) = p * r * r + q * s * s.
Proof.
  intros p q x y a b m gx hx r s; unfold m, gx, hx, r, s; split; ring.
Qed.

(** Section 5.6 (p. 38): exact double-counting symmetry
    [y <= f(x) <-> e^{-x} + e^{-y} >= 1 <-> x <= f(y)] for [f(t) = -ln(1 - e^{-t})]. *)
Theorem sec56_double_count_symmetry :
  forall (x y : R),
    0 < x -> 0 < y ->
    (y <= f_press x <-> 1 <= exp (- x) + exp (- y)) /\
    (1 <= exp (- x) + exp (- y) <-> x <= f_press y).
Proof.
  intros x y Hx Hy.
  assert (Hhalf : forall u v : R,
    0 < u -> 0 < v -> (v <= f_press u <-> 1 <= exp (- u) + exp (- v))).
  { intros u v Hu Hv.
    unfold f_press, corr_diff.
    assert (Hu1 : exp (- u) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
    assert (Hu0 : 0 < exp (- u)) by apply exp_pos.
    split; intro H.
    - assert (Hle : ln (1 - exp (- u)) <= - v) by lra.
      assert (Hexp : exp (ln (1 - exp (- u))) <= exp (- v)).
      { destruct (Rle_lt_or_eq_dec _ _ Hle) as [Hlt | ->];
          [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
      rewrite exp_ln in Hexp by lra; lra.
    - assert (Hle : 1 - exp (- u) <= exp (- v)) by lra.
      assert (Hln : ln (1 - exp (- u)) <= ln (exp (- v))).
      { destruct (Rle_lt_or_eq_dec _ _ Hle) as [Hlt | ->];
          [left; apply ln_increasing; lra | right; reflexivity]. }
      rewrite ln_exp in Hln; lra. }
  split.
  - exact (Hhalf x y Hx Hy).
  - rewrite Rplus_comm; apply iff_sym; exact (Hhalf y x Hy Hx).
Qed.

(** Section 5.6 (pp. 37-40): exact variance & parallelogram law for EVERY
    [N33.Metric2] (including [P00X.euclid_metric2]). *)
Theorem sec56_metric2_variance_and_parallelogram :
  forall (g : Metric2) (x y : R * R) (p q : R),
    m2_eval g (p * fst x + q * fst y, p * snd x + q * snd y)
              (p * fst x + q * fst y, p * snd x + q * snd y) +
    p * q * m2_eval g (fst x - fst y, snd x - snd y)
                      (fst x - fst y, snd x - snd y) =
    (p + q) * (p * m2_eval g x x + q * m2_eval g y y) /\
    m2_eval g (fst x + fst y, snd x + snd y) (fst x + fst y, snd x + snd y) +
    m2_eval g (fst x - fst y, snd x - snd y) (fst x - fst y, snd x - snd y) =
    2 * (m2_eval g x x + m2_eval g y y).
Proof.
  intros [ga gb gc] [x1 x2] [y1 y2] p q.
  unfold m2_eval; cbn [g11 g12 g22 fst snd]; split; ring.
Qed.

(** Example 27 (p. 38): the [L_inf] max-norm fails the [p = q = 1] variance /
    parallelogram law strictly ([2 <> 1]) on [x = (1/2, 1/2)], [y = (1/2, -1/2)]. *)
Definition L_inf_R2 (u : R * R) : R :=
  Rmax (Rabs (fst u)) (Rabs (snd u)).

Theorem ex27_max_norm_fails_variance_law :
  let x : R * R := (1 / 2, 1 / 2) in
  let y : R * R := (1 / 2, - (1 / 2)) in
  L_inf_R2 (fst x + fst y, snd x + snd y) ^ 2 +
    L_inf_R2 (fst x - fst y, snd x - snd y) ^ 2 = 2 /\
  2 * (L_inf_R2 x ^ 2 + L_inf_R2 y ^ 2) = 1.
Proof.
  intros x y; unfold x, y, L_inf_R2; cbn [fst snd].
  replace (1 / 2 + 1 / 2) with 1 by field.
  replace (1 / 2 + - (1 / 2)) with 0 by field.
  replace (1 / 2 - 1 / 2) with 0 by field.
  replace (1 / 2 - - (1 / 2)) with 1 by field.
  rewrite (Rabs_pos_eq 1) by lra.
  rewrite Rabs_R0.
  rewrite (Rabs_pos_eq (1 / 2)) by lra.
  rewrite Rabs_Ropp, (Rabs_pos_eq (1 / 2)) by lra.
  rewrite (Rmax_left 1 0) by lra.
  rewrite (Rmax_right 0 1) by lra.
  rewrite (Rmax_left (1 / 2) (1 / 2)) by lra.
  split; field.
Qed.
