(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N20_AffineCocycleLine.v — Pure 1D Affine Shift / 1-Cocycle Line
 *   (N20 pure 1D axis layer).
 *
 *  Built strictly on `Stdlib` + `N13_SignedCFLine` + `N19_ResidueModLine`
 *  (zero `P*` imports, zero `vm_compute`, zero `Admitted`, zero custom `Axiom`):
 *    1. Upper-triangular 2x2 affine matrices `affine_mat a b := [[a, b], [0, 1]]`
 *       embedded in `N13_SignedCFLine.mat2`:
 *         - `affine_mat_mul`:        composition produces the exact 1-cocycle law
 *                                    `b1 + a1 * b2`.
 *         - `affine_mat_euler_poly`: off-diagonal shift `b` is invisible to the
 *                                    Euler polynomial `(1 - a*z)*(1 - z)`.
 *         - `affine_origin_conj`:    conjugation by `[[1, u], [0, 1]]` shifts `b`
 *                                    by the exact coboundary `(a - 1) * u`.
 *    2. Modular 1-cocycles (`is_1_cocycle`), coboundaries (`coboundary`), and
 *       cohomology equivalence (`cohom_eq`) for any multiplicative character
 *       `chi : G -> Z` modulo `m > 0`:
 *         - `cocycle_id_zero`, `cocycle_zero`, `cocycle_add`, `cocycle_scale`
 *         - `coboundary_is_1_cocycle`
 *         - `cohom_eq_refl`, `cohom_eq_sym`, `cohom_eq_trans`.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia.
From SBP Require Import N13_SignedCFLine N19_ResidueModLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. UPPER-TRIANGULAR 2x2 AFFINE MATRICES (N13 EMBEDDING)                   *)
(** ========================================================================= *)

Definition affine_mat (a b : Z) : mat2 := mk_mat2 a b 0 1.

Theorem affine_mat_mul : forall a1 b1 a2 b2,
  mat2_mul (affine_mat a1 b1) (affine_mat a2 b2) =
  affine_mat (a1 * a2) (b1 + a1 * b2).
Proof.
  intros a1 b1 a2 b2.
  unfold affine_mat, mat2_mul; cbn [m11 m12 m21 m22].
  f_equal; ring.
Qed.

Theorem affine_mat_det : forall a b,
  mat2_det (affine_mat a b) = a.
Proof.
  intros a b. unfold affine_mat, mat2_det; cbn [m11 m12 m21 m22]; ring.
Qed.

Theorem affine_mat_trace : forall a b,
  mat2_trace (affine_mat a b) = a + 1.
Proof.
  intros a b. unfold affine_mat, mat2_trace; cbn [m11 m12 m21 m22]; ring.
Qed.

(** The off-diagonal cocycle shift [b] is invisible to the Euler polynomial. *)
Theorem affine_mat_euler_poly : forall a b z,
  mat2_euler_poly (affine_mat a b) z = (1 - a * z) * (1 - z).
Proof.
  intros a b z.
  rewrite mat2_euler_poly_char, affine_mat_trace, affine_mat_det.
  ring.
Qed.

(** Conjugating by an origin shift [u] adds the coboundary [(a - 1) * u]. *)
Theorem affine_origin_conj : forall a b u,
  mat2_mul (affine_mat 1 (- u)) (mat2_mul (affine_mat a b) (affine_mat 1 u)) =
  affine_mat a (b + (a - 1) * u).
Proof.
  intros a b u.
  rewrite !affine_mat_mul.
  f_equal; ring.
Qed.

(** ========================================================================= *)
(** 2. MODULAR 1-COCYCLES, COBOUNDARIES & COHOMOLOGY EQUIVALENCE              *)
(** ========================================================================= *)

Definition is_res_char {G : Type} (m : Z) (mulG : G -> G -> G) (idG : G)
    (chi : G -> Z) : Prop :=
  res_eq m (chi idG) 1 /\
  forall g h, res_eq m (chi (mulG g h)) (chi g * chi h).

Definition is_1_cocycle {G : Type} (m : Z) (mulG : G -> G -> G)
    (chi c : G -> Z) : Prop :=
  forall g h, res_eq m (c (mulG g h)) (c g + chi g * c h).

Definition coboundary {G : Type} (chi : G -> Z) (u : Z) (g : G) : Z :=
  (chi g - 1) * u.

Lemma cocycle_zero : forall {G : Type} m (mulG : G -> G -> G) (chi : G -> Z),
  0 < m ->
  is_1_cocycle m mulG chi (fun _ => 0).
Proof.
  intros G m mulG chi Hm g h.
  replace (0 + chi g * 0) with 0 by ring.
  apply res_eq_refl.
Qed.

Lemma cocycle_id_zero : forall {G : Type} m (mulG : G -> G -> G) (idG : G)
    (chi c : G -> Z),
  0 < m ->
  mulG idG idG = idG ->
  is_res_char m mulG idG chi ->
  is_1_cocycle m mulG chi c ->
  res_eq m (c idG) 0.
Proof.
  intros G m mulG idG chi c Hm Hid [Hchi1 _] Hcoc.
  pose proof (Hcoc idG idG) as H1.
  rewrite Hid in H1.
  assert (H2 : res_eq m (c idG) (c idG + 1 * c idG)).
  { eapply res_eq_trans; [exact H1 |].
    apply res_add_compat; [exact Hm | apply res_eq_refl |].
    apply res_mul_compat; [exact Hm | exact Hchi1 | apply res_eq_refl]. }
  apply res_eq_iff_divide in H2; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  replace (c idG - 0) with (- (c idG - (c idG + 1 * c idG))) by ring.
  apply Z.divide_opp_r. exact H2.
Qed.

Lemma cocycle_add : forall {G : Type} m (mulG : G -> G -> G) (chi c1 c2 : G -> Z),
  0 < m ->
  is_1_cocycle m mulG chi c1 ->
  is_1_cocycle m mulG chi c2 ->
  is_1_cocycle m mulG chi (fun g => c1 g + c2 g).
Proof.
  intros G m mulG chi c1 c2 Hm H1 H2 g h.
  eapply res_eq_trans.
  - apply res_add_compat; [exact Hm | apply H1 | apply H2].
  - replace (c1 g + chi g * c1 h + (c2 g + chi g * c2 h))
       with (c1 g + c2 g + chi g * (c1 h + c2 h)) by ring.
    apply res_eq_refl.
Qed.

Lemma cocycle_scale : forall {G : Type} m (mulG : G -> G -> G) (chi c : G -> Z) (k : Z),
  0 < m ->
  is_1_cocycle m mulG chi c ->
  is_1_cocycle m mulG chi (fun g => k * c g).
Proof.
  intros G m mulG chi c k Hm Hc g h.
  eapply res_eq_trans.
  - apply res_mul_compat; [exact Hm | apply res_eq_refl | apply Hc].
  - replace (k * (c g + chi g * c h)) with (k * c g + chi g * (k * c h)) by ring.
    apply res_eq_refl.
Qed.

Theorem coboundary_is_1_cocycle : forall {G : Type} m (mulG : G -> G -> G) (idG : G)
    (chi : G -> Z) (u : Z),
  0 < m ->
  is_res_char m mulG idG chi ->
  is_1_cocycle m mulG chi (coboundary chi u).
Proof.
  intros G m mulG idG chi u Hm [_ Hmul] g h.
  unfold coboundary.
  eapply res_eq_trans.
  - apply res_mul_compat; [exact Hm | | apply res_eq_refl].
    apply res_sub_compat; [exact Hm | apply Hmul | apply res_eq_refl].
  - replace ((chi g * chi h - 1) * u)
       with ((chi g - 1) * u + chi g * ((chi h - 1) * u)) by ring.
    apply res_eq_refl.
Qed.

Definition cohom_eq {G : Type} (m : Z) (chi c1 c2 : G -> Z) : Prop :=
  exists u : Z, forall g, res_eq m (c1 g - c2 g) (coboundary chi u g).

Lemma cohom_eq_refl : forall {G : Type} m (chi c : G -> Z),
  0 < m -> cohom_eq m chi c c.
Proof.
  intros G m chi c Hm. exists 0. intros g.
  unfold coboundary.
  replace (c g - c g) with 0 by ring.
  replace ((chi g - 1) * 0) with 0 by ring.
  apply res_eq_refl.
Qed.

Lemma cohom_eq_sym : forall {G : Type} m (chi c1 c2 : G -> Z),
  0 < m -> cohom_eq m chi c1 c2 -> cohom_eq m chi c2 c1.
Proof.
  intros G m chi c1 c2 Hm [u Hu].
  exists (- u). intros g.
  pose proof (Hu g) as Hg.
  apply res_eq_iff_divide in Hg; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  unfold coboundary in *.
  replace (c2 g - c1 g - (chi g - 1) * - u)
     with (- (c1 g - c2 g - (chi g - 1) * u)) by ring.
  apply Z.divide_opp_r. exact Hg.
Qed.

Lemma cohom_eq_trans : forall {G : Type} m (chi c1 c2 c3 : G -> Z),
  0 < m ->
  cohom_eq m chi c1 c2 -> cohom_eq m chi c2 c3 -> cohom_eq m chi c1 c3.
Proof.
  intros G m chi c1 c2 c3 Hm [u1 H1] [u2 H2].
  exists (u1 + u2). intros g.
  pose proof (H1 g) as Hg1.
  pose proof (H2 g) as Hg2.
  apply res_eq_iff_divide in Hg1; [| exact Hm].
  apply res_eq_iff_divide in Hg2; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  unfold coboundary in *.
  replace (c1 g - c3 g - (chi g - 1) * (u1 + u2))
     with ((c1 g - c2 g - (chi g - 1) * u1) + (c2 g - c3 g - (chi g - 1) * u2)) by ring.
  apply Z.divide_add_r; assumption.
Qed.

(** ========================================================================= *)
(** 3. COCYCLE BASE-m REBASE LIFTING (m -> m^2 OBSTRUCTION EQUATION)          *)
(** ========================================================================= *)

Definition cocycle_rebase_lift {G : Type} (m : Z) (c delta : G -> Z) (g : G) : Z :=
  c g + m * delta g.

Theorem cocycle_rebase_lift_reduces : forall {G : Type} m (c delta : G -> Z) g,
  0 < m ->
  res_eq m (cocycle_rebase_lift m c delta g) (c g).
Proof.
  intros G m c delta g Hm.
  apply res_eq_iff_divide; [exact Hm |].
  unfold cocycle_rebase_lift. exists (delta g). ring.
Qed.

(** Base-[m] cocycle lifting obstruction: [c + m * delta] is a 1-cocycle
    mod [m * m] iff [m * (delta(gh) - delta(g) - chi(g)*delta(h))] cancels
    the mod-[m^2] defect [c(gh) - c(g) - chi(g)*c(h)]. *)
Theorem cocycle_rebase_lift_iff_obstruction :
  forall {G : Type} m (mulG : G -> G -> G) (chi c delta : G -> Z),
  0 < m ->
  (is_1_cocycle (m * m) mulG chi (cocycle_rebase_lift m c delta) <->
   forall g h,
     res_eq (m * m)
       (c (mulG g h) - c g - chi g * c h)
       (- m * (delta (mulG g h) - delta g - chi g * delta h))).
Proof.
  intros G m mulG chi c delta Hm.
  assert (Hm2 : 0 < m * m) by nia.
  split; intros H g h; specialize (H g h);
    apply res_eq_iff_divide in H; [| exact Hm2 | | exact Hm2];
    apply res_eq_iff_divide; [exact Hm2 | | exact Hm2 |];
    unfold cocycle_rebase_lift in *.
  - replace (c (mulG g h) - c g - chi g * c h -
             - m * (delta (mulG g h) - delta g - chi g * delta h))
       with (c (mulG g h) + m * delta (mulG g h) -
             (c g + m * delta g + chi g * (c h + m * delta h))) by ring.
    exact H.
  - replace (c (mulG g h) + m * delta (mulG g h) -
             (c g + m * delta g + chi g * (c h + m * delta h)))
       with (c (mulG g h) - c g - chi g * c h -
             - m * (delta (mulG g h) - delta g - chi g * delta h)) by ring.
    exact H.
Qed.

