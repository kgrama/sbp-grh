(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ak_PolyhedronCurvatureOscillation.v — Exact Convex / Concave Curvature
 *   Oscillation of SBP Force Polyhedra (Three Formal Mechanisms)
 *
 *  While every static half-space intersection [in_polyhedron Hs] in
 *  [P03e_HalfSpacePolyhedron] is convex ([polyhedron_convex]), this module
 *  proves all three exact mechanisms by which the SBP polyhedron system
 *  oscillates between convex and concave (zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute]):
 *
 *    1. Discrete Budget Curvature Oscillation via Ramanujan's `exp` CF
 *       (`ramanujan_exp_cf_budget_curvature_oscillation`):
 *       With [B_k(L) := gcf_p (ram_exp_a L) ram_exp_b k / gcf_q ... k] ([L <> 0]),
 *       the discrete second difference [Delta2 B_k := B_{k+2} - 2*B_{k+1} + B_k]
 *       strictly alternates sign at every step:
 *         - Even [k = 2*m]:     [Delta2 B_{2m} < 0]     (strictly concave)
 *         - Odd  [k = 2*m + 1]: [0 < Delta2 B_{2m + 1}] (strictly convex)
 *       while every fixed slice [P(B_k)] remains convex.
 *
 *    2. Continuous Phase-Curvature Oscillation on the Critical-Strip Boundary
 *       (`prime_phase_curvature_oscillation`):
 *       For every prime [p >= 2], [phi_p(t) := cos (t * ln p)] satisfies
 *         [d^2/dt^2 phi_p(t) = - (ln p)^2 * cos (t * ln p)],
 *       strictly alternating concave ([cos > 0]) / convex ([cos < 0]) with
 *       exact half-period sign flip every [PI / ln p] and inflection points at
 *       [cos (t * ln p) = 0].
 *
 *    3. Spatial Convex Interior (/\ H_i) vs. Non-Convex / Concave Exterior
 *       (\/ H_i^c) Across the Sign / Gray Mirror
 *       (`polyhedron_interior_convex_exterior_nonconvex`):
 *       Proves [in_polyhedron_exterior Hs x <-> ~ in_polyhedron Hs x],
 *       convexity of the interior [P], and strict non-convexity (concavity) of
 *       the exterior [P^c] by exhibiting two explicit exterior points [x, y]
 *       whose midpoint [(1/2) * (x + y)] lies inside [P].
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import N01_SignMirrorLine
                        N04_GrayLine
                        N10_PhaseOscillationLine
                        P03e_HalfSpacePolyhedron
                        P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF
                        P87ae_EulerRamanujanKuttaka
                        P87aj_LocalForceLinkage.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. DISCRETE BUDGET CURVATURE OSCILLATION VIA RAMANUJAN'S `exp` CF         *)
(** ========================================================================= *)

Definition ram_exp_budget (L : R) (k : nat) : R :=
  gcf_p (ram_exp_a L) ram_exp_b k / gcf_q (ram_exp_a L) ram_exp_b k.

Definition discrete_second_diff (B : nat -> R) (k : nat) : R :=
  B (S (S k)) - 2 * B (S k) + B k.

Lemma ram_exp_budget_step_sign : forall L k,
  L <> 0 ->
  ram_exp_budget L (S k) - ram_exp_budget L k =
    (pow (- 1) k * Rprod_from1 (ram_exp_a L) (S k)) /
    (gcf_q (ram_exp_a L) ram_exp_b k * gcf_q (ram_exp_a L) ram_exp_b (S k)) /\
  0 < Rprod_from1 (ram_exp_a L) (S k) /
      (gcf_q (ram_exp_a L) ram_exp_b k * gcf_q (ram_exp_a L) ram_exp_b (S k)).
Proof.
  intros L k HL.
  pose proof (gcf_q_pos_lower (ram_exp_a L) ram_exp_b k
                (fun j Hj => Rlt_le _ _ (ram_exp_a_pos L j HL Hj)) ram_exp_b_pos) as [_ Hq0].
  pose proof (gcf_q_pos_lower (ram_exp_a L) ram_exp_b (S k)
                (fun j Hj => Rlt_le _ _ (ram_exp_a_pos L j HL Hj)) ram_exp_b_pos) as [_ Hq1].
  pose proof (Rprod_from1_pos (ram_exp_a L) (S k) (fun j Hj => ram_exp_a_pos L j HL Hj)) as Hp.
  split.
  - unfold ram_exp_budget. apply gcf_step_diff; lra.
  - apply Rdiv_lt_0_compat; [exact Hp | nra].
Qed.

(** Theorem 1: Discrete budget curvature strictly oscillates concave/convex
    at every step [k], while every individual slice [P(B_k)] stays convex. *)
Theorem ramanujan_exp_cf_budget_curvature_oscillation :
  forall (L F_plus F_minus : R) (m : nat),
  L <> 0 ->
  (* Even step 2m: B_{2m+1} > B_{2m}, B_{2m+2} < B_{2m+1}, Delta^2 B_{2m} < 0 (strictly concave) *)
  ram_exp_budget L (2 * m) < ram_exp_budget L (S (2 * m)) /\
  ram_exp_budget L (S (S (2 * m))) < ram_exp_budget L (S (2 * m)) /\
  discrete_second_diff (ram_exp_budget L) (2 * m) < 0 /\
  (* Odd step 2m+1: B_{2m+2} < B_{2m+1}, B_{2m+3} > B_{2m+2}, Delta^2 B_{2m+1} > 0 (strictly convex) *)
  ram_exp_budget L (S (2 * m + 1)) < ram_exp_budget L (2 * m + 1) /\
  ram_exp_budget L (S (2 * m + 1)) < ram_exp_budget L (S (S (2 * m + 1))) /\
  0 < discrete_second_diff (ram_exp_budget L) (2 * m + 1) /\
  (* Every individual fixed-k polyhedron slice P(B_k) remains convex *)
  (forall k x y t,
     length x = length y -> 0 <= t <= 1 ->
     in_polyhedron (local_force_polyhedron F_plus F_minus (ram_exp_budget L k)) x ->
     in_polyhedron (local_force_polyhedron F_plus F_minus (ram_exp_budget L k)) y ->
     in_polyhedron (local_force_polyhedron F_plus F_minus (ram_exp_budget L k))
       (rvec_add (rvec_scale (1 - t) x) (rvec_scale t y))).
Proof.
  intros L F_plus F_minus m HL.
  destruct (ram_exp_budget_step_sign L (2 * m) HL) as [Hs0 Hp0].
  destruct (ram_exp_budget_step_sign L (2 * m + 1) HL) as [Hs1 Hp1].
  destruct (ram_exp_budget_step_sign L (2 * S m) HL) as [Hs2 Hp2].
  rewrite pow_neg1_even in Hs0.
  assert (Hpow_odd : pow (- 1) (2 * m + 1) = - 1)
    by (replace (2 * m + 1)%nat with (S (2 * m))%nat by lia; apply pow_neg1_odd).
  rewrite Hpow_odd in Hs1.
  rewrite pow_neg1_even in Hs2.
  assert (Hstep0 : 0 < ram_exp_budget L (S (2 * m)) - ram_exp_budget L (2 * m)).
  { rewrite Hs0, Rmult_1_l. exact Hp0. }
  assert (Hstep1 : ram_exp_budget L (S (2 * m + 1)) - ram_exp_budget L (2 * m + 1) < 0).
  { rewrite Hs1. unfold Rdiv in *.
    replace (- 1 * Rprod_from1 (ram_exp_a L) (S (2 * m + 1)) *
             / (gcf_q (ram_exp_a L) ram_exp_b (2 * m + 1) * gcf_q (ram_exp_a L) ram_exp_b (S (2 * m + 1))))
      with (- (Rprod_from1 (ram_exp_a L) (S (2 * m + 1)) *
               / (gcf_q (ram_exp_a L) ram_exp_b (2 * m + 1) * gcf_q (ram_exp_a L) ram_exp_b (S (2 * m + 1))))) by ring.
    lra. }
  assert (Hstep2 : 0 < ram_exp_budget L (S (2 * S m)) - ram_exp_budget L (2 * S m)).
  { rewrite Hs2, Rmult_1_l. exact Hp2. }
  replace (2 * m + 1)%nat with (S (2 * m))%nat in Hstep1 by lia.
  replace (2 * S m)%nat with (S (S (2 * m)))%nat in Hstep2 by lia.
  split; [lra |].
  split; [lra |].
  split; [unfold discrete_second_diff; lra |].
  split; [replace (2 * m + 1)%nat with (S (2 * m))%nat by lia; lra |].
  split; [replace (2 * m + 1)%nat with (S (2 * m))%nat by lia; lra |].
  split; [unfold discrete_second_diff; replace (2 * m + 1)%nat with (S (2 * m))%nat by lia; lra |].
  intros k x y t Hlen Ht Hx Hy.
  apply polyhedron_convex; assumption.
Qed.

(** ========================================================================= *)
(** 2. CONTINUOUS PHASE-CURVATURE OSCILLATION ON THE CRITICAL-STRIP BOUNDARY  *)
(** ========================================================================= *)

Definition prime_phase_env (p : nat) (t : R) : R :=
  cos (t * ln (INR p)).

Definition prime_phase_env_d1 (p : nat) (t : R) : R :=
  - ln (INR p) * sin (t * ln (INR p)).

Definition prime_phase_env_d2 (p : nat) (t : R) : R :=
  - (ln (INR p) * ln (INR p)) * cos (t * ln (INR p)).

(** Theorem 2: Exact second derivative [d^2/dt^2 cos(t ln p) = -(ln p)^2 cos(t ln p)],
    concave/convex/inflection trichotomy, and exact sign flip every [PI / ln p]. *)
Theorem prime_phase_curvature_oscillation :
  forall (p : nat) (t : R),
  (2 <= p)%nat ->
  let L := ln (INR p) in
  0 < L /\
  derivable_pt_lim (prime_phase_env p) t (prime_phase_env_d1 p t) /\
  derivable_pt_lim (prime_phase_env_d1 p) t (prime_phase_env_d2 p t) /\
  (0 < cos (t * L) -> prime_phase_env_d2 p t < 0) /\
  (cos (t * L) < 0 -> 0 < prime_phase_env_d2 p t) /\
  (cos (t * L) = 0 -> prime_phase_env_d2 p t = 0) /\
  prime_phase_env_d2 p (t + PI / L) = - prime_phase_env_d2 p t.
Proof.
  intros p t Hp L.
  assert (Hp1 : 1 < INR p) by (replace 1 with (INR 1) by reflexivity; apply lt_INR; lia).
  assert (HL : 0 < L) by (unfold L; rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hlin : derivable_pt_lim (fun x => x * L) t L).
  { intros eps Heps. exists (mkposreal 1 ltac:(lra)). intros h H1 _.
    replace (((t + h) * L - t * L) / h - L) with 0 by (field; exact H1).
    rewrite Rabs_R0; exact Heps. }
  assert (Hd1 : derivable_pt_lim (prime_phase_env p) t (prime_phase_env_d1 p t)).
  { unfold prime_phase_env, prime_phase_env_d1; fold L.
    pose proof (derivable_pt_lim_comp (fun x => x * L) cos t L (- sin (t * L))
                  Hlin (derivable_pt_lim_cos (t * L))) as Hc.
    replace (- L * sin (t * L)) with (- sin (t * L) * L) by ring.
    exact Hc. }
  assert (Hd2 : derivable_pt_lim (prime_phase_env_d1 p) t (prime_phase_env_d2 p t)).
  { unfold prime_phase_env_d1, prime_phase_env_d2; fold L.
    pose proof (derivable_pt_lim_comp (fun x => x * L) sin t L (cos (t * L))
                  Hlin (derivable_pt_lim_sin (t * L))) as Hs.
    pose proof (derivable_pt_lim_scal (fun x => sin (x * L)) (- L) t (cos (t * L) * L) Hs) as Hsc.
    replace (- (L * L) * cos (t * L)) with (- L * (cos (t * L) * L)) by ring.
    exact Hsc. }
  assert (HL2 : 0 < L * L) by nra.
  split; [exact HL |].
  split; [exact Hd1 |].
  split; [exact Hd2 |].
  split; [intro Hpos; unfold prime_phase_env_d2; fold L; nra |].
  split; [intro Hneg; unfold prime_phase_env_d2; fold L; nra |].
  split; [intro Hz; unfold prime_phase_env_d2; fold L; rewrite Hz; ring |].
  unfold prime_phase_env_d2; fold L.
  replace ((t + PI / L) * L) with (t * L + PI) by (field; lra).
  rewrite neg_cos. ring.
Qed.

(** ========================================================================= *)
(** 3. SPATIAL CONVEX INTERIOR (/\ H_i) VS. NON-CONVEX EXTERIOR (\/ H_i^c)    *)
(** ========================================================================= *)

Definition in_polyhedron_exterior (Hs : list HalfSpace) (x : list R) : Prop :=
  Exists (fun H => hs_rhs H < rdot (hs_normal H) x) Hs.

Theorem exterior_iff_not_in_polyhedron : forall Hs x,
  in_polyhedron_exterior Hs x <-> ~ in_polyhedron Hs x.
Proof.
  intros Hs x. unfold in_polyhedron_exterior, in_polyhedron.
  induction Hs as [| H rest IH].
  - split; [intro He; inversion He | intro Hn; exfalso; apply Hn; constructor].
  - split.
    + intros He Hall. inversion Hall; subst.
      inversion He; subst.
      * unfold in_halfspace in *; lra.
      * exact (proj1 IH H1 H3).
    + intro Hnot.
      destruct (Rle_lt_dec (rdot (hs_normal H) x) (hs_rhs H)) as [Hle | Hgt].
      * apply Exists_cons_tl. apply (proj2 IH).
        intro Hrest. apply Hnot. constructor; [exact Hle | exact Hrest].
      * apply Exists_cons_hd; exact Hgt.
Qed.

(** Theorem 3: For every feasible local-force polyhedron [P] ([F_plus - F_minus <= B]),
    the interior [P] is convex while its disjunctive exterior [P^c] is strictly
    non-convex / concave: there exist two explicit exterior points [x, y in P^c]
    whose midpoint [(1/2)*(x + y)] lies inside [P] (NOT in [P^c]). *)
Theorem polyhedron_interior_convex_exterior_nonconvex :
  forall F_plus F_minus B : R,
  F_plus - F_minus <= B ->
  let P := local_force_polyhedron F_plus F_minus B in
  (* 1. Interior P is convex *)
  (forall x y t,
     length x = length y -> 0 <= t <= 1 ->
     in_polyhedron P x -> in_polyhedron P y ->
     in_polyhedron P (rvec_add (rvec_scale (1 - t) x) (rvec_scale t y))) /\
  (* 2. Exterior P^c is strictly non-convex / concave *)
  (exists x y : list R,
     length x = 2%nat /\ length y = 2%nat /\
     in_polyhedron_exterior P x /\
     in_polyhedron_exterior P y /\
     in_polyhedron P (rvec_add (rvec_scale (1 / 2) x) (rvec_scale (1 / 2) y)) /\
     ~ in_polyhedron_exterior P (rvec_add (rvec_scale (1 / 2) x) (rvec_scale (1 / 2) y))).
Proof.
  intros F_plus F_minus B Hfeas P.
  split; [intros x y t Hlen Ht Hx Hy; apply polyhedron_convex; assumption |].
  set (mid := (B + (F_plus - F_minus)) / 2).
  set (rad := (B - (F_plus - F_minus)) / 2 + 1).
  exists [mid + rad; 0], [mid - rad; 0].
  assert (Hx_ext : in_polyhedron_exterior P [mid + rad; 0]).
  { unfold P, local_force_polyhedron, in_polyhedron_exterior.
    apply Exists_cons_hd. cbn [hs_normal hs_rhs rdot]. unfold mid, rad; lra. }
  assert (Hy_ext : in_polyhedron_exterior P [mid - rad; 0]).
  { unfold P, local_force_polyhedron, in_polyhedron_exterior.
    apply Exists_cons_tl, Exists_cons_hd. cbn [hs_normal hs_rhs rdot]. unfold mid, rad; lra. }
  assert (Hmid_in : in_polyhedron P (rvec_add (rvec_scale (1 / 2) [mid + rad; 0])
                                              (rvec_scale (1 / 2) [mid - rad; 0]))).
  { unfold P, local_force_polyhedron, in_polyhedron.
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot rvec_add rvec_scale]; unfold mid, rad; lra |].
    constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot rvec_add rvec_scale]; unfold mid, rad; lra |].
    constructor. }
  repeat split; try reflexivity; try assumption.
  intro Hext. exact (proj1 (exterior_iff_not_in_polyhedron P _) Hext Hmid_in).
Qed.

(** Master unification of all 3 convex/concave oscillation mechanisms. *)
Theorem polyhedron_three_curvature_oscillations :
  forall (L F_plus F_minus B t : R) (m p : nat),
  L <> 0 -> (2 <= p)%nat -> F_plus - F_minus <= B ->
  (* 1. Discrete Ramanujan exp CF budget curvature oscillation + outer Mobius Un_cv *)
  (discrete_second_diff (ram_exp_budget L) (2 * m) < 0 /\
   0 < discrete_second_diff (ram_exp_budget L) (2 * m + 1) /\
   Un_cv (ram_exp_mobius L) (exp L)) /\
  (* 2. Continuous prime-phase curvature oscillation every PI / ln p *)
  (derivable_pt_lim (prime_phase_env p) t (prime_phase_env_d1 p t) /\
   derivable_pt_lim (prime_phase_env_d1 p) t (prime_phase_env_d2 p t) /\
   prime_phase_env_d2 p (t + PI / ln (INR p)) = - prime_phase_env_d2 p t) /\
  (* 3. Spatial convex interior vs. strictly non-convex exterior *)
  (exists x y : list R,
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) x /\
     in_polyhedron_exterior (local_force_polyhedron F_plus F_minus B) y /\
     in_polyhedron (local_force_polyhedron F_plus F_minus B)
       (rvec_add (rvec_scale (1 / 2) x) (rvec_scale (1 / 2) y))).
Proof.
  intros L F_plus F_minus B t m p HL Hp Hfeas.
  destruct (ramanujan_exp_cf_budget_curvature_oscillation L F_plus F_minus m HL)
    as [_ [_ [Heven [_ [_ [Hodd _]]]]]].
  destruct (prime_phase_curvature_oscillation p t Hp)
    as [_ [Hd1 [Hd2 [_ [_ [_ Hflip]]]]]].
  destruct (polyhedron_interior_convex_exterior_nonconvex F_plus F_minus B Hfeas)
    as [_ [x [y [_ [_ [Hx [Hy [Hmid _]]]]]]]].
  split; [split; [exact Heven | split; [exact Hodd | apply ram_exp_mobius_cv_exp]] |].
  split; [split; [exact Hd1 | split; [exact Hd2 | exact Hflip]] |].
  exists x, y. repeat split; assumption.
Qed.
