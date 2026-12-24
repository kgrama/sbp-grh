(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125i1_MidpointAndChordGeometry.v — Minimal K1/K2/K5 Bridges from
 *   ordinary-rh-v2.pdf (§4.4 Thm 17, §5.1 Lem 18-19, §5.3-5.4 eq. 17 & 22, §6.1):
 *     1. [SitePseudometric] & division points [is_div_pt], forced equality from
 *        triangle inequality + [N05a.cline_lerp] wire convexity (Thm 17).
 *     2. Midpoint uniqueness & collinear segment distance (Lemma 19).
 *     3. Monotone dyadic chord gap [c_j - c_{j+1} <= 1/m] (§5.3), general chord
 *        [X_r Z_r = r XZ] (eq. 22), and parallel-segment invariance (§5.4).
 *     4. Mixed-weight halving identity (Lemma 18) & translation invariance (§6.1).
 *
 *  Directly reuses [N05a_ContinuousCore] and [P125h2_ReplacementTreePrices].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05a_ContinuousCore P125h2_ReplacementTreePrices.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SITE PSEUDOMETRIC, DIVISION POINTS & THEOREM 17 FORCED EQUALITY        *)
(** ========================================================================= *)

Record SitePseudometric (Site : Type) : Type := mk_site_pseudometric {
  sp_dist   : Site -> Site -> R;
  sp_nonneg : forall x y, 0 <= sp_dist x y;
  sp_refl   : forall x, sp_dist x x = 0;
  sp_sym    : forall x y, sp_dist x y = sp_dist y x;
  sp_tri    : forall x y z, sp_dist x z <= sp_dist x y + sp_dist y z
}.

Arguments sp_dist {Site}.
Arguments sp_nonneg {Site}.
Arguments sp_refl {Site}.
Arguments sp_sym {Site}.
Arguments sp_tri {Site}.

Definition is_div_pt {Site : Type} (M : SitePseudometric Site)
    (t : R) (A B U : Site) : Prop :=
  sp_dist M A U <= t * sp_dist M A B /\
  sp_dist M U B <= (1 - t) * sp_dist M A B.

(** Triangle inequality forces both division bounds to be exact equalities. *)
Theorem thm17_div_pt_exact_equality :
  forall {Site : Type} (M : SitePseudometric Site) (t : R) (A B U : Site),
    0 <= t <= 1 ->
    is_div_pt M t A B U ->
    sp_dist M A U = t * sp_dist M A B /\
    sp_dist M U B = (1 - t) * sp_dist M A B.
Proof.
  intros Site M t A B U _ [H1 H2].
  pose proof (sp_tri M A U B) as Htri.
  lra.
Qed.

(** Reusing [N05a.cline_lerp]: Theorem 17's wire convexity bound (eq. 13)
    immediately produces an exact division point. *)
Theorem thm17_wire_convexity_gives_div_pt :
  forall {Site : Type} (M : SitePseudometric Site) (t : R) (A B U : Site),
    0 <= t <= 1 ->
    sp_dist M A U <= cline_lerp t (sp_dist M A A) (sp_dist M A B) ->
    sp_dist M U B <= cline_lerp t (sp_dist M A B) (sp_dist M B B) ->
    is_div_pt M t A B U /\
    sp_dist M A U = t * sp_dist M A B /\
    sp_dist M U B = (1 - t) * sp_dist M A B.
Proof.
  intros Site M t A B U Ht H1 H2.
  unfold cline_lerp in H1, H2.
  rewrite (sp_refl M A) in H1.
  rewrite (sp_refl M B) in H2.
  assert (Hdiv : is_div_pt M t A B U) by (unfold is_div_pt; split; lra).
  destruct (thm17_div_pt_exact_equality M t A B U Ht Hdiv) as [He1 He2].
  exact (conj Hdiv (conj He1 He2)).
Qed.

(** ========================================================================= *)
(** 2. LEMMA 19: MIDPOINT UNIQUENESS & COLLINEAR SEGMENT DISTANCE             *)
(** ========================================================================= *)

(** Lemma 19 (p. 27): if [PQ <= (1 - t) XX + t YY], then [PQ = 0]. *)
Theorem lem19_midpoint_unique :
  forall {Site : Type} (M : SitePseudometric Site) (t : R) (X Y P Q : Site),
    sp_dist M P Q <= cline_lerp t (sp_dist M X X) (sp_dist M Y Y) ->
    sp_dist M P Q = 0.
Proof.
  intros Site M t X Y P Q Hle.
  unfold cline_lerp in Hle.
  rewrite (sp_refl M X), (sp_refl M Y) in Hle.
  pose proof (sp_nonneg M P Q).
  lra.
Qed.

(** Lemma 19 (p. 27): points dividing the same segment [XY] at fractions
    [0 <= s <= t <= 1] have distance [(t - s) * d(X, Y)]. *)
Theorem lem19_collinear_segment_dist :
  forall {Site : Type} (M : SitePseudometric Site) (s t : R) (X Y P Q : Site),
    0 <= s <= t ->
    t <= 1 ->
    is_div_pt M s X Y P ->
    is_div_pt M t X Y Q ->
    (0 < t -> exists P' : Site,
       is_div_pt M (s / t) X Q P' /\ sp_dist M P P' = 0) ->
    sp_dist M P Q = (t - s) * sp_dist M X Y.
Proof.
  intros Site M s t X Y P Q [Hs0 Hst] Ht1 HP HQ Hex.
  destruct (thm17_div_pt_exact_equality M s X Y P ltac:(lra) HP) as [HXP _].
  destruct (thm17_div_pt_exact_equality M t X Y Q ltac:(lra) HQ) as [HXQ _].
  destruct (Req_dec t 0) as [-> | Htnz].
  - assert (Hs_eq : s = 0) by lra; subst s.
    pose proof (sp_tri M P X Q) as Htri.
    rewrite (sp_sym M P X) in Htri.
    pose proof (sp_nonneg M P Q); lra.
  - assert (Ht_pos : 0 < t) by lra.
    destruct (Hex Ht_pos) as [P' [HP' HPP']].
    assert (Hst_range : 0 <= s / t <= 1).
    { split.
      - apply Rmult_le_pos; [exact Hs0 | apply Rlt_le, Rinv_0_lt_compat; exact Ht_pos].
      - apply (Rmult_le_reg_r t); [exact Ht_pos |].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra. }
    destruct (thm17_div_pt_exact_equality M (s / t) X Q P' Hst_range HP') as [_ HP'Q].
    assert (Heq_PQ : sp_dist M P Q = sp_dist M P' Q).
    { pose proof (sp_tri M P P' Q) as H1.
      pose proof (sp_tri M P' P Q) as H2.
      rewrite (sp_sym M P' P) in H2; lra. }
    rewrite Heq_PQ, HP'Q, HXQ.
    field; lra.
Qed.

(** ========================================================================= *)
(** 3. DYADIC CHORD BISECTION (§5.3), EQ. 22 & PARALLEL SEGMENTS (§5.4)       *)
(** ========================================================================= *)

(** Section 5.3 (p. 30): any nonincreasing sequence [1 >= c_0 >= ... >= c_m >= 0]
    has some step [j < m] with [c_j - c_{j+1} <= 1 / m]. *)
Theorem sec53_monotone_dyadic_chord_gap :
  forall (m : nat) (c : nat -> R),
    (1 <= m)%nat ->
    (forall j : nat, (j < m)%nat -> c (S j) <= c j) ->
    0 <= c m ->
    c 0%nat <= 1 ->
    exists j : nat, (j < m)%nat /\ c j - c (S j) <= 1 / INR m.
Proof.
  intros m c Hm Hmono Hcm Hc0.
  (* Constructive proof by finite induction on the upper index [k <= m]! *)
  assert (Hfind : forall k : nat,
    (k <= m)%nat ->
    (exists j : nat, (j < k)%nat /\ c j - c (S j) <= 1 / INR m) \/
    (k = 0%nat \/ c 0%nat - c k > INR k * (1 / INR m))).
  { induction k as [| k' IH]; intro Hk.
    - right; left; reflexivity.
    - destruct (IH ltac:(lia)) as [[j [Hj Hgap]] | Hgt].
      + left; exists j; split; [lia | exact Hgap].
      + destruct (Rle_dec (c k' - c (S k')) (1 / INR m)) as [Hle | Hnle].
        * left; exists k'; split; [lia | exact Hle].
        * destruct Hgt as [Hk0 | Hstrict];
            [subst k'; right; right; cbn [INR]; lra
            | right; right; rewrite S_INR; lra]. }
  destruct (Hfind m (le_n m)) as [Hex | Hcontra]; [exact Hex |].
  destruct Hcontra as [Hm0 | Hcontra]; [lia |].
  exfalso.
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; lia).
  replace (INR m * (1 / INR m)) with 1 in Hcontra by (field; lra).
  lra.
Qed.

(** Section 5.4 eq. (22) (pp. 30-31): exact half-chord [2 X'Z' = XZ] forces
    [X_r Z_r = r XZ] for every [0 <= r <= 1]. *)
Theorem sec54_general_chord_eq22 :
  forall (r d_XZ d_half d_r d_1mr : R),
    0 <= r <= 1 ->
    2 * d_half = d_XZ ->
    d_r <= r * d_XZ ->
    d_1mr <= (1 - r) * d_XZ ->
    2 * d_half <= d_r + d_1mr ->
    d_r = r * d_XZ /\ d_1mr = (1 - r) * d_XZ.
Proof.
  intros r d_XZ d_half d_r d_1mr _ Hhalf Hr H1mr Htri.
  split; lra.
Qed.

(** Section 5.4 (p. 31): parallel segment equality from vanishing tolerance. *)
Theorem sec54_parallel_segment_invariance :
  forall (d_uv d_rl B : R),
    0 <= B ->
    (forall t : R, 0 < t < 1 -> d_uv <= d_rl + t * B /\ d_rl <= d_uv + t * B) ->
    d_uv = d_rl.
Proof.
  intros d_uv d_rl B HB Hall.
  destruct (Req_dec d_uv d_rl) as [Heq | Hne]; [exact Heq |].
  exfalso.
  set (eps := Rabs (d_uv - d_rl)).
  assert (Heps_pos : 0 < eps) by (unfold eps; apply Rabs_pos_lt; lra).
  set (t := Rmin (1 / 2) (eps / (2 * (B + 1)))).
  assert (Ht_pos : 0 < t).
  { unfold t; apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]. }
  assert (Ht_lt1 : t < 1).
  { eapply Rle_lt_trans; [apply Rmin_l | lra]. }
  destruct (Hall t (conj Ht_pos Ht_lt1)) as [H1 H2].
  assert (Htb : t * B < eps).
  { assert (Ht_le : t <= eps / (2 * (B + 1))) by apply Rmin_r.
    assert (Hmul : t * B <= (eps / (2 * (B + 1))) * B)
      by (apply Rmult_le_compat_r; [exact HB | exact Ht_le]).
    assert (Hfrac : (eps / (2 * (B + 1))) * B < eps).
    { apply (Rmult_lt_reg_r (2 * (B + 1))); [lra |].
      replace (eps / (2 * (B + 1)) * B * (2 * (B + 1))) with (eps * B) by (field; lra).
      nra. }
    lra. }
  assert (Heps_le : eps <= t * B)
    by (unfold eps; apply Rabs_le; lra).
  lra.
Qed.

(** ========================================================================= *)
(** 4. LEMMA 18 MIXED-WEIGHT HALVING & §6.1 TRANSLATION INVARIANCE            *)
(** ========================================================================= *)

(** Lemma 18 (p. 27): choosing [c = (P00 - P10 + P01 - P11) / 2] shifts the
    mixed endpoints by [-Gamma / 2], halving the [theta * Gamma] cross term. *)
Theorem lem18_mixed_weight_halving_identity :
  forall (t theta P00 P01 P10 P11 : R),
    let Gamma := P01 + P10 - P00 - P11 in
    let c := (P00 - P10 + P01 - P11) / 2 in
    P11 + c = P01 - Gamma / 2 /\
    P00 - c = P10 - Gamma / 2 /\
    (1 - t - theta) * P00 + theta * (P01 - Gamma / 2) + theta * P10 + (t - theta) * P11 =
      (1 - t) * P00 + t * P11 + (theta / 2) * Gamma /\
    (1 - t - theta) * P00 + theta * P01 + theta * (P10 - Gamma / 2) + (t - theta) * P11 =
      (1 - t) * P00 + t * P11 + (theta / 2) * Gamma.
Proof.
  intros t theta P00 P01 P10 P11 Gamma c; unfold Gamma, c.
  repeat split; field.
Qed.

(** Section 6.1 (p. 41): if [|P_z - P_0| <= 2B / m] for all [m >= 1], then [P_z = P_0]. *)
Theorem sec61_translation_invariance :
  forall (P0 Pz B : R),
    0 <= B ->
    (forall m : nat, (1 <= m)%nat -> Rabs (Pz - P0) <= 2 * B / INR m) ->
    Pz = P0.
Proof.
  intros P0 Pz B HB Hall.
  destruct (Req_dec Pz P0) as [Heq | Hne]; [exact Heq |].
  exfalso.
  set (eps := Rabs (Pz - P0)).
  assert (Heps_pos : 0 < eps) by (unfold eps; apply Rabs_pos_lt; lra).
  destruct (archimed (2 * B / eps)) as [Hgt _].
  set (k := up (2 * B / eps)).
  assert (Hk_pos : (0 < k)%Z).
  { assert (Hnn : 0 <= 2 * B / eps)
      by (apply Rmult_le_pos; [lra | apply Rlt_le, Rinv_0_lt_compat; exact Heps_pos]).
    apply lt_IZR; unfold k; cbn [IZR]; lra. }
  set (m := Z.to_nat k).
  assert (Hm_ge1 : (1 <= m)%nat) by (unfold m; lia).
  assert (Hm_eq : INR m = IZR k).
  { unfold m; rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity. }
  pose proof (Hall m Hm_ge1) as Hbd.
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; exact Hm_ge1).
  assert (Hstrict : 2 * B / INR m < eps).
  { apply (Rmult_lt_reg_r (INR m)); [exact Hm_pos |].
    replace (2 * B / INR m * INR m) with (2 * B) by (field; lra).
    rewrite Hm_eq.
    apply (Rmult_lt_reg_r (/ eps)); [apply Rinv_0_lt_compat; exact Heps_pos |].
    replace (eps * IZR k * / eps) with (IZR k) by (field; lra).
    change (2 * B * / eps) with (2 * B / eps); exact Hgt. }
  fold eps in Hbd; lra.
Qed.
