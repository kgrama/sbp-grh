(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00N_CompositeHyperplaneS1S2.v — Closed Composite Hyperplane on S^1 x S^2
    with Mirror-Intercept Bounds.

    Part of [P00N_CompositeHyperplane] (Section 6):
      - Closed polar state (`hp_zero`, `hp_fin`, `hp_inf`) and `hpt_closed_R`
      - Stereographic projection onto `S^2` and compact product `S^1 x S^2`
      - Boundary gluing and sentinel poles
      - Rebase invariance on `S^1 x S^2`
      - Scalar and polar mirror-intercept bounds and orthogonality/distinctness

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import N05_ContinuousLine.

(** ========================================================================= *)
(** 6. CLOSED COMPOSITE HYPERPLANE ON S^1 x S^2 WITH MIRROR-INTERCEPT BOUNDS  *)
(** ========================================================================= *)

Section ClosedCompositeHyperplaneS1S2.

  Local Open Scope R_scope.

  (** Closed polar state: finite cylinder coordinate `(rho, theta)` adjoined
      with the two radial sentinel poles `0` (`hp_zero`) and `inf` (`hp_inf`). *)
  Inductive hp_polar_closed : Type :=
    | hp_zero
    | hp_fin (rho theta : R)
    | hp_inf.

  (** Closed continuous composite hyperplane point:
      - scalar coordinate `hp_u_s` on the closed unit interval `[0, 1]`,
      - closed polar state `hp_polar`,
      - non-zero log-base rebase ratio `hp_lnB <> 0`. *)
  Record hpt_closed_R : Type := {
    hp_u_s        : R;
    hp_u_s_closed : in_unit_closed hp_u_s;
    hp_polar      : hp_polar_closed;
    hp_lnB        : R;
    hp_lnB_nz     : hp_lnB <> 0
  }.

  (** Stereographic projection of the closed polar sector onto the unit
      Riemann sphere `S^2`:
      - `hp_zero` maps to the south pole `(0, 0, -1)`,
      - `hp_inf`  maps to the north pole `(0, 0, 1)`,
      - `hp_fin rho theta` maps via `r = exp (lnB * rho)` to
        `(2*r*cos theta / (r^2 + 1), 2*r*sin theta / (r^2 + 1), (r^2 - 1)/(r^2 + 1))`. *)
  Definition hp_polar_to_S2 (lnB : R) (pol : hp_polar_closed) : R * R * R :=
    match pol with
    | hp_zero => (0, 0, -1)
    | hp_inf  => (0, 0, 1)
    | hp_fin rho theta =>
        let r := exp (lnB * rho) in
        let d := r * r + 1 in
        (2 * r * cos theta / d,
         2 * r * sin theta / d,
         (r * r - 1) / d)
    end.

  (** Direct compact projection of the closed composite hyperplane onto
      `S^1 x S^2`: scalar sector via `N05_ContinuousLine.u_closed_to_S1`
      and polar sector via stereographic projection `hp_polar_to_S2`. *)
  Definition hpt_to_S1_S2 (p : hpt_closed_R) : (R * R) * (R * R * R) :=
    (u_closed_to_S1 (hp_u_s p), hp_polar_to_S2 (hp_lnB p) (hp_polar p)).

  (** Boundary gluing on `S^1` and sentinel poles on `S^2`:
      `u_s = 0, 1` glue at `(1, 0)`, the sign mirror `1/2` sits at `(-1, 0)`,
      and `hp_zero` / `hp_inf` sit at `(0, 0, -1)` / `(0, 0, 1)`. *)
  Theorem hpt_to_S1_S2_gluing_and_poles : forall lnB : R,
    u_closed_to_S1 0 = (1, 0) /\
    u_closed_to_S1 1 = (1, 0) /\
    u_closed_to_S1 u_sign_mirror = (-1, 0) /\
    hp_polar_to_S2 lnB hp_zero = (0, 0, -1) /\
    hp_polar_to_S2 lnB hp_inf = (0, 0, 1).
  Proof.
    intros lnB.
    destruct u_closed_to_S1_glues_endpoints as [H0 H1].
    pose proof u_closed_to_S1_sign_mirror_antipode as Hm.
    repeat split; try assumption; reflexivity.
  Qed.

  (** Every closed composite hyperplane point lands strictly on the compact
      product manifold `S^1 x S^2`. *)
  Theorem hpt_to_S1_S2_on_product : forall p : hpt_closed_R,
    let '((X1, Y1), (X2, Y2, Z2)) := hpt_to_S1_S2 p in
    X1 * X1 + Y1 * Y1 = 1 /\
    X2 * X2 + Y2 * Y2 + Z2 * Z2 = 1.
  Proof.
    intros p.
    unfold hpt_to_S1_S2.
    pose proof (u_closed_to_S1_unit_circle (hp_u_s p)) as HS1.
    destruct (u_closed_to_S1 (hp_u_s p)) as [X1 Y1].
    destruct (hp_polar p) as [| rho theta |] eqn:Hpol; simpl.
    - split; [exact HS1 | ring].
    - split; [exact HS1 |].
      set (r := exp (hp_lnB p * rho)).
      assert (Hr_pos : 0 < r) by (unfold r; apply exp_pos).
      assert (Hd_nz : r * r + 1 <> 0) by nra.
      pose proof (sin2_cos2 theta) as Hsc.
      unfold Rsqr in Hsc.
      replace (2 * r * cos theta / (r * r + 1) * (2 * r * cos theta / (r * r + 1)) +
               2 * r * sin theta / (r * r + 1) * (2 * r * sin theta / (r * r + 1)) +
               (r * r - 1) / (r * r + 1) * ((r * r - 1) / (r * r + 1)))
        with ((4 * r * r * (sin theta * sin theta + cos theta * cos theta) +
               (r * r - 1) * (r * r - 1)) / ((r * r + 1) * (r * r + 1)))
        by (field; exact Hd_nz).
      rewrite Hsc. field; exact Hd_nz.
    - split; [exact HS1 | ring].
  Qed.

  (** Rebase action on the closed polar sector: scales `rho |-> rho * lnB / lnB2`
      while keeping `theta` and the sentinel poles `hp_zero`, `hp_inf` fixed. *)
  Definition hp_polar_rebase (lnB lnB2 : R) (pol : hp_polar_closed) : hp_polar_closed :=
    match pol with
    | hp_zero => hp_zero
    | hp_inf  => hp_inf
    | hp_fin rho theta => hp_fin (rho * lnB / lnB2) theta
    end.

  Definition hp_closed_rebase (p : hpt_closed_R) (lnB2 : R) (HlnB2 : lnB2 <> 0) : hpt_closed_R :=
    {| hp_u_s        := hp_u_s p;
       hp_u_s_closed := hp_u_s_closed p;
       hp_polar      := hp_polar_rebase (hp_lnB p) lnB2 (hp_polar p);
       hp_lnB        := lnB2;
       hp_lnB_nz     := HlnB2 |}.

  (** Rebasing `lnB -> lnB2 <> 0` leaves the compact projection `hpt_to_S1_S2`
      strictly invariant. *)
  Theorem hpt_closed_rebase_invar : forall (p : hpt_closed_R) (lnB2 : R) (HlnB2 : lnB2 <> 0),
    hpt_to_S1_S2 (hp_closed_rebase p lnB2 HlnB2) = hpt_to_S1_S2 p.
  Proof.
    intros p lnB2 HlnB2.
    unfold hpt_to_S1_S2, hp_closed_rebase, hp_polar_rebase, hp_polar_to_S2; simpl.
    destruct (hp_polar p) as [| rho theta |]; try reflexivity.
    replace (lnB2 * (rho * hp_lnB p / lnB2)) with (hp_lnB p * rho)
      by (field; exact HlnB2).
    reflexivity.
  Qed.

  (** Scalar sign mirror on `hpt_closed_R`: `u_s |-> u_not_sign u_s`. *)
  Definition hp_closed_scalar_mirror (p : hpt_closed_R) : hpt_closed_R :=
    {| hp_u_s        := u_not_sign (hp_u_s p);
       hp_u_s_closed := u_not_sign_preserves_closed (hp_u_s p) (hp_u_s_closed p);
       hp_polar      := hp_polar p;
       hp_lnB        := hp_lnB p;
       hp_lnB_nz     := hp_lnB_nz p |}.

  (** Polar radial mirror on `hp_polar_closed`: swaps `hp_zero <-> hp_inf` and
      negates `rho |-> -rho`. *)
  Definition hp_polar_rad_mirror (pol : hp_polar_closed) : hp_polar_closed :=
    match pol with
    | hp_zero => hp_inf
    | hp_inf  => hp_zero
    | hp_fin rho theta => hp_fin (- rho) theta
    end.

  Definition hp_closed_polar_mirror (p : hpt_closed_R) : hpt_closed_R :=
    {| hp_u_s        := hp_u_s p;
       hp_u_s_closed := hp_u_s_closed p;
       hp_polar      := hp_polar_rad_mirror (hp_polar p);
       hp_lnB        := hp_lnB p;
       hp_lnB_nz     := hp_lnB_nz p |}.

  (** Helper: the polar radial mirror flips `Z2 |-> -Z2` on `S^2` while fixing
      `X2` and `Y2`. *)
  Lemma hp_polar_to_S2_rad_mirror : forall lnB pol,
    let '(X2, Y2, Z2) := hp_polar_to_S2 lnB pol in
    hp_polar_to_S2 lnB (hp_polar_rad_mirror pol) = (X2, Y2, - Z2).
  Proof.
    intros lnB [| rho theta |]; simpl.
    - f_equal; ring.
    - replace (lnB * - rho) with (- (lnB * rho)) by ring.
      rewrite exp_Ropp.
      set (r := exp (lnB * rho)).
      assert (Hr_pos : 0 < r) by (unfold r; apply exp_pos).
      assert (Hr_nz : r <> 0) by lra.
      assert (Hd_nz : r * r + 1 <> 0) by nra.
      assert (Hinv_nz : / r * / r + 1 <> 0).
      { assert (Hinv_pos : 0 < / r) by (apply Rinv_0_lt_compat; exact Hr_pos). nra. }
      f_equal.
      + f_equal; field; repeat split; assumption.
      + field; repeat split; assumption.
    - f_equal; ring.
  Qed.

  (** Mirror-intercept bounds & orthogonality on `S^1 x S^2`:
      1. Scalar mirror `u_s |-> u_not_sign u_s` conjugates `S^1` (`Y1 -> -Y1`),
         fixes `S^2`, and obeys `0 <= Rabs (u_s - u_sign_mirror) <= 1 / 2`.
      2. Polar radial mirror (`hp_zero <-> hp_inf`, `rho -> -rho`) flips
         `Z2 -> -Z2` on `S^2`, fixes `S^1`, and intercepts the equator
         `Z2 = 0 <-> rho = 0` (for `lnB <> 0`).
      3. Orthogonality & distinctness on `S^1 x S^2`: the two mirrors commute
         on orthogonal factors and coincide iff `Y1 = 0 /\ Z2 = 0`. *)
  Theorem hpt_closed_mirror_bounds : forall p : hpt_closed_R,
    let '((X1, Y1), (X2, Y2, Z2)) := hpt_to_S1_S2 p in
    hpt_to_S1_S2 (hp_closed_scalar_mirror p) = ((X1, - Y1), (X2, Y2, Z2)) /\
    (0 <= Rabs (hp_u_s p - u_sign_mirror) <= 1 / 2) /\
    hpt_to_S1_S2 (hp_closed_polar_mirror p) = ((X1, Y1), (X2, Y2, - Z2)) /\
    (forall rho theta,
       hp_polar p = hp_fin rho theta ->
       (Z2 = 0 <-> rho = 0)) /\
    hpt_to_S1_S2 (hp_closed_scalar_mirror (hp_closed_polar_mirror p)) =
      hpt_to_S1_S2 (hp_closed_polar_mirror (hp_closed_scalar_mirror p)) /\
    (hpt_to_S1_S2 (hp_closed_scalar_mirror p) =
       hpt_to_S1_S2 (hp_closed_polar_mirror p) <-> Y1 = 0 /\ Z2 = 0).
  Proof.
    intros p.
    unfold hpt_to_S1_S2.
    pose proof (u_closed_to_S1_not_sign_conj (hp_u_s p)) as Hconj.
    pose proof (u_closed_mirror_dist_bound (hp_u_s p) (hp_u_s_closed p)) as [Hdist _].
    pose proof (hp_polar_to_S2_rad_mirror (hp_lnB p) (hp_polar p)) as Hrad.
    destruct (u_closed_to_S1 (hp_u_s p)) as [X1 Y1] eqn:HS1.
    destruct (hp_polar_to_S2 (hp_lnB p) (hp_polar p)) as [[X2 Y2] Z2] eqn:HS2.
    simpl in Hconj.
    assert (Hsc_eq :
      (u_closed_to_S1 (hp_u_s (hp_closed_scalar_mirror p)),
       hp_polar_to_S2 (hp_lnB (hp_closed_scalar_mirror p)) (hp_polar (hp_closed_scalar_mirror p))) =
      ((X1, - Y1), (X2, Y2, Z2))).
    { simpl. rewrite Hconj, HS2. reflexivity. }
    assert (Hpl_eq :
      (u_closed_to_S1 (hp_u_s (hp_closed_polar_mirror p)),
       hp_polar_to_S2 (hp_lnB (hp_closed_polar_mirror p)) (hp_polar (hp_closed_polar_mirror p))) =
      ((X1, Y1), (X2, Y2, - Z2))).
    { simpl. rewrite HS1, Hrad. reflexivity. }
    split; [exact Hsc_eq |].
    split; [exact Hdist |].
    split; [exact Hpl_eq |].
    split.
    - intros rho theta Hpol.
      rewrite Hpol in HS2. simpl in HS2.
      injection HS2 as _ _ HZ2.
      set (r := exp (hp_lnB p * rho)) in *.
      assert (Hr_pos : 0 < r) by (unfold r; apply exp_pos).
      assert (Hd_nz : r * r + 1 <> 0) by nra.
      split.
      + intros HZ0.
        rewrite <- HZ2 in HZ0.
        assert (Hnum : r * r - 1 = 0).
        { apply (Rmult_eq_compat_r (r * r + 1)) in HZ0.
          replace ((r * r - 1) / (r * r + 1) * (r * r + 1)) with (r * r - 1) in HZ0
            by (field; exact Hd_nz).
          lra. }
        assert (Hr1 : r = 1) by nra.
        assert (Hprod : hp_lnB p * rho = 0).
        { unfold r in Hr1.
          destruct (Rtotal_order (hp_lnB p * rho) 0) as [Hlt | [Heq | Hgt]].
          - pose proof (exp_increasing (hp_lnB p * rho) 0 Hlt) as Hinc.
            rewrite exp_0 in Hinc. lra.
          - exact Heq.
          - pose proof (exp_increasing 0 (hp_lnB p * rho) Hgt) as Hinc.
            rewrite exp_0 in Hinc. lra. }
        destruct (Rmult_integral _ _ Hprod) as [HlnB0 | Hrho0].
        * exfalso. apply (hp_lnB_nz p). exact HlnB0.
        * exact Hrho0.
      + intros Hrho0. rewrite <- HZ2.
        unfold r. rewrite Hrho0.
        replace (hp_lnB p * 0) with 0 by ring.
        rewrite exp_0. field.
    - split.
      + simpl. rewrite Hconj, Hrad. reflexivity.
      + rewrite Hsc_eq, Hpl_eq. split.
        * intros Heq. injection Heq as HY HZ. lra.
        * intros [HY HZ]. rewrite HY, HZ. f_equal; f_equal; ring.
  Qed.

  (** Explicit distinctness witness: the scalar and polar mirrors are distinct
      transformations on `S^1 x S^2`. *)
  Corollary hpt_closed_mirrors_distinct :
    exists p : hpt_closed_R,
      hpt_to_S1_S2 (hp_closed_scalar_mirror p) <>
      hpt_to_S1_S2 (hp_closed_polar_mirror p).
  Proof.
    assert (Hu0 : in_unit_closed 0) by (unfold in_unit_closed; lra).
    assert (H1 : (1 : R) <> 0) by lra.
    exists {| hp_u_s := 0; hp_u_s_closed := Hu0;
              hp_polar := hp_inf; hp_lnB := 1; hp_lnB_nz := H1 |}.
    intros Heq.
    unfold hpt_to_S1_S2 in Heq; simpl in Heq.
    injection Heq as _ _ HZ. lra.
  Qed.

End ClosedCompositeHyperplaneS1S2.
