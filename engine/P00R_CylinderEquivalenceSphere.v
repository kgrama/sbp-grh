(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R_CylinderEquivalenceSphere.v — Sentinel Compactification to the
    Riemann Sphere S^2 and Stereographic Projection (Section 7 of
    `P00R_CylinderEquivalence`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import N07_ComplexLine
                        P00R_CylinderEquivalenceCore
                        P00R_CylinderEquivalenceMirrors.

Open Scope R_scope.

(** ========================================================================= *)
(** 7. SENTINEL COMPACTIFICATION TO THE RIEMANN SPHERE (`S^2`)                *)
(** ========================================================================= *)

(** Closing the open polar cylinder `L_rho x S^1_theta` with the two sentinel
    poles `cs_zero` (south pole, `r -> 0`) and `cs_inf` (north pole, `r -> +oo`)
    yields the exact one-point/two-sentinel compactification isomorphic to the
    unit 2-sphere `S^2` under stereographic projection. *)

Inductive cyl_sphere_val : Type :=
  | cs_zero   : cyl_sphere_val
  | cs_finite : R -> R -> cyl_sphere_val
  | cs_inf    : cyl_sphere_val.

Definition cyl_to_sphere (v : cyl_val) : cyl_sphere_val :=
  match v with
  | cyl_zero => cs_zero
  | cyl_finite rho theta => cs_finite rho theta
  end.

Definition cs_equiv (u v : cyl_sphere_val) : Prop :=
  match u, v with
  | cs_zero, cs_zero => True
  | cs_inf, cs_inf => True
  | cs_finite r1 t1, cs_finite r2 t2 =>
      r1 = r2 /\ cos t1 = cos t2 /\ sin t1 = sin t2
  | _, _ => False
  end.

Lemma cs_equiv_refl : forall u, cs_equiv u u.
Proof. intros [| r t |]; simpl; repeat split; reflexivity. Qed.

Lemma cs_equiv_sym : forall u v, cs_equiv u v -> cs_equiv v u.
Proof.
  intros [| r1 t1 |] [| r2 t2 |] H; simpl in *; try exact H;
    destruct H as [Hr [Hc Hs]]; repeat split; symmetry; assumption.
Qed.

Lemma cs_equiv_trans : forall u v w,
  cs_equiv u v -> cs_equiv v w -> cs_equiv u w.
Proof.
  intros [| r1 t1 |] [| r2 t2 |] [| r3 t3 |] H1 H2;
    simpl in *; try contradiction; try exact I.
  destruct H1 as [Hr1 [Hc1 Hs1]], H2 as [Hr2 [Hc2 Hs2]].
  repeat split; etransitivity; eassumption.
Qed.

Lemma cyl_to_sphere_equiv_iff : forall u v,
  cs_equiv (cyl_to_sphere u) (cyl_to_sphere v) <-> cyl_equiv u v.
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; tauto.
Qed.

(** Exact Möbius inversion (`z |-> 1/z`), radial mirror (`rho |-> -rho`),
    and complex conjugation (`theta |-> -theta`) on the compactified sphere. *)

Definition cs_recip (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_inf
  | cs_inf => cs_zero
  | cs_finite rho theta => cs_finite (- rho) (- theta)
  end.

Definition cs_rad_mirror (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_inf
  | cs_inf => cs_zero
  | cs_finite rho theta => cs_finite (- rho) theta
  end.

Definition cs_conj (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_zero
  | cs_inf => cs_inf
  | cs_finite rho theta => cs_finite rho (- theta)
  end.

Theorem cs_recip_invol : forall v, cs_recip (cs_recip v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite !Ropp_involutive. reflexivity.
Qed.

Theorem cs_rad_mirror_invol : forall v, cs_rad_mirror (cs_rad_mirror v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite Ropp_involutive. reflexivity.
Qed.

Theorem cs_conj_invol : forall v, cs_conj (cs_conj v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite Ropp_involutive. reflexivity.
Qed.

Theorem cs_recip_swaps_poles :
  cs_recip cs_zero = cs_inf /\ cs_recip cs_inf = cs_zero.
Proof. split; reflexivity. Qed.

Theorem cs_recip_eq_c_inv : forall rho theta,
  cs_recip (cs_finite rho theta) = cs_finite (- rho) (- theta) /\
  cyl_decode (cyl_finite (- rho) (- theta)) =
    c_inv (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta. split; [reflexivity |].
  exact (cyl_mirrors_compose_inv rho theta).
Qed.

(** Exact stereographic projection from the compactified SBP cylinder onto
    the unit 2-sphere `S^2 subset R^3`. *)

Definition cs_to_S2 (v : cyl_sphere_val) : R * R * R :=
  match v with
  | cs_zero => (0, 0, -1)
  | cs_inf  => (0, 0, 1)
  | cs_finite rho theta =>
      let '(x, y) := cyl_decode (cyl_finite rho theta) in
      let r2 := exp (2 * rho) in
      (2 * x / (r2 + 1), 2 * y / (r2 + 1), (r2 - 1) / (r2 + 1))
  end.

Lemma exp_2_rho : forall rho, exp (2 * rho) = exp rho * exp rho.
Proof.
  intros rho. replace (2 * rho) with (rho + rho) by ring.
  exact (exp_plus rho rho).
Qed.

Theorem cs_to_S2_unit_sphere : forall v,
  let '(X, Y, Z) := cs_to_S2 v in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros [| rho theta |]; simpl; [ring | | ring].
  pose proof (exp_pos (2 * rho)) as Hpos.
  pose proof (ccx_0_1_norm2 rho theta) as Hn2.
  rewrite <- exp_2_rho in Hn2.
  set (x := ccx_re 0 1 rho theta) in *.
  set (y := ccx_im 0 1 rho theta) in *.
  set (r2 := exp (2 * rho)) in *.
  replace (2 * x / (r2 + 1) * (2 * x / (r2 + 1)) +
           2 * y / (r2 + 1) * (2 * y / (r2 + 1)) +
           (r2 - 1) / (r2 + 1) * ((r2 - 1) / (r2 + 1)))
    with ((4 * (x * x + y * y) + (r2 - 1) * (r2 - 1)) / ((r2 + 1) * (r2 + 1)))
    by (field; lra).
  rewrite Hn2. field; lra.
Qed.

Theorem cs_to_S2_equator_iff_unit_circle : forall rho theta,
  let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in
  Z = 0 <-> rho = 0.
Proof.
  intros rho theta. simpl.
  pose proof (exp_pos (2 * rho)) as Hpos.
  split.
  - intros HZ.
    assert (Hnum : exp (2 * rho) - 1 = 0).
    { apply (Rmult_eq_reg_r (/ (exp (2 * rho) + 1))); [| apply Rinv_neq_0_compat; lra].
      unfold Rdiv in HZ. lra. }
    assert (He1 : exp (2 * rho) = 1) by lra.
    assert (H2r : 2 * rho = 0).
    { rewrite <- (ln_exp (2 * rho)), He1, ln_1. reflexivity. }
    lra.
  - intros ->. replace (2 * 0) with 0 by ring. rewrite exp_0. field.
Qed.

Theorem cs_to_S2_hemisphere_bounds :
  (forall v, let '(_, _, Z) := cs_to_S2 v in -1 <= Z <= 1) /\
  (let '(_, _, Z) := cs_to_S2 cs_zero in Z = -1) /\
  (let '(_, _, Z) := cs_to_S2 cs_inf in Z = 1) /\
  (forall rho theta, rho < 0 ->
     let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in -1 < Z < 0) /\
  (forall rho theta, 0 < rho ->
     let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in 0 < Z < 1).
Proof.
  split; [| split; [| split; [| split]]].
  - intros [| rho theta |]; simpl; try lra.
    pose proof (exp_pos (2 * rho)) as Hpos.
    split.
    + unfold Rdiv. apply (Rmult_le_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_le_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
  - reflexivity.
  - reflexivity.
  - intros rho theta Hlt. simpl.
    pose proof (exp_pos (2 * rho)) as Hpos.
    assert (Hlt1 : exp (2 * rho) < 1).
    { rewrite <- exp_0. apply exp_increasing. lra. }
    split.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
  - intros rho theta Hgt. simpl.
    pose proof (exp_pos (2 * rho)) as Hpos.
    assert (Hgt1 : 1 < exp (2 * rho)).
    { rewrite <- exp_0. apply exp_increasing. lra. }
    split.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
Qed.

Theorem cs_to_S2_rad_mirror_flips_Z : forall v,
  let '(X, Y, Z) := cs_to_S2 v in
  cs_to_S2 (cs_rad_mirror v) = (X, Y, - Z) /\
  cs_to_S2 (cs_recip v) = (X, - Y, - Z).
Proof.
  intros [| rho theta |]; simpl.
  - split; (apply f_equal2; [apply f_equal2 |]); ring.
  - destruct (ccx_0_1_eval rho theta) as [Hre1 Him1].
    destruct (ccx_0_1_eval (- rho) theta) as [Hre2 Him2].
    destruct (ccx_0_1_eval (- rho) (- theta)) as [Hre3 Him3].
    rewrite Hre1, Him1, Hre2, Him2, Hre3, Him3.
    rewrite cos_neg, sin_neg.
    rewrite !exp_2_rho, exp_Ropp.
    pose proof (exp_pos rho) as Hpos.
    pose proof (Rinv_0_lt_compat (exp rho) Hpos) as Hinv.
    split; (apply f_equal2; [apply f_equal2 |]); field; repeat split; nra.
  - split; (apply f_equal2; [apply f_equal2 |]); ring.
Qed.
