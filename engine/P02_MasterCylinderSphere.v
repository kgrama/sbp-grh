(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinderSphere.v — Riemann Sphere (S^2) Compactification of Master Cylinder

    Closing the Consolidated SBP Master Cylinder ([master_cyl]) with the two
    sentinel poles [mc_zero] (south pole, `r -> 0`) and [mc_inf] (north pole,
    `r -> +oo`) lifts every master cylinder state onto the compact unit
    2-sphere `S^2` (`P01_BaseVariantCylinder.bvcyl_ext` / `bvc_to_S2`), with
    exact 0-ULP rebase invariance and equatorial mirror symmetry.

    Zero Admitted, zero custom Axiom. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals.
From SBP Require Import P01_BaseVariantCylinder P02_MasterCylinderCore.

Open Scope R_scope.

Inductive mc_ext : Type :=
  | mc_zero : mc_ext
  | mc_fin  : master_cyl -> mc_ext
  | mc_inf  : mc_ext.

Definition mc_to_bvc_ext (v : mc_ext) : bvcyl_ext :=
  match v with
  | mc_zero  => bvc_zero
  | mc_fin m => bvc_fin (mc_bv m)
  | mc_inf   => bvc_inf
  end.

Definition mc_to_S2 (v : mc_ext) : R * R * R :=
  bvc_to_S2 (mc_to_bvc_ext v).

Definition mc_rebase_ext (lnB2 : R) (v : mc_ext) : mc_ext :=
  match v with
  | mc_zero  => mc_zero
  | mc_fin m => mc_fin (mc_rebase lnB2 m)
  | mc_inf   => mc_inf
  end.

Definition mc_mirror_ext (v : mc_ext) : mc_ext :=
  match v with
  | mc_zero  => mc_inf
  | mc_fin m => mc_fin (mc_mirror m)
  | mc_inf   => mc_zero
  end.

Lemma mc_to_bvc_ext_rebase : forall lnB2 v,
  mc_to_bvc_ext (mc_rebase_ext lnB2 v) = bvc_rebase_ext lnB2 (mc_to_bvc_ext v).
Proof.
  intros lnB2 [| m |]; reflexivity.
Qed.

Lemma mc_to_bvc_ext_mirror : forall v,
  mc_to_bvc_ext (mc_mirror_ext v) = bvc_rad_mirror_ext (mc_to_bvc_ext v).
Proof.
  intros [| m |]; reflexivity.
Qed.

Theorem mc_to_S2_unit_sphere : forall v,
  let '(X, Y, Z) := mc_to_S2 v in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros v. unfold mc_to_S2.
  exact (bvc_to_S2_unit_sphere (mc_to_bvc_ext v)).
Qed.

Theorem mc_rebase_ext_fixes_poles : forall lnB2,
  mc_rebase_ext lnB2 mc_zero = mc_zero /\
  mc_rebase_ext lnB2 mc_inf = mc_inf.
Proof.
  intros lnB2. split; reflexivity.
Qed.

Theorem mc_rebase_ext_preserves_S2 : forall lnB2 v,
  lnB2 <> 0 ->
  mc_to_S2 (mc_rebase_ext lnB2 v) = mc_to_S2 v.
Proof.
  intros lnB2 v H2. unfold mc_to_S2.
  rewrite mc_to_bvc_ext_rebase.
  exact (proj2 (bvc_rebase_ext_preserves_sphere lnB2 (mc_to_bvc_ext v) H2)).
Qed.

Theorem mc_mirror_ext_swaps_poles :
  mc_mirror_ext mc_zero = mc_inf /\
  mc_mirror_ext mc_inf = mc_zero.
Proof.
  split; reflexivity.
Qed.

Theorem mc_mirror_ext_invol : forall v,
  mc_mirror_ext (mc_mirror_ext v) = v.
Proof.
  intros [| [[r t b] W w n p] |]; simpl; [reflexivity | | reflexivity].
  unfold mc_mirror, bvcyl_mirror; cbn [mc_bv mc_W mc_w mc_n mc_p bv_rho bv_theta bv_lnB].
  f_equal; f_equal; f_equal; ring.
Qed.

Theorem mc_to_S2_equator_iff_mirror_fixed : forall m,
  bvcyl_valid (mc_bv m) ->
  let '(_, _, Z) := mc_to_S2 (mc_fin m) in
  Z = 0 <-> bv_rho (mc_bv m) = 0.
Proof.
  intros m Hbv. unfold mc_to_S2; cbn [mc_to_bvc_ext].
  exact (bvc_to_S2_equator_iff_zero_rho (mc_bv m) Hbv).
Qed.

Theorem mc_to_S2_mirror_flips_Z : forall v,
  let '(X, Y, Z) := mc_to_S2 v in
  mc_to_S2 (mc_mirror_ext v) = (X, Y, - Z).
Proof.
  intros v. unfold mc_to_S2.
  rewrite mc_to_bvc_ext_mirror.
  pose proof (bvc_to_S2_rad_mirror_flips_Z (mc_to_bvc_ext v)) as H.
  destruct (bvc_to_S2 (mc_to_bvc_ext v)) as [[X Y] Z].
  exact (proj1 H).
Qed.
