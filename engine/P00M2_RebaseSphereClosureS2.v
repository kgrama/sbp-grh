(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00M2_RebaseSphereClosureS2.v — Compact S^2 Surface Closure
    of the Continuous Rebase Cylinder.

    Submodule 3 of [P00M2_RebaseSphereClosure] (Section 7 of P00M_RebaseCylinder).
    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra.
From SBP Require Import N05_ContinuousLine N06_RebaseLine
                        P00M2_RebaseSphereClosureContinuous.

(** ========================================================================= *)
(** 7. COMPACT S^2 SURFACE CLOSURE OF THE CONTINUOUS REBASE CYLINDER          *)
(** ========================================================================= *)

Section RebaseCylinderS2Closure.
  Open Scope R_scope.

  Variables Qr lnB0 Qb lnBb Mr Mb : R.
  Hypothesis HQr   : 0 < Qr.
  Hypothesis HlnB0 : 0 < lnB0.
  Hypothesis HQb   : 0 < Qb.
  Hypothesis HlnBb : 0 < lnBb.

  Inductive rcyl_ext : Type :=
  | rcyl_zero : rcyl_ext
  | rcyl_inf  : rcyl_ext
  | rcyl_fin  : R -> R -> R -> rcyl_ext.

  Definition rcyl_ext_to_S2 (v : rcyl_ext) : R * R * R :=
    match v with
    | rcyl_zero => (0, 0, -1)
    | rcyl_inf  => (0, 0, 1)
    | rcyl_fin rho_c theta_c b =>
        let x  := rcyl_cre Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b in
        let y  := rcyl_cim Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b in
        let r2 := x * x + y * y in
        (2 * x / (r2 + 1), 2 * y / (r2 + 1), (r2 - 1) / (r2 + 1))
    end.

  Definition rcyl_ext_mirror (v : rcyl_ext) : rcyl_ext :=
    match v with
    | rcyl_zero => rcyl_inf
    | rcyl_inf  => rcyl_zero
    | rcyl_fin rho_c theta_c b => rcyl_fin (cline_reflect Mr rho_c) theta_c b
    end.

  Definition rcyl_ext_rebase (b2 : R) (v : rcyl_ext) : rcyl_ext :=
    match v with
    | rcyl_zero => rcyl_zero
    | rcyl_inf  => rcyl_inf
    | rcyl_fin rho_c theta_c b1 =>
        rcyl_fin (rebase_transport Qb lnBb Mb Mr b1 b2 rho_c) theta_c b2
    end.

  Theorem rcyl_ext_to_S2_unit_sphere : forall v : rcyl_ext,
    let '(X, Y, Z) := rcyl_ext_to_S2 v in
    X * X + Y * Y + Z * Z = 1.
  Proof.
    intros [| | rho_c theta_c b]; simpl; [ring | ring |].
    set (x := rcyl_cre Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b).
    set (y := rcyl_cim Qr lnB0 Qb lnBb Mr Mb rho_c theta_c b).
    assert (Hden : x * x + y * y + 1 <> 0) by nra.
    field; exact Hden.
  Qed.

  Theorem rcyl_ext_rebase_preserves_S2 : forall b2 (v : rcyl_ext),
    rcyl_ext_to_S2 (rcyl_ext_rebase b2 v) = rcyl_ext_to_S2 v.
  Proof.
    intros b2 [| | rho_c theta_c b1]; [reflexivity | reflexivity |].
    simpl.
    destruct (rcyl_transport_preserves_complex Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 b1 b2 rho_c theta_c)
      as [_ [Hre Him]].
    rewrite Hre, Him. reflexivity.
  Qed.

  Theorem rcyl_ext_mirror_flips_Z : forall v : rcyl_ext,
    let '(X, Y, Z) := rcyl_ext_to_S2 v in
    rcyl_ext_to_S2 (rcyl_ext_mirror v) = (X, Y, - Z).
  Proof.
    intros [| | rho_c theta_c b]; simpl.
    - f_equal; ring.
    - reflexivity.
    - destruct (rcyl_continuous_ops_same_base Qr lnB0 Qb lnBb Mr Mb HQr HlnB0 b rho_c rho_c theta_c theta_c 1)
        as [_ [_ [Hinv _]]].
      unfold rcyl_cre, rcyl_cim.
      rewrite Hinv.
      set (m := rcyl_cmag Qr lnB0 Qb lnBb Mr Mb rho_c b).
      assert (Hm_pos : 0 < m).
      { unfold m, rcyl_cmag. apply cval_exp_pos. }
      assert (Hsc : cos theta_c * cos theta_c + sin theta_c * sin theta_c = 1).
      { rewrite Rplus_comm; apply sin2_cos2. }
      assert (Hr2 : m * cos theta_c * (m * cos theta_c) + m * sin theta_c * (m * sin theta_c) = m * m).
      { replace (m * cos theta_c * (m * cos theta_c) + m * sin theta_c * (m * sin theta_c))
          with (m * m * (cos theta_c * cos theta_c + sin theta_c * sin theta_c)) by ring.
        rewrite Hsc; ring. }
      assert (Hr2' : / m * cos theta_c * (/ m * cos theta_c) + / m * sin theta_c * (/ m * sin theta_c) = / (m * m)).
      { replace (/ m * cos theta_c * (/ m * cos theta_c) + / m * sin theta_c * (/ m * sin theta_c))
          with (/ m * / m * (cos theta_c * cos theta_c + sin theta_c * sin theta_c)) by ring.
        rewrite Hsc, Rmult_1_r, <- Rinv_mult. reflexivity. }
      rewrite Hr2, Hr2'.
      f_equal; [f_equal |]; field; nra.
  Qed.

End RebaseCylinderS2Closure.
