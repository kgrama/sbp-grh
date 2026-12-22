(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00K_GrayPolarCylinder.v — The Gray-Coded SBP Polar Mirror Cylinder,
    composed from N04_GrayLine and P00J_PolarMirrorCylinder (L_rho x S^1_theta).

    Re-export facade for:
      - [P00K_GrayPolarCylinderCore]: bit-plane/half-space helpers,
        [cyl_gray_encode]/[cyl_gray_decode], Gray polar symmetries,
        [packed_gray_recip_is_2bit_xor], and the 32-bit sanity check.
      - [P00K_GrayPolarCylinderIntercepts]: radial and phase mirror
        intercept bounds, bit-plane orthogonality, and finite-cylinder
        intercept sandwich bounds.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From SBP Require Import P00_NumberLine P00J_PolarMirrorCylinder.
From SBP Require Export N04_GrayLine
                        P00K_GrayPolarCylinderCore
                        P00K_GrayPolarCylinderIntercepts.

(* Preserve canonical Theorem declaration for card-referenced anchor. *)
Section GrayPolarCylinderAnchor.
  Open Scope Z_scope.

  Variables Wr_n Wt_n : nat.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Theorem packed_gray_recip_is_2bit_xor : forall p,
    is_cyl_code Wr Wt p ->
    Z.lxor (2 ^ (Wr + Wt - 1) + 2 ^ (Wt - 1)) (pack_polar Wt (cyl_gray_encode p)) =
      pack_polar Wt (cyl_gray_encode (cyl_not_recip Wr Wt p)).
  Proof.
    exact (P00K_GrayPolarCylinderCore.packed_gray_recip_is_2bit_xor Wr_n Wt_n HWr HWt).
  Qed.
End GrayPolarCylinderAnchor.
