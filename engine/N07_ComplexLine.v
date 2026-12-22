(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N07_ComplexLine.v — The 1D SBP Complex Number Line L_C.

    Re-export facade for [N07_ComplexLineCore] (Sections 1-2: 1D complex
    line topology, virtual unit-circle mirror, spiral stepping, and commuting
    (Z2)^3 bitwise complex symmetry group) and [N07_ComplexLineSemantics]
    (Sections 3-5: exact 0-ULP complex semantics & rebase action, 1D Gray
    complex number line, and continuous complex number line bridge).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Reals Ranalysis1.
From SBP Require Import P00_NumberLine P00C_Integers
                        N02_RadialLogLine N03_PhaseCircleLine
                        N05_ContinuousLine N06_RebaseLine.
From SBP Require Export N07_ComplexLineCore N07_ComplexLineSemantics.

(* Preserve qualified N07_ComplexLine.<decl> resolution for HW extraction. *)
Notation cx_word := N07_ComplexLineCore.cx_word (only parsing).
Notation cx_rho := N07_ComplexLineCore.cx_rho (only parsing).
Notation cx_theta := N07_ComplexLineCore.cx_theta (only parsing).
Notation cx_recip := N07_ComplexLineCore.cx_recip (only parsing).
Notation cx_conj := N07_ComplexLineCore.cx_conj (only parsing).
Notation cx_rad := N07_ComplexLineCore.cx_rad (only parsing).
Notation cx_neg := N07_ComplexLineCore.cx_neg (only parsing).
Notation ccx_re := N07_ComplexLineSemantics.ccx_re (only parsing).
Notation ccx_im := N07_ComplexLineSemantics.ccx_im (only parsing).

(* Preserve canonical Theorem declarations for card-referenced anchors. *)
Open Scope Z_scope.

Theorem cx_word_decompose : forall Wt, 2 <= Wt ->
  forall w,
    w = cx_word Wt (cx_rho Wt w) (cx_theta Wt w) /\
    0 <= cx_theta Wt w < Ft Wt.
Proof. exact N07_ComplexLineCore.cx_word_decompose. Qed.

Theorem cx_state_accounting : forall Wr Wt, 3 <= Wr -> 2 <= Wt ->
  let disk_card := (Hr Wr - 2) * Ft Wt in
  let ext_card  := (Hr Wr - 2) * Ft Wt in
  let sent_card := 4 * Ft Wt in
  0 < disk_card /\
  disk_card = (Hc Wr Wt - 1) - 2 * Ft Wt + 1 /\
  ext_card = (Fc Wr Wt - 2 * Ft Wt - 1) - Hc Wr Wt + 1 /\
  disk_card + ext_card + sent_card = Fc Wr Wt.
Proof. exact N07_ComplexLineCore.cx_state_accounting. Qed.

Theorem cx_unit_circle_mirror_virtual : forall Wr Wt w,
  disp2 (Hc Wr Wt) w <> 0 /\ Z.odd (disp2 (Hc Wr Wt) w) = true /\
  (is_cx_disk Wr Wt w -> w < Hc Wr Wt) /\
  (is_cx_exterior Wr Wt w -> Hc Wr Wt <= w).
Proof. exact N07_ComplexLineCore.cx_unit_circle_mirror_virtual. Qed.

Theorem cx_spiral_step : forall Wt, 2 <= Wt ->
  forall w,
    (cx_theta Wt w < Ft Wt - 1 ->
       cx_rho Wt (w + 1) = cx_rho Wt w /\
       cx_theta Wt (w + 1) = cx_theta Wt w + 1) /\
    (cx_theta Wt w = Ft Wt - 1 ->
       cx_rho Wt (w + 1) = cx_rho Wt w + 1 /\
       cx_theta Wt (w + 1) = 0).
Proof. exact N07_ComplexLineCore.cx_spiral_step. Qed.

Theorem cx_not_boolean_group8 : forall Wr Wt w,
  1 <= Wr -> 1 <= Wt ->
  cx_recip Wr Wt (cx_recip Wr Wt w) = w /\
  cx_conj  Wt (cx_conj  Wt w) = w /\
  cx_rad   Wr Wt (cx_rad   Wr Wt w) = w /\
  cx_neg   Wt (cx_neg   Wt w) = w /\
  cx_imag  Wt (cx_imag  Wt w) = w /\
  cx_rad   Wr Wt (cx_conj  Wt w) = cx_recip Wr Wt w /\
  cx_conj  Wt (cx_rad   Wr Wt w) = cx_recip Wr Wt w /\
  cx_conj  Wt (cx_neg   Wt w) = cx_imag Wt w /\
  cx_neg   Wt (cx_conj  Wt w) = cx_imag Wt w /\
  cx_conj  Wt (cx_imag  Wt w) = cx_neg Wt w.
Proof. exact N07_ComplexLineCore.cx_not_boolean_group8. Qed.

Theorem cx_gray_1bit_spiral_step : forall w,
  0 <= w ->
  let d := Z.lxor (gray_encode w) (gray_encode (w + 1)) in
  d <> 0 /\ Z.land d (d - 1) = 0.
Proof. exact N07_ComplexLineSemantics.cx_gray_1bit_spiral_step. Qed.

Open Scope R_scope.

Theorem cx_recip_exact : forall Q lnB, 0 < Q ->
  forall Wr Wt, (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  forall w, is_cx_code Wr Wt w ->
  let m2 := cx_mag Q lnB Wr Wt w * cx_mag Q lnB Wr Wt w in
  cx_re Q lnB Wr Wt (cx_recip Wr Wt w) = cx_re Q lnB Wr Wt w / m2 /\
  cx_im Q lnB Wr Wt (cx_recip Wr Wt w) = - cx_im Q lnB Wr Wt w / m2.
Proof. exact N07_ComplexLineSemantics.cx_recip_exact. Qed.

Theorem cx_rebase_power_law : forall Q lnB, 0 < Q ->
  forall Wr Wt Qb lnBb Wb w beta,
  cyl_mag Q (rebase_lnB Qb lnBb Wb lnB beta) Wr (cx_rho Wt w) =
    exp (rebase_alpha Qb lnBb Wb beta * ln (cx_mag Q lnB Wr Wt w)).
Proof. exact N07_ComplexLineSemantics.cx_rebase_power_law. Qed.

Theorem ccx_mul_div_recip_continuous : forall Mr scale, 0 < scale ->
  forall r1 t1 r2 t2,
  ccx_re Mr scale (cline_add Mr r1 r2) (t1 + t2) =
    ccx_re Mr scale r1 t1 * ccx_re Mr scale r2 t2 -
    ccx_im Mr scale r1 t1 * ccx_im Mr scale r2 t2 /\
  ccx_im Mr scale (cline_add Mr r1 r2) (t1 + t2) =
    ccx_re Mr scale r1 t1 * ccx_im Mr scale r2 t2 +
    ccx_im Mr scale r1 t1 * ccx_re Mr scale r2 t2 /\
  ccx_re Mr scale (cline_reflect Mr r1) (- t1) =
    ccx_re Mr scale r1 t1 / (cval_exp Mr scale r1 * cval_exp Mr scale r1) /\
  ccx_im Mr scale (cline_reflect Mr r1) (- t1) =
    - ccx_im Mr scale r1 t1 / (cval_exp Mr scale r1 * cval_exp Mr scale r1) /\
  continuity_pt (fun r => ccx_re Mr scale r t1) r1.
Proof. exact N07_ComplexLineSemantics.ccx_mul_div_recip_continuous. Qed.
