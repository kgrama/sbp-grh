(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87i_DiscreteCylinderBridge.v — Row 7 W-Bit Discrete Cylinder Bridge
    (`cx_word`, `cx_rho`, `cx_theta`) onto `P00R` and the P87 Zeta/Eta Theorems
    (P87 composed analysis series).

    Singular file closing Row 7 of `proof/critique.md`: lifts any W-bit discrete
    SBP cylinder word `w = cx_word Wt (cx_rho Wt w) (cx_theta Wt w)` from
    `N07_ComplexLine` directly into `P00R_CylinderEquivalence.cyl_val` and the
    critical-strip cylinder chart `P87e_CylinderEta.cyl_to_strip`:
      1. `cx_word_to_cyl_decode`: exact match with `(cx_re, cx_im)`.
      2. `cx_word_decode_eq_iff`: exact `P00R.cyl_equiv` iff for W-bit words.
      3. `cx_word_eta_exists_in_strip`: Row 1 (`eta_partial` convergence) on W-bit words.
      4. `cx_word_eta_zero_mirror_sym`: Row 3 (mirror symmetry of zeros) on W-bit words.
      5. `cx_word_eta_nonzero_low_height`: low-height zero-free band on W-bit words.
      6. `cx_word_zeta_341_ge_1`: 3-4-1 Euler-product positivity on W-bit words.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Reals Lra Lia.
From SBP Require Import N01_SignMirrorLine N02_RadialLogLine
                        N05_ContinuousLine N07_ComplexLine
                        P00J_PolarMirrorCylinder P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87e_CylinderEta
                        P87g_LowHeightZeroFree P87h_EulerPhasePositivity.

Open Scope R_scope.

Definition cx_rho_cont (Q lnB : R) (Wr Wt w : Z) : R :=
  lnB * (IZR (cx_rho Wt w) - IZR (Hr Wr) + / 2) / Q.

Definition cx_word_to_cyl (Q lnB : R) (Wr Wt w : Z) : cyl_val :=
  cyl_finite (cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w).

Definition cx_word_to_strip (Q lnB : R) (Wr Wt w : Z) : C :=
  cyl_to_strip (cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w).

(** 1. Exact decode equality between `P00R.cyl_decode` and `N07.cx_re`/`cx_im`. *)
Theorem cx_word_to_cyl_decode : forall Q lnB Wr Wt w,
  0 < Q -> 0 < lnB ->
  cyl_decode (cx_word_to_cyl Q lnB Wr Wt w) =
    (cx_re Q lnB Wr Wt w, cx_im Q lnB Wr Wt w).
Proof.
  intros Q lnB Wr Wt w HQ Hln.
  destruct (ccx_extends_discrete (IZR (Hr Wr)) (Q / lnB) Q lnB Wr Wt w HQ Hln
              eq_refl eq_refl) as [Hre Him].
  rewrite <- Hre, <- Him.
  unfold cx_word_to_cyl, cx_rho_cont, cyl_decode, ccx_re, ccx_im, cval_exp.
  replace ((lnB * (IZR (cx_rho Wt w) - IZR (Hr Wr) + / 2) / Q - 0) / 1)
    with ((IZR (cx_rho Wt w) + / 2 - IZR (Hr Wr)) / (Q / lnB)) by (field; lra).
  reflexivity.
Qed.

(** 2. Two W-bit cylinder words decode identically iff their `P00R` cylinders are `cyl_equiv`. *)
Theorem cx_word_decode_eq_iff : forall Q lnB Wr Wt w1 w2,
  0 < Q -> 0 < lnB ->
  cyl_equiv (cx_word_to_cyl Q lnB Wr Wt w1) (cx_word_to_cyl Q lnB Wr Wt w2) <->
    (cx_re Q lnB Wr Wt w1, cx_im Q lnB Wr Wt w1) =
    (cx_re Q lnB Wr Wt w2, cx_im Q lnB Wr Wt w2).
Proof.
  intros Q lnB Wr Wt w1 w2 HQ Hln.
  rewrite <- !(cx_word_to_cyl_decode Q lnB Wr Wt _ HQ Hln).
  apply cyl_equiv_iff_decode_eq.
Qed.

(** 3. Row 1 on W-bit words: `eta_partial` converges for every W-bit strip word. *)
Theorem cx_word_eta_exists_in_strip : forall Q lnB Wr Wt w,
  - (1 / 2) < cx_rho_cont Q lnB Wr Wt w < 1 / 2 ->
  exists E : C, c_lim (eta_partial (cx_word_to_strip Q lnB Wr Wt w)) E.
Proof.
  intros Q lnB Wr Wt w Hrho.
  apply eta_converges_re_pos.
  unfold cx_word_to_strip, cyl_to_strip, u_sign_mirror; cbn [fst]; lra.
Qed.

(** 4. Row 3 on W-bit words: radial mirror symmetry of `.zero` sentinels. *)
Theorem cx_word_eta_zero_mirror_sym : forall Q lnB Wr Wt w,
  - (1 / 2) < cx_rho_cont Q lnB Wr Wt w < 1 / 2 ->
  (cyl_eta_has_val (cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w) cyl_zero <->
   cyl_eta_has_val (- cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w) cyl_zero).
Proof.
  intros Q lnB Wr Wt w Hrho.
  apply cyl_eta_zero_rad_flip; exact Hrho.
Qed.

(** 5. Low-height zero-free band on W-bit cylinder words (`|cx_ang Wt w| <= 3`). *)
Theorem cx_word_eta_nonzero_low_height : forall Q lnB Wr Wt w,
  - (1 / 2) < cx_rho_cont Q lnB Wr Wt w < 1 / 2 ->
  Rabs (cx_ang Wt w) <= 3 ->
  ~ cyl_eta_has_val (cx_rho_cont Q lnB Wr Wt w) (cx_ang Wt w) cyl_zero.
Proof.
  intros Q lnB Wr Wt w Hrho Hang.
  exact (cyl_eta_nonzero_low_height _ _ Hrho Hang).
Qed.

(** 6. 3-4-1 Euler-product positivity directly at any W-bit cylinder word with `rho > 1/2`. *)
Theorem cx_word_zeta_341_ge_1 : forall Q lnB Wr Wt w Z0 Z1 Z2,
  1 / 2 < cx_rho_cont Q lnB Wr Wt w ->
  let sg := fst (cx_word_to_strip Q lnB Wr Wt w) in
  let th := snd (cx_word_to_strip Q lnB Wr Wt w) in
  c_lim (zeta_partial (sg, 0)) Z0 ->
  c_lim (zeta_partial (sg, th)) Z1 ->
  c_lim (zeta_partial (sg, 2 * th)) Z2 ->
  1 <= pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2.
Proof.
  intros Q lnB Wr Wt w Z0 Z1 Z2 Hrho sg th HZ0 HZ1 HZ2.
  apply (zeta_341_ge_1 sg th Z0 Z1 Z2); [| exact HZ0 | exact HZ1 | exact HZ2].
  unfold sg, cx_word_to_strip, cyl_to_strip, u_sign_mirror; cbn [fst]; lra.
Qed.
