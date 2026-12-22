(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N07_ComplexLineSemantics.v — Semantics, Gray Line & Continuous Bridge for L_C.

    Analytical, Gray-coded, and continuous extensions for [N07_ComplexLine]:
      3. Exact 0-ULP Complex Semantics & Rebase Action:
         - Real/imaginary semantics for `cx_recip`, `cx_conj`, `cx_rad`,
           `cx_neg`, `cx_imag`, and `cx_rot90`
         - Rebase power-law compatibility (`cx_rebase_power_law`)
      4. Single-Word 1D Gray Complex Number Line:
         - Exact round-trip (`cx_gray_decode_encode`), 1-bit spiral steps
           (`cx_gray_1bit_spiral_step`), and 1-bit MSB flip for `1/z`
           (`cx_gray_recip_is_1bit_msb_flip`)
      5. Continuous Complex Number Line Bridge (N05_ContinuousLine):
         - Normalized `(0, 1) \ {1/2}` embedding (`cx_embed_u_in_open_and_recip`)
         - Continuous exponential chart (`ccx_re`, `ccx_im`,
           `ccx_extends_discrete`, `ccx_mul_div_recip_continuous`)

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Ranalysis1.
From SBP Require Import P00C_Integers P00D_GrayAdder P00E_NumberLineOps
                        P00F_TwoReadings
                        N01_SignMirrorLine N02_RadialLogLine N03_PhaseCircleLine
                        N04_GrayLine N05_ContinuousLine N06_RebaseLine
                        N07_ComplexLineCore.

Open Scope Z_scope.

(** ========================================================================= *)
(** 3. EXACT 0-ULP COMPLEX SEMANTICS & REBASE COMPATIBILITY                   *)
(** ========================================================================= *)

Section ComplexLineSemantics.

  Local Open Scope R_scope.

  Variables Q lnB : R.
  Hypothesis HQ : 0 < Q.

  Variables Wr Wt : Z.
  Hypothesis HWr : (3 <= Wr)%Z.
  Hypothesis HWt : (2 <= Wt)%Z.

  Definition cx_mag (w : Z) : R := cyl_mag Q lnB Wr (cx_rho Wt w).
  Definition cx_ang (w : Z) : R := cyl_ang Wt (cx_theta Wt w).
  Definition cx_re  (w : Z) : R := cx_mag w * cos (cx_ang w).
  Definition cx_im  (w : Z) : R := cx_mag w * sin (cx_ang w).

  Theorem cx_recip_exact : forall w,
    is_cx_code Wr Wt w ->
    let m2 := cx_mag w * cx_mag w in
    cx_re (cx_recip Wr Wt w) = cx_re w / m2 /\
    cx_im (cx_recip Wr Wt w) = - cx_im w / m2.
  Proof.
    intros w Hw m2.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [Hr_c Ht_c].
    destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw) as ([Hrr Hrt] & _).
    assert (Hpos : 0 < cx_mag w) by (unfold cx_mag, cyl_mag, geo; apply exp_pos).
    unfold m2, cx_re, cx_im, cx_mag, cx_ang in *.
    rewrite Hrr, Hrt.
    rewrite (rad_not_exact_reciprocal Q lnB HQ Wr HWr _ Hr_c).
    destruct (phase_not_conj_trig Wt HWt _ Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; field; lra.
  Qed.

  Theorem cx_conj_exact : forall w,
    is_cx_code Wr Wt w ->
    cx_re (cx_conj Wt w) = cx_re w /\
    cx_im (cx_conj Wt w) = - cx_im w.
  Proof.
    intros w Hw.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [_ Ht_c].
    destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw) as (_ & [Hcr Hct] & _).
    unfold cx_re, cx_im, cx_mag, cx_ang. rewrite Hcr, Hct.
    destruct (phase_not_conj_trig Wt HWt _ Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cx_rad_exact : forall w,
    is_cx_code Wr Wt w ->
    cx_mag (cx_rad Wr Wt w) = / cx_mag w /\
    cx_ang (cx_rad Wr Wt w) = cx_ang w.
  Proof.
    intros w Hw.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [Hr_c _].
    destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw) as (_ & _ & [Hrr Hrt] & _).
    unfold cx_mag, cx_ang. rewrite Hrr, Hrt.
    split; [apply (rad_not_exact_reciprocal Q lnB HQ Wr HWr _ Hr_c) | reflexivity].
  Qed.

  Theorem cx_neg_exact : forall w,
    is_cx_code Wr Wt w ->
    cx_re (cx_neg Wt w) = - cx_re w /\
    cx_im (cx_neg Wt w) = - cx_im w.
  Proof.
    intros w Hw.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [_ Ht_c].
    destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw) as (_ & _ & _ & [Hnr Hnt] & _).
    unfold cx_re, cx_im, cx_mag, cx_ang. rewrite Hnr, Hnt.
    destruct (phase_not_neg_trig Wt HWt _ Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cx_imag_exact : forall w,
    is_cx_code Wr Wt w ->
    cx_re (cx_imag Wt w) = - cx_re w /\
    cx_im (cx_imag Wt w) = cx_im w.
  Proof.
    intros w Hw.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [_ Ht_c].
    destruct (cx_symmetries_fields Wr Wt w HWr HWt Hw) as (_ & _ & _ & _ & [Hir Hit]).
    unfold cx_re, cx_im, cx_mag, cx_ang. rewrite Hir, Hit.
    destruct (phase_not_imag_trig Wt HWt _ Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  Theorem cx_rot90_exact : forall w,
    is_cx_code Wr Wt w ->
    cx_re (cx_rot90 Wt w) = - cx_im w /\
    cx_im (cx_rot90 Wt w) = cx_re w.
  Proof.
    intros w Hw.
    destruct (proj1 (cx_code_iff_fields Wr Wt HWr HWt w) Hw) as [_ Ht_c].
    assert (Hr90_b : (0 <= phase_rot90 Wt (cx_theta Wt w) < Ft Wt)%Z)
      by (unfold phase_rot90; apply Z.mod_pos_bound; apply Ft_pos_cx; lia).
    destruct (cx_word_roundtrip Wt HWt (cx_rho Wt w) _ Hr90_b) as [Hrr Hrt].
    unfold cx_re, cx_im, cx_mag, cx_ang, cx_rot90. rewrite Hrr, Hrt.
    destruct (phase_rot90_trig Wt HWt _ Ht_c) as [Hc Hs].
    rewrite Hc, Hs. split; ring.
  Qed.

  (** Rebase Compatibility (`N06_RebaseLine`):
      Rebasing L_C by `beta` from `N06_RebaseLine` raises `|z| |-> |z|^(alpha(beta))`
      while leaving phase `cx_ang` completely invariant. *)
  Theorem cx_rebase_power_law : forall Qb lnBb Wb w beta,
    cyl_mag Q (rebase_lnB Qb lnBb Wb lnB beta) Wr (cx_rho Wt w) =
      exp (rebase_alpha Qb lnBb Wb beta * ln (cx_mag w)).
  Proof.
    intros Qb lnBb Wb w beta.
    destruct (rebase_action_on_readings Qb lnBb Wb Q lnB
                (IZR (cx_rho Wt w - Hr Wr) + / 2) beta HQ) as [Hpow _].
    exact Hpow.
  Qed.

End ComplexLineSemantics.

(** ========================================================================= *)
(** 4. SINGLE-WORD 1D GRAY COMPLEX NUMBER LINE (1-BIT SPIRAL & 1-BIT 1/z!)    *)
(** ========================================================================= *)

Section GrayComplexLine.
  Open Scope Z_scope.

  Variables Wr_n Wt_n : nat.
  Let Wr : Z := Z.of_nat Wr_n.
  Let Wt : Z := Z.of_nat Wt_n.
  Let Wc_n : nat := (Wr_n + Wt_n)%nat.
  Let Wc_z : Z := Wr + Wt.
  Hypothesis HWr : 3 <= Wr.
  Hypothesis HWt : 2 <= Wt.

  Theorem cx_gray_decode_encode : forall w,
    is_cx_code Wr Wt w ->
    gray_decode Wc_n (gray_encode w) = w.
  Proof.
    intros w Hw. unfold is_cx_code, Fc, Wc in Hw.
    apply gray_decode_encode.
    unfold Wc_n. rewrite Nat2Z.inj_add. exact Hw.
  Qed.

  (** Every `+1` spiral step along L_C changes EXACTLY 1 BIT in 1D Gray space,
      including crossing the virtual unit-circle mirror |z| = 1 (Hc - 1 -> Hc)! *)
  Theorem cx_gray_1bit_spiral_step : forall w,
    0 <= w ->
    let d := Z.lxor (gray_encode w) (gray_encode (w + 1)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros w Hw d. unfold d. apply gray_encode_1bit_step; exact Hw.
  Qed.

  (** 1-BIT COMPLEX RECIPROCAL THEOREM:
      In 1D single-word Gray space `gray_encode w`, the exact 0-ULP complex
      reciprocal `z |-> 1/z` (`cx_recip`) flips ONLY ONE SINGLE BIT (the MSB)! *)
  Theorem cx_gray_recip_is_1bit_msb_flip : forall w,
    is_cx_code Wr Wt w ->
    gray_encode (cx_recip Wr Wt w) = not_msb Wc_z (gray_encode w).
  Proof.
    intros w Hw. unfold is_cx_code, Fc, Wc in Hw.
    unfold cx_recip, Wc_z.
    apply (gray_not_sign_is_msb_flip (Wr + Wt) w ltac:(lia) Hw).
  Qed.

End GrayComplexLine.

(** ========================================================================= *)
(** 5. CONTINUOUS COMPLEX NUMBER LINE BRIDGE (N05_ContinuousLine)             *)
(** ========================================================================= *)

Section ContinuousComplexLine.

  Local Open Scope R_scope.

  (** 5A. Normalized 1D Embedding `embed_u (Wr + Wt) w in (0, 1) \ {1/2}`:
          Embeds L_C directly into N05's continuous unit line, avoiding 1/2
          (|z| = 1), strictly monotone in |z|, and intertwining `cx_recip`
          with `u_not_sign` ($u \mapsto 1 - u$). *)
  Theorem cx_embed_u_in_open_and_recip : forall Wr Wt w,
    (3 <= Wr)%Z -> (2 <= Wt)%Z -> is_cx_code Wr Wt w ->
    in_unit_open (embed_u (Wr + Wt) w) /\
    embed_u (Wr + Wt) w <> u_sign_mirror /\
    embed_u (Wr + Wt) (cx_recip Wr Wt w) = u_not_sign (embed_u (Wr + Wt) w).
  Proof.
    intros Wr Wt w HWr HWt Hw. unfold is_cx_code, Fc, Wc in Hw.
    split; [| split].
    - apply embed_u_in_open; lia.
    - apply embed_u_avoids_sign_mirror; lia.
    - unfold cx_recip. apply embed_u_intertwines_not_sign; lia.
  Qed.

  (** 5B. Continuous Complex Exponential Chart via `N05.cval_exp` & `N05.cline_*` *)
  Variables Mr scale : R.
  Hypothesis Hscale : 0 < scale.

  Definition ccx_re (rho_c theta_c : R) : R := cval_exp Mr scale rho_c * cos theta_c.
  Definition ccx_im (rho_c theta_c : R) : R := cval_exp Mr scale rho_c * sin theta_c.

  Theorem ccx_extends_discrete : forall Q lnB Wr Wt w,
    0 < Q -> 0 < lnB ->
    Mr = IZR (Hr Wr) -> scale = Q / lnB ->
    ccx_re (IZR (cx_rho Wt w) + / 2) (cx_ang Wt w) = cx_re Q lnB Wr Wt w /\
    ccx_im (IZR (cx_rho Wt w) + / 2) (cx_ang Wt w) = cx_im Q lnB Wr Wt w.
  Proof.
    intros Q lnB Wr Wt w HQ Hln HMr Hsc.
    unfold ccx_re, ccx_im, cx_re, cx_im, cx_mag, cyl_mag, cval_exp, geo.
    rewrite HMr, Hsc, minus_IZR.
    assert (Heq : (IZR (cx_rho Wt w) + / 2 - IZR (Hr Wr)) / (Q / lnB) =
                  lnB * (IZR (cx_rho Wt w) - IZR (Hr Wr) + / 2) / Q)
      by (field; lra).
    rewrite Heq. split; reflexivity.
  Qed.

  Theorem ccx_mul_div_recip_continuous : forall r1 t1 r2 t2,
    ccx_re (cline_add Mr r1 r2) (t1 + t2) =
      ccx_re r1 t1 * ccx_re r2 t2 - ccx_im r1 t1 * ccx_im r2 t2 /\
    ccx_im (cline_add Mr r1 r2) (t1 + t2) =
      ccx_re r1 t1 * ccx_im r2 t2 + ccx_im r1 t1 * ccx_re r2 t2 /\
    ccx_re (cline_reflect Mr r1) (- t1) =
      ccx_re r1 t1 / (cval_exp Mr scale r1 * cval_exp Mr scale r1) /\
    ccx_im (cline_reflect Mr r1) (- t1) =
      - ccx_im r1 t1 / (cval_exp Mr scale r1 * cval_exp Mr scale r1) /\
    continuity_pt (fun r => ccx_re r t1) r1.
  Proof.
    intros r1 t1 r2 t2.
    pose proof (cval_exp_pos Mr scale r1) as Hp1.
    unfold ccx_re, ccx_im.
    rewrite (cval_exp_add Mr scale Hscale r1 r2).
    rewrite (cval_exp_reflect Mr scale Hscale r1).
    rewrite cos_plus, sin_plus, cos_neg, sin_neg.
    repeat split; try ring; try (field; lra).
    apply continuity_pt_mult.
    - apply cval_exp_continuous; exact Hscale.
    - apply continuity_pt_const. unfold constant; reflexivity.
  Qed.

End ContinuousComplexLine.

(** Concrete 32-bit (16:16) 1D Complex Number Line verification:
    - Unit-real Q1 corner `w = 0x8000_0000` (rho = 0x8000, theta = 0x0000)
    - Full-word NOT `cx_recip` = `0x7FFF_FFFF` (exact 1/z)
    - Lower-16-bit XOR `cx_conj` = `0x8000_FFFF` (exact conj z)
    - Single-bit XOR `cx_neg` = `0x8000_8000` (exact -z)
    - Spiral step `0x7FFF_FFFF + 1 = 0x8000_0000` crosses |z| = 1 in 1 bit in Gray!
    - 1D Gray reciprocal `gray_encode (cx_recip w)` flips ONLY the single MSB bit `0x8000_0000`! *)
Open Scope Z_scope.
Example n07_complex_line32_check :
  let w := cx_word 16 0x8000 0x0000 in
  w = 0x80000000 /\
  cx_recip 16 16 w = 0x7FFFFFFF /\
  cx_conj 16 w = 0x8000FFFF /\
  cx_rad 16 16 w = 0x7FFF0000 /\
  cx_neg 16 w = 0x80008000 /\
  cx_imag 16 w = 0x80007FFF /\
  cx_rot90 16 w = 0x80004000 /\
  cx_rho 16 (0x7FFFFFFF + 1) = 0x8000 /\
  cx_theta 16 (0x7FFFFFFF + 1) = 0x0000 /\
  gray_encode (cx_recip 16 16 w) = not_msb 32 (gray_encode w) /\
  Z.lxor (gray_encode 0x7FFFFFFF) (gray_encode 0x80000000) = 0x80000000.
Proof. repeat split; compute; reflexivity. Qed.
