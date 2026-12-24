(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02c3_PrimeComplexSpiral.v — Prime 1D Complex Spiral, Unit-Line Mirror
 *   Placement & Full Prime-Stack Rebase Coherence.
 *
 *  Lifts [N07_ComplexLine] and [N05_ContinuousLine] onto the prime polar
 *  coordinates from [P02c2_PrimePolarCylinder]:
 *    1. Single-word prime complex spiral [pcx_word]: code validity, exact
 *       decode roundtrip, and strict ordering by prime index.
 *    2. 1D Gray prime complex spiral: exact roundtrip, 1-bit MSB flip for
 *       prime reciprocal [1/z], and 1-bit spiral step.
 *    3. Unit-line mirror embedding [embed_u]: every prime sits strictly above
 *       [u_sign_mirror = 1/2], while its reciprocal sits strictly below [1/2].
 *    4. Unified prime-stack rebase coherence linking [P02b]/[P02c2] cylinder
 *       realizations to base-free [pp_to_S2], [pp_polar_re], and [pp_polar_im].
 *
 *  Zero [P85+]/[P108+] imports, zero [Admitted], zero custom [Axiom],
 *  zero [Parameter], zero [vm_compute], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N07_ComplexLine
                        P00_NumberLine P00C_Integers P00D_GrayAdder P00J_PolarMirrorCylinder
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P02c1_PrimeGrayLine
                        P02c2_PrimePolarCylinder.

(** ========================================================================= *)
(** 1. SINGLE-WORD PRIME COMPLEX SPIRAL (ON N07_ComplexLine)                  *)
(** ========================================================================= *)

Section PrimeComplexSpiral.
  Open Scope Z_scope.

  Definition pcx_word (Wr Wt : Z) (k p : nat) : Z :=
    cx_word Wt (ppolar_rad Wr k) (ppolar_phase Wt p).

  Theorem pcx_word_code_and_roundtrip :
    forall (Wr Wt : Z) (k p : nat),
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      is_cx_code Wr Wt (pcx_word Wr Wt k p) /\
      cx_rho Wt (pcx_word Wr Wt k p) = ppolar_rad Wr k /\
      cx_theta Wt (pcx_word Wr Wt k p) = ppolar_phase Wt p.
  Proof.
    intros Wr Wt k p HWr HWt Hk.
    pose proof (Fr_is_full_Hr Wr HWr) as Hfr.
    pose proof (Hr_ge_4 Wr HWr) as Hr4.
    pose proof (ppolar_phase_range Wt p HWt) as Hph.
    unfold is_phase_code in Hph.
    assert (HFt_pos : 0 < Ft Wt) by (unfold Ft; apply Z.pow_pos_nonneg; lia).
    assert (Hrad_rng : 0 <= ppolar_rad Wr k < Fr Wr)
      by (unfold ppolar_rad, full in *; lia).
    split.
    - unfold is_cx_code, pcx_word, cx_word, Fc, Wc.
      rewrite Z.pow_add_r by lia.
      fold (Fr Wr); fold (Ft Wt).
      nia.
    - unfold pcx_word.
      exact (cx_word_roundtrip Wt HWt (ppolar_rad Wr k) (ppolar_phase Wt p) Hph).
  Qed.

  Theorem pcx_word_order_by_prime_idx :
    forall (Wr Wt : Z) (k1 k2 p1 p2 : nat),
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k1 < Hr Wr - 2 ->
      0 <= Z.of_nat k2 < Hr Wr - 2 ->
      (k1 < k2)%nat ->
      pcx_word Wr Wt k1 p1 < pcx_word Wr Wt k2 p2.
  Proof.
    intros Wr Wt k1 k2 p1 p2 HWr HWt Hk1 Hk2 Hlt.
    destruct (pcx_word_code_and_roundtrip Wr Wt k1 p1 HWr HWt Hk1) as [_ [Hr1 _]].
    destruct (pcx_word_code_and_roundtrip Wr Wt k2 p2 HWr HWt Hk2) as [_ [Hr2 _]].
    apply (cx_order_by_mag Wt HWt).
    rewrite Hr1, Hr2; unfold ppolar_rad; lia.
  Qed.

  Theorem pcx_gray_1bit_recip_and_roundtrip :
    forall (Wr_n Wt_n k p : nat),
      let Wr := Z.of_nat Wr_n in
      let Wt := Z.of_nat Wt_n in
      3 <= Wr -> 2 <= Wt ->
      0 <= Z.of_nat k < Hr Wr - 2 ->
      gray_decode (Wr_n + Wt_n)%nat (gray_encode (pcx_word Wr Wt k p)) =
        pcx_word Wr Wt k p /\
      gray_encode (cx_recip Wr Wt (pcx_word Wr Wt k p)) =
        not_msb (Wr + Wt) (gray_encode (pcx_word Wr Wt k p)) /\
      (let d := Z.lxor (gray_encode (pcx_word Wr Wt k p))
                       (gray_encode (pcx_word Wr Wt k p + 1)) in
         d <> 0 /\ Z.land d (d - 1) = 0).
  Proof.
    intros Wr_n Wt_n k p Wr Wt HWr HWt Hk.
    destruct (pcx_word_code_and_roundtrip Wr Wt k p HWr HWt Hk) as [Hcode _].
    assert (Hnn : 0 <= pcx_word Wr Wt k p) by (unfold is_cx_code in Hcode; lia).
    split.
    - exact (cx_gray_decode_encode Wr_n Wt_n (pcx_word Wr Wt k p) Hcode).
    - split.
      + exact (cx_gray_recip_is_1bit_msb_flip Wr_n Wt_n HWr HWt (pcx_word Wr Wt k p) Hcode).
      + exact (cx_gray_1bit_spiral_step (pcx_word Wr Wt k p) Hnn).
  Qed.

End PrimeComplexSpiral.

(** ========================================================================= *)
(** 2. CONTINUOUS UNIT-LINE MIRROR PLACEMENT & FULL REBASE COHERENCE          *)
(** ========================================================================= *)

Section PrimeUnitMirrorAndRebase.
  Open Scope R_scope.

  Theorem pcx_embed_u_above_mirror_and_recip :
    forall (Wr Wt : Z) (k p : nat),
      (3 <= Wr)%Z -> (2 <= Wt)%Z ->
      (0 <= Z.of_nat k < Hr Wr - 2)%Z ->
      in_unit_open (embed_u (Wr + Wt) (pcx_word Wr Wt k p)) /\
      u_sign_mirror < embed_u (Wr + Wt) (pcx_word Wr Wt k p) /\
      embed_u (Wr + Wt) (cx_recip Wr Wt (pcx_word Wr Wt k p)) =
        u_not_sign (embed_u (Wr + Wt) (pcx_word Wr Wt k p)) /\
      embed_u (Wr + Wt) (cx_recip Wr Wt (pcx_word Wr Wt k p)) < u_sign_mirror.
  Proof.
    intros Wr Wt k p HWr HWt Hk.
    destruct (pcx_word_code_and_roundtrip Wr Wt k p HWr HWt Hk) as [Hcode _].
    destruct (cx_embed_u_in_open_and_recip Wr Wt (pcx_word Wr Wt k p) HWr HWt Hcode)
      as [Hopen [_ Hrec]].
    assert (Hpow_eq : (2 ^ (Wr + Wt) = 2 * (Hr Wr * Ft Wt))%Z).
    { unfold Hr, Ft.
      replace (2 * (2 ^ (Wr - 1) * 2 ^ Wt))%Z
        with (2 ^ 1 * 2 ^ (Wr - 1) * 2 ^ Wt)%Z by ring.
      rewrite <- !Z.pow_add_r by lia.
      f_equal; lia. }
    assert (Hw_ge : (Hr Wr * Ft Wt <= pcx_word Wr Wt k p)%Z).
    { unfold pcx_word, cx_word, ppolar_rad.
      pose proof (ppolar_phase_range Wt p HWt) as [Hph0 _].
      assert (HFt_pos : (0 < Ft Wt)%Z) by (unfold Ft; apply Z.pow_pos_nonneg; lia).
      nia. }
    assert (Hgt : u_sign_mirror < embed_u (Wr + Wt) (pcx_word Wr Wt k p)).
    { unfold u_sign_mirror, embed_u.
      assert (Hpow_pos : 0 < IZR (2 ^ (Wr + Wt)))
        by (apply IZR_lt, Z.pow_pos_nonneg; lia).
      assert (Hle_R : IZR (Hr Wr * Ft Wt) <= IZR (pcx_word Wr Wt k p))
        by (apply IZR_le; exact Hw_ge).
      assert (H2_eq : IZR (2 ^ (Wr + Wt)) = 2 * IZR (Hr Wr * Ft Wt))
        by (rewrite Hpow_eq, mult_IZR; reflexivity).
      apply Rmult_lt_reg_r with (r := IZR (2 ^ (Wr + Wt))); [exact Hpow_pos |].
      replace ((IZR (pcx_word Wr Wt k p) + 1 / 2) / IZR (2 ^ (Wr + Wt)) *
               IZR (2 ^ (Wr + Wt)))
        with (IZR (pcx_word Wr Wt k p) + 1 / 2) by (field; lra).
      replace (1 / 2 * IZR (2 ^ (Wr + Wt))) with (IZR (Hr Wr * Ft Wt))
        by (rewrite H2_eq; field).
      lra. }
    split; [exact Hopen |].
    split; [exact Hgt |].
    split; [exact Hrec |].
    rewrite Hrec; unfold u_not_sign, u_sign_mirror in *; lra.
  Qed.

  Theorem prime_stack_rebase_coherence :
    forall (lnB1 lnB2 : R) (p : nat) (theta : R),
      lnB1 <> 0 -> lnB2 <> 0 ->
      (1 <= p)%nat ->
      bvcyl_rebase lnB2 (pp_cyl lnB1 p) = pp_cyl lnB2 p /\
      bvc_to_S2 (bvc_fin (pp_cyl lnB1 p)) = pp_to_S2 p /\
      exp (bvcyl_inv_rho (pp_cyl lnB1 p)) * cos theta = pp_polar_re p theta /\
      exp (bvcyl_inv_rho (pp_cyl lnB1 p)) * sin theta = pp_polar_im p theta.
  Proof.
    intros lnB1 lnB2 p theta H1 H2 Hp.
    destruct (pp_polar_exact_norm_mul_and_rebase p 1%nat theta 0 Hp ltac:(lia))
      as [_ [_ [_ [Hpol _]]]].
    destruct (Hpol lnB1 H1) as [Hre Him].
    split; [exact (pp_rebase_exact lnB1 lnB2 p H1 H2) |].
    split; [exact (pp_to_S2_rebase_invariant lnB1 p H1) |].
    exact (conj Hre Him).
  Qed.

End PrimeUnitMirrorAndRebase.
