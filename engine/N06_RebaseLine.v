(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N06_RebaseLine.v — The standalone 1D SBP Rebase Number Line L_beta.
    A Wb-bit SBP number line representing positive base-scale factors
    alpha(beta) = ln(B) / ln(B0) > 0 about the virtual identity-rebase mirror
    alpha = 1 at Hb - 1/2 (Hb = 2^(Wb - 1), Fb = 2^Wb).

    Follows the same standalone 1D line pattern as P00_NumberLine.v, ready to
    be composed with any SBP line, plane (P00H/P00I), or cylinder (P00J/P00K):

      1. Topology & Partition of L_beta (Section 1):
         - 4 sentinels: 0 (zero), 1 (-inf), Fb - 2 (+inf), Fb - 1 (NaN).
         - Fine/contracted half  (2 <= beta <= Hb - 1, MSB = 0): 0 < alpha < 1 (B < B0).
         - Coarse/expanded half  (Hb <= beta <= Fb - 3, MSB = 1): alpha > 1 (B > B0).
         - Virtual identity-rebase mirror alpha = 1 at Hb - 1/2: no code sits on it;
           doubled displacement `disp2 Hb beta` is always odd, flanked by (Hb - 1, Hb).
         - Exact state accounting: 4 + (Hb - 2) + (Hb - 2) = Fb.

      2. Carry-Free Rebase Inversion & Native P00E/P00G Group Ops (Section 2):
         - Bitwise NOT `not_rebase Wb b := not_sign Wb b` is an involutive,
           carry-free Wb-wire inverter swapping fine <-> coarse bases.
         - Native P00E rebase algebra about any anchor Mb:
             * `rebase_compose Mb b1 b2` = `line_add Mb b1 b2`   (alpha1 * alpha2)
             * `rebase_ratio   Mb b1 b2` = `line_sub Mb b1 b2`   (alpha1 / alpha2)
             * `rebase_inv     Mb b`     = `line_reflect Mb b`   (1 / alpha)
             * `rebase_pow     Mb n b`   = `line_scale Mb n b`   (alpha^n)
         - Satisfies `P00G.native_ops` in the multiplicative log domain (R>0, *, 1, /)
           and `line_integrate` compounds base scale geometrically.

      3. Real Base-Scale Semantics & Action on an SBP Line (Section 3):
         - Midpoint rebase scale `rebase_alpha Qb lnBb Wb beta = geo Qb lnBb (beta - Hb + 1/2)`.
         - Effective log-base `rebase_lnB lnB0 Qb lnBb Wb beta = lnB0 * rebase_alpha ...`.
         - Exact 0-ULP inverse-rebase theorem:
             `rebase_alpha (not_rebase Wb beta) = / rebase_alpha beta`.
         - Power-law action on geometric readings and linear homogeneity on offset
           readings (`P00F.rebase_preserves_offset_reading`), fixing the unit mirror
           (`geo(0) = 1`).

      4. Gray-Coded Rebase Number Line (Section 4):
         - Exact round-trip `gray_decode` / `gray_encode` on [0, Fb).
         - 1-bit step adjacency along L_beta, including across the virtual alpha = 1
           mirror from Hb - 1 to Hb.
         - Rebase inversion `not_rebase Wb` in Gray space is a SINGLE 1-bit MSB flip
           (`not_msb Wb`).

      5. Continuous Rebase Number Line & Value-Preserving Transport (Section 5):
         - Continuous base-scale chart `calpha` / `cenc_alpha` (P00L bridge).
         - Exact value-preserving rebase transport `rebase_transport_line Mr b1 b2 x`
           via `P00L.cline_scale`: changing base from b1 to b2 while scaling
           displacement by `calpha b1 / calpha b2` preserves geometric values
           identically, forms a transitive group action across bases, fixes the
           mirror Mr, and commutes with reflection.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains
                        N01_SignMirrorLine N04_GrayLine N05_ContinuousLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. TOPOLOGY, PARTITION & VIRTUAL IDENTITY-REBASE MIRROR OF L_beta         *)
(** ========================================================================= *)

Section RebaseLineTopology.

  Variable Wb : Z.
  Hypothesis HWb : 3 <= Wb.

  Definition Hb : Z := 2 ^ (Wb - 1).
  Definition Fb : Z := 2 ^ Wb.

  Lemma Hb_ge_4 : 4 <= Hb.
  Proof using HWb.
    unfold Hb. change 4 with (2 ^ 2). apply Z.pow_le_mono_r; lia.
  Qed.

  Lemma Fb_is_full_Hb : Fb = full Hb.
  Proof using HWb.
    unfold Fb, Hb, full.
    replace Wb with (Z.succ (Wb - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. ring.
  Qed.

  Lemma Fb_pos : 0 < Fb.
  Proof using HWb. pose proof Hb_ge_4. pose proof Fb_is_full_Hb. unfold full in *. lia. Qed.

  (** Code classes on the rebase number line L_beta:
        - fine   : 2 <= b <= Hb - 1       (0 < alpha < 1, finer base than B0)
        - coarse : Hb <= b <= Fb - 3      (alpha > 1, coarser base than B0)
        - sent   : 0, 1, Fb - 2, Fb - 1   (unsigned/infinite sentinels) *)
  Definition is_rebase_code     (b : Z) : Prop := 0 <= b < Fb.
  Definition is_rebase_fine     (b : Z) : Prop := is_finite_neg Hb b.
  Definition is_rebase_coarse   (b : Z) : Prop := is_finite_pos Hb b.
  Definition is_rebase_finite   (b : Z) : Prop := is_finite_line Hb b.
  Definition is_rebase_sentinel (b : Z) : Prop := is_sentinel Hb b.

  Definition rebase_flank_fine   : Z := c_smallest_neg Hb.
  Definition rebase_flank_coarse : Z := c_smallest_pos Hb.

  Theorem rebase_line_partition : forall b,
    is_rebase_code b ->
    is_rebase_sentinel b \/ is_rebase_fine b \/ is_rebase_coarse b.
  Proof.
    intros b Hb_c.
    apply line_partition.
    unfold is_code, is_rebase_code in *. pose proof Fb_is_full_Hb. lia.
  Qed.

  Theorem rebase_finite_not_sentinel : forall b,
    is_rebase_finite b -> ~ is_rebase_sentinel b.
  Proof.
    intros b Hf. exact (finite_not_sentinel Hb Hb_ge_4 b Hf).
  Qed.

  Theorem rebase_fine_not_coarse : forall b,
    is_rebase_fine b -> ~ is_rebase_coarse b.
  Proof.
    intros b Hf. exact (finite_neg_not_pos Hb b Hf).
  Qed.

  Theorem rebase_state_accounting :
    let fine_card   := Hb - 2 in
    let coarse_card := Hb - 2 in
    0 < fine_card /\
    fine_card = coarse_card /\
    4 + fine_card + coarse_card = Fb.
  Proof.
    pose proof Hb_ge_4. pose proof Fb_is_full_Hb. unfold full in *.
    repeat split; lia.
  Qed.

  (** Virtual Identity-Rebase Mirror Theorem (alpha = 1 at Hb - 1/2):
      No code sits on the identity mirror; doubled displacement is always odd,
      and the flanking pair `(Hb - 1, Hb)` sits at `(-1, +1)`. *)
  Theorem rebase_identity_mirror_virtual : forall b,
    disp2 Hb b <> 0 /\
    Z.odd (disp2 Hb b) = true /\
    disp2 Hb rebase_flank_fine = -1 /\
    disp2 Hb rebase_flank_coarse = 1.
  Proof.
    intros b.
    pose proof (disp2_flanking Hb) as [Hfn Hfp].
    unfold disp2, full, rebase_flank_fine, rebase_flank_coarse in *.
    assert (Eb : 2 * b - (2 * Hb - 1) = 2 * (b - Hb) + 1) by ring.
    rewrite Eb.
    repeat split; try lia; try assumption.
    rewrite Z.odd_add, Z.odd_mul. reflexivity.
  Qed.

End RebaseLineTopology.

(** ========================================================================= *)
(** 2. CARRY-FREE REBASE INVERSION & NATIVE P00E/P00G REBASE ALGEBRA          *)
(** ========================================================================= *)

(** Carry-free bitwise NOT rebase inversion: alpha |-> 1 / alpha. *)
Definition not_rebase (Wb b : Z) : Z := not_sign Wb b.

Theorem not_rebase_involutive : forall Wb b,
  not_rebase Wb (not_rebase Wb b) = b.
Proof.
  intros Wb b. unfold not_rebase, not_sign. apply sbp_not_involutive.
Qed.

Theorem not_rebase_preserves_code : forall Wb b,
  3 <= Wb -> is_rebase_code Wb b -> is_rebase_code Wb (not_rebase Wb b).
Proof.
  intros Wb b HWb Hb_c. unfold is_rebase_code, not_rebase, not_sign, Fb in *.
  apply sbp_not_preserves_word_range; lia.
Qed.

Theorem not_rebase_swaps_fine_coarse : forall Wb b,
  3 <= Wb -> is_rebase_finite Wb b ->
  is_rebase_finite Wb (not_rebase Wb b) /\
  (is_rebase_fine Wb b <-> is_rebase_coarse Wb (not_rebase Wb b)).
Proof.
  intros Wb b HWb Hfb.
  pose proof (Hb_ge_4 Wb HWb) as H4.
  pose proof (Fb_is_full_Hb Wb HWb) as Hfull.
  apply (proj1 (is_finite_line_bounds (Hb Wb) b H4)) in Hfb.
  assert (Hnot : not_rebase Wb b = 2 ^ Wb - 1 - b)
    by (unfold not_rebase, not_sign; apply sbp_not_is_complement; unfold Fb, full in *; lia).
  split.
  - apply (proj2 (is_finite_line_bounds (Hb Wb) (not_rebase Wb b) H4)).
    unfold Fb, full in *. lia.
  - unfold is_rebase_fine, is_rebase_coarse, is_finite_neg, is_finite_pos, Fb, full in *.
    rewrite Hnot. split; lia.
Qed.

Theorem not_rebase_flips_msb : forall Wb b,
  1 <= Wb ->
  Z.testbit (not_rebase Wb b) (Wb - 1) = negb (Z.testbit b (Wb - 1)).
Proof.
  intros Wb b HWb. unfold not_rebase, not_sign. apply sbp_not_bit; lia.
Qed.

(** Native P00E rebase operations on L_beta about any anchor Mb: *)
Definition rebase_compose (Mb b1 b2 : Z) : Z := line_add Mb b1 b2.
Definition rebase_ratio   (Mb b1 b2 : Z) : Z := line_sub Mb b1 b2.
Definition rebase_inv     (Mb b : Z)     : Z := line_reflect Mb b.
Definition rebase_pow     (Mb : Z) (n : nat) (b : Z) : Z := line_scale Mb n b.

Theorem rebase_compose_laws : forall Mb b1 b2 b3,
  rebase_compose Mb b1 b2 = rebase_compose Mb b2 b1 /\
  rebase_compose Mb (rebase_compose Mb b1 b2) b3 =
    rebase_compose Mb b1 (rebase_compose Mb b2 b3) /\
  rebase_compose Mb b1 Mb = b1 /\
  rebase_ratio Mb (rebase_compose Mb b1 b2) b2 = b1 /\
  rebase_inv Mb (rebase_inv Mb b1) = b1 /\
  rebase_ratio Mb b1 b2 = rebase_compose Mb b1 (rebase_inv Mb b2).
Proof.
  intros Mb b1 b2 b3.
  unfold rebase_compose, rebase_ratio, rebase_inv.
  repeat split.
  - apply line_add_comm.
  - apply line_add_assoc.
  - apply line_add_id_r.
  - apply line_add_sub_cancel.
  - apply line_reflect_involutive.
  - apply line_sub_is_add_reflect.
Qed.

(** P00G native log-domain group laws & geometric compounding under line_integrate. *)
Theorem rebase_line_native_log_ops : forall Qb lnBb,
  (0 < Qb)%R ->
  native_ops R Rmult 1%R Rinv (rd_log Qb lnBb).
Proof.
  intros Qb lnBb HQb. exact (log_offsets_native Qb lnBb HQb).
Qed.

Theorem rebase_line_integrate_compounds : forall Qb lnBb,
  (0 < Qb)%R ->
  forall b k,
    rd_log Qb lnBb (line_integrate b k) =
      (rd_log Qb lnBb b * pow (rd_log Qb lnBb 1) k)%R.
Proof.
  intros Qb lnBb HQb b k.
  destruct (integral_switches_domains Qb lnBb 1 HQb ltac:(lia) b k) as [Hlog _].
  exact Hlog.
Qed.

(** ========================================================================= *)
(** 3. REAL BASE-SCALE SEMANTICS & ACTION ON AN SBP LINE                      *)
(** ========================================================================= *)

Section RebaseLineSemantics.

  Local Open Scope R_scope.

  Variables Qb lnBb : R.
  Hypothesis HQb : 0 < Qb.

  Variable Wb : Z.
  Hypothesis HWb : (3 <= Wb)%Z.

  (** Midpoint rebase scale factor alpha(beta) > 0 about virtual mirror Hb - 1/2. *)
  Definition rebase_alpha (beta : Z) : R :=
    geo Qb lnBb (IZR (beta - Hb Wb) + / 2).

  (** Effective log-base given reference log-base lnB0 > 0. *)
  Definition rebase_lnB (lnB0 : R) (beta : Z) : R :=
    lnB0 * rebase_alpha beta.

  Lemma rebase_alpha_pos : forall beta, 0 < rebase_alpha beta.
  Proof. intros beta. unfold rebase_alpha, geo. apply exp_pos. Qed.

  Lemma rebase_lnB_pos : forall lnB0 beta, 0 < lnB0 -> 0 < rebase_lnB lnB0 beta.
  Proof.
    intros lnB0 beta HB0. unfold rebase_lnB.
    apply Rmult_lt_0_compat; [exact HB0 | apply rebase_alpha_pos].
  Qed.

  (** Strict monotonicity of rebase_alpha when lnBb > 0:
      fine codes have alpha < 1, coarse codes have alpha > 1. *)
  Theorem rebase_alpha_strict_mono : forall b1 b2,
    0 < lnBb -> (b1 < b2)%Z ->
    rebase_alpha b1 < rebase_alpha b2.
  Proof.
    intros b1 b2 Hln Hlt. unfold rebase_alpha, geo.
    apply exp_increasing.
    assert (Hiz : IZR (b1 - Hb Wb) < IZR (b2 - Hb Wb)) by (apply IZR_lt; lia).
    unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HQb | nra].
  Qed.

  Theorem rebase_fine_lt_one_coarse_gt_one : forall b,
    0 < lnBb ->
    (is_rebase_fine Wb b -> rebase_alpha b < 1) /\
    (is_rebase_coarse Wb b -> 1 < rebase_alpha b).
  Proof.
    intros b Hln. unfold rebase_alpha, geo. split; intros H.
    - unfold is_rebase_fine, is_finite_neg in H.
      rewrite <- exp_0. apply exp_increasing.
      assert (Hle : IZR (b - Hb Wb) <= -1)
        by (replace (-1) with (IZR (-1)) by reflexivity; apply IZR_le; lia).
      unfold Rdiv.
      replace 0 with (0 * / Qb) by ring.
      apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HQb | nra].
    - unfold is_rebase_coarse, is_finite_pos in H.
      rewrite <- exp_0. apply exp_increasing.
      assert (Hge : 0 <= IZR (b - Hb Wb))
        by (replace 0 with (IZR 0) by reflexivity; apply IZR_le; lia).
      unfold Rdiv.
      replace 0 with (0 * / Qb) by ring.
      apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HQb | nra].
  Qed.

  (** Exact 0-ULP Inverse-Rebase Theorem:
      Bitwise NOT `not_rebase Wb` inverts the base-scale factor identically! *)
  Theorem not_rebase_is_exact_inverse : forall beta,
    is_rebase_code Wb beta ->
    rebase_alpha (not_rebase Wb beta) = / rebase_alpha beta.
  Proof.
    intros beta Hb_c.
    unfold is_rebase_code, not_rebase, not_sign in *.
    pose proof (Fb_is_full_Hb Wb HWb) as Hfull. unfold Fb, full in *.
    rewrite (sbp_not_is_complement Wb beta) by lia.
    unfold rebase_alpha, geo.
    rewrite <- exp_Ropp. f_equal.
    replace (2 ^ Wb - 1 - beta - Hb Wb)%Z with (- (beta - Hb Wb) - 1)%Z by lia.
    rewrite minus_IZR, opp_IZR. field. lra.
  Qed.

  (** Action of L_beta on any SBP line's geometric and offset readings (P00F):
        - Geometric reading: raises base-B0 value to the power alpha(beta).
        - Offset reading: scales linearly by alpha(beta) (no exp/ln evaluated).
        - Unit mirror (d = 0): invariant under every rebase beta. *)
  Theorem rebase_action_on_readings : forall Qr lnB0 d beta,
    0 < Qr ->
    geo Qr (rebase_lnB lnB0 beta) d = exp (rebase_alpha beta * ln (geo Qr lnB0 d)) /\
    off Qr (rebase_lnB lnB0 beta) d = rebase_alpha beta * off Qr lnB0 d /\
    off Qr (rebase_lnB lnB0 beta) d = off Qr lnB0 (rebase_alpha beta * d) /\
    geo Qr (rebase_lnB lnB0 beta) 0 = 1.
  Proof.
    intros Qr lnB0 d beta HQr.
    unfold rebase_lnB, geo, off.
    repeat split.
    - rewrite ln_exp. f_equal. field. lra.
    - field. lra.
    - field. lra.
    - replace (lnB0 * rebase_alpha beta * 0 / Qr) with 0 by (field; lra).
      apply exp_0.
  Qed.

End RebaseLineSemantics.

(** ========================================================================= *)
(** 4. GRAY-CODED REBASE NUMBER LINE (1-BIT ADJACENCY & 1-BIT MSB INVERSION)  *)
(** ========================================================================= *)

Section GrayRebaseLine.
  Open Scope Z_scope.

  Variable Wb_n : nat.
  Let Wb : Z := Z.of_nat Wb_n.
  Hypothesis HWb : 3 <= Wb.

  Theorem rebase_gray_decode_encode : forall b,
    is_rebase_code Wb b ->
    gray_decode Wb_n (gray_encode b) = b.
  Proof.
    intros b Hb_c. unfold is_rebase_code, Fb in Hb_c.
    apply gray_decode_encode; exact Hb_c.
  Qed.

  Theorem rebase_gray_encode_in_range : forall b,
    is_rebase_code Wb b ->
    is_rebase_code Wb (gray_encode b).
  Proof.
    intros b Hb_c. unfold is_rebase_code, Fb in *.
    apply gray_encode_bound; lia.
  Qed.

  (** 1-bit adjacency along L_beta, including crossing the virtual alpha = 1 mirror. *)
  Theorem rebase_gray_1bit_step : forall b,
    0 <= b ->
    let d := Z.lxor (gray_encode b) (gray_encode (b + 1)) in
    d <> 0 /\ Z.land d (d - 1) = 0.
  Proof.
    intros b Hb0 d. unfold d. apply gray_encode_1bit_step; exact Hb0.
  Qed.

  (** Rebase inversion (`not_rebase Wb`) in Gray space is a SINGLE 1-BIT MSB FLIP! *)
  Theorem rebase_gray_not_is_msb_flip : forall b,
    is_rebase_code Wb b ->
    gray_encode (not_rebase Wb b) = not_msb Wb (gray_encode b).
  Proof.
    intros b Hb_c. unfold is_rebase_code, not_rebase, Fb in *.
    apply gray_not_sign_is_msb_flip; lia.
  Qed.

End GrayRebaseLine.

(** ========================================================================= *)
(** 5. CONTINUOUS REBASE NUMBER LINE & VALUE-PRESERVING TRANSPORT (P00L)      *)
(** ========================================================================= *)

Section ContinuousRebaseLine.

  Local Open Scope R_scope.

  Variables Qb lnBb Mb : R.
  Hypothesis HQb : 0 < Qb.

  (** Continuous rebase scale factor centered at real mirror Mb. *)
  Definition calpha (beta_c : R) : R := geo Qb lnBb (beta_c - Mb).

  Lemma calpha_pos : forall b, 0 < calpha b.
  Proof. intros b. unfold calpha, geo. apply exp_pos. Qed.

  Theorem calpha_mirror : calpha Mb = 1.
  Proof.
    unfold calpha, geo.
    replace (lnBb * (Mb - Mb) / Qb) with 0 by (field; lra).
    apply exp_0.
  Qed.

  Theorem calpha_compose : forall b1 b2,
    calpha (cline_add Mb b1 b2) = calpha b1 * calpha b2.
  Proof.
    intros b1 b2. unfold calpha, cline_add, geo.
    rewrite <- exp_plus. f_equal. field. lra.
  Qed.

  Theorem calpha_ratio : forall b1 b2,
    calpha (cline_sub Mb b1 b2) = calpha b1 / calpha b2.
  Proof.
    intros b1 b2. unfold calpha, cline_sub, geo, Rdiv.
    rewrite <- exp_Ropp, <- exp_plus. f_equal. field. lra.
  Qed.

  Theorem calpha_reflect : forall b,
    calpha (cline_reflect Mb b) = / calpha b.
  Proof.
    intros b. unfold calpha, cline_reflect, geo.
    rewrite <- exp_Ropp. f_equal. field. lra.
  Qed.

  (** Exact value-preserving rebase transport on any continuous SBP line
      centered at mirror Mr: moving from base b1 to base b2 scales displacement
      from Mr by `calpha b1 / calpha b2` via `P00L.cline_scale`. *)
  Definition rebase_transport (Mr b1 b2 x : R) : R :=
    cline_scale Mr (calpha b1 / calpha b2) x.

  Theorem rebase_transport_preserves_geo : forall Qr lnB0 Mr b1 b2 x,
    0 < Qr ->
    geo Qr (lnB0 * calpha b2) (rebase_transport Mr b1 b2 x - Mr) =
      geo Qr (lnB0 * calpha b1) (x - Mr).
  Proof.
    intros Qr lnB0 Mr b1 b2 x HQr.
    pose proof (calpha_pos b2) as Hb2.
    unfold rebase_transport, cline_scale, geo.
    f_equal. field. split; lra.
  Qed.

  Theorem rebase_transport_group_action : forall Mr b1 b2 b3 x,
    rebase_transport Mr b1 b1 x = x /\
    rebase_transport Mr b2 b3 (rebase_transport Mr b1 b2 x) =
      rebase_transport Mr b1 b3 x /\
    rebase_transport Mr b2 b1 (rebase_transport Mr b1 b2 x) = x /\
    rebase_transport Mr b1 b2 Mr = Mr /\
    rebase_transport Mr b1 b2 (cline_reflect Mr x) =
      cline_reflect Mr (rebase_transport Mr b1 b2 x).
  Proof.
    intros Mr b1 b2 b3 x.
    pose proof (calpha_pos b1) as H1.
    pose proof (calpha_pos b2) as H2.
    pose proof (calpha_pos b3) as H3.
    unfold rebase_transport.
    repeat split.
    - replace (calpha b1 / calpha b1) with 1 by (field; lra). apply cline_scale_one.
    - rewrite cline_scale_comp. f_equal. field; lra.
    - rewrite cline_scale_comp.
      replace (calpha b2 / calpha b1 * (calpha b1 / calpha b2)) with 1 by (field; lra).
      apply cline_scale_one.
    - unfold cline_scale. ring.
    - unfold cline_scale, cline_reflect. ring.
  Qed.

End ContinuousRebaseLine.

(** Concrete 16-bit Rebase Number Line verification via vm_compute. *)
Open Scope Z_scope.
Example p00m_rebase_line16_check :
  Hb 16 = 0x8000 /\
  Fb 16 = 0x10000 /\
  not_rebase 16 0x8000 = 0x7FFF /\
  not_rebase 16 0x7FFF = 0x8000 /\
  gray_encode (not_rebase 16 0x8000) = not_msb 16 (gray_encode 0x8000) /\
  Z.lxor (gray_encode 0x7FFF) (gray_encode 0x8000) = 0x8000.
Proof. repeat split; vm_compute; reflexivity. Qed.
