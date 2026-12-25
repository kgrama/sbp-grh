(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * SBP_SingletonALU.v — Singleton Half-Adder and Singleton Full-Adder
      Dispatch Proofs for All N01–N33 Number-Line Wrappers.

    Proves that all number-line wrappers across [SBP_Line_Core],
    [SBP_Line_Analysis], and [SBP_Line_Algebra] (N01–N33, excluding N04)
    route through:
      - ONE singleton carry-free half-adder  (`salu_half := sbp_half_add W HW`)
      - ONE singleton carry-free full-adder  (`salu_full := sbp_full_add W HW`)
      - ONE singleton rebasing   half-adder  (`sralu_half := r_half_add W HW`)
      - ONE singleton rebasing   full-adder  (`sralu_full := r_full_add W HW`)

    Also proves the half-via-full reduction on both mirror axes (so even a
    single full-adder subsumes the half-adder at the mirror identity).

    Zero casts, zero raw Z, zero carry bits, zero shifters.
    Verified with Coq / Rocq Prover 9.1.1 (zero Admitted, zero custom Axioms). *)

From Stdlib Require Import ZArith Lia Bool.
From SBP Require Import N01_SignMirrorLine.
Require Import SBP_MirrorAdder SBP_RebasingMirrorAdder
               SBP_Line_Core SBP_Line_Analysis SBP_Line_Algebra.

Section SingletonALUProofs.

Variable W : Z.
Hypothesis HW : 4 <= W.

(** ========================================================================= *)
(** 1. SINGLETON HARDWARE INSTANCES                                           *)
(** ========================================================================= *)

Record SingletonALU : Type := mk_singleton_alu {
  salu_half : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W;
  salu_full : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpWord W;
  salu_hsub : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W;
  salu_fsub : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpWord W
}.

Definition the_alu : SingletonALU :=
  mk_singleton_alu
    (sbp_half_add W HW)
    (sbp_full_add W HW)
    (sbp_half_sub W HW)
    (sbp_full_sub W HW).

Record SingletonRebaseALU : Type := mk_singleton_ralu {
  sralu_half : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpRebased W;
  sralu_full : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpWord W -> SbpRebased W;
  sralu_hsub : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpRebased W;
  sralu_fsub : MirrorAxis -> SbpWord W -> SbpWord W -> SbpWord W -> SbpWord W -> SbpRebased W
}.

Definition the_ralu : SingletonRebaseALU :=
  mk_singleton_ralu
    (r_half_add W HW)
    (r_full_add W HW)
    (r_half_sub W HW)
    (r_full_sub W HW).

(** Convenience aliases referencing the singletons. *)
Let HA  := salu_half the_alu.
Let FA  := salu_full the_alu.
Let HS  := salu_hsub the_alu.
Let FS  := salu_fsub the_alu.
Let RHA := sralu_half the_ralu.
Let RFA := sralu_full the_ralu.
Let RHS := sralu_hsub the_ralu.
Let RFS := sralu_fsub the_ralu.

(** Half-adder reduces to the singleton full-adder at the mirror identity. *)
Theorem sign_half_via_singleton_full : forall a b : SbpWord W,
  FA AxSign a b (sw_msb W HW) = HA AxSign a b.
Proof. intros a b. exact (sign_full_add_id_c W HW a b). Qed.

Theorem mult_pos_half_via_full : forall a b : SbpWord W,
  mult_full_add_pos W HW a b (sw_one W HW) = mult_half_add_pos W HW a b.
Proof. intros a b. exact (mult_full_add_pos_id_c W HW a b). Qed.

(** ========================================================================= *)
(** 2. CORE LINES (N01–N08, EXCLUDING N04) VIA SINGLETONS                     *)
(** ========================================================================= *)

Theorem n01_via_singleton : forall a b : SbpWord W,
  n01_add W HW a b = HA AxSign a b /\
  n01_sub W HW a b = HS AxSign a b /\
  n01_mul W HW a b = HA AxMult a b /\
  n01_div W HW a b = HS AxMult a b.
Proof. repeat split; reflexivity. Qed.

Theorem n02_via_singleton : forall a b c beta : SbpWord W,
  n02_mul W HW a b = HA AxMult a b /\
  n02_div W HW a b = HS AxMult a b /\
  n02_mul3 W HW a b c = FA AxMult a b c /\
  n02_rmul W HW a b beta = RHA AxMult a b beta /\
  n02_rdiv W HW a b beta = RHS AxMult a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n03_via_singleton : forall a b c beta : SbpWord W,
  n03_add W HW a b = HA AxSign a b /\
  n03_sub W HW a b = HS AxSign a b /\
  n03_add3 W HW a b c = FA AxSign a b c /\
  n03_radd W HW a b beta = RHA AxSign a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n05_via_singleton : forall a b c beta : SbpWord W,
  n05_add W HW a b = HA AxSign a b /\
  n05_sub W HW a b = HS AxSign a b /\
  n05_radd W HW a b beta = RHA AxSign a b beta /\
  n05_rsub W HW a b beta = RHS AxSign a b beta /\
  n05_mul W HW a b = HA AxMult a b /\
  n05_div W HW a b = HS AxMult a b /\
  n05_scale W HW a b c = FA AxMult a b c.
Proof. repeat split; reflexivity. Qed.

Theorem n06_via_singleton : forall a b c beta : SbpWord W,
  n06_compose W HW a b = HA AxSign a b /\
  n06_ratio W HW a b = HS AxSign a b /\
  n06_compose3 W HW a b c = FA AxSign a b c /\
  n06_rcompose W HW a b beta = RHA AxSign a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n07_via_singleton : forall (z1 z2 z3 : SbpComplex W) (beta : SbpWord W),
  n07_mul W HW z1 z2 = (HA AxMult (fst z1) (fst z2), HA AxSign (snd z1) (snd z2)) /\
  n07_div W HW z1 z2 = (HS AxMult (fst z1) (fst z2), HS AxSign (snd z1) (snd z2)) /\
  n07_mul3 W HW z1 z2 z3 =
    (FA AxMult (fst z1) (fst z2) (fst z3), FA AxSign (snd z1) (snd z2) (snd z3)) /\
  n07_rmul W HW z1 z2 beta =
    (RHA AxMult (fst z1) (fst z2) beta, HA AxSign (snd z1) (snd z2)) /\
  n07_rdiv W HW z1 z2 beta =
    (RHS AxMult (fst z1) (fst z2) beta, HS AxSign (snd z1) (snd z2)).
Proof. repeat split; reflexivity. Qed.

(** ========================================================================= *)
(** 3. ANALYSIS LINES (N09–N16) VIA SINGLETONS                                *)
(** ========================================================================= *)

Theorem n09_via_singleton : forall a b c beta : SbpWord W,
  n09_decay_step W HW a b = HS AxMult a b /\
  n09_decay_pair W HW a b c = FS AxMult a b c /\
  n09_acc_add W HW a b beta = RHA AxSign a b beta /\
  n09_riemann_step W HW a b beta = RHA AxMult a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n10_via_singleton : forall (z1 z2 : SbpComplex W) (beta : SbpWord W),
  n10_osc_mul W HW z1 z2 = (HA AxMult (fst z1) (fst z2), HA AxSign (snd z1) (snd z2)) /\
  n10_osc_div W HW z1 z2 = (HS AxMult (fst z1) (fst z2), HS AxSign (snd z1) (snd z2)) /\
  n10_osc_rmul W HW z1 z2 beta =
    (RHA AxMult (fst z1) (fst z2) beta, HA AxSign (snd z1) (snd z2)).
Proof. repeat split; reflexivity. Qed.

Theorem n11_via_singleton : forall a b c beta : SbpWord W,
  n11_gauss_combine W HW a b c = FA AxMult a b c /\
  n11_gauss_rcombine W HW a b c beta = RFA AxMult a b c beta.
Proof. repeat split; reflexivity. Qed.

Theorem n13_via_singleton : forall a b c d beta : SbpWord W,
  n13_kuttaka_step W HW a b = HS AxSign a b /\
  n13_kuttaka_pivot W HW a b c = FS AxSign a b c /\
  n13_cf_rstep W HW a b beta = RHS AxSign a b beta /\
  n13_det2 W HW a b c d = HS AxSign (HA AxMult a d) (HA AxMult b c).
Proof. repeat split; reflexivity. Qed.

Theorem n14_via_singleton : forall a b beta : SbpWord W,
  n14_conv_term W HW a b = HA AxMult a b /\
  n14_conv_acc W HW a b beta = RHA AxSign a b beta /\
  n14_conv_diff W HW a b beta = RHS AxSign a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n15_via_singleton : forall a b beta : SbpWord W,
  n15_weight_mul W HW a b = HA AxMult a b /\
  n15_chebyshev_acc W HW a b beta = RHA AxSign a b beta /\
  n15_interval_diff W HW a b = HS AxSign a b.
Proof. repeat split; reflexivity. Qed.

Theorem n16_via_singleton : forall a b beta : SbpWord W,
  n16_rad_mul W HW a b = HA AxMult a b /\
  n16_rad_div W HW a b = HS AxMult a b /\
  n16_rad_rmul W HW a b beta = RHA AxMult a b beta.
Proof. repeat split; reflexivity. Qed.

(** ========================================================================= *)
(** 4. ALGEBRA & GEOMETRY LINES (N17–N33) VIA SINGLETONS                      *)
(** ========================================================================= *)

Theorem n17_to_n24_via_singleton : forall a b c d beta : SbpWord W,
  n17_height_add W HW a b beta = RHA AxMult a b beta /\
  n17_gram_det W HW a b c d = HS AxSign (HA AxMult a d) (HA AxMult b c) /\
  n18_gap_sub W HW a b beta = RHS AxSign a b beta /\
  n18_power_diff W HW a b c beta = RFA AxMult a b c beta /\
  n19_res_add W HW a b = HA AxSign a b /\
  n19_res_sub W HW a b = HS AxSign a b /\
  n19_unit_mul W HW a b = HA AxMult a b /\
  n20_cocycle_add W HW a b c = FA AxSign a b c /\
  n20_coboundary W HW a b = HS AxSign a b /\
  n20_cup W HW a b = HA AxMult a b /\
  n21_norm_pair W HW a b c = FA AxSign a b c /\
  n21_eisenstein_step W HW a b beta = RHA AxSign a b beta /\
  n22_butterfly W HW a b = (HA AxSign a b, HS AxSign a b) /\
  n22_rbutterfly W HW a b beta = (RHA AxSign a b beta, RHS AxSign a b beta) /\
  n23_idele_prod W HW a b c beta = RFA AxMult a b c beta /\
  n23_idele_quot W HW a b beta = RHS AxMult a b beta /\
  n24_dual_pair W HW a b = (HA AxMult a b, HA AxSign a b) /\
  n24_spectral_sub W HW a b beta = RHS AxSign a b beta.
Proof. repeat split; reflexivity. Qed.

Theorem n25_to_n33_via_singleton :
  forall (ax : MirrorAxis) (z1 z2 : SbpComplex W) (a b c beta : SbpWord W),
  n25_logderiv_step W HW a b beta = RHS AxMult a b beta /\
  n25_ray_acc W HW a b beta = RHA AxSign a b beta /\
  n26_char_mul W HW z1 z2 = (HA AxMult (fst z1) (fst z2), HA AxSign (snd z1) (snd z2)) /\
  n27_int_step W HW a b beta = RHA AxSign a b beta /\
  n27_int_rscale W HW a b beta = RHA AxMult a b beta /\
  n28_boost_add W HW a b = HA AxSign a b /\
  n28_boost_sub W HW a b = HS AxSign a b /\
  n28_minkowski_pair W HW a b = (HA AxMult a b, HS AxSign a b) /\
  n29_tangent_step W HW a b beta = RHA AxSign a b beta /\
  n29_arc_combine W HW a b c beta = RFA AxMult a b c beta /\
  n30_chord_slope W HW a b beta = RHS AxMult a b beta /\
  n30_point_combine W HW a b c beta = RFA AxSign a b c beta /\
  n31_minor2 W HW a b = HS AxSign a b /\
  n31_entropy_acc W HW a b c beta = RFA AxMult a b c beta /\
  n31_frob_step W HW a b = HA AxSign a b /\
  n32_linear_add W HW a b = HA AxSign a b /\
  n32_linear_sub W HW a b = HS AxSign a b /\
  n32_mult_add W HW a b = HA AxMult a b /\
  n32_mult_sub W HW a b = HS AxMult a b /\
  n32_dual_radd W HW ax a b beta = RHA ax a b beta /\
  n32_dual_rsub W HW ax a b beta = RHS ax a b beta /\
  n33_contract2 W HW a b beta = RHA AxSign a b beta /\
  n33_tracefree_step W HW a b beta = RHS AxSign a b beta /\
  n33_conformal_mul W HW a b beta = RHA AxMult a b beta /\
  n33_curv_diff W HW a b c beta = RFS AxSign a b c beta.
Proof. repeat split; reflexivity. Qed.

End SingletonALUProofs.
