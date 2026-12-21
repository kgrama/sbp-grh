(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126c_SbpEllipticCurve.v — 100% SBP-Native Elliptic Curve Group Law.
 *
 *  All values enter ONCE at the boundary ([sbp_ec_aff], [sbp_fp_of_Z]).
 *  Every group op runs strictly on W-bit SBP words via [SbpTwoReadingFp],
 *  carry-free [sbp_neg] ([not_sign W]), and [P96d_CFChainSelect.clz_aux]
 *  XOR+CLZ matching, factoring shared slope/point helpers.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Setoid Morphisms Lia.
From SBP Require Import P00_NumberLine P00C_Integers
                        N01_SignMirrorLine N04_GrayLine N06_RebaseLine N08_SentinelLine
                        N19_ResidueModLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. POINTS, BOUNDARY ENTER/EXIT & SENTINEL-SAFE MATCHING                   *)
(** ========================================================================= *)

Definition sbp_ec_inf (W : nat) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in (sent_embed h s_pos_inf, sent_embed h s_pos_inf).

Definition sbp_ec_nan (W : nat) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in (sent_embed h s_nan, sent_embed h s_nan).

Definition sbp_ec_aff (W : nat) (p x y : Z) : Z * Z :=
  (sbp_fp_of_Z W p x, sbp_fp_of_Z W p y).

Definition sbp_ec_exit (W : nat) (P : Z * Z) : Z * Z :=
  (sbp_code_to_z W (fst P), sbp_code_to_z W (snd P)).

Definition sbp_ec_is_inf (W : nat) (P : Z * Z) : bool :=
  let h := 2 ^ (Z.of_nat W - 1) in
  (clz_aux W (Z.lxor (fst P) (c_pos_inf h)) =? Z.of_nat W) &&
  (clz_aux W (Z.lxor (snd P) (c_pos_inf h)) =? Z.of_nat W).

Definition sbp_ec_is_nan (W : nat) (P : Z * Z) : bool :=
  let h := 2 ^ (Z.of_nat W - 1) in
  (clz_aux W (Z.lxor (fst P) (c_nan h)) =? Z.of_nat W) ||
  (clz_aux W (Z.lxor (snd P) (c_nan h)) =? Z.of_nat W).

Definition sbp_ec_on_curve (W : nat) (p cA cB : Z) (P : Z * Z) : Prop :=
  P = sbp_ec_inf W \/
  (sbp_fp_code_valid W p (fst P) /\
   sbp_fp_code_valid W p (snd P) /\
   let x := sbp_code_to_z W (fst P) in
   let y := sbp_code_to_z W (snd P) in
   res_eq p (y * y) (x * x * x + sbp_code_to_z W cA * x + sbp_code_to_z W cB)).

Lemma sbp_ec_boundary_roundtrip : forall (W : nat) p x y,
  (3 <= W)%nat -> Z.prime p -> 2 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p (fst (sbp_ec_aff W p x y)) /\
  sbp_fp_code_valid W p (snd (sbp_ec_aff W p x y)) /\
  res_eq p (fst (sbp_ec_exit W (sbp_ec_aff W p x y))) x /\
  res_eq p (snd (sbp_ec_exit W (sbp_ec_aff W p x y))) y.
Proof.
  intros W p x y HW Hp Hp2 Hfit.
  destruct (sbp_fp_of_Z_valid W p x HW Hp Hp2 Hfit) as [Hvx Hrx].
  destruct (sbp_fp_of_Z_valid W p y HW Hp Hp2 Hfit) as [Hvy Hry].
  unfold sbp_ec_aff, sbp_ec_exit; cbn [fst snd].
  exact (conj Hvx (conj Hvy (conj Hrx Hry))).
Qed.

Lemma sbp_ec_inf_flags : forall W : nat, (3 <= W)%nat ->
  sbp_ec_is_nan W (sbp_ec_inf W) = false /\ sbp_ec_is_inf W (sbp_ec_inf W) = true.
Proof.
  intros W HW. set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh. fold h in Hh.
  pose proof (sbp_sent_range W HW) as [_ [Hpi Hna]]. fold h in Hpi, Hna.
  unfold sbp_ec_is_nan, sbp_ec_is_inf, sbp_ec_inf. fold h.
  change (sent_embed h s_pos_inf) with (c_pos_inf h). cbn [fst snd].
  rewrite (sbp_xor_clz_match_bool W _ _ Hpi Hna), (sbp_xor_clz_match_bool W _ _ Hpi Hpi).
  assert (Hne : c_pos_inf h <> c_nan h) by (unfold c_pos_inf, c_nan; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Hne), Z.eqb_refl. split; reflexivity.
Qed.

Theorem sbp_ec_disjoint : forall (W : nat) p cx cy,
  (3 <= W)%nat -> sbp_fp_code_valid W p cx -> sbp_fp_code_valid W p cy ->
  sbp_ec_is_inf W (cx, cy) = false /\
  sbp_ec_is_nan W (cx, cy) = false /\
  sbp_ec_is_inf W (sbp_ec_inf W) = true /\
  sbp_ec_is_nan W (sbp_ec_inf W) = false /\
  sbp_ec_is_nan W (sbp_ec_nan W) = true /\
  sbp_ec_inf W <> sbp_ec_nan W.
Proof.
  intros W p cx cy HW [Hvx _] [Hvy _].
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh. fold h in Hh.
  pose proof (sbp_sent_range W HW) as [_ [Hpi Hna]]. fold h in Hpi, Hna.
  pose proof (sbp_z_code_range W cx HW Hvx) as Hcx. pose proof (sbp_z_code_range W cy HW Hvy) as Hcy.
  destruct (sbp_z_valid_no_inf_nan W cx HW Hvx) as [_ [Hx1 Hx2]]. fold h in Hx1, Hx2.
  destruct (sbp_z_valid_no_inf_nan W cy HW Hvy) as [_ [Hy1 Hy2]]. fold h in Hy1, Hy2.
  destruct (sbp_ec_inf_flags W HW) as [Hin Hii].
  unfold sbp_ec_is_inf, sbp_ec_is_nan, sbp_ec_nan. fold h.
  change (sent_embed h s_nan) with (c_nan h). cbn [fst snd].
  rewrite (sbp_xor_clz_match_bool W cx _ Hcx Hpi), (sbp_xor_clz_match_bool W cy _ Hcy Hpi),
          (sbp_xor_clz_match_bool W cx _ Hcx Hna), (sbp_xor_clz_match_bool W cy _ Hcy Hna),
          (sbp_xor_clz_match_bool W _ _ Hna Hna).
  rewrite (proj2 (Z.eqb_neq _ _) Hx1), (proj2 (Z.eqb_neq _ _) Hx2),
          (proj2 (Z.eqb_neq _ _) Hy2), Z.eqb_refl.
  repeat split; try assumption; try reflexivity.
  unfold sbp_ec_inf, sbp_ec_nan. fold h.
  change (sent_embed h s_pos_inf) with (c_pos_inf h). change (sent_embed h s_nan) with (c_nan h).
  intro E. inversion E as [H1]. unfold c_pos_inf, c_nan in H1. lia.
Qed.

(** ========================================================================= *)
(** 2. SHARED SBP-NATIVE SLOPE / POINT HELPERS & GROUP OPERATIONS             *)
(** ========================================================================= *)

Definition sbp_ec_neg (W : nat) (P : Z * Z) : Z * Z :=
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (fst P, sbp_neg (2 ^ (Z.of_nat W - 1)) (snd P)).

Definition sbp_ec_from_slope (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cm cx1 cy1 cx2 : Z) : Z * Z :=
  let cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx2 in
  let cy3 := fp_sub W p F (fp_mul W p F cm (fp_sub W p F cx1 cx3)) cy1 in
  (cx3, cy3).

Definition sbp_ec_tangent_slope (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cA cx1 cy1 : Z) : Z :=
  let sq := fp_mul W p F cx1 cx1 in
  let num := fp_add W p F (fp_add W p F (fp_add W p F sq sq) sq) cA in
  fp_div W p F num (fp_add W p F cy1 cy1).

Definition sbp_ec_chord_slope (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cx1 cy1 cx2 cy2 : Z) : Z :=
  fp_div W p F (fp_sub W p F cy2 cy1) (fp_sub W p F cx2 cx1).

Definition sbp_ec_add (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cA : Z) (P Q : Z * Z) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if sbp_ec_is_nan W P || sbp_ec_is_nan W Q then sbp_ec_nan W
  else if sbp_ec_is_inf W P then Q
  else if sbp_ec_is_inf W Q then P
  else
    let (cx1, cy1) := P in let (cx2, cy2) := Q in
    if clz_aux W (Z.lxor cx1 cx2) =? Z.of_nat W then
      if clz_aux W (Z.lxor cy2 (sbp_neg h cy1)) =? Z.of_nat W then sbp_ec_inf W
      else sbp_ec_from_slope W p F (sbp_ec_tangent_slope W p F cA cx1 cy1) cx1 cy1 cx1
    else sbp_ec_from_slope W p F (sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2) cx1 cy1 cx2.

Lemma sbp_ec_from_slope_spec : forall (W : nat) p (F : SbpTwoReadingFp W p) cm cx1 cy1 cx2,
  Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p cm -> sbp_fp_code_valid W p cx1 ->
  sbp_fp_code_valid W p cy1 -> sbp_fp_code_valid W p cx2 ->
  let (cx3, cy3) := sbp_ec_from_slope W p F cm cx1 cy1 cx2 in
  sbp_fp_code_valid W p cx3 /\ sbp_fp_code_valid W p cy3 /\
  res_eq p (sbp_code_to_z W cx3) (sbp_code_to_z W cm * sbp_code_to_z W cm - sbp_code_to_z W cx1 - sbp_code_to_z W cx2) /\
  res_eq p (sbp_code_to_z W cy3) (sbp_code_to_z W cm * (sbp_code_to_z W cx1 - sbp_code_to_z W cx3) - sbp_code_to_z W cy1).
Proof.
  intros W p F cm cx1 cy1 cx2 Hp Hp2 Hm Hx1 Hy1 Hx2.
  unfold sbp_ec_from_slope.
  destruct (fp_mul_spec W p F cm cm Hm Hm) as [Hmm_v Hmm_r].
  destruct (fp_sub_z F Hp2 _ cx1 Hmm_v Hx1) as [Ht_v Ht_r].
  destruct (fp_sub_z F Hp2 _ cx2 Ht_v Hx2) as [Hx3_v Hx3_r].
  set (cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx2) in *.
  destruct (fp_sub_z F Hp2 cx1 cx3 Hx1 Hx3_v) as [Hdx_v Hdx_r].
  destruct (fp_mul_spec W p F cm _ Hm Hdx_v) as [Hmd_v Hmd_r].
  destruct (fp_sub_z F Hp2 _ cy1 Hmd_v Hy1) as [Hy3_v Hy3_r].
  refine (conj Hx3_v (conj Hy3_v (conj _ _))).
  - rewrite Hx3_r, Ht_r, Hmm_r. reflexivity.
  - rewrite Hy3_r, Hmd_r, Hdx_r. reflexivity.
Qed.

Lemma sbp_ec_tangent_slope_spec : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cx1 cy1,
  Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p cA -> sbp_fp_code_valid W p cx1 -> sbp_fp_code_valid W p cy1 ->
  (2 * sbp_code_to_z W cy1) mod p <> 0 ->
  let cm := sbp_ec_tangent_slope W p F cA cx1 cy1 in
  sbp_fp_code_valid W p cm /\
  res_eq p (2 * sbp_code_to_z W cy1 * sbp_code_to_z W cm)
           (3 * sbp_code_to_z W cx1 * sbp_code_to_z W cx1 + sbp_code_to_z W cA).
Proof.
  intros W p F cA cx1 cy1 Hp Hp2 HcA Hx1 Hy1 H2y.
  unfold sbp_ec_tangent_slope.
  destruct (fp_mul_spec W p F cx1 cx1 Hx1 Hx1) as [H1v H1r].
  destruct (fp_add_z F Hp2 _ _ H1v H1v) as [H2v H2r].
  destruct (fp_add_z F Hp2 _ _ H2v H1v) as [H3v H3r].
  destruct (fp_add_z F Hp2 _ cA H3v HcA) as [Hnv Hnr].
  destruct (fp_add_z F Hp2 cy1 cy1 Hy1 Hy1) as [Hdv Hdr].
  assert (Hdn : res_eq p (sbp_code_to_z W (fp_add W p F cy1 cy1)) (2 * sbp_code_to_z W cy1))
    by (rewrite Hdr; replace (sbp_code_to_z W cy1 + sbp_code_to_z W cy1) with (2 * sbp_code_to_z W cy1) by ring; reflexivity).
  assert (Hnum : res_eq p (sbp_code_to_z W (fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx1 cx1) (fp_mul W p F cx1 cx1)) (fp_mul W p F cx1 cx1)) cA))
                        (3 * sbp_code_to_z W cx1 * sbp_code_to_z W cx1 + sbp_code_to_z W cA))
    by (rewrite Hnr, H3r, H2r, H1r; apply res_eq_iff_divide; [lia | exists 0; ring]).
  assert (Hdnz : sbp_code_to_z W (fp_add W p F cy1 cy1) mod p <> 0)
    by (unfold res_eq, res_red in Hdn; congruence).
  destruct (fp_div_spec W p F _ _ Hnv Hdv Hdnz) as [Hmv Hmr].
  split; [exact Hmv |].
  rewrite <- Hdn, Z.mul_comm, Hmr, Hnum. reflexivity.
Qed.

Lemma sbp_ec_chord_slope_spec : forall (W : nat) p (F : SbpTwoReadingFp W p) cx1 cy1 cx2 cy2,
  Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p cx1 -> sbp_fp_code_valid W p cy1 ->
  sbp_fp_code_valid W p cx2 -> sbp_fp_code_valid W p cy2 ->
  (sbp_code_to_z W cx2 - sbp_code_to_z W cx1) mod p <> 0 ->
  let cm := sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2 in
  sbp_fp_code_valid W p cm /\
  res_eq p (sbp_code_to_z W cm * (sbp_code_to_z W cx2 - sbp_code_to_z W cx1))
           (sbp_code_to_z W cy2 - sbp_code_to_z W cy1).
Proof.
  intros W p F cx1 cy1 cx2 cy2 Hp Hp2 Hx1 Hy1 Hx2 Hy2 Hdx.
  unfold sbp_ec_chord_slope.
  destruct (fp_sub_z F Hp2 cy2 cy1 Hy2 Hy1) as [Hnv Hnr].
  destruct (fp_sub_z F Hp2 cx2 cx1 Hx2 Hx1) as [Hdv Hdr].
  assert (Hdnz : sbp_code_to_z W (fp_sub W p F cx2 cx1) mod p <> 0)
    by (unfold res_eq, res_red in Hdr; congruence).
  destruct (fp_div_spec W p F _ _ Hnv Hdv Hdnz) as [Hmv Hmr].
  split; [exact Hmv | rewrite <- Hdr, Hmr, Hnr; reflexivity].
Qed.

Lemma sbp_ec_same_x_y_eq : forall (W : nat) p A B cx cy1 cy2,
  (3 <= W)%nat -> Z.prime p -> 2 < p ->
  sbp_fp_code_valid W p cy1 -> sbp_fp_code_valid W p cy2 ->
  let x := sbp_code_to_z W cx in let y1 := sbp_code_to_z W cy1 in let y2 := sbp_code_to_z W cy2 in
  res_eq p (y1 * y1) (x * x * x + A * x + B) ->
  res_eq p (y2 * y2) (x * x * x + A * x + B) ->
  (y1 + y2) mod p <> 0 ->
  y1 = y2 /\ cy1 = cy2.
Proof.
  intros W p A B cx cy1 cy2 HW Hp Hp2 H1 H2 x y1 y2 He1 He2 Hys.
  assert (Hdiff : res_eq p ((y1 - y2) * (y1 + y2)) 0).
  { replace ((y1 - y2) * (y1 + y2)) with (y1 * y1 - y2 * y2) by ring.
    rewrite He1, He2. replace (x * x * x + A * x + B - (x * x * x + A * x + B)) with 0 by ring. reflexivity. }
  apply res_eq_zero_iff_mod in Hdiff.
  destruct (prime_mod_mul_zero p _ _ Hp Hdiff) as [Hd |]; [| contradiction].
  assert (Hy : y1 = y2)
    by (exact (srem_z_unique_odd p y1 y2 Hp Hp2
                 (proj2 (res_eq_iff_divide p y1 y2 ltac:(lia)) (proj1 (Z.mod_divide _ p ltac:(lia)) Hd))
                 (proj2 H1) (proj2 H2))).
  split; [exact Hy | apply (sbp_fp_code_inj W p cy1 cy2 HW Hp Hp2 H1 H2); fold y1 y2; rewrite Hy; reflexivity].
Qed.

(** ========================================================================= *)
(** 3. GROUP LAWS (NEGATION, SENTINELS, CLOSURE, COMMUTATIVITY)               *)
(** ========================================================================= *)

Theorem sbp_ec_neg_on_curve : forall (W : nat) p cA cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P -> sbp_ec_on_curve W p cA cB (sbp_ec_neg W P).
Proof.
  intros W p cA cB P HW Hp Hp3 _ [-> | [Hx [Hy Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_ec_neg. rewrite Hin, Hii. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    unfold sbp_ec_neg. rewrite Hn, Hi. cbn [fst snd].
    right. split; [exact Hx | split; [apply sbp_fp_code_valid_neg; assumption |]].
    cbn [fst snd]. rewrite (sbp_fp_neg_z W p cy HW Hy).
    replace ((- sbp_code_to_z W cy) * (- sbp_code_to_z W cy))
      with (sbp_code_to_z W cy * sbp_code_to_z W cy) by ring. exact Heq.
Qed.

Theorem sbp_ec_neg_invol : forall (W : nat) p cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P -> sbp_ec_neg W (sbp_ec_neg W P) = P.
Proof.
  intros W p cA cB P HW [-> | [Hx [Hy _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_ec_neg. rewrite Hin, Hii, Hin, Hii. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    unfold sbp_ec_neg. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx _ HW Hx (sbp_fp_code_valid_neg W p cy HW Hy)) as [Hi' [Hn' _]].
    rewrite Hn', Hi'. cbn [fst snd]. f_equal.
    apply neg_involutive. pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh.
    destruct (proj1 Hy) as [-> | [? | ?]]; unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia.
Qed.

Theorem sbp_ec_neg_gray_1bit : forall (W : nat) p cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P -> P <> sbp_ec_inf W ->
  (snd P = c_zero -> sbp_ec_neg W P = P) /\
  (snd P <> c_zero ->
     snd (sbp_ec_neg W P) = not_sign (Z.of_nat W) (snd P) /\
     gray_encode (snd (sbp_ec_neg W P)) = not_msb (Z.of_nat W) (gray_encode (snd P))).
Proof.
  intros W p cA cB P HW Hon Hninf. set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct Hon as [-> | [Hx [Hy _]]]; [contradiction |].
  destruct P as [cx cy]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
  unfold sbp_ec_neg. fold h. rewrite Hn, Hi. cbn [fst snd].
  split; [intros ->; rewrite neg_zero_noop; reflexivity |].
  intro Hnz. destruct (sbp_z_code_roundtrip W cy HW (proj1 Hy)) as [Hrt Hbd].
  assert (Hky : sbp_code_to_z W cy <> 0) by (intro H0; apply Hnz; rewrite <- Hrt, H0; reflexivity).
  destruct (sbp_z_not_sign_and_gray_1bit W _ HW Hky Hbd) as [Hns Hg].
  fold h in Hns, Hg. rewrite Hrt in Hns, Hg.
  assert (Hsn : sbp_neg h cy = sbp_z_to_code W (- sbp_code_to_z W cy))
    by (rewrite <- Hrt at 1; apply sbp_z_neg_exact; assumption).
  rewrite Hsn, <- Hns. split; [reflexivity | rewrite Hns; exact Hg].
Qed.

Theorem sbp_ec_add_nan_l : forall (W : nat) p (F : SbpTwoReadingFp W p) cA P,
  sbp_ec_add W p F cA (sbp_ec_nan W) P = sbp_ec_nan W.
Proof.
  intros; unfold sbp_ec_add, sbp_ec_is_nan, sbp_ec_nan, sent_embed.
  cbn [fst snd]; rewrite Z.lxor_nilpotent, clz_aux_0, Z.eqb_refl; reflexivity.
Qed.

Theorem sbp_ec_add_nan_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA P,
  sbp_ec_add W p F cA P (sbp_ec_nan W) = sbp_ec_nan W.
Proof.
  intros; unfold sbp_ec_add, sbp_ec_is_nan, sbp_ec_nan, sent_embed.
  cbn [fst snd]; rewrite Z.lxor_nilpotent, clz_aux_0, Z.eqb_refl, Bool.orb_true_r; reflexivity.
Qed.

Theorem sbp_ec_add_inf_l : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P -> sbp_ec_add W p F cA (sbp_ec_inf W) P = P.
Proof.
  intros W p F cA cB P HW Hon. destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_ec_add.
  destruct Hon as [-> | [Hx [Hy _]]]; [rewrite Hin, Hii; reflexivity |].
  destruct P as [cx cy]; destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [_ [Hn _]].
  rewrite Hin, Hn, Hii; reflexivity.
Qed.

Theorem sbp_ec_add_inf_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P -> sbp_ec_add W p F cA P (sbp_ec_inf W) = P.
Proof.
  intros W p F cA cB P HW Hon. destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_ec_add.
  destruct Hon as [-> | [Hx [Hy _]]]; [rewrite Hin, Hii; reflexivity |].
  destruct P as [cx cy]; destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
  rewrite Hn, Hin, Hi, Hii; reflexivity.
Qed.

Theorem sbp_ec_add_neg_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P -> sbp_ec_add W p F cA P (sbp_ec_neg W P) = sbp_ec_inf W.
Proof.
  intros W p F cA cB P HW Hp Hp3 Hfit Hon. set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct Hon as [-> | [Hx [Hy _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_ec_neg. rewrite Hin, Hii.
    exact (sbp_ec_add_inf_l W p F cA cB _ HW (or_introl eq_refl)).
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    unfold sbp_ec_neg. fold h. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx _ HW Hx (sbp_fp_code_valid_neg W p cy HW Hy)) as [Hi2 [Hn2 _]].
    unfold sbp_ec_add. fold h. rewrite Hn, Hi. fold h in Hn2, Hi2. rewrite Hn2, Hi2, !Z.lxor_nilpotent, !clz_aux_0, !Z.eqb_refl. reflexivity.
Qed.

Theorem sbp_ec_add_on_curve : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cA ->
  sbp_ec_on_curve W p cA cB P -> sbp_ec_on_curve W p cA cB Q ->
  sbp_ec_on_curve W p cA cB (sbp_ec_add W p F cA P Q).
Proof.
  intros W p F cA cB P Q HW Hp Hp3 Hfit HcA HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *. set (A := sbp_code_to_z W cA) in *. set (B := sbp_code_to_z W cB) in *.
  destruct HP as [-> | [Hx1 [Hy1 He1]]]; [rewrite sbp_ec_add_inf_l with (cB := cB); assumption |].
  destruct HQ as [-> | [Hx2 [Hy2 He2]]];
    [rewrite sbp_ec_add_inf_r with (cB := cB) by (assumption || right; exact (conj Hx1 (conj Hy1 He1)));
     right; exact (conj Hx1 (conj Hy1 He1)) |].
  destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx1 cy1 HW Hx1 Hy1) as [Hi1 [Hn1 _]].
  destruct (sbp_ec_disjoint W p cx2 cy2 HW Hx2 Hy2) as [Hi2 [Hn2 _]].
  unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [orb].
  rewrite (sbp_xor_clz_match_bool W cx1 cx2 (sbp_z_code_range W _ HW (proj1 Hx1)) (sbp_z_code_range W _ HW (proj1 Hx2))).
  rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) (sbp_z_code_range W _ HW (proj1 Hy2))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy1 HW Hy1)))).
  set (x1 := sbp_code_to_z W cx1) in *. set (y1 := sbp_code_to_z W cy1) in *.
  set (x2 := sbp_code_to_z W cx2) in *. set (y2 := sbp_code_to_z W cy2) in *.
  fold A B in He1, He2.
  destruct (Z.eqb_spec cx1 cx2) as [<- | Hxne].
  - destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [_ | Hyn]; [left; reflexivity | right].
    assert (Hys : (y1 + y2) mod p <> 0)
      by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2) H0)).
    destruct (sbp_ec_same_x_y_eq W p A B cx1 cy1 cy2 HW Hp ltac:(lia) Hy1 Hy2 He1 He2 Hys) as [Hye _].
    fold y1 y2 in Hye.
    assert (H2y : (2 * y1) mod p <> 0) by (intro H0; apply Hys; rewrite <- Hye; replace (y1 + y1) with (2 * y1) by ring; exact H0).
    destruct (sbp_ec_tangent_slope_spec W p F cA cx1 cy1 Hp ltac:(lia) HcA Hx1 Hy1 H2y) as [Hm_v H2ym].
    set (cm := sbp_ec_tangent_slope W p F cA cx1 cy1) in *. set (m := sbp_code_to_z W cm) in *. fold A x1 y1 in H2ym.
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx1 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx1) as Hfs.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx1) as [cx3 cy3].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. fold m x1 y1 in Hx3_r, Hy3_r.
    split; [exact Hx3_v | split; [exact Hy3_v |]]. cbn [fst snd]. fold A B.
    set (X := m * m - 2 * x1).
    assert (Hx3 : res_eq p (sbp_code_to_z W cx3) X) by (rewrite Hx3_r; unfold X; apply res_eq_iff_divide; [lia | exists 0; ring]).
    assert (Hy3 : res_eq p (sbp_code_to_z W cy3) (m * (x1 - X) - y1)) by (rewrite Hy3_r, Hx3; reflexivity).
    rewrite Hy3, Hx3.
    replace ((m * (x1 - X) - y1) * (m * (x1 - X) - y1))
      with (y1 * y1 + (m * m * (x1 - X) * (x1 - X) - 2 * y1 * m * (x1 - X))) by ring.
    rewrite He1, H2ym. unfold X. apply res_eq_iff_divide; [lia | exists 0; ring].
  - right.
    assert (Hdx : (x2 - x1) mod p <> 0)
      by (intro H0; apply Hxne; apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2);
          symmetry; apply res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]).
    destruct (sbp_ec_chord_slope_spec W p F cx1 cy1 cx2 cy2 Hp ltac:(lia) Hx1 Hy1 Hx2 Hy2 Hdx) as [Hm_v Hyd].
    set (cm := sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2) in *. set (m := sbp_code_to_z W cm) in *. fold x1 y1 x2 y2 in Hyd.
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx2 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx2) as Hfs.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx2) as [cx3 cy3].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. fold m x1 y1 x2 in Hx3_r, Hy3_r.
    split; [exact Hx3_v | split; [exact Hy3_v |]]. cbn [fst snd]. fold A B.
    assert (H2ym : res_eq p (2 * y1 * m) (x2 * x2 + x1 * x2 + x1 * x1 + A - m * m * (x2 - x1))).
    { apply (prime_mod_cancel_l p (x2 - x1) _ _ Hp Hdx).
      replace ((x2 - x1) * (2 * y1 * m)) with (m * (x2 - x1) * (2 * y1)) by ring.
      rewrite Hyd.
      replace ((y2 - y1) * (2 * y1)) with (y2 * y2 - y1 * y1 - (y2 - y1) * (y2 - y1)) by ring.
      rewrite He2, He1, <- Hyd. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    set (X := m * m - x1 - x2). fold X in Hx3_r.
    assert (Hy3 : res_eq p (sbp_code_to_z W cy3) (m * (x1 - X) - y1)) by (rewrite Hy3_r, Hx3_r; reflexivity).
    rewrite Hy3, Hx3_r.
    replace ((m * (x1 - X) - y1) * (m * (x1 - X) - y1))
      with (y1 * y1 + (m * m * (x1 - X) * (x1 - X) - 2 * y1 * m * (x1 - X))) by ring.
    rewrite He1, H2ym. unfold X. apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Theorem sbp_ec_add_comm : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P -> sbp_ec_on_curve W p cA cB Q ->
  sbp_ec_add W p F cA P Q = sbp_ec_add W p F cA Q P.
Proof.
  intros W p F cA cB P Q HW Hp Hp3 Hfit HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *. set (A := sbp_code_to_z W cA) in *. set (B := sbp_code_to_z W cB) in *.
  destruct HP as [-> | [Hx1 [Hy1 He1]]]; [rewrite (sbp_ec_add_inf_l W p F cA cB Q HW HQ), (sbp_ec_add_inf_r W p F cA cB Q HW HQ); reflexivity |].
  destruct HQ as [-> | [Hx2 [Hy2 He2]]];
    [rewrite (sbp_ec_add_inf_r W p F cA cB P HW (or_intror (conj Hx1 (conj Hy1 He1)))),
             (sbp_ec_add_inf_l W p F cA cB P HW (or_intror (conj Hx1 (conj Hy1 He1)))); reflexivity |].
  destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx1 cy1 HW Hx1 Hy1) as [Hi1 [Hn1 _]].
  destruct (sbp_ec_disjoint W p cx2 cy2 HW Hx2 Hy2) as [Hi2 [Hn2 _]].
  unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [orb].
  rewrite (sbp_xor_clz_match_bool W cx1 cx2 (sbp_z_code_range W _ HW (proj1 Hx1)) (sbp_z_code_range W _ HW (proj1 Hx2))).
  rewrite (sbp_xor_clz_match_bool W cx2 cx1 (sbp_z_code_range W _ HW (proj1 Hx2)) (sbp_z_code_range W _ HW (proj1 Hx1))).
  rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) (sbp_z_code_range W _ HW (proj1 Hy2))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy1 HW Hy1)))).
  rewrite (sbp_xor_clz_match_bool W cy1 (sbp_neg h cy2) (sbp_z_code_range W _ HW (proj1 Hy1))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy2 HW Hy2)))).
  set (x1 := sbp_code_to_z W cx1) in *. set (y1 := sbp_code_to_z W cy1) in *.
  set (x2 := sbp_code_to_z W cx2) in *. set (y2 := sbp_code_to_z W cy2) in *.
  fold A B in He1, He2.
  destruct (Z.eqb_spec cx1 cx2) as [<- | Hxne].
  - rewrite Z.eqb_refl.
    assert (Hsym : (cy2 =? sbp_neg h cy1) = (cy1 =? sbp_neg h cy2)).
    { destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [H1 | H1]; destruct (Z.eqb_spec cy1 (sbp_neg h cy2)) as [H2 | H2]; try reflexivity; exfalso;
      [apply H2; apply (proj2 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit Hy2 Hy1)); rewrite Z.add_comm;
       exact (proj1 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2) H1)
      | apply H1; apply (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2)); rewrite Z.add_comm;
        exact (proj1 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit Hy2 Hy1) H2)]. }
    rewrite Hsym. destruct (Z.eqb_spec cy1 (sbp_neg h cy2)) as [_ | Hyn]; [reflexivity |].
    assert (Hys : (y1 + y2) mod p <> 0)
      by (intro H0; apply Hyn; apply (proj2 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit Hy2 Hy1)); rewrite Z.add_comm; exact H0).
    destruct (sbp_ec_same_x_y_eq W p A B cx1 cy1 cy2 HW Hp ltac:(lia) Hy1 Hy2 He1 He2 Hys) as [_ ->]. reflexivity.
  - rewrite (proj2 (Z.eqb_neq cx2 cx1) ltac:(congruence)).
    assert (Hdx1 : (x2 - x1) mod p <> 0)
      by (intro H0; apply Hxne; apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2);
          symmetry; apply res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]).
    assert (Hdx2 : (x1 - x2) mod p <> 0)
      by (intro H0; apply Hdx1; rewrite <- res_eq_zero_iff_mod in *; replace (x2 - x1) with (- (x1 - x2)) by ring; rewrite H0; reflexivity).
    destruct (sbp_ec_chord_slope_spec W p F cx1 cy1 cx2 cy2 Hp ltac:(lia) Hx1 Hy1 Hx2 Hy2 Hdx1) as [Hm1_v Hyd1].
    destruct (sbp_ec_chord_slope_spec W p F cx2 cy2 cx1 cy1 Hp ltac:(lia) Hx2 Hy2 Hx1 Hy1 Hdx2) as [Hm2_v Hyd2].
    set (cm1 := sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2) in *.
    set (cm2 := sbp_ec_chord_slope W p F cx2 cy2 cx1 cy1) in *.
    set (m1 := sbp_code_to_z W cm1) in *. set (m2 := sbp_code_to_z W cm2) in *. fold x1 y1 x2 y2 in Hyd1, Hyd2.
    assert (Hm_eq : res_eq p m1 m2).
    { apply (prime_mod_cancel_l p (x2 - x1) _ _ Hp Hdx1).
      replace ((x2 - x1) * m1) with (m1 * (x2 - x1)) by ring.
      replace ((x2 - x1) * m2) with (- (m2 * (x1 - x2))) by ring.
      rewrite Hyd1, Hyd2. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    pose proof (sbp_ec_from_slope_spec W p F cm1 cx1 cy1 cx2 Hp ltac:(lia) Hm1_v Hx1 Hy1 Hx2) as Hf1.
    pose proof (sbp_ec_from_slope_spec W p F cm2 cx2 cy2 cx1 Hp ltac:(lia) Hm2_v Hx2 Hy2 Hx1) as Hf2.
    destruct (sbp_ec_from_slope W p F cm1 cx1 cy1 cx2) as [cx3_1 cy3_1].
    destruct (sbp_ec_from_slope W p F cm2 cx2 cy2 cx1) as [cx3_2 cy3_2].
    destruct Hf1 as [Hx31_v [Hy31_v [Hx31_r Hy31_r]]]. destruct Hf2 as [Hx32_v [Hy32_v [Hx32_r Hy32_r]]].
    fold m1 x1 y1 x2 in Hx31_r, Hy31_r. fold m2 x2 y2 x1 in Hx32_r, Hy32_r.
    assert (Hx3 : res_eq p (sbp_code_to_z W cx3_1) (sbp_code_to_z W cx3_2))
      by (rewrite Hx31_r, Hx32_r, Hm_eq; apply res_eq_iff_divide; [lia | exists 0; ring]).
    assert (Hy3 : res_eq p (sbp_code_to_z W cy3_1) (sbp_code_to_z W cy3_2)).
    { rewrite Hy31_r, Hy32_r, Hx3.
      replace (m1 * (x1 - sbp_code_to_z W cx3_2) - y1)
        with (- (m1 * (x2 - x1)) + m1 * (x2 - sbp_code_to_z W cx3_2) - y1) by ring.
      rewrite Hyd1, Hm_eq. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    f_equal; exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hx31_v Hx32_v Hx3)
          || exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy31_v Hy32_v Hy3).
Qed.
