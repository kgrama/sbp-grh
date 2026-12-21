(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126c_SbpEllipticCurve.v — 100% SBP-Native Elliptic Curve Group Law.
 *
 *  All values enter ONCE at the boundary ([sbp_ec_aff], [sbp_fp_of_Z]).
 *  Every group operation inside runs strictly on W-bit SBP words via
 *  [SbpTwoReadingFp] ([fp_add]/[fp_sub]/[fp_mul]/[fp_div]), carry-free
 *  [sbp_neg] ([not_sign W]), and [P96d_CFChainSelect.clz_aux] XOR+CLZ matching.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Lia.
From SBP Require Import P00_NumberLine P00C_Integers
                        N01_SignMirrorLine N04_GrayLine N08_SentinelLine
                        N19_ResidueModLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField.

Open Scope Z_scope.

(** ========================================================================= *)
(** 2. SBP-NATIVE ELLIPTIC CURVE POINTS & SENTINEL-SAFE GROUP LAW             *)
(** ========================================================================= *)

Definition sbp_ec_inf (W : nat) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  (sent_embed h s_pos_inf, sent_embed h s_pos_inf).

Definition sbp_ec_nan (W : nat) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  (sent_embed h s_nan, sent_embed h s_nan).

(** Boundary enter / exit (called ONCE outside the SBP curve kernel). *)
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

Lemma sent_embed_pos_inf_eq : forall h, sent_embed h s_pos_inf = c_pos_inf h.
Proof. intro h. reflexivity. Qed.

Lemma sent_embed_nan_eq : forall h, sent_embed h s_nan = c_nan h.
Proof. intro h. reflexivity. Qed.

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
  split; [exact Hvx | split; [exact Hvy | split; [exact Hrx | exact Hry]]].
Qed.

Lemma sbp_ec_inf_flags : forall W : nat,
  (3 <= W)%nat ->
  sbp_ec_is_nan W (sbp_ec_inf W) = false /\
  sbp_ec_is_inf W (sbp_ec_inf W) = true.
Proof.
  intros W HW.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_sent_range W HW) as [_ [Hpi_rng Hna_rng]]. fold h in Hpi_rng, Hna_rng.
  unfold sbp_ec_is_nan, sbp_ec_is_inf, sbp_ec_inf. fold h.
  rewrite !sent_embed_pos_inf_eq. cbn [fst snd].
  rewrite (sbp_xor_clz_match_bool W (c_pos_inf h) (c_nan h) Hpi_rng Hna_rng).
  rewrite (sbp_xor_clz_match_bool W (c_pos_inf h) (c_pos_inf h) Hpi_rng Hpi_rng).
  assert (Hne : c_pos_inf h <> c_nan h) by (unfold c_pos_inf, c_nan; lia).
  rewrite (proj2 (Z.eqb_neq _ _) Hne), Z.eqb_refl.
  split; reflexivity.
Qed.

Theorem sbp_ec_disjoint : forall (W : nat) p cx cy,
  (3 <= W)%nat ->
  sbp_fp_code_valid W p cx ->
  sbp_fp_code_valid W p cy ->
  sbp_ec_is_inf W (cx, cy) = false /\
  sbp_ec_is_nan W (cx, cy) = false /\
  sbp_ec_is_inf W (sbp_ec_inf W) = true /\
  sbp_ec_is_nan W (sbp_ec_inf W) = false /\
  sbp_ec_is_nan W (sbp_ec_nan W) = true /\
  sbp_ec_inf W <> sbp_ec_nan W.
Proof.
  intros W p cx cy HW [Hvx _] [Hvy _].
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_half_ge4 W HW) as Hh.
  pose proof (sbp_sent_range W HW) as [_ [Hpi_rng Hna_rng]]. fold h in Hpi_rng, Hna_rng.
  pose proof (sbp_z_code_range W cx HW Hvx) as Hcx_rng.
  pose proof (sbp_z_code_range W cy HW Hvy) as Hcy_rng.
  destruct (sbp_z_valid_no_inf_nan W cx HW Hvx) as [_ [Hx1 Hx2]]. fold h in Hx1, Hx2.
  destruct (sbp_z_valid_no_inf_nan W cy HW Hvy) as [_ [Hy1 Hy2]]. fold h in Hy1, Hy2.
  destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
  unfold sbp_ec_is_inf, sbp_ec_is_nan, sbp_ec_nan. fold h.
  rewrite !sent_embed_nan_eq. cbn [fst snd].
  rewrite (sbp_xor_clz_match_bool W cx (c_pos_inf h) Hcx_rng Hpi_rng).
  rewrite (sbp_xor_clz_match_bool W cy (c_pos_inf h) Hcy_rng Hpi_rng).
  rewrite (sbp_xor_clz_match_bool W cx (c_nan h) Hcx_rng Hna_rng).
  rewrite (sbp_xor_clz_match_bool W cy (c_nan h) Hcy_rng Hna_rng).
  rewrite (sbp_xor_clz_match_bool W (c_nan h) (c_nan h) Hna_rng Hna_rng).
  split; [rewrite (proj2 (Z.eqb_neq _ _) Hx1); reflexivity |].
  split; [rewrite (proj2 (Z.eqb_neq _ _) Hx2), (proj2 (Z.eqb_neq _ _) Hy2); reflexivity |].
  split; [exact Hinf_inf |].
  split; [exact Hinf_nan |].
  split; [rewrite Z.eqb_refl; reflexivity |].
  unfold sbp_ec_inf, sbp_ec_nan. fold h.
  rewrite !sent_embed_pos_inf_eq; try rewrite !sent_embed_nan_eq.
  intro Heq. inversion Heq as [H1]. unfold c_pos_inf, c_nan in H1. lia.
Qed.

Definition sbp_ec_neg (W : nat) (P : Z * Z) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (fst P, sbp_neg h (snd P)).

(** 100% SBP-native chord-and-tangent addition: zero [sbp_code_to_z],
    zero [sbp_fp_of_Z], zero raw arithmetic, zero [kuttaka_mod_inv]. *)
Definition sbp_ec_add (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cA : Z) (P Q : Z * Z) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if sbp_ec_is_nan W P || sbp_ec_is_nan W Q then sbp_ec_nan W
  else if sbp_ec_is_inf W P then Q
  else if sbp_ec_is_inf W Q then P
  else
    let cx1 := fst P in
    let cy1 := snd P in
    let cx2 := fst Q in
    let cy2 := snd Q in
    if clz_aux W (Z.lxor cx1 cx2) =? Z.of_nat W then
      if clz_aux W (Z.lxor cy2 (sbp_neg h cy1)) =? Z.of_nat W then sbp_ec_inf W
      else
        let cx1_sq := fp_mul W p F cx1 cx1 in
        let cnum := fp_add W p F (fp_add W p F (fp_add W p F cx1_sq cx1_sq) cx1_sq) cA in
        let cden := fp_add W p F cy1 cy1 in
        let cm := fp_div W p F cnum cden in
        let cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx1 in
        let cy3 := fp_sub W p F (fp_mul W p F cm (fp_sub W p F cx1 cx3)) cy1 in
        (cx3, cy3)
    else
      let cm := fp_div W p F (fp_sub W p F cy2 cy1) (fp_sub W p F cx2 cx1) in
      let cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx2 in
      let cy3 := fp_sub W p F (fp_mul W p F cm (fp_sub W p F cx1 cx3)) cy1 in
      (cx3, cy3).

Theorem sbp_ec_neg_on_curve : forall (W : nat) p cA cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P ->
  sbp_ec_on_curve W p cA cB (sbp_ec_neg W P).
Proof.
  intros W p cA cB P HW Hp Hp3 Hfit [-> | [[Hvx Hbx] [[Hvy Hby] Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_ec_neg. rewrite Hinf_nan, Hinf_inf. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_ec_neg. rewrite Hn, Hi. cbn [fst snd].
    right.
    pose proof (proj1 (sbp_z_code_roundtrip W cy HW Hvy)) as Hrt.
    assert (Hcy : cy = sbp_fp_of_Z W p (sbp_code_to_z W cy)).
    { unfold sbp_fp_of_Z. rewrite srem_z_small by lia. exact (eq_sym Hrt). }
    rewrite Hcy, (sbp_fp_of_Z_neg W p _ HW Hp ltac:(lia) Hfit).
    destruct (sbp_fp_of_Z_valid W p (- sbp_code_to_z W cy) HW Hp ltac:(lia) Hfit) as [Hvn Hrn].
    split; [exact (conj Hvx Hbx) | split; [exact Hvn |]].
    eapply res_eq_trans.
    + apply res_mul_compat; [lia | exact Hrn | exact Hrn].
    + replace ((- sbp_code_to_z W cy) * (- sbp_code_to_z W cy))
        with (sbp_code_to_z W cy * sbp_code_to_z W cy) by ring.
      exact Heq.
Qed.

Theorem sbp_ec_neg_invol : forall (W : nat) p cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P ->
  sbp_ec_neg W (sbp_ec_neg W P) = P.
Proof.
  intros W p cA cB P HW [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_ec_neg. rewrite Hinf_nan, Hinf_inf, Hinf_nan, Hinf_inf. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_ec_neg. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx (sbp_neg (2 ^ (Z.of_nat W - 1)) cy) HW
                (conj Hvx Hbx) (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))) as [Hi' [Hn' _]].
    rewrite Hn', Hi'. cbn [fst snd].
    f_equal. apply neg_involutive.
    pose proof (sbp_half_ge4 W HW) as Hh.
    destruct Hvy as [-> | [Hneg | Hpos]];
      unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia.
Qed.

Theorem sbp_ec_neg_gray_1bit : forall (W : nat) p cA cB P,
  (3 <= W)%nat ->
  sbp_ec_on_curve W p cA cB P ->
  P <> sbp_ec_inf W ->
  (snd P = c_zero -> sbp_ec_neg W P = P) /\
  (snd P <> c_zero ->
     snd (sbp_ec_neg W P) = not_sign (Z.of_nat W) (snd P) /\
     gray_encode (snd (sbp_ec_neg W P)) = not_msb (Z.of_nat W) (gray_encode (snd P))).
Proof.
  intros W p cA cB P HW Hon Hninf.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] _]]]; [contradiction |].
  destruct P as [cx cy]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
  unfold sbp_ec_neg. fold h. rewrite Hn, Hi. cbn [fst snd].
  split.
  - intro Hz. subst cy. rewrite neg_zero_noop. reflexivity.
  - intro Hnz.
    pose proof (sbp_z_code_roundtrip W cy HW Hvy) as [Hrt Hbd].
    assert (Hky : sbp_code_to_z W cy <> 0)
      by (intro H0; apply Hnz; rewrite <- Hrt, H0; reflexivity).
    assert (Hcy : cy = sbp_z_to_code W (sbp_code_to_z W cy)) by (symmetry; exact Hrt).
    destruct (sbp_z_not_sign_and_gray_1bit W (sbp_code_to_z W cy) HW Hky Hbd) as [Hns Hg].
    fold h in Hns, Hg. rewrite <- Hcy in Hns, Hg.
    assert (Hsn : sbp_neg h cy = sbp_z_to_code W (- sbp_code_to_z W cy))
      by (rewrite Hcy at 1; apply sbp_z_neg_exact; assumption).
    rewrite Hsn, <- Hns. split; [reflexivity | rewrite Hns; exact Hg].
Qed.

Theorem sbp_ec_add_nan_l : forall (W : nat) p (F : SbpTwoReadingFp W p) cA P,
  sbp_ec_add W p F cA (sbp_ec_nan W) P = sbp_ec_nan W.
Proof.
  intros W p F cA P. unfold sbp_ec_add, sbp_ec_is_nan, sbp_ec_nan.
  rewrite sent_embed_nan_eq. cbn [fst snd].
  rewrite Z.lxor_nilpotent, clz_aux_0, Z.eqb_refl. reflexivity.
Qed.

Theorem sbp_ec_add_nan_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA P,
  sbp_ec_add W p F cA P (sbp_ec_nan W) = sbp_ec_nan W.
Proof.
  intros W p F cA P. unfold sbp_ec_add, sbp_ec_is_nan, sbp_ec_nan.
  rewrite sent_embed_nan_eq. cbn [fst snd].
  rewrite Z.lxor_nilpotent, clz_aux_0, Z.eqb_refl, Bool.orb_true_r. reflexivity.
Qed.

Theorem sbp_ec_add_inf_l : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P ->
  sbp_ec_add W p F cA (sbp_ec_inf W) P = P.
Proof.
  intros W p F cA cB P HW Hon.
  destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
  unfold sbp_ec_add.
  destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - rewrite Hinf_nan, Hinf_inf. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [_ [Hn _]].
    rewrite Hinf_nan, Hn, Hinf_inf. reflexivity.
Qed.

Theorem sbp_ec_add_inf_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> sbp_ec_on_curve W p cA cB P ->
  sbp_ec_add W p F cA P (sbp_ec_inf W) = P.
Proof.
  intros W p F cA cB P HW Hon.
  destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
  unfold sbp_ec_add.
  destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - rewrite Hinf_nan, Hinf_inf. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    rewrite Hn, Hinf_nan, Hi, Hinf_inf. reflexivity.
Qed.

Theorem sbp_ec_add_neg_r : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P ->
  sbp_ec_add W p F cA P (sbp_ec_neg W P) = sbp_ec_inf W.
Proof.
  intros W p F cA cB P HW Hp Hp3 Hfit Hon.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_ec_neg. rewrite Hinf_nan, Hinf_inf.
    apply sbp_ec_add_inf_l with (cB := cB); [exact HW | left; reflexivity].
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_ec_neg. fold h. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx (sbp_neg h cy) HW
                (conj Hvx Hbx) (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))) as [Hi2 [Hn2 _]].
    unfold sbp_ec_add. fold h. rewrite Hn, Hn2, Hi, Hi2. cbn [fst snd].
    rewrite !Z.lxor_nilpotent, !clz_aux_0, !Z.eqb_refl. reflexivity.
Qed.

Theorem sbp_ec_add_on_curve : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cA ->
  sbp_ec_on_curve W p cA cB P ->
  sbp_ec_on_curve W p cA cB Q ->
  sbp_ec_on_curve W p cA cB (sbp_ec_add W p F cA P Q).
Proof.
  intros W p F cA cB P Q HW Hp Hp3 Hfit HcA HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  set (A := sbp_code_to_z W cA) in *.
  set (B := sbp_code_to_z W cB) in *.
  destruct HP as [-> | [[Hvx1 Hbx1] [[Hvy1 Hby1] Heq1]]].
  - rewrite (sbp_ec_add_inf_l W p F cA cB Q HW HQ). exact HQ.
  - destruct HQ as [-> | [[Hvx2 Hbx2] [[Hvy2 Hby2] Heq2]]].
    + rewrite (sbp_ec_add_inf_r W p F cA cB P HW (or_intror (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)))).
      right. exact (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)).
    + destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
      destruct (sbp_ec_disjoint W p cx1 cy1 HW (conj Hvx1 Hbx1) (conj Hvy1 Hby1)) as [Hi1 [Hn1 _]].
      destruct (sbp_ec_disjoint W p cx2 cy2 HW (conj Hvx2 Hbx2) (conj Hvy2 Hby2)) as [Hi2 [Hn2 _]].
      pose proof (sbp_z_code_range W cx1 HW Hvx1) as Hcx1_rng.
      pose proof (sbp_z_code_range W cx2 HW Hvx2) as Hcx2_rng.
      pose proof (sbp_z_code_range W cy2 HW Hvy2) as Hcy2_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy1) HW
                    (proj1 (sbp_fp_code_valid_neg W p cy1 HW (conj Hvy1 Hby1)))) as Hny1_rng.
      unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd].
      rewrite (sbp_xor_clz_match_bool W cx1 cx2 Hcx1_rng Hcx2_rng).
      rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) Hcy2_rng Hny1_rng).
      set (x1 := sbp_code_to_z W cx1) in *.
      set (y1 := sbp_code_to_z W cy1) in *.
      set (x2 := sbp_code_to_z W cx2) in *.
      set (y2 := sbp_code_to_z W cy2) in *.
      fold A B in Heq1, Heq2.
      destruct (Z.eqb_spec cx1 cx2) as [Hxeq | Hxne].
      * subst cx2. change x2 with x1 in Heq2, Hbx2.
        destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [Hyn | Hyn];
          [left; reflexivity |].
        assert (Hysum : (y1 + y2) mod p <> 0)
          by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2)) H0)).
        right.
        assert (Hyeq : y1 = y2).
        { assert (Hdiff : res_eq p ((y1 - y2) * (y1 + y2)) 0).
          { replace ((y1 - y2) * (y1 + y2)) with (y1 * y1 - y2 * y2) by ring.
            eapply res_eq_trans; [apply res_sub_compat; [lia | exact Heq1 | exact Heq2] |].
            replace (x1 * x1 * x1 + A * x1 + B - (x1 * x1 * x1 + A * x1 + B)) with 0 by ring; apply res_eq_refl. }
          apply res_eq_zero_iff_mod in Hdiff.
          destruct (prime_mod_mul_zero p (y1 - y2) (y1 + y2) Hp Hdiff) as [Hd | Hs]; [| contradiction].
          exact (srem_z_unique_odd p y1 y2 Hp ltac:(lia)
                   (proj2 (res_eq_iff_divide p y1 y2 ltac:(lia)) (proj1 (Z.mod_divide (y1 - y2) p ltac:(lia)) Hd))
                   Hby1 Hby2). }
        rewrite <- Hyeq in Hysum.
        assert (H2y_nz : (2 * y1) mod p <> 0)
          by (intro H0; apply Hysum; replace (y1 + y1) with (2 * y1) by ring; exact H0).
        pose proof (fp_mul_spec W p F cx1 cx1 (conj Hvx1 Hbx1) (conj Hvx1 Hbx1)) as [Hsq_v Hsq_r].
        set (csq := fp_mul W p F cx1 cx1) in *.
        pose proof (fp_add_spec W p F csq csq Hsq_v Hsq_v) as [H2sq_v _].
        pose proof (fp_add_res F ltac:(lia) csq csq Hsq_v Hsq_v) as H2sq_r.
        set (c2sq := fp_add W p F csq csq) in *.
        pose proof (fp_add_spec W p F c2sq csq H2sq_v Hsq_v) as [H3sq_v _].
        pose proof (fp_add_res F ltac:(lia) c2sq csq H2sq_v Hsq_v) as H3sq_r.
        set (c3sq := fp_add W p F c2sq csq) in *.
        pose proof (fp_add_spec W p F c3sq cA H3sq_v HcA) as [Hnum_v _].
        pose proof (fp_add_res F ltac:(lia) c3sq cA H3sq_v HcA) as Hnum_r.
        set (cnum := fp_add W p F c3sq cA) in *.
        pose proof (fp_add_spec W p F cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as [Hden_v _].
        pose proof (fp_add_res F ltac:(lia) cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as Hden_r.
        set (cden := fp_add W p F cy1 cy1) in *.
        fold x1 in Hsq_r. fold y1 in Hden_r. fold A in Hnum_r.
        assert (Hden_res : res_eq p (sbp_code_to_z W cden) (2 * y1))
          by (eapply res_eq_trans; [exact Hden_r | replace (y1 + y1) with (2 * y1) by ring; apply res_eq_refl]).
        assert (Hden_nz : sbp_code_to_z W cden mod p <> 0)
          by (unfold res_eq, res_red in Hden_res; congruence).
        assert (Hnum_res : res_eq p (sbp_code_to_z W cnum) (3 * x1 * x1 + A)).
        { eapply res_eq_trans; [exact Hnum_r |].
          apply res_add_compat; [lia | | apply res_eq_refl].
          eapply res_eq_trans; [exact H3sq_r |].
          eapply res_eq_trans; [apply res_add_compat; [lia | exact H2sq_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsq_r | exact Hsq_r] | exact Hsq_r] |].
          replace (x1 * x1 + x1 * x1 + x1 * x1) with (3 * x1 * x1) by ring; apply res_eq_refl. }
        pose proof (fp_div_spec W p F cnum cden Hnum_v Hden_v Hden_nz) as [Hm_v Hm_r].
        set (cm := fp_div W p F cnum cden) in *.
        set (m := sbp_code_to_z W cm) in *.
        assert (H2ym : res_eq p (2 * y1 * m) (3 * x1 * x1 + A)).
        { eapply res_eq_trans; [replace (2 * y1 * m) with (m * (2 * y1)) by ring;
                               apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hden_res] |].
          eapply res_eq_trans; [exact Hm_r | exact Hnum_res]. }
        pose proof (fp_mul_spec W p F cm cm Hm_v Hm_v) as [Hmm_v Hmm_r].
        set (cmm := fp_mul W p F cm cm) in *. fold m in Hmm_r.
        pose proof (fp_sub_spec W p F cmm cx1 Hmm_v (conj Hvx1 Hbx1)) as [Ht1_v _].
        pose proof (fp_sub_res F ltac:(lia) cmm cx1 Hmm_v (conj Hvx1 Hbx1)) as Ht1_r.
        set (ct1 := fp_sub W p F cmm cx1) in *. fold x1 in Ht1_r.
        pose proof (fp_sub_spec W p F ct1 cx1 Ht1_v (conj Hvx1 Hbx1)) as [Hx3_v _].
        pose proof (fp_sub_res F ltac:(lia) ct1 cx1 Ht1_v (conj Hvx1 Hbx1)) as Hx3_r.
        set (cx3 := fp_sub W p F ct1 cx1) in *. fold x1 in Hx3_r.
        pose proof (fp_sub_spec W p F cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as [Hdx_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as Hdx_r.
        set (cdx := fp_sub W p F cx1 cx3) in *. fold x1 in Hdx_r.
        pose proof (fp_mul_spec W p F cm cdx Hm_v Hdx_v) as [Hmd_v Hmd_r].
        set (cmd := fp_mul W p F cm cdx) in *. fold m in Hmd_r.
        pose proof (fp_sub_spec W p F cmd cy1 Hmd_v (conj Hvy1 Hby1)) as [Hy3_v _].
        pose proof (fp_sub_res F ltac:(lia) cmd cy1 Hmd_v (conj Hvy1 Hby1)) as Hy3_r.
        set (cy3 := fp_sub W p F cmd cy1) in *. fold y1 in Hy3_r.
        split; [exact Hx3_v | split; [exact Hy3_v |]].
        set (x3 := sbp_code_to_z W cx3) in *.
        set (y3 := sbp_code_to_z W cy3) in *.
        assert (Hx3_eq : res_eq p x3 (m * m - 2 * x1)).
        { eapply res_eq_trans; [exact Hx3_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl] |].
          replace (m * m - x1 - x1) with (m * m - 2 * x1) by ring; apply res_eq_refl. }
        assert (Hy3_eq : res_eq p y3 (m * (x1 - x3) - y1)).
        { eapply res_eq_trans; [exact Hy3_r |].
          apply res_sub_compat; [lia | | apply res_eq_refl].
          eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]]. }
        eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hy3_eq | exact Hy3_eq] |].
        eapply res_eq_trans with (b := (m * (x1 - (m * m - 2 * x1)) - y1) * (m * (x1 - (m * m - 2 * x1)) - y1));
          [apply res_mul_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | apply res_sub_compat; [lia | apply res_eq_refl | exact Hx3_eq]] | apply res_eq_refl]
                                      | apply res_sub_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | apply res_sub_compat; [lia | apply res_eq_refl | exact Hx3_eq]] | apply res_eq_refl]] |].
        eapply res_eq_trans with (b := y1 * y1 + (m * m * (x1 - (m * m - 2 * x1)) * (x1 - (m * m - 2 * x1)) - (2 * y1 * m) * (x1 - (m * m - 2 * x1)))).
        -- replace ((m * (x1 - (m * m - 2 * x1)) - y1) * (m * (x1 - (m * m - 2 * x1)) - y1))
             with (y1 * y1 + (m * m * (x1 - (m * m - 2 * x1)) * (x1 - (m * m - 2 * x1)) - 2 * y1 * m * (x1 - (m * m - 2 * x1)))) by ring; apply res_eq_refl.
        -- eapply res_eq_trans.
           ++ apply res_add_compat; [lia | exact Heq1 | apply res_sub_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | exact H2ym | apply res_eq_refl]]].
           ++ eapply res_eq_trans with (b := (m * m - 2 * x1) * (m * m - 2 * x1) * (m * m - 2 * x1) + A * (m * m - 2 * x1) + B).
              ** replace (x1 * x1 * x1 + A * x1 + B + (m * m * (x1 - (m * m - 2 * x1)) * (x1 - (m * m - 2 * x1)) - (3 * x1 * x1 + A) * (x1 - (m * m - 2 * x1))))
                   with ((m * m - 2 * x1) * (m * m - 2 * x1) * (m * m - 2 * x1) + A * (m * m - 2 * x1) + B) by ring; apply res_eq_refl.
              ** apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_mul_compat; [lia | apply res_mul_compat; [lia | apply res_eq_sym; exact Hx3_eq | apply res_eq_sym; exact Hx3_eq] | apply res_eq_sym; exact Hx3_eq] | apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hx3_eq]] | apply res_eq_refl].
      * right.
        assert (Hdx_nz : (x2 - x1) mod p <> 0).
        { intro H0. apply Hxne.
          apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)).
          apply res_eq_sym, res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]. }
        pose proof (fp_sub_spec W p F cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as [Hdy_v _].
        pose proof (fp_sub_res F ltac:(lia) cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as Hdy_r.
        set (cdy := fp_sub W p F cy2 cy1) in *. fold y1 y2 in Hdy_r.
        pose proof (fp_sub_spec W p F cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as [Hdx0_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as Hdx0_r.
        set (cdx0 := fp_sub W p F cx2 cx1) in *. fold x1 x2 in Hdx0_r.
        assert (Hdx0_nz : sbp_code_to_z W cdx0 mod p <> 0)
          by (unfold res_eq, res_red in Hdx0_r; congruence).
        pose proof (fp_div_spec W p F cdy cdx0 Hdy_v Hdx0_v Hdx0_nz) as [Hm_v Hm_r].
        set (cm := fp_div W p F cdy cdx0) in *.
        set (m := sbp_code_to_z W cm) in *.
        assert (Hyd : res_eq p (m * (x2 - x1)) (y2 - y1)).
        { eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hdx0_r] |].
          eapply res_eq_trans; [exact Hm_r | exact Hdy_r]. }
        pose proof (fp_mul_spec W p F cm cm Hm_v Hm_v) as [Hmm_v Hmm_r].
        set (cmm := fp_mul W p F cm cm) in *. fold m in Hmm_r.
        pose proof (fp_sub_spec W p F cmm cx1 Hmm_v (conj Hvx1 Hbx1)) as [Ht1_v _].
        pose proof (fp_sub_res F ltac:(lia) cmm cx1 Hmm_v (conj Hvx1 Hbx1)) as Ht1_r.
        set (ct1 := fp_sub W p F cmm cx1) in *. fold x1 in Ht1_r.
        pose proof (fp_sub_spec W p F ct1 cx2 Ht1_v (conj Hvx2 Hbx2)) as [Hx3_v _].
        pose proof (fp_sub_res F ltac:(lia) ct1 cx2 Ht1_v (conj Hvx2 Hbx2)) as Hx3_r.
        set (cx3 := fp_sub W p F ct1 cx2) in *. fold x2 in Hx3_r.
        pose proof (fp_sub_spec W p F cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as [Hdx_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as Hdx_r.
        set (cdx := fp_sub W p F cx1 cx3) in *. fold x1 in Hdx_r.
        pose proof (fp_mul_spec W p F cm cdx Hm_v Hdx_v) as [Hmd_v Hmd_r].
        set (cmd := fp_mul W p F cm cdx) in *. fold m in Hmd_r.
        pose proof (fp_sub_spec W p F cmd cy1 Hmd_v (conj Hvy1 Hby1)) as [Hy3_v _].
        pose proof (fp_sub_res F ltac:(lia) cmd cy1 Hmd_v (conj Hvy1 Hby1)) as Hy3_r.
        set (cy3 := fp_sub W p F cmd cy1) in *. fold y1 in Hy3_r.
        split; [exact Hx3_v | split; [exact Hy3_v |]].
        set (x3 := sbp_code_to_z W cx3) in *.
        set (y3 := sbp_code_to_z W cy3) in *.
        assert (Hx3_eq : res_eq p x3 (m * m - x1 - x2)).
        { eapply res_eq_trans; [exact Hx3_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl]. }
        assert (Hy3_eq : res_eq p y3 (m * (x1 - x3) - y1)).
        { eapply res_eq_trans; [exact Hy3_r |].
          apply res_sub_compat; [lia | | apply res_eq_refl].
          eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]]. }
        assert (H2ym : res_eq p (2 * y1 * m)
                                (x2 * x2 + x1 * x2 + x1 * x1 + A - m * m * (x2 - x1))).
        { apply (prime_mod_cancel_l p (x2 - x1) _ _ Hp Hdx_nz).
          eapply res_eq_trans.
          - replace ((x2 - x1) * (2 * y1 * m)) with ((m * (x2 - x1)) * (2 * y1)) by ring.
            apply res_mul_compat; [lia | exact Hyd | apply res_eq_refl].
          - replace ((y2 - y1) * (2 * y1)) with ((y2 * y2 - y1 * y1) - (y2 - y1) * (y2 - y1)) by ring.
            eapply res_eq_trans.
            + apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Heq2 | exact Heq1] |].
              apply res_mul_compat; [lia | apply res_eq_sym; exact Hyd | apply res_eq_sym; exact Hyd].
            + replace (x2 * x2 * x2 + A * x2 + B - (x1 * x1 * x1 + A * x1 + B) -
                       m * (x2 - x1) * (m * (x2 - x1)))
                with ((x2 - x1) * (x2 * x2 + x1 * x2 + x1 * x1 + A - m * m * (x2 - x1))) by ring.
              apply res_eq_refl. }
        eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hy3_eq | exact Hy3_eq] |].
        eapply res_eq_trans with (b := (m * (x1 - (m * m - x1 - x2)) - y1) * (m * (x1 - (m * m - x1 - x2)) - y1));
          [apply res_mul_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | apply res_sub_compat; [lia | apply res_eq_refl | exact Hx3_eq]] | apply res_eq_refl]
                                      | apply res_sub_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | apply res_sub_compat; [lia | apply res_eq_refl | exact Hx3_eq]] | apply res_eq_refl]] |].
        eapply res_eq_trans with (b := y1 * y1 + (m * m * (x1 - (m * m - x1 - x2)) * (x1 - (m * m - x1 - x2)) - (2 * y1 * m) * (x1 - (m * m - x1 - x2)))).
        -- replace ((m * (x1 - (m * m - x1 - x2)) - y1) * (m * (x1 - (m * m - x1 - x2)) - y1))
             with (y1 * y1 + (m * m * (x1 - (m * m - x1 - x2)) * (x1 - (m * m - x1 - x2)) - 2 * y1 * m * (x1 - (m * m - x1 - x2)))) by ring; apply res_eq_refl.
        -- eapply res_eq_trans.
           ++ apply res_add_compat; [lia | exact Heq1 | apply res_sub_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | exact H2ym | apply res_eq_refl]]].
           ++ eapply res_eq_trans with (b := (m * m - x1 - x2) * (m * m - x1 - x2) * (m * m - x1 - x2) + A * (m * m - x1 - x2) + B).
              ** replace (x1 * x1 * x1 + A * x1 + B + (m * m * (x1 - (m * m - x1 - x2)) * (x1 - (m * m - x1 - x2)) - (x2 * x2 + x1 * x2 + x1 * x1 + A - m * m * (x2 - x1)) * (x1 - (m * m - x1 - x2))))
                   with ((m * m - x1 - x2) * (m * m - x1 - x2) * (m * m - x1 - x2) + A * (m * m - x1 - x2) + B) by ring; apply res_eq_refl.
              ** apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_mul_compat; [lia | apply res_mul_compat; [lia | apply res_eq_sym; exact Hx3_eq | apply res_eq_sym; exact Hx3_eq] | apply res_eq_sym; exact Hx3_eq] | apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hx3_eq]] | apply res_eq_refl].
Qed.

Theorem sbp_ec_add_comm : forall (W : nat) p (F : SbpTwoReadingFp W p) cA cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_ec_on_curve W p cA cB P ->
  sbp_ec_on_curve W p cA cB Q ->
  sbp_ec_add W p F cA P Q = sbp_ec_add W p F cA Q P.
Proof.
  intros W p F cA cB P Q HW Hp Hp3 Hfit HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  set (A := sbp_code_to_z W cA) in *.
  set (B := sbp_code_to_z W cB) in *.
  destruct HP as [-> | [[Hvx1 Hbx1] [[Hvy1 Hby1] Heq1]]].
  - rewrite (sbp_ec_add_inf_l W p F cA cB Q HW HQ), (sbp_ec_add_inf_r W p F cA cB Q HW HQ). reflexivity.
  - destruct HQ as [-> | [[Hvx2 Hbx2] [[Hvy2 Hby2] Heq2]]].
    + rewrite (sbp_ec_add_inf_r W p F cA cB P HW (or_intror (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)))),
              (sbp_ec_add_inf_l W p F cA cB P HW (or_intror (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)))).
      reflexivity.
    + destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
      destruct (sbp_ec_disjoint W p cx1 cy1 HW (conj Hvx1 Hbx1) (conj Hvy1 Hby1)) as [Hi1 [Hn1 _]].
      destruct (sbp_ec_disjoint W p cx2 cy2 HW (conj Hvx2 Hbx2) (conj Hvy2 Hby2)) as [Hi2 [Hn2 _]].
      pose proof (sbp_z_code_range W cx1 HW Hvx1) as Hcx1_rng.
      pose proof (sbp_z_code_range W cx2 HW Hvx2) as Hcx2_rng.
      pose proof (sbp_z_code_range W cy1 HW Hvy1) as Hcy1_rng.
      pose proof (sbp_z_code_range W cy2 HW Hvy2) as Hcy2_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy1) HW
                    (proj1 (sbp_fp_code_valid_neg W p cy1 HW (conj Hvy1 Hby1)))) as Hny1_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy2) HW
                    (proj1 (sbp_fp_code_valid_neg W p cy2 HW (conj Hvy2 Hby2)))) as Hny2_rng.
      unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd orb].
      rewrite (sbp_xor_clz_match_bool W cx1 cx2 Hcx1_rng Hcx2_rng).
      rewrite (sbp_xor_clz_match_bool W cx2 cx1 Hcx2_rng Hcx1_rng).
      rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) Hcy2_rng Hny1_rng).
      rewrite (sbp_xor_clz_match_bool W cy1 (sbp_neg h cy2) Hcy1_rng Hny2_rng).
      set (x1 := sbp_code_to_z W cx1) in *.
      set (y1 := sbp_code_to_z W cy1) in *.
      set (x2 := sbp_code_to_z W cx2) in *.
      set (y2 := sbp_code_to_z W cy2) in *.
      fold A B in Heq1, Heq2.
      destruct (Z.eqb_spec cx1 cx2) as [Hxeq | Hxne].
      * subst cx2. rewrite Z.eqb_refl. change x2 with x1 in Heq2, Hbx2.
        assert (Hinv_sym : (cy2 =? sbp_neg h cy1) = (cy1 =? sbp_neg h cy2)).
        { destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [H1 | H1];
          destruct (Z.eqb_spec cy1 (sbp_neg h cy2)) as [H2 | H2]; try reflexivity.
          - exfalso. apply H2.
            apply (proj2 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit (conj Hvy2 Hby2) (conj Hvy1 Hby1))).
            rewrite Z.add_comm.
            exact (proj1 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2)) H1).
          - exfalso. apply H1.
            apply (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2))).
            rewrite Z.add_comm.
            exact (proj1 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit (conj Hvy2 Hby2) (conj Hvy1 Hby1)) H2). }
        rewrite Hinv_sym.
        destruct (Z.eqb_spec cy1 (sbp_neg h cy2)) as [Hyn | Hyn]; [reflexivity |].
        assert (Hys : (y1 + y2) mod p <> 0)
          by (intro H0; apply Hyn; apply (proj2 (sbp_fp_neg_match_iff W p cy2 cy1 HW Hp ltac:(lia) Hfit (conj Hvy2 Hby2) (conj Hvy1 Hby1))); rewrite Z.add_comm; exact H0).
        assert (Hyeq : y1 = y2).
        { assert (Hdiff : res_eq p ((y1 - y2) * (y1 + y2)) 0).
          { replace ((y1 - y2) * (y1 + y2)) with (y1 * y1 - y2 * y2) by ring.
            eapply res_eq_trans; [apply res_sub_compat; [lia | exact Heq1 | exact Heq2] |].
            replace (x1 * x1 * x1 + A * x1 + B - (x1 * x1 * x1 + A * x1 + B)) with 0 by ring; apply res_eq_refl. }
          apply res_eq_zero_iff_mod in Hdiff.
          destruct (prime_mod_mul_zero p (y1 - y2) (y1 + y2) Hp Hdiff) as [Hd | Hs]; [| contradiction].
          exact (srem_z_unique_odd p y1 y2 Hp ltac:(lia)
                   (proj2 (res_eq_iff_divide p y1 y2 ltac:(lia)) (proj1 (Z.mod_divide (y1 - y2) p ltac:(lia)) Hd))
                   Hby1 Hby2). }
        assert (Hcy_eq : cy1 = cy2).
        { apply (sbp_fp_code_inj W p cy1 cy2 HW Hp ltac:(lia) (conj Hvy1 Hby1) (conj Hvy2 Hby2)).
          fold y1 y2; rewrite Hyeq; apply res_eq_refl. }
        rewrite <- Hcy_eq. reflexivity.
      * assert (Hxne' : cx2 <> cx1) by congruence.
        rewrite (proj2 (Z.eqb_neq _ _) Hxne').
        assert (Hdx_nz : (x2 - x1) mod p <> 0).
        { intro H0. apply Hxne.
          apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)).
          apply res_eq_sym, res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]. }
        pose proof (fp_sub_spec W p F cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as [Hdy1_v _].
        pose proof (fp_sub_res F ltac:(lia) cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as Hdy1_r.
        pose proof (fp_sub_spec W p F cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as [Hdx1_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as Hdx1_r.
        pose proof (fp_sub_spec W p F cy1 cy2 (conj Hvy1 Hby1) (conj Hvy2 Hby2)) as [Hdy2_v _].
        pose proof (fp_sub_res F ltac:(lia) cy1 cy2 (conj Hvy1 Hby1) (conj Hvy2 Hby2)) as Hdy2_r.
        pose proof (fp_sub_spec W p F cx1 cx2 (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)) as [Hdx2_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx2 (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)) as Hdx2_r.
        fold x1 y1 x2 y2 in Hdy1_r, Hdx1_r, Hdy2_r, Hdx2_r.
        assert (Hdx1_nz : sbp_code_to_z W (fp_sub W p F cx2 cx1) mod p <> 0)
          by (unfold res_eq, res_red in Hdx1_r; congruence).
        assert (Hdx2_nz : sbp_code_to_z W (fp_sub W p F cx1 cx2) mod p <> 0).
        { intro H0. apply Hdx_nz.
          assert (Hr : res_eq p (x1 - x2) 0)
            by (eapply res_eq_trans; [apply res_eq_sym; exact Hdx2_r | rewrite res_eq_zero_iff_mod; exact H0]).
          apply res_eq_zero_iff_mod.
          replace (x2 - x1) with (- (x1 - x2)) by ring.
          apply res_neg_compat with (m := p) in Hr; [| lia].
          replace (- 0) with 0 in Hr by ring. exact Hr. }
        pose proof (fp_div_spec W p F _ _ Hdy1_v Hdx1_v Hdx1_nz) as [Hm1_v Hm1_r].
        pose proof (fp_div_spec W p F _ _ Hdy2_v Hdx2_v Hdx2_nz) as [Hm2_v Hm2_r].
        set (cm1 := fp_div W p F (fp_sub W p F cy2 cy1) (fp_sub W p F cx2 cx1)) in *.
        set (cm2 := fp_div W p F (fp_sub W p F cy1 cy2) (fp_sub W p F cx1 cx2)) in *.
        assert (Hm_eq : res_eq p (sbp_code_to_z W cm1) (sbp_code_to_z W cm2)).
        { eapply res_eq_trans with (b := 1 * sbp_code_to_z W cm2); [| replace (1 * sbp_code_to_z W cm2) with (sbp_code_to_z W cm2) by ring; apply res_eq_refl].
          apply (fp_div_res_scale F Hp ltac:(lia) _ _ _ _ 1 Hdy2_v Hdx2_v Hdy1_v Hdx1_v Hdx2_nz Hdx1_nz).
          eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hdy1_r | exact Hdx2_r] |].
          replace ((y2 - y1) * (x1 - x2)) with (1 * ((y1 - y2) * (x2 - x1))) by ring.
          apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_sym; exact Hdy2_r | apply res_eq_sym; exact Hdx1_r]]. }
        assert (Hyd : res_eq p (sbp_code_to_z W cm1 * (x1 - x2)) (y1 - y2)).
        { assert (H1 : res_eq p (sbp_code_to_z W cm1 * (x2 - x1)) (y2 - y1))
            by (eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hdx1_r] | eapply res_eq_trans; [exact Hm1_r | exact Hdy1_r]]).
          replace (sbp_code_to_z W cm1 * (x1 - x2)) with (- (sbp_code_to_z W cm1 * (x2 - x1))) by ring.
          replace (y1 - y2) with (- (y2 - y1)) by ring.
          apply res_neg_compat; [lia | exact H1]. }
        pose proof (fp_mul_spec W p F cm1 cm1 Hm1_v Hm1_v) as [Hmm1_v Hmm1_r].
        pose proof (fp_mul_spec W p F cm2 cm2 Hm2_v Hm2_v) as [Hmm2_v Hmm2_r].
        pose proof (fp_sub_spec W p F _ cx1 Hmm1_v (conj Hvx1 Hbx1)) as [Ht1_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx1 Hmm1_v (conj Hvx1 Hbx1)) as Ht1_r.
        pose proof (fp_sub_spec W p F _ cx2 Ht1_v (conj Hvx2 Hbx2)) as [Hx3_1_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx2 Ht1_v (conj Hvx2 Hbx2)) as Hx3_1_r.
        pose proof (fp_sub_spec W p F _ cx2 Hmm2_v (conj Hvx2 Hbx2)) as [Ht2_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx2 Hmm2_v (conj Hvx2 Hbx2)) as Ht2_r.
        pose proof (fp_sub_spec W p F _ cx1 Ht2_v (conj Hvx1 Hbx1)) as [Hx3_2_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx1 Ht2_v (conj Hvx1 Hbx1)) as Hx3_2_r.
        set (cx3_1 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm1 cm1) cx1) cx2) in *.
        set (cx3_2 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm2 cm2) cx2) cx1) in *.
        fold x1 x2 in Ht1_r, Hx3_1_r, Ht2_r, Hx3_2_r.
        assert (Hx3_eq : res_eq p (sbp_code_to_z W cx3_1) (sbp_code_to_z W cx3_2)).
        { eapply res_eq_trans; [exact Hx3_1_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm1_r | apply res_eq_refl] | apply res_eq_refl] |].
          eapply res_eq_trans with (b := sbp_code_to_z W cm2 * sbp_code_to_z W cm2 - x2 - x1).
          - replace (sbp_code_to_z W cm2 * sbp_code_to_z W cm2 - x2 - x1)
              with (sbp_code_to_z W cm2 * sbp_code_to_z W cm2 - x1 - x2) by ring.
            apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hm_eq | exact Hm_eq] | apply res_eq_refl] | apply res_eq_refl].
          - eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_eq_sym; exact Hmm2_r | apply res_eq_refl] | apply res_eq_refl] |].
            eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_eq_sym; exact Ht2_r | apply res_eq_refl] |].
            apply res_eq_sym; exact Hx3_2_r. }
        pose proof (fp_sub_spec W p F cx1 cx3_1 (conj Hvx1 Hbx1) Hx3_1_v) as [Hd1_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx3_1 (conj Hvx1 Hbx1) Hx3_1_v) as Hd1_r.
        pose proof (fp_mul_spec W p F cm1 _ Hm1_v Hd1_v) as [Hp1_v Hp1_r].
        pose proof (fp_sub_spec W p F _ cy1 Hp1_v (conj Hvy1 Hby1)) as [Hy3_1_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy1 Hp1_v (conj Hvy1 Hby1)) as Hy3_1_r.
        pose proof (fp_sub_spec W p F cx2 cx3_2 (conj Hvx2 Hbx2) Hx3_2_v) as [Hd2_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2 cx3_2 (conj Hvx2 Hbx2) Hx3_2_v) as Hd2_r.
        pose proof (fp_mul_spec W p F cm2 _ Hm2_v Hd2_v) as [Hp2_v Hp2_r].
        pose proof (fp_sub_spec W p F _ cy2 Hp2_v (conj Hvy2 Hby2)) as [Hy3_2_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy2 Hp2_v (conj Hvy2 Hby2)) as Hy3_2_r.
        fold x1 y1 x2 y2 in Hd1_r, Hy3_1_r, Hd2_r, Hy3_2_r.
        assert (Hy3_eq : res_eq p (sbp_code_to_z W (fp_sub W p F (fp_mul W p F cm1 (fp_sub W p F cx1 cx3_1)) cy1))
                                  (sbp_code_to_z W (fp_sub W p F (fp_mul W p F cm2 (fp_sub W p F cx2 cx3_2)) cy2))).
        { eapply res_eq_trans; [exact Hy3_1_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hp1_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hd1_r]] | apply res_eq_refl] |].
          eapply res_eq_trans with (b := sbp_code_to_z W cm1 * (x1 - x2) + (sbp_code_to_z W cm1 * (x2 - sbp_code_to_z W cx3_1) - y1)).
          - replace (sbp_code_to_z W cm1 * (x1 - x2) + (sbp_code_to_z W cm1 * (x2 - sbp_code_to_z W cx3_1) - y1))
              with (sbp_code_to_z W cm1 * (x1 - sbp_code_to_z W cx3_1) - y1) by ring; apply res_eq_refl.
          - eapply res_eq_trans with (b := y1 - y2 + (sbp_code_to_z W cm2 * (x2 - sbp_code_to_z W cx3_2) - y1)).
            + apply res_add_compat; [lia | exact Hyd | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hm_eq | apply res_sub_compat; [lia | apply res_eq_refl | exact Hx3_eq]] | apply res_eq_refl]].
            + eapply res_eq_trans with (b := sbp_code_to_z W cm2 * (x2 - sbp_code_to_z W cx3_2) - y2).
              * replace (y1 - y2 + (sbp_code_to_z W cm2 * (x2 - sbp_code_to_z W cx3_2) - y1))
                  with (sbp_code_to_z W cm2 * (x2 - sbp_code_to_z W cx3_2) - y2) by ring; apply res_eq_refl.
              * apply res_eq_sym.
                eapply res_eq_trans; [exact Hy3_2_r |].
                apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hp2_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hd2_r]] | apply res_eq_refl]. }
        f_equal.
        -- exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hx3_1_v Hx3_2_v Hx3_eq).
        -- exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_1_v Hy3_2_v Hy3_eq).
Qed.
