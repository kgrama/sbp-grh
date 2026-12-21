(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126d_GlvEndoJ0.v — SBP-Native GLV Family I: j = 0 Hexagonal / Eisenstein
 *   Endomorphism [phi_beta(cx, cy) = (fp_mul F cbeta cx, cy)], Z[omega] Bridge,
 *   and P00G Multiplicative-Reading Order-3 Exponent Shift.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Setoid Morphisms Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains N19_ResidueModLine
                        N21a_EisensteinNormParityLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField
                        P126c_SbpEllipticCurve.

Open Scope Z_scope.

Definition sbp_glv_j0_phi (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cbeta : Z) (P : Z * Z) : Z * Z :=
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (fp_mul W p F cbeta (fst P), snd P).

Lemma sbp_glv_j0_beta_cube : forall p beta,
  Z.prime p -> 2 < p -> res_eq p (beta * beta + beta + 1) 0 ->
  res_eq p (beta * beta * beta) 1 /\ beta mod p <> 0.
Proof.
  intros p beta _ Hp2 Hb.
  assert (Hcube : res_eq p (beta * beta * beta) 1)
    by (replace (beta * beta * beta) with ((beta - 1) * (beta * beta + beta + 1) + 1) by ring;
        rewrite Hb; replace ((beta - 1) * 0 + 1) with 1 by ring; reflexivity).
  split; [exact Hcube | intro H0].
  apply res_eq_iff_divide in Hcube as [k Hk]; [| lia].
  apply Z.mod_divide in H0 as [q Hq]; [| lia].
  assert (H1 : (p | 1)) by (exists (q * q * q * p * p - k); clear - Hk Hq; nia).
  destruct H1 as [r Hr]. clear - Hp2 Hr. assert (r <= - 1 \/ r = 0 \/ 1 <= r) by lia. intuition nia.
Qed.

Theorem sbp_glv_j0_phi_exp_order3 : forall p e_beta e,
  2 < p -> 3 * e_beta = p - 1 ->
  rd_ang_mod (p - 1) (sbp_fp_mul_exp p (sbp_fp_mul_exp p (sbp_fp_mul_exp p e e_beta) e_beta) e_beta) =
  rd_ang_mod (p - 1) e.
Proof.
  intros p e_beta e Hp2 Heb.
  unfold rd_ang_mod, sbp_fp_mul_exp.
  rewrite !line_add_mod_zero, Z.mod_mod by lia.
  repeat (rewrite Zplus_mod_idemp_l || rewrite <- Z.add_assoc).
  replace (e + (e_beta + (e_beta + e_beta))) with (e + 1 * (p - 1)) by lia.
  apply Z.mod_add. lia.
Qed.

Theorem sbp_glv_j0_phi_on_curve : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 ->
  sbp_ec_on_curve W p c_zero cB P ->
  sbp_ec_on_curve W p c_zero cB (sbp_glv_j0_phi W p F cbeta P).
Proof.
  intros W p F cbeta cB P HW Hp Hp3 _ Hcb beta Hb [-> | [Hx [Hy Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j0_phi. rewrite Hin, Hii. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    unfold sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx Hcb Hx) as [Hvx' Hrx']. fold beta in Hrx'.
    destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube _].
    pose proof (proj2 (sbp_fp_zero_valid W p HW ltac:(lia))) as Hc0.
    right. split; [exact Hvx' | split; [exact Hy |]]. cbn [fst snd].
    rewrite Hc0 in Heq |- *. rewrite Heq, Hrx'.
    set (x := sbp_code_to_z W cx). set (B := sbp_code_to_z W cB).
    replace (beta * x * (beta * x) * (beta * x) + 0 * (beta * x) + B)
      with ((beta * beta * beta) * (x * x * x) + B) by ring.
    rewrite Hcube. apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Theorem sbp_glv_j0_phi_neg : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta -> sbp_ec_on_curve W p c_zero cB P ->
  sbp_glv_j0_phi W p F cbeta (sbp_ec_neg W P) = sbp_ec_neg W (sbp_glv_j0_phi W p F cbeta P).
Proof.
  intros W p F cbeta cB P HW _ _ _ Hcb [-> | [Hx [Hy _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j0_phi, sbp_ec_neg. rewrite Hin, Hii, Hin, Hii. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    destruct (sbp_ec_disjoint W p cx _ HW Hx (sbp_fp_code_valid_neg W p cy HW Hy)) as [Hi1 [Hn1 _]].
    destruct (sbp_ec_disjoint W p _ cy HW (proj1 (fp_mul_spec W p F cbeta cx Hcb Hx)) Hy) as [Hi2 [Hn2 _]].
    unfold sbp_ec_neg, sbp_glv_j0_phi. rewrite Hn, Hi; cbn [fst snd]; rewrite Hn1, Hi1, Hn2, Hi2; cbn [fst snd]. reflexivity.
Qed.

Theorem sbp_glv_j0_phi_order3 : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 -> sbp_ec_on_curve W p c_zero cB P ->
  sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta P)) = P.
Proof.
  intros W p F cbeta cB P HW Hp Hp3 _ Hcb beta Hb [-> | [Hx [Hy _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j0_phi. rewrite Hin, Hii, Hin, Hii, Hin, Hii. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    destruct (fp_mul_spec W p F cbeta cx Hcb Hx) as [Hv1 Hr1].
    destruct (fp_mul_spec W p F cbeta _ Hcb Hv1) as [Hv2 Hr2].
    destruct (fp_mul_spec W p F cbeta _ Hcb Hv2) as [Hv3 Hr3].
    destruct (sbp_ec_disjoint W p _ cy HW Hv1 Hy) as [Hi1 [Hn1 _]].
    destruct (sbp_ec_disjoint W p _ cy HW Hv2 Hy) as [Hi2 [Hn2 _]].
    destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube _].
    unfold sbp_glv_j0_phi. rewrite Hn, Hi; cbn [fst snd]; rewrite Hn1, Hi1; cbn [fst snd]; rewrite Hn2, Hi2; cbn [fst snd]. f_equal.
    apply (sbp_fp_code_inj W p _ cx HW Hp ltac:(lia) Hv3 Hx).
    fold beta in Hr1, Hr2, Hr3. rewrite Hr3, Hr2, Hr1.
    replace (beta * (beta * (beta * sbp_code_to_z W cx))) with ((beta * beta * beta) * sbp_code_to_z W cx) by ring.
    rewrite Hcube, Z.mul_1_l. reflexivity.
Qed.

Theorem sbp_glv_j0_phi_hom : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 ->
  sbp_ec_on_curve W p c_zero cB P -> sbp_ec_on_curve W p c_zero cB Q ->
  sbp_glv_j0_phi W p F cbeta (sbp_ec_add W p F c_zero P Q) =
    sbp_ec_add W p F c_zero (sbp_glv_j0_phi W p F cbeta P) (sbp_glv_j0_phi W p F cbeta Q).
Proof.
  intros W p F cbeta cB P Q HW Hp Hp3 Hfit Hcb beta Hb HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube Hbnz].
  pose proof (sbp_fp_zero_valid W p HW ltac:(lia)) as [Hc0_v Hc0_z].
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB P HW Hp Hp3 Hfit Hcb Hb HP) as HPp.
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB Q HW Hp Hp3 Hfit Hcb Hb HQ) as HQp.
  destruct (sbp_ec_inf_flags W HW) as [Hin Hii].
  assert (Hphi_inf : sbp_glv_j0_phi W p F cbeta (sbp_ec_inf W) = sbp_ec_inf W)
    by (unfold sbp_glv_j0_phi; rewrite Hin, Hii; reflexivity).
  destruct HP as [-> | [Hx1 [Hy1 He1]]];
    [rewrite (sbp_ec_add_inf_l W p F c_zero cB Q HW HQ), Hphi_inf, (sbp_ec_add_inf_l W p F c_zero cB _ HW HQp); reflexivity |].
  destruct HQ as [-> | [Hx2 [Hy2 He2]]];
    [rewrite (sbp_ec_add_inf_r W p F c_zero cB P HW (or_intror (conj Hx1 (conj Hy1 He1)))),
             Hphi_inf, (sbp_ec_add_inf_r W p F c_zero cB _ HW HPp); reflexivity |].
  destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx1 cy1 HW Hx1 Hy1) as [Hi1 [Hn1 _]].
  destruct (sbp_ec_disjoint W p cx2 cy2 HW Hx2 Hy2) as [Hi2 [Hn2 _]].
  destruct (fp_mul_spec W p F cbeta cx1 Hcb Hx1) as [Hvx1p Hrx1p]. fold beta in Hrx1p.
  destruct (fp_mul_spec W p F cbeta cx2 Hcb Hx2) as [Hvx2p Hrx2p]. fold beta in Hrx2p.
  set (cx1p := fp_mul W p F cbeta cx1) in *. set (cx2p := fp_mul W p F cbeta cx2) in *.
  destruct (sbp_ec_disjoint W p cx1p cy1 HW Hvx1p Hy1) as [Hi1p [Hn1p _]].
  destruct (sbp_ec_disjoint W p cx2p cy2 HW Hvx2p Hy2) as [Hi2p [Hn2p _]].
  assert (Hxeq_iff : cx1p = cx2p <-> cx1 = cx2).
  { split; intro E; [| subst; reflexivity].
    apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2).
    apply (prime_mod_cancel_l p beta _ _ Hp Hbnz).
    rewrite <- Hrx1p, <- Hrx2p, E. reflexivity. }
  unfold sbp_glv_j0_phi at 2 3. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd]. fold cx1p cx2p.
  unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2, Hn1p, Hn2p, Hi1p, Hi2p. cbn [orb].
  rewrite (sbp_xor_clz_match_bool W cx1 cx2 (sbp_z_code_range W _ HW (proj1 Hx1)) (sbp_z_code_range W _ HW (proj1 Hx2))).
  rewrite (sbp_xor_clz_match_bool W cx1p cx2p (sbp_z_code_range W _ HW (proj1 Hvx1p)) (sbp_z_code_range W _ HW (proj1 Hvx2p))).
  rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) (sbp_z_code_range W _ HW (proj1 Hy2))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy1 HW Hy1)))).
  set (x1 := sbp_code_to_z W cx1) in *. set (y1 := sbp_code_to_z W cy1) in *.
  set (x2 := sbp_code_to_z W cx2) in *. set (y2 := sbp_code_to_z W cy2) in *.
  rewrite Hc0_z in He1, He2.
  destruct (Z.eqb_spec cx1 cx2) as [<- | Hxne].
  - rewrite (proj2 (Z.eqb_eq cx1p cx2p) (proj2 Hxeq_iff eq_refl)).
    destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [_ | Hyn]; [exact Hphi_inf |].
    assert (Hys : (y1 + y2) mod p <> 0)
      by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2) H0)).
    destruct (sbp_ec_same_x_y_eq W p 0 (sbp_code_to_z W cB) cx1 cy1 cy2 HW Hp ltac:(lia) Hy1 Hy2 He1 He2 Hys) as [Hye _].
    fold y1 y2 in Hye.
    assert (H2y : (2 * y1) mod p <> 0) by (intro H0; apply Hys; rewrite <- Hye; replace (y1 + y1) with (2 * y1) by ring; exact H0).
    destruct (sbp_ec_tangent_slope_spec W p F c_zero cx1 cy1 Hp ltac:(lia) Hc0_v Hx1 Hy1 H2y) as [Hm_v H2ym].
    destruct (sbp_ec_tangent_slope_spec W p F c_zero cx1p cy1 Hp ltac:(lia) Hc0_v Hvx1p Hy1 H2y) as [Hmp_v H2ymp].
    set (cm := sbp_ec_tangent_slope W p F c_zero cx1 cy1) in *.
    set (cmp := sbp_ec_tangent_slope W p F c_zero cx1p cy1) in *.
    set (m := sbp_code_to_z W cm) in *. set (mp := sbp_code_to_z W cmp) in *.
    fold x1 y1 in H2ym. fold y1 in H2ymp. rewrite Hc0_z in H2ym, H2ymp.
    assert (Hmp : res_eq p mp (beta * beta * m)).
    { apply (prime_mod_cancel_l p (2 * y1) _ _ Hp H2y).
      rewrite H2ymp, Hrx1p.
      replace (3 * (beta * x1) * (beta * x1) + 0) with (beta * beta * (3 * x1 * x1 + 0)) by ring.
      rewrite <- H2ym. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx1 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx1) as Hfs.
    pose proof (sbp_ec_from_slope_spec W p F cmp cx1p cy1 cx1p Hp ltac:(lia) Hmp_v Hvx1p Hy1 Hvx1p) as Hfsp.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx1) as [cx3 cy3].
    destruct (sbp_ec_from_slope W p F cmp cx1p cy1 cx1p) as [cx3p cy3p].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. destruct Hfsp as [Hx3p_v [Hy3p_v [Hx3p_r Hy3p_r]]].
    fold m x1 y1 in Hx3_r, Hy3_r. fold mp y1 in Hx3p_r, Hy3p_r.
    destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
    unfold sbp_glv_j0_phi. rewrite Hn3, Hi3. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx3 Hcb Hx3_v) as [Hbx3_v Hbx3_r]. fold beta in Hbx3_r.
    assert (Hx3p : res_eq p (sbp_code_to_z W cx3p) (beta * sbp_code_to_z W cx3)).
    { rewrite Hx3p_r, Hx3_r, Hmp, Hrx1p.
      replace ((beta * beta * m) * (beta * beta * m) - beta * x1 - beta * x1)
        with ((beta * beta * beta) * (beta * (m * m)) - beta * x1 - beta * x1) by ring.
      rewrite Hcube. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    f_equal.
    + exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hbx3_v Hx3p_v (ltac:(rewrite Hbx3_r, Hx3p; reflexivity))).
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v Hy3p_v).
      rewrite Hy3_r, Hy3p_r, Hmp, Hrx1p, Hx3p.
      replace (beta * beta * m * (beta * x1 - beta * sbp_code_to_z W cx3) - y1)
        with ((beta * beta * beta) * (m * (x1 - sbp_code_to_z W cx3)) - y1) by ring.
      rewrite Hcube. apply res_eq_iff_divide; [lia | exists 0; ring].
  - rewrite (proj2 (Z.eqb_neq cx1p cx2p) (fun E => Hxne (proj1 Hxeq_iff E))).
    assert (Hdx : (x2 - x1) mod p <> 0)
      by (intro H0; apply Hxne; apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2);
          symmetry; apply res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]).
    assert (Hdxp : (sbp_code_to_z W cx2p - sbp_code_to_z W cx1p) mod p <> 0)
      by (intro H0; rewrite <- res_eq_zero_iff_mod, Hrx2p, Hrx1p in H0;
          replace (beta * x2 - beta * x1) with (beta * (x2 - x1)) in H0 by ring;
          apply res_eq_zero_iff_mod in H0; destruct (prime_mod_mul_zero p _ _ Hp H0); contradiction).
    destruct (sbp_ec_chord_slope_spec W p F cx1 cy1 cx2 cy2 Hp ltac:(lia) Hx1 Hy1 Hx2 Hy2 Hdx) as [Hm_v Hyd].
    destruct (sbp_ec_chord_slope_spec W p F cx1p cy1 cx2p cy2 Hp ltac:(lia) Hvx1p Hy1 Hvx2p Hy2 Hdxp) as [Hmp_v Hydp].
    set (cm := sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2) in *.
    set (cmp := sbp_ec_chord_slope W p F cx1p cy1 cx2p cy2) in *.
    set (m := sbp_code_to_z W cm) in *. set (mp := sbp_code_to_z W cmp) in *.
    fold x1 y1 x2 y2 in Hyd. fold y1 y2 in Hydp.
    assert (Hmp : res_eq p mp (beta * beta * m)).
    { apply (prime_mod_cancel_l p (beta * (x2 - x1)) _ _ Hp
               (fun H0 => match prime_mod_mul_zero p _ _ Hp H0 with or_introl h => Hbnz h | or_intror h => Hdx h end)).
      assert (Hrhs : res_eq p (beta * (x2 - x1) * mp) (y2 - y1))
        by (replace (beta * (x2 - x1) * mp) with (mp * (beta * x2 - beta * x1)) by ring;
            rewrite <- Hrx2p, <- Hrx1p, Hydp; reflexivity).
      rewrite Hrhs.
      replace (beta * (x2 - x1) * (beta * beta * m)) with ((beta * beta * beta) * (m * (x2 - x1))) by ring.
      rewrite Hcube, Hyd, Z.mul_1_l. reflexivity. }
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx2 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx2) as Hfs.
    pose proof (sbp_ec_from_slope_spec W p F cmp cx1p cy1 cx2p Hp ltac:(lia) Hmp_v Hvx1p Hy1 Hvx2p) as Hfsp.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx2) as [cx3 cy3].
    destruct (sbp_ec_from_slope W p F cmp cx1p cy1 cx2p) as [cx3p cy3p].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. destruct Hfsp as [Hx3p_v [Hy3p_v [Hx3p_r Hy3p_r]]].
    fold m x1 y1 x2 in Hx3_r, Hy3_r. fold mp y1 in Hx3p_r, Hy3p_r.
    destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
    unfold sbp_glv_j0_phi. rewrite Hn3, Hi3. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx3 Hcb Hx3_v) as [Hbx3_v Hbx3_r]. fold beta in Hbx3_r.
    assert (Hx3p : res_eq p (sbp_code_to_z W cx3p) (beta * sbp_code_to_z W cx3)).
    { rewrite Hx3p_r, Hx3_r, Hmp, Hrx1p, Hrx2p.
      replace ((beta * beta * m) * (beta * beta * m) - beta * x1 - beta * x2)
        with ((beta * beta * beta) * (beta * (m * m)) - beta * x1 - beta * x2) by ring.
      rewrite Hcube. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    f_equal.
    + exact (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hbx3_v Hx3p_v (ltac:(rewrite Hbx3_r, Hx3p; reflexivity))).
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v Hy3p_v).
      rewrite Hy3_r, Hy3p_r, Hmp, Hrx1p, Hx3p.
      replace (beta * beta * m * (beta * x1 - beta * sbp_code_to_z W cx3) - y1)
        with ((beta * beta * beta) * (m * (x1 - sbp_code_to_z W cx3)) - y1) by ring.
      rewrite Hcube. apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Theorem sbp_glv_j0_phi_char_poly : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 -> beta mod p <> 1 ->
  sbp_code_to_z W cB mod p <> 0 -> sbp_ec_on_curve W p c_zero cB P ->
  sbp_ec_add W p F c_zero (sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta P))
    (sbp_ec_add W p F c_zero (sbp_glv_j0_phi W p F cbeta P) P) = sbp_ec_inf W.
Proof.
  intros W p F cbeta cB P HW Hp Hp3 Hfit Hcb beta Hb Hb1 HB HP.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  pose proof (sbp_fp_zero_valid W p HW ltac:(lia)) as [Hc0_v Hc0_z].
  destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube _].
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB P HW Hp Hp3 Hfit Hcb Hb HP) as HP1.
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB _ HW Hp Hp3 Hfit Hcb Hb HP1) as HP2.
  destruct HP as [-> | [Hx [Hy Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j0_phi. rewrite Hin, Hii, Hin, Hii.
    rewrite !(sbp_ec_add_inf_l W p F c_zero cB _ HW (or_introl eq_refl)). reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    unfold sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx Hcb Hx) as [Hv1 Hr1]. fold beta in Hr1.
    set (cx1 := fp_mul W p F cbeta cx) in *.
    destruct (sbp_ec_disjoint W p cx1 cy HW Hv1 Hy) as [Hi1 [Hn1 _]].
    rewrite Hn1, Hi1. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx1 Hcb Hv1) as [Hv2 Hr2]. fold beta in Hr2.
    set (cx2 := fp_mul W p F cbeta cx1) in *.
    destruct (sbp_ec_disjoint W p cx2 cy HW Hv2 Hy) as [Hi2 [Hn2 _]].
    assert (Hsum : sbp_ec_add W p F c_zero (cx1, cy) (cx, cy) = sbp_ec_neg W (cx2, cy)).
    { unfold sbp_ec_neg. fold h. rewrite Hn2, Hi2. cbn [fst snd].
      unfold sbp_ec_add. fold h. rewrite Hn1, Hn, Hi1, Hi. cbn [orb].
      rewrite (sbp_xor_clz_match_bool W cx1 cx (sbp_z_code_range W _ HW (proj1 Hv1)) (sbp_z_code_range W _ HW (proj1 Hx))).
      rewrite (sbp_xor_clz_match_bool W cy (sbp_neg h cy) (sbp_z_code_range W _ HW (proj1 Hy))
                 (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy HW Hy)))).
      assert (Hcy_neg : sbp_code_to_z W (sbp_neg h cy) = - sbp_code_to_z W cy) by exact (sbp_fp_neg_z W p cy HW Hy).
      set (x := sbp_code_to_z W cx) in *. set (y := sbp_code_to_z W cy) in *.
      rewrite Hc0_z in Heq.
      destruct (Z.eq_dec x 0) as [Hx0 | Hxnz].
      * assert (Hcy_ne : cy <> sbp_neg h cy).
        { intro E. apply HB.
          assert (Hy0 : y = 0)
            by (apply (srem_z_unique_odd p y 0 Hp ltac:(lia)); [| exact (proj2 Hy) | lia];
                assert (Hyy : y = - y) by (fold y; rewrite <- Hcy_neg, <- E; reflexivity);
                apply (prime_mod_cancel_l p 2 y 0 Hp ltac:(rewrite Z.mod_small by lia; lia));
                replace (2 * y) with (y + y) by ring; rewrite Hyy at 2; apply res_eq_iff_divide; [lia | exists 0; ring]).
          apply (proj1 (res_eq_zero_iff_mod p _)). fold x y in Heq. rewrite Hx0, Hy0 in Heq.
          ring_simplify in Heq. symmetry. exact Heq. }
        assert (Hcx0 : cx1 = cx)
          by (apply (sbp_fp_code_inj W p cx1 cx HW Hp ltac:(lia) Hv1 Hx); fold x; rewrite Hr1, Hx0, Z.mul_0_r; reflexivity).
        rewrite (proj2 (Z.eqb_eq cx1 cx) Hcx0), (proj2 (Z.eqb_neq cy (sbp_neg h cy)) Hcy_ne).
        assert (H2y : (2 * y) mod p <> 0)
          by (intro H0; apply Hcy_ne; apply (proj2 (sbp_fp_neg_match_iff W p cy cy HW Hp ltac:(lia) Hfit Hy Hy));
              fold y; replace (y + y) with (2 * y) by ring; exact H0).
        destruct (sbp_ec_tangent_slope_spec W p F c_zero cx1 cy Hp ltac:(lia) Hc0_v Hv1 Hy H2y) as [Hm_v H2ym].
        set (cm := sbp_ec_tangent_slope W p F c_zero cx1 cy) in *. set (m := sbp_code_to_z W cm) in *.
        rewrite Hc0_z in H2ym. fold y in H2ym.
        assert (Hm0 : res_eq p m 0)
          by (apply (prime_mod_cancel_l p (2 * y) m 0 Hp H2y); rewrite H2ym, Hr1, Hx0;
              replace (3 * (beta * 0) * (beta * 0) + 0) with (2 * y * 0) by ring; reflexivity).
        pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy cx1 Hp ltac:(lia) Hm_v Hv1 Hy Hv1) as Hfs.
        destruct (sbp_ec_from_slope W p F cm cx1 cy cx1) as [cx3 cy3].
        destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. fold m y in Hx3_r, Hy3_r.
        f_equal.
        -- apply (sbp_fp_code_inj W p cx3 cx2 HW Hp ltac:(lia) Hx3_v Hv2).
           rewrite Hx3_r, Hr2, Hr1, Hm0, Hx0. apply res_eq_iff_divide; [lia | exists 0; ring].
        -- apply (sbp_fp_code_inj W p cy3 _ HW Hp ltac:(lia) Hy3_v (sbp_fp_code_valid_neg W p cy HW Hy)).
           fold h. rewrite Hy3_r, Hcy_neg, Hm0. apply res_eq_iff_divide; [lia | exists 0; ring].
      * assert (Hxnz_m : x mod p <> 0)
          by (intro H0; apply Hxnz; apply (srem_z_unique_odd p x 0 Hp ltac:(lia)); [rewrite res_eq_zero_iff_mod; exact H0 | exact (proj2 Hx) | lia]).
        assert (Hcxne : cx1 <> cx).
        { intro E. apply Hb1.
          assert (Hb_eq : res_eq p beta 1)
            by (apply (prime_mod_cancel_l p x beta 1 Hp Hxnz_m);
                replace (x * beta) with (beta * x) by ring; rewrite <- Hr1, E, Z.mul_1_r; reflexivity).
          unfold res_eq, res_red in Hb_eq. rewrite (Z.mod_small 1 p) in Hb_eq by lia. exact Hb_eq. }
        rewrite (proj2 (Z.eqb_neq cx1 cx) Hcxne).
        assert (Hdx : (x - sbp_code_to_z W cx1) mod p <> 0)
          by (intro H0; apply Hcxne; apply (sbp_fp_code_inj W p cx1 cx HW Hp ltac:(lia) Hv1 Hx);
              symmetry; apply res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]).
        destruct (sbp_ec_chord_slope_spec W p F cx1 cy cx cy Hp ltac:(lia) Hv1 Hy Hx Hy Hdx) as [Hm_v Hyd].
        set (cm := sbp_ec_chord_slope W p F cx1 cy cx cy) in *. set (m := sbp_code_to_z W cm) in *.
        fold x y in Hyd.
        assert (Hm0 : res_eq p m 0)
          by (apply (prime_mod_cancel_l p (x - sbp_code_to_z W cx1) m 0 Hp Hdx);
              replace ((x - sbp_code_to_z W cx1) * m) with (m * (x - sbp_code_to_z W cx1)) by ring;
              rewrite Hyd; apply res_eq_iff_divide; [lia | exists 0; ring]).
        pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy cx Hp ltac:(lia) Hm_v Hv1 Hy Hx) as Hfs.
        destruct (sbp_ec_from_slope W p F cm cx1 cy cx) as [cx3 cy3].
        destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. fold m x y in Hx3_r, Hy3_r.
        f_equal.
        -- apply (sbp_fp_code_inj W p cx3 cx2 HW Hp ltac:(lia) Hx3_v Hv2).
           rewrite Hx3_r, Hr2, Hr1, Hm0.
           replace (0 * 0 - beta * x - x) with (beta * (beta * x) - x * (beta * beta + beta + 1)) by ring.
           rewrite Hb. apply res_eq_iff_divide; [lia | exists 0; ring].
        -- apply (sbp_fp_code_inj W p cy3 _ HW Hp ltac:(lia) Hy3_v (sbp_fp_code_valid_neg W p cy HW Hy)).
           fold h. rewrite Hy3_r, Hcy_neg, Hm0. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    unfold sbp_glv_j0_phi in HP2. rewrite Hn, Hi in HP2. cbn [fst snd] in HP2. fold cx1 in HP2.
    rewrite Hn1, Hi1 in HP2. cbn [fst snd] in HP2. fold cx2 in HP2.
    rewrite Hsum. exact (sbp_ec_add_neg_r W p F c_zero cB _ HW Hp Hp3 Hfit HP2).
Qed.

Definition eis_eval (lam : Z) (z : eis_int) : Z := eis_a z + eis_b z * lam.

Theorem eis_eval_ring_hom : forall n lam z1 z2,
  0 < n -> res_eq n (lam * lam + lam + 1) 0 ->
  res_eq n (eis_eval lam (eis_add z1 z2)) (eis_eval lam z1 + eis_eval lam z2) /\
  res_eq n (eis_eval lam (eis_mul z1 z2)) (eis_eval lam z1 * eis_eval lam z2) /\
  res_eq n (eis_eval lam (eis_add (eis_add (eis_mul eis_omega eis_omega) eis_omega) eis_one)) 0 /\
  res_eq n (eis_eval lam z1 * eis_eval lam (eis_conj z1)) (eis_norm z1) /\
  ((n | eis_eval lam z1) -> (n | eis_norm z1)).
Proof.
  intros n lam z1 z2 Hn Hl.
  assert (Hmul : forall u v, res_eq n (eis_eval lam (eis_mul u v)) (eis_eval lam u * eis_eval lam v)).
  { intros [a1 b1] [a2 b2]; unfold eis_eval, eis_mul; simpl.
    replace (a1 * a2 - b1 * b2 + (a1 * b2 + b1 * a2 - b1 * b2) * lam)
      with ((a1 + b1 * lam) * (a2 + b2 * lam) - b1 * b2 * (lam * lam + lam + 1)) by ring.
    rewrite Hl. apply res_eq_iff_divide; [exact Hn | exists 0; ring]. }
  assert (Hnorm : res_eq n (eis_eval lam z1 * eis_eval lam (eis_conj z1)) (eis_norm z1))
    by (rewrite <- Hmul, eis_mul_conj_eq_norm; unfold eis_eval; simpl; rewrite Z.add_0_r; reflexivity).
  repeat split.
  - destruct z1, z2; unfold eis_eval, eis_add; simpl; apply res_eq_iff_divide; [exact Hn | exists 0; ring].
  - exact (Hmul z1 z2).
  - exact Hnorm.
  - intro Hdiv. apply res_eq_iff_divide in Hnorm; [| exact Hn].
    replace (eis_norm z1) with
      (eis_eval lam z1 * eis_eval lam (eis_conj z1) - (eis_eval lam z1 * eis_eval lam (eis_conj z1) - eis_norm z1)) by ring.
    exact (Z.divide_sub_r _ _ _ (Z.divide_mul_l _ _ _ Hdiv) Hnorm).
Qed.
