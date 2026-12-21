(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126e_GlvEndoJ1728.v — SBP-Native GLV Family II: j = 1728 Square / Gaussian
 *   Endomorphism [phi_i(cx, cy) = (sbp_neg cx, fp_mul F cip cy)], P00G Order-4
 *   Exponent Shift, and 1D Complex Embodiment.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Reals Setoid Morphisms Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains N06_RebaseLine N07_ComplexLine N12_QuadraticLine
                        N19_ResidueModLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField
                        P126c_SbpEllipticCurve.

Open Scope Z_scope.

Definition sbp_glv_j1728_phi (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cip : Z) (P : Z * Z) : Z * Z :=
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (sbp_neg (2 ^ (Z.of_nat W - 1)) (fst P), fp_mul W p F cip (snd P)).

Theorem sbp_glv_j1728_ip_exists_qleg : forall p,
  Z.prime p -> 2 < p -> p mod 4 = 1 -> qleg p (- 1) = 1.
Proof.
  intros p Hp Hp2 Hp4. rewrite (qleg_neg_one p Hp Hp2).
  pose proof (Z.div_mod p 4 ltac:(lia)). rewrite Hp4 in *.
  replace ((p - 1) / 2) with (2 * (p / 4)) by (apply Z.div_unique with 0; lia).
  rewrite Z.even_mul. reflexivity.
Qed.

Lemma sbp_glv_j1728_ip_sq : forall p ip,
  Z.prime p -> 2 < p -> res_eq p (ip * ip + 1) 0 ->
  res_eq p (ip * ip) (- 1) /\ ip mod p <> 0.
Proof.
  intros p ip _ Hp2 Hip.
  assert (Hsq : res_eq p (ip * ip) (- 1))
    by (replace (ip * ip) with ((ip * ip + 1) - 1) by ring; rewrite Hip; reflexivity).
  split; [exact Hsq | intro H0].
  apply res_eq_iff_divide in Hsq as [k Hk]; [| lia].
  apply Z.mod_divide in H0 as [q Hq]; [| lia].
  assert (H1 : (p | 1)) by (exists (k - q * q * p); clear - Hk Hq; nia).
  destruct H1 as [r Hr]. clear - Hp2 Hr. assert (r <= - 1 \/ r = 0 \/ 1 <= r) by lia. intuition nia.
Qed.

Theorem sbp_glv_j1728_phi_exp_order4 : forall p e_ip e,
  2 < p -> (4 * e_ip = p - 1 \/ 4 * e_ip = 3 * (p - 1)) ->
  rd_ang_mod (p - 1) (sbp_fp_mul_exp p (sbp_fp_mul_exp p e e_ip) e_ip) =
    rd_ang_mod (p - 1) (sbp_fp_mul_exp p e ((p - 1) / 2)) /\
  rd_ang_mod (p - 1) (sbp_fp_mul_exp p (sbp_fp_mul_exp p (sbp_fp_mul_exp p (sbp_fp_mul_exp p e e_ip) e_ip) e_ip) e_ip) =
    rd_ang_mod (p - 1) e.
Proof.
  intros p e_ip e Hp2 [H1 | H3];
    unfold rd_ang_mod, sbp_fp_mul_exp;
    rewrite !line_add_mod_zero; rewrite !Z.mod_mod by lia;
    repeat (rewrite Zplus_mod_idemp_l || rewrite <- Z.add_assoc); split.
  - replace (e + (e_ip + e_ip)) with (e + (p - 1) / 2)
      by (assert ((p - 1) / 2 = 2 * e_ip) by (symmetry; apply Z.div_unique with 0; lia); lia). reflexivity.
  - replace (e + (e_ip + (e_ip + (e_ip + e_ip)))) with (e + 1 * (p - 1)) by lia. apply Z.mod_add. lia.
  - replace (e + (e_ip + e_ip)) with ((e + (p - 1) / 2) + 1 * (p - 1))
      by (assert ((p - 1) / 2 = 2 * e_ip - (p - 1)) by (symmetry; apply Z.div_unique with 0; lia); lia).
    apply Z.mod_add. lia.
  - replace (e + (e_ip + (e_ip + (e_ip + e_ip)))) with (e + 3 * (p - 1)) by lia. apply Z.mod_add. lia.
Qed.

Theorem sbp_glv_j1728_phi_on_curve : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip ->
  let ip := sbp_code_to_z W cip in res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_ec_on_curve W p cA c_zero (sbp_glv_j1728_phi W p F cip P).
Proof.
  intros W p F cip cA P HW Hp Hp3 _ Hci ip Hip [-> | [Hx [Hy Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j1728_phi. rewrite Hin, Hii. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    destruct (fp_mul_spec W p F cip cy Hci Hy) as [Hvy' Hry']. fold ip in Hry'.
    destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq _].
    pose proof (proj2 (sbp_fp_zero_valid W p HW ltac:(lia))) as Hc0.
    unfold sbp_glv_j1728_phi. rewrite Hn, Hi. cbn [fst snd].
    right. split; [apply sbp_fp_code_valid_neg; assumption | split; [exact Hvy' |]]. cbn [fst snd].
    rewrite Hc0 in Heq |- *. rewrite (sbp_fp_neg_z W p cx HW Hx), Hry'.
    replace (ip * sbp_code_to_z W cy * (ip * sbp_code_to_z W cy))
      with ((ip * ip) * (sbp_code_to_z W cy * sbp_code_to_z W cy)) by ring.
    rewrite Hipsq, Heq. apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Theorem sbp_glv_j1728_phi_neg : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip -> sbp_ec_on_curve W p cA c_zero P ->
  sbp_glv_j1728_phi W p F cip (sbp_ec_neg W P) = sbp_ec_neg W (sbp_glv_j1728_phi W p F cip P).
Proof.
  intros W p F cip cA P HW Hp Hp3 _ Hci [-> | [Hx [Hy _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j1728_phi, sbp_ec_neg. rewrite Hin, Hii, Hin, Hii. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    set (h := 2 ^ (Z.of_nat W - 1)) in *.
    destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
    destruct (sbp_ec_disjoint W p cx _ HW Hx (sbp_fp_code_valid_neg W p cy HW Hy)) as [Hi1 [Hn1 _]].
    destruct (fp_mul_spec W p F cip cy Hci Hy) as [Hvy' Hry'].
    destruct (fp_mul_spec W p F cip (sbp_neg h cy) Hci (sbp_fp_code_valid_neg W p cy HW Hy)) as [Hvny' Hrny'].
    destruct (sbp_ec_disjoint W p (sbp_neg h cx) _ HW (sbp_fp_code_valid_neg W p cx HW Hx) Hvy') as [Hi2 [Hn2 _]].
    unfold sbp_ec_neg, sbp_glv_j1728_phi. fold h. fold h in Hn1, Hi1. rewrite Hn, Hi; cbn [fst snd]; rewrite Hn1, Hi1, Hn2, Hi2; cbn [fst snd]. f_equal.
    apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hvny' (sbp_fp_code_valid_neg W p _ HW Hvy')).
    unfold h in Hrny' |- *. rewrite Hrny', (sbp_fp_neg_z W p cy HW Hy), (sbp_fp_neg_z W p _ HW Hvy'), Hry'.
    apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Theorem sbp_glv_j1728_phi_char_poly : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip ->
  let ip := sbp_code_to_z W cip in res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P) = sbp_ec_neg W P /\
  sbp_ec_add W p F cA (sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P)) P = sbp_ec_inf W.
Proof.
  intros W p F cip cA P HW Hp Hp3 Hfit Hci ip Hip Hon.
  destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq _].
  assert (Hsq : sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P) = sbp_ec_neg W P).
  { destruct Hon as [-> | [Hx [Hy _]]].
    - destruct (sbp_ec_inf_flags W HW) as [Hin Hii]. unfold sbp_glv_j1728_phi, sbp_ec_neg. rewrite Hin, Hii, Hin, Hii. reflexivity.
    - destruct P as [cx cy]; cbn [fst snd] in *.
      set (h := 2 ^ (Z.of_nat W - 1)) in *.
      destruct (sbp_ec_disjoint W p cx cy HW Hx Hy) as [Hi [Hn _]].
      destruct (fp_mul_spec W p F cip cy Hci Hy) as [Hv1 Hr1].
      destruct (fp_mul_spec W p F cip _ Hci Hv1) as [Hv2 Hr2].
      destruct (sbp_ec_disjoint W p (sbp_neg h cx) _ HW (sbp_fp_code_valid_neg W p cx HW Hx) Hv1) as [Hi1 [Hn1 _]].
      unfold sbp_glv_j1728_phi, sbp_ec_neg. fold h. rewrite Hn, Hi; cbn [fst snd]; rewrite Hn1, Hi1; cbn [fst snd]. f_equal.
      + apply neg_involutive. pose proof (Hb_ge_4 (Z.of_nat W) ltac:(lia)) as Hh. unfold Hb in Hh.
        destruct (proj1 Hx) as [-> | [? | ?]]; unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia.
      + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hv2 (sbp_fp_code_valid_neg W p cy HW Hy)).
        fold ip in Hr1, Hr2. unfold h. rewrite (sbp_fp_neg_z W p cy HW Hy), Hr2, Hr1.
        replace (ip * (ip * sbp_code_to_z W cy)) with ((ip * ip) * sbp_code_to_z W cy) by ring.
        rewrite Hipsq. apply res_eq_iff_divide; [lia | exists 0; ring]. }
  split; [exact Hsq |].
  rewrite Hsq, (sbp_ec_add_comm W p F cA c_zero _ P HW Hp Hp3 Hfit (sbp_ec_neg_on_curve W p cA c_zero P HW Hp Hp3 Hfit Hon) Hon).
  exact (sbp_ec_add_neg_r W p F cA c_zero P HW Hp Hp3 Hfit Hon).
Qed.

Theorem sbp_glv_j1728_phi_hom : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip -> sbp_fp_code_valid W p cA ->
  let ip := sbp_code_to_z W cip in res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P -> sbp_ec_on_curve W p cA c_zero Q ->
  sbp_glv_j1728_phi W p F cip (sbp_ec_add W p F cA P Q) =
    sbp_ec_add W p F cA (sbp_glv_j1728_phi W p F cip P) (sbp_glv_j1728_phi W p F cip Q).
Proof.
  intros W p F cip cA P Q HW Hp Hp3 Hfit Hci HcA ip Hip HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq Hipnz].
  pose proof (proj2 (sbp_fp_zero_valid W p HW ltac:(lia))) as Hc0.
  pose proof (sbp_glv_j1728_phi_on_curve W p F cip cA P HW Hp Hp3 Hfit Hci Hip HP) as HPp.
  pose proof (sbp_glv_j1728_phi_on_curve W p F cip cA Q HW Hp Hp3 Hfit Hci Hip HQ) as HQp.
  destruct (sbp_ec_inf_flags W HW) as [Hin Hii].
  assert (Hphi_inf : sbp_glv_j1728_phi W p F cip (sbp_ec_inf W) = sbp_ec_inf W)
    by (unfold sbp_glv_j1728_phi; rewrite Hin, Hii; reflexivity).
  destruct HP as [-> | [Hx1 [Hy1 He1]]];
    [rewrite (sbp_ec_add_inf_l W p F cA c_zero Q HW HQ), Hphi_inf, (sbp_ec_add_inf_l W p F cA c_zero _ HW HQp); reflexivity |].
  destruct HQ as [-> | [Hx2 [Hy2 He2]]];
    [rewrite (sbp_ec_add_inf_r W p F cA c_zero P HW (or_intror (conj Hx1 (conj Hy1 He1)))),
             Hphi_inf, (sbp_ec_add_inf_r W p F cA c_zero _ HW HPp); reflexivity |].
  destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
  destruct (sbp_ec_disjoint W p cx1 cy1 HW Hx1 Hy1) as [Hi1 [Hn1 _]].
  destruct (sbp_ec_disjoint W p cx2 cy2 HW Hx2 Hy2) as [Hi2 [Hn2 _]].
  pose proof (sbp_fp_code_valid_neg W p cx1 HW Hx1) as Hvx1p.
  pose proof (sbp_fp_code_valid_neg W p cx2 HW Hx2) as Hvx2p.
  destruct (fp_mul_spec W p F cip cy1 Hci Hy1) as [Hvy1p Hry1p]. fold ip in Hry1p.
  destruct (fp_mul_spec W p F cip cy2 Hci Hy2) as [Hvy2p Hry2p]. fold ip in Hry2p.
  set (cx1p := sbp_neg h cx1) in *. set (cx2p := sbp_neg h cx2) in *.
  set (cy1p := fp_mul W p F cip cy1) in *. set (cy2p := fp_mul W p F cip cy2) in *.
  pose proof (sbp_fp_neg_z W p cx1 HW Hx1) as Hrx1p. fold h cx1p in Hrx1p.
  pose proof (sbp_fp_neg_z W p cx2 HW Hx2) as Hrx2p. fold h cx2p in Hrx2p.
  destruct (sbp_ec_disjoint W p cx1p cy1p HW Hvx1p Hvy1p) as [Hi1p [Hn1p _]].
  destruct (sbp_ec_disjoint W p cx2p cy2p HW Hvx2p Hvy2p) as [Hi2p [Hn2p _]].
  assert (Hxeq_iff : cx1p = cx2p <-> cx1 = cx2).
  { split; intro E; [| subst; reflexivity].
    apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2).
    assert (Hneg : res_eq p (- sbp_code_to_z W cx1) (- sbp_code_to_z W cx2)) by (rewrite <- Hrx1p, <- Hrx2p, E; reflexivity).
    replace (sbp_code_to_z W cx1) with (- - sbp_code_to_z W cx1) by ring.
    replace (sbp_code_to_z W cx2) with (- - sbp_code_to_z W cx2) by ring. rewrite Hneg; reflexivity. }
  assert (Hsum_iff : (sbp_code_to_z W cy1 + sbp_code_to_z W cy2) mod p = 0 <->
                     (sbp_code_to_z W cy1p + sbp_code_to_z W cy2p) mod p = 0).
  { rewrite <- !res_eq_zero_iff_mod, Hry1p, Hry2p.
    replace (ip * sbp_code_to_z W cy1 + ip * sbp_code_to_z W cy2) with (ip * (sbp_code_to_z W cy1 + sbp_code_to_z W cy2)) by ring.
    split; intro H0; [rewrite H0, Z.mul_0_r; reflexivity |].
    apply (prime_mod_cancel_l p ip _ 0 Hp Hipnz). rewrite H0, Z.mul_0_r; reflexivity. }
  unfold sbp_glv_j1728_phi at 2 3. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd]. fold cx1p cx2p cy1p cy2p.
  unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2, Hn1p, Hn2p, Hi1p, Hi2p. cbn [orb].
  rewrite (sbp_xor_clz_match_bool W cx1 cx2 (sbp_z_code_range W _ HW (proj1 Hx1)) (sbp_z_code_range W _ HW (proj1 Hx2))).
  rewrite (sbp_xor_clz_match_bool W cx1p cx2p (sbp_z_code_range W _ HW (proj1 Hvx1p)) (sbp_z_code_range W _ HW (proj1 Hvx2p))).
  rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) (sbp_z_code_range W _ HW (proj1 Hy2))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy1 HW Hy1)))).
  rewrite (sbp_xor_clz_match_bool W cy2p (sbp_neg h cy1p) (sbp_z_code_range W _ HW (proj1 Hvy2p))
             (sbp_z_code_range W _ HW (proj1 (sbp_fp_code_valid_neg W p cy1p HW Hvy1p)))).
  set (x1 := sbp_code_to_z W cx1) in *. set (y1 := sbp_code_to_z W cy1) in *.
  set (x2 := sbp_code_to_z W cx2) in *. set (y2 := sbp_code_to_z W cy2) in *.
  set (A := sbp_code_to_z W cA) in *. rewrite Hc0 in He1, He2.
  destruct (Z.eqb_spec cx1 cx2) as [<- | Hxne].
  - rewrite (proj2 (Z.eqb_eq cx1p cx2p) (proj2 Hxeq_iff eq_refl)).
    assert (Hinv : (cy2 =? sbp_neg h cy1) = (cy2p =? sbp_neg h cy1p)).
    { destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [H1 | H1]; destruct (Z.eqb_spec cy2p (sbp_neg h cy1p)) as [H2 | H2]; try reflexivity; exfalso;
      [apply H2; apply (proj2 (sbp_fp_neg_match_iff W p cy1p cy2p HW Hp ltac:(lia) Hfit Hvy1p Hvy2p)); apply Hsum_iff;
       exact (proj1 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2) H1)
      | apply H1; apply (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2)); apply Hsum_iff;
        exact (proj1 (sbp_fp_neg_match_iff W p cy1p cy2p HW Hp ltac:(lia) Hfit Hvy1p Hvy2p) H2)]. }
    rewrite <- Hinv. destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [_ | Hyn]; [exact Hphi_inf |].
    assert (Hys : (y1 + y2) mod p <> 0)
      by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit Hy1 Hy2) H0)).
    destruct (sbp_ec_same_x_y_eq W p A 0 cx1 cy1 cy2 HW Hp ltac:(lia) Hy1 Hy2 He1 He2 Hys) as [Hye _].
    fold y1 y2 in Hye.
    assert (H2y : (2 * y1) mod p <> 0) by (intro H0; apply Hys; rewrite <- Hye; replace (y1 + y1) with (2 * y1) by ring; exact H0).
    assert (H2yp : (2 * sbp_code_to_z W cy1p) mod p <> 0)
      by (intro H0; rewrite <- res_eq_zero_iff_mod, Hry1p in H0;
          replace (2 * (ip * y1)) with (ip * (2 * y1)) in H0 by ring;
          apply res_eq_zero_iff_mod in H0; destruct (prime_mod_mul_zero p _ _ Hp H0); contradiction).
    destruct (sbp_ec_tangent_slope_spec W p F cA cx1 cy1 Hp ltac:(lia) HcA Hx1 Hy1 H2y) as [Hm_v H2ym].
    destruct (sbp_ec_tangent_slope_spec W p F cA cx1p cy1p Hp ltac:(lia) HcA Hvx1p Hvy1p H2yp) as [Hmp_v H2ymp].
    set (cm := sbp_ec_tangent_slope W p F cA cx1 cy1) in *.
    set (cmp := sbp_ec_tangent_slope W p F cA cx1p cy1p) in *.
    set (m := sbp_code_to_z W cm) in *. set (mp := sbp_code_to_z W cmp) in *.
    fold A x1 y1 in H2ym. fold A in H2ymp.
    assert (Hmp : res_eq p mp (- ip * m)).
    { apply (prime_mod_cancel_l p (ip * (2 * y1)) _ _ Hp
               (fun H0 => match prime_mod_mul_zero p _ _ Hp H0 with or_introl h => Hipnz h | or_intror h => H2y h end)).
      assert (Hlhs : res_eq p (ip * (2 * y1) * mp) (3 * x1 * x1 + A))
        by (replace (ip * (2 * y1) * mp) with (2 * (ip * y1) * mp) by ring;
            rewrite <- Hry1p, H2ymp, Hrx1p; apply res_eq_iff_divide; [lia | exists 0; ring]).
      rewrite Hlhs.
      replace (ip * (2 * y1) * (- ip * m)) with (- (ip * ip) * (2 * y1 * m)) by ring.
      rewrite Hipsq, H2ym. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx1 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx1) as Hfs.
    pose proof (sbp_ec_from_slope_spec W p F cmp cx1p cy1p cx1p Hp ltac:(lia) Hmp_v Hvx1p Hvy1p Hvx1p) as Hfsp.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx1) as [cx3 cy3].
    destruct (sbp_ec_from_slope W p F cmp cx1p cy1p cx1p) as [cx3p cy3p].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. destruct Hfsp as [Hx3p_v [Hy3p_v [Hx3p_r Hy3p_r]]].
    fold m x1 y1 in Hx3_r, Hy3_r. fold mp in Hx3p_r, Hy3p_r.
    destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
    unfold sbp_glv_j1728_phi. fold h. rewrite Hn3, Hi3. cbn [fst snd].
    destruct (fp_mul_spec W p F cip cy3 Hci Hy3_v) as [Hiy3_v Hiy3_r]. fold ip in Hiy3_r.
    assert (Hx3p : res_eq p (sbp_code_to_z W cx3p) (- sbp_code_to_z W cx3)).
    { rewrite Hx3p_r, Hx3_r, Hmp, Hrx1p.
      replace ((- ip * m) * (- ip * m) - - x1 - - x1) with ((ip * ip) * (m * m) + 2 * x1) by ring.
      rewrite Hipsq. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    f_equal.
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) (sbp_fp_code_valid_neg W p cx3 HW Hx3_v) Hx3p_v).
      unfold h. rewrite (sbp_fp_neg_z W p cx3 HW Hx3_v), Hx3p. reflexivity.
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hiy3_v Hy3p_v).
      rewrite Hiy3_r, Hy3_r, Hy3p_r, Hmp, Hrx1p, Hry1p, Hx3p.
      apply res_eq_iff_divide; [lia | exists 0; ring].
  - rewrite (proj2 (Z.eqb_neq cx1p cx2p) (fun E => Hxne (proj1 Hxeq_iff E))).
    assert (Hdx : (x2 - x1) mod p <> 0)
      by (intro H0; apply Hxne; apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) Hx1 Hx2);
          symmetry; apply res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]).
    assert (Hdxp : (sbp_code_to_z W cx2p - sbp_code_to_z W cx1p) mod p <> 0)
      by (intro H0; apply Hdx; rewrite <- res_eq_zero_iff_mod, Hrx2p, Hrx1p in H0;
          rewrite <- res_eq_zero_iff_mod; replace (x2 - x1) with (- (- x2 - - x1)) by ring; rewrite H0; reflexivity).
    destruct (sbp_ec_chord_slope_spec W p F cx1 cy1 cx2 cy2 Hp ltac:(lia) Hx1 Hy1 Hx2 Hy2 Hdx) as [Hm_v Hyd].
    destruct (sbp_ec_chord_slope_spec W p F cx1p cy1p cx2p cy2p Hp ltac:(lia) Hvx1p Hvy1p Hvx2p Hvy2p Hdxp) as [Hmp_v Hydp].
    set (cm := sbp_ec_chord_slope W p F cx1 cy1 cx2 cy2) in *.
    set (cmp := sbp_ec_chord_slope W p F cx1p cy1p cx2p cy2p) in *.
    set (m := sbp_code_to_z W cm) in *. set (mp := sbp_code_to_z W cmp) in *.
    fold x1 y1 x2 y2 in Hyd.
    assert (Hmp : res_eq p mp (- ip * m)).
    { apply (prime_mod_cancel_l p (x2 - x1) _ _ Hp Hdx).
      assert (Hlhs : res_eq p ((x2 - x1) * mp) (- (ip * (y2 - y1))))
        by (replace ((x2 - x1) * mp) with (- (mp * (- x2 - - x1))) by ring;
            rewrite <- Hrx2p, <- Hrx1p, Hydp, Hry2p, Hry1p; apply res_eq_iff_divide; [lia | exists 0; ring]).
      rewrite Hlhs.
      replace ((x2 - x1) * (- ip * m)) with (- (ip * (m * (x2 - x1)))) by ring.
      rewrite Hyd. reflexivity. }
    pose proof (sbp_ec_from_slope_spec W p F cm cx1 cy1 cx2 Hp ltac:(lia) Hm_v Hx1 Hy1 Hx2) as Hfs.
    pose proof (sbp_ec_from_slope_spec W p F cmp cx1p cy1p cx2p Hp ltac:(lia) Hmp_v Hvx1p Hvy1p Hvx2p) as Hfsp.
    destruct (sbp_ec_from_slope W p F cm cx1 cy1 cx2) as [cx3 cy3].
    destruct (sbp_ec_from_slope W p F cmp cx1p cy1p cx2p) as [cx3p cy3p].
    destruct Hfs as [Hx3_v [Hy3_v [Hx3_r Hy3_r]]]. destruct Hfsp as [Hx3p_v [Hy3p_v [Hx3p_r Hy3p_r]]].
    fold m x1 y1 x2 in Hx3_r, Hy3_r. fold mp in Hx3p_r, Hy3p_r.
    destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
    unfold sbp_glv_j1728_phi. fold h. rewrite Hn3, Hi3. cbn [fst snd].
    destruct (fp_mul_spec W p F cip cy3 Hci Hy3_v) as [Hiy3_v Hiy3_r]. fold ip in Hiy3_r.
    assert (Hx3p : res_eq p (sbp_code_to_z W cx3p) (- sbp_code_to_z W cx3)).
    { rewrite Hx3p_r, Hx3_r, Hmp, Hrx1p, Hrx2p.
      replace ((- ip * m) * (- ip * m) - - x1 - - x2) with ((ip * ip) * (m * m) + x1 + x2) by ring.
      rewrite Hipsq. apply res_eq_iff_divide; [lia | exists 0; ring]. }
    f_equal.
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) (sbp_fp_code_valid_neg W p cx3 HW Hx3_v) Hx3p_v).
      unfold h. rewrite (sbp_fp_neg_z W p cx3 HW Hx3_v), Hx3p. reflexivity.
    + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hiy3_v Hy3p_v).
      rewrite Hiy3_r, Hy3_r, Hy3p_r, Hmp, Hrx1p, Hry1p, Hx3p.
      apply res_eq_iff_divide; [lia | exists 0; ring].
Qed.

Definition sbp_cx_glv_j1728_phi (Wt : Z) (P : Z * Z) : Z * Z :=
  (cx_neg Wt (fst P), cx_rot90 Wt (snd P)).

Theorem sbp_cx_glv_j1728_laws : forall (Q lnB : R) Wr Wt wx wy,
  (0 < Q)%R -> 3 <= Wr -> 2 <= Wt ->
  is_cx_code Wr Wt wx -> is_cx_code Wr Wt wy ->
  sbp_cx_glv_j1728_phi Wt (sbp_cx_glv_j1728_phi Wt (wx, wy)) = (wx, cx_neg Wt wy) /\
  cx_re Q lnB Wr Wt (fst (sbp_cx_glv_j1728_phi Wt (wx, wy))) = (- cx_re Q lnB Wr Wt wx)%R /\
  cx_im Q lnB Wr Wt (fst (sbp_cx_glv_j1728_phi Wt (wx, wy))) = (- cx_im Q lnB Wr Wt wx)%R /\
  cx_re Q lnB Wr Wt (snd (sbp_cx_glv_j1728_phi Wt (wx, wy))) = (- cx_im Q lnB Wr Wt wy)%R /\
  cx_im Q lnB Wr Wt (snd (sbp_cx_glv_j1728_phi Wt (wx, wy))) = cx_re Q lnB Wr Wt wy.
Proof.
  intros Q lnB Wr Wt wx wy HQ HWr HWt Hx Hy.
  assert (Hx0 : 0 <= wx) by (unfold is_cx_code in Hx; lia).
  assert (Hy0 : 0 <= wy) by (unfold is_cx_code in Hy; lia).
  destruct (cx_neg_exact Q lnB Wr Wt HWr HWt wx Hx).
  destruct (cx_rot90_exact Q lnB Wr Wt HWr HWt wy Hy).
  unfold sbp_cx_glv_j1728_phi; cbn [fst snd].
  split; [f_equal; [unfold cx_neg; rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l; reflexivity
                    | exact (proj1 (cx_rot90_laws Wt wy HWt Hy0))] | tauto].
Qed.
