(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126e_GlvEndoJ1728.v — SBP-Native GLV Family II: j = 1728 Square / Gaussian
 *   Endomorphism [phi_i(cx, cy) = (sbp_neg cx, fp_mul F cip cy)], P00G Order-4
 *   Exponent Shift, and 1D Complex Embodiment.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Reals Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains N07_ComplexLine N12_QuadraticLine
                        N19_ResidueModLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField
                        P126c_SbpEllipticCurve.

Open Scope Z_scope.

(** ========================================================================= *)
(** 4. SBP-NATIVE GLV FAMILY II: j = 1728 SQUARE / GAUSSIAN Z[i]              *)
(** ========================================================================= *)

(** 100% SBP-native endomorphism on [y^2 = x^3 + A*x]: x-negation is carry-free
    [P00_NumberLine.sbp_neg]; y scales by [fp_mul F cip]. *)
Definition sbp_glv_j1728_phi (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cip : Z) (P : Z * Z) : Z * Z :=
  let h := 2 ^ (Z.of_nat W - 1) in
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (sbp_neg h (fst P), fp_mul W p F cip (snd P)).

Theorem sbp_glv_j1728_ip_exists_qleg : forall p,
  Z.prime p -> 2 < p -> p mod 4 = 1 ->
  qleg p (- 1) = 1.
Proof.
  intros p Hp Hp2 Hp4.
  rewrite (qleg_neg_one p Hp Hp2).
  pose proof (Z.div_mod p 4 ltac:(lia)) as Hdm.
  rewrite Hp4 in Hdm.
  replace ((p - 1) / 2) with (2 * (p / 4)) by (apply Z.div_unique with 0; lia).
  rewrite Z.even_mul. reflexivity.
Qed.

Lemma sbp_glv_j1728_ip_sq : forall p ip,
  Z.prime p -> 2 < p ->
  res_eq p (ip * ip + 1) 0 ->
  res_eq p (ip * ip) (- 1) /\ ip mod p <> 0.
Proof.
  intros p ip Hp Hp2 Hip.
  assert (Hsq : res_eq p (ip * ip) (- 1)).
  { eapply res_eq_trans with (b := (ip * ip + 1) - 1); [replace (ip * ip + 1 - 1) with (ip * ip) by ring; apply res_eq_refl |].
    eapply res_eq_trans; [apply res_sub_compat; [lia | exact Hip | apply res_eq_refl] |].
    replace (0 - 1) with (- 1) by ring; apply res_eq_refl. }
  split; [exact Hsq |].
  intro H0.
  apply res_eq_iff_divide in Hsq; [| lia].
  apply Z.mod_divide in H0; [| lia].
  destruct Hsq as [k Hk], H0 as [q Hq].
  assert (H1 : (p | 1)) by (exists (k - q * q * p); clear - Hk Hq; nia).
  destruct H1 as [r Hr]. clear - Hp2 Hr. assert (r <= - 1 \/ r = 0 \/ 1 <= r) by lia. intuition nia.
Qed.

(** P00G multiplicative-reading order-4 exponent shift: when [4 * e_ip = p - 1]
    or [4 * e_ip = 3 * (p - 1)], shifting twice gives the half-turn [(p - 1) / 2]
    (field negation) and four times is identity on [rd_ang_mod (p - 1)]. *)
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
    repeat (rewrite Zplus_mod_idemp_l || rewrite <- Z.add_assoc).
  - split.
    + replace (e + (e_ip + e_ip)) with (e + (p - 1) / 2)
        by (assert (He : (p - 1) / 2 = 2 * e_ip) by (symmetry; apply Z.div_unique with 0; lia); lia).
      reflexivity.
    + replace (e + (e_ip + (e_ip + (e_ip + e_ip)))) with (e + 1 * (p - 1)) by lia.
      apply Z.mod_add. lia.
  - split.
    + replace (e + (e_ip + e_ip)) with ((e + (p - 1) / 2) + 1 * (p - 1))
        by (assert (He : (p - 1) / 2 = 2 * e_ip - (p - 1)) by (symmetry; apply Z.div_unique with 0; lia); lia).
      apply Z.mod_add. lia.
    + replace (e + (e_ip + (e_ip + (e_ip + e_ip)))) with (e + 3 * (p - 1)) by lia.
      apply Z.mod_add. lia.
Qed.

Theorem sbp_glv_j1728_phi_on_curve : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip ->
  let ip := sbp_code_to_z W cip in
  res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_ec_on_curve W p cA c_zero (sbp_glv_j1728_phi W p F cip P).
Proof.
  intros W p F cip cA P HW Hp Hp3 Hfit Hci ip Hip [-> | [[Hvx Hbx] [[Hvy Hby] Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j1728_phi. rewrite Hinf_nan, Hinf_inf. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    set (h := 2 ^ (Z.of_nat W - 1)) in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_glv_j1728_phi. fold h. rewrite Hn, Hi. cbn [fst snd].
    assert (Hc0_z : sbp_code_to_z W c_zero = 0)
      by (pose proof (sbp_sent_range W HW) as [Hz _];
          unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
    set (x := sbp_code_to_z W cx) in *.
    set (y := sbp_code_to_z W cy) in *.
    set (A := sbp_code_to_z W cA) in *.
    rewrite Hc0_z in Heq.
    assert (Hcx : cx = sbp_fp_of_Z W p x)
      by (unfold sbp_fp_of_Z; rewrite srem_z_small by lia; symmetry; exact (proj1 (sbp_z_code_roundtrip W cx HW Hvx))).
    rewrite Hcx. unfold h. rewrite (sbp_fp_of_Z_neg W p x HW Hp ltac:(lia) Hfit).
    destruct (sbp_fp_of_Z_valid W p (- x) HW Hp ltac:(lia) Hfit) as [Hvx' Hrx'].
    destruct (fp_mul_spec W p F cip cy Hci (conj Hvy Hby)) as [Hvy' Hry'].
    fold ip y in Hry'.
    destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq _].
    right. split; [exact Hvx' | split; [exact Hvy' |]].
    rewrite Hc0_z.
    eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hry' | exact Hry'] |].
    replace (ip * y * (ip * y)) with ((ip * ip) * (y * y)) by ring.
    eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hipsq | exact Heq] |].
    apply res_eq_sym.
    eapply res_eq_trans.
    + apply res_add_compat; [lia | apply res_add_compat; [lia |
        apply res_mul_compat; [lia | apply res_mul_compat; [lia | exact Hrx' | exact Hrx'] | exact Hrx'] |
        apply res_mul_compat; [lia | apply res_eq_refl | exact Hrx']] | apply res_eq_refl].
    + fold A. replace ((- x) * (- x) * (- x) + A * (- x) + 0)
        with (- 1 * (x * x * x + A * x + 0)) by ring; apply res_eq_refl.
Qed.

Theorem sbp_glv_j1728_phi_neg : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_glv_j1728_phi W p F cip (sbp_ec_neg W P) =
    sbp_ec_neg W (sbp_glv_j1728_phi W p F cip P).
Proof.
  intros W p F cip cA P HW Hp Hp3 Hfit Hci [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j1728_phi, sbp_ec_neg. rewrite Hinf_nan, Hinf_inf, Hinf_nan, Hinf_inf. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    set (h := 2 ^ (Z.of_nat W - 1)) in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_ec_neg, sbp_glv_j1728_phi. fold h. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx (sbp_neg h cy) HW
                (conj Hvx Hbx) (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))) as [Hi1 [Hn1 _]].
    destruct (fp_mul_spec W p F cip cy Hci (conj Hvy Hby)) as [Hvyp Hryp].
    destruct (fp_mul_spec W p F cip (sbp_neg h cy) Hci (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))) as [Hvnyp Hrnyp].
    destruct (sbp_ec_disjoint W p (sbp_neg h cx) _ HW
                (sbp_fp_code_valid_neg W p cx HW (conj Hvx Hbx)) Hvyp) as [Hi2 [Hn2 _]].
    rewrite Hn1, Hi1, Hn2, Hi2. f_equal.
    apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hvnyp (sbp_fp_code_valid_neg W p _ HW Hvyp)).
    assert (Hny_z : sbp_code_to_z W (sbp_neg h cy) = - sbp_code_to_z W cy).
    { assert (Hcy : cy = sbp_fp_of_Z W p (sbp_code_to_z W cy))
        by (unfold sbp_fp_of_Z; rewrite srem_z_small by lia; symmetry; exact (proj1 (sbp_z_code_roundtrip W cy HW Hvy))).
      rewrite Hcy at 1. unfold h. rewrite (sbp_fp_of_Z_neg W p _ HW Hp ltac:(lia) Hfit).
      unfold sbp_fp_of_Z. rewrite srem_z_small by lia.
      exact (proj2 (sbp_z_roundtrip W (- sbp_code_to_z W cy) HW ltac:(pose proof (sbp_full_pow2 W HW) as Hf; unfold full in Hf; lia))). }
    assert (Hnp_z : sbp_code_to_z W (sbp_neg h (fp_mul W p F cip cy)) = - sbp_code_to_z W (fp_mul W p F cip cy)).
    { assert (Hp_eq : fp_mul W p F cip cy = sbp_fp_of_Z W p (sbp_code_to_z W (fp_mul W p F cip cy)))
        by (unfold sbp_fp_of_Z; rewrite srem_z_small by (pose proof (proj2 Hvyp); lia);
            symmetry; exact (proj1 (sbp_z_code_roundtrip W _ HW (proj1 Hvyp)))).
      rewrite Hp_eq at 1. unfold h. rewrite (sbp_fp_of_Z_neg W p _ HW Hp ltac:(lia) Hfit).
      unfold sbp_fp_of_Z. rewrite srem_z_small by (pose proof (proj2 Hvyp); lia).
      exact (proj2 (sbp_z_roundtrip W (- sbp_code_to_z W (fp_mul W p F cip cy)) HW ltac:(pose proof (proj2 Hvyp); pose proof (sbp_full_pow2 W HW) as Hf; unfold full in Hf; lia))). }
    fold h. rewrite Hnp_z.
    eapply res_eq_trans; [exact Hrnyp |].
    rewrite Hny_z.
    replace (sbp_code_to_z W cip * - sbp_code_to_z W cy) with (- (sbp_code_to_z W cip * sbp_code_to_z W cy)) by ring.
    apply res_neg_compat; [lia | apply res_eq_sym; exact Hryp].
Qed.

Theorem sbp_glv_j1728_phi_char_poly : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip ->
  let ip := sbp_code_to_z W cip in
  res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P) = sbp_ec_neg W P /\
  sbp_ec_add W p F cA (sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P)) P = sbp_ec_inf W.
Proof.
  intros W p F cip cA P HW Hp Hp3 Hfit Hci ip Hip Hon.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq _].
  assert (Hsq : sbp_glv_j1728_phi W p F cip (sbp_glv_j1728_phi W p F cip P) = sbp_ec_neg W P).
  { destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
    - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
      unfold sbp_glv_j1728_phi, sbp_ec_neg. repeat (rewrite Hinf_nan || rewrite Hinf_inf). reflexivity.
    - destruct P as [cx cy]; cbn [fst snd] in *.
      destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
      unfold sbp_glv_j1728_phi, sbp_ec_neg. fold h. rewrite Hn, Hi. cbn [fst snd].
      destruct (fp_mul_spec W p F cip cy Hci (conj Hvy Hby)) as [Hvyp Hryp].
      destruct (fp_mul_spec W p F cip _ Hci Hvyp) as [Hvyy Hryy].
      fold ip in Hryp, Hryy.
      destruct (sbp_ec_disjoint W p (sbp_neg h cx) _ HW
                  (sbp_fp_code_valid_neg W p cx HW (conj Hvx Hbx)) Hvyp) as [Hi1 [Hn1 _]].
      rewrite Hn1, Hi1. cbn [fst snd].
      f_equal.
      + apply neg_involutive.
        pose proof (sbp_half_ge4 W HW) as Hh.
        destruct Hvx as [-> | [H0 | H1]]; unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia.
      + apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hvyy (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))).
        assert (Hny_z : sbp_code_to_z W (sbp_neg h cy) = - sbp_code_to_z W cy).
        { assert (Hcy : cy = sbp_fp_of_Z W p (sbp_code_to_z W cy))
            by (unfold sbp_fp_of_Z; rewrite srem_z_small by lia; symmetry; exact (proj1 (sbp_z_code_roundtrip W cy HW Hvy))).
          rewrite Hcy at 1. unfold h. rewrite (sbp_fp_of_Z_neg W p _ HW Hp ltac:(lia) Hfit).
          unfold sbp_fp_of_Z. rewrite srem_z_small by lia.
          exact (proj2 (sbp_z_roundtrip W (- sbp_code_to_z W cy) HW ltac:(pose proof (sbp_full_pow2 W HW) as Hf; unfold full in Hf; lia))). }
        fold h. rewrite Hny_z.
        eapply res_eq_trans; [exact Hryy |].
        eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | exact Hryp] |].
        replace (ip * (ip * sbp_code_to_z W cy)) with ((ip * ip) * sbp_code_to_z W cy) by ring.
        eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hipsq | apply res_eq_refl] |].
        replace (- 1 * sbp_code_to_z W cy) with (- sbp_code_to_z W cy) by ring; apply res_eq_refl. }
  split; [exact Hsq |].
  rewrite Hsq.
  rewrite (sbp_ec_add_comm W p F cA c_zero _ P HW Hp Hp3 Hfit (sbp_ec_neg_on_curve W p cA c_zero P HW Hp Hp3 Hfit Hon) Hon).
  apply sbp_ec_add_neg_r with (cB := c_zero); assumption.
Qed.

Theorem sbp_glv_j1728_phi_hom : forall (W : nat) p (F : SbpTwoReadingFp W p) cip cA P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cip -> sbp_fp_code_valid W p cA ->
  let ip := sbp_code_to_z W cip in
  res_eq p (ip * ip + 1) 0 ->
  sbp_ec_on_curve W p cA c_zero P ->
  sbp_ec_on_curve W p cA c_zero Q ->
  sbp_glv_j1728_phi W p F cip (sbp_ec_add W p F cA P Q) =
    sbp_ec_add W p F cA (sbp_glv_j1728_phi W p F cip P) (sbp_glv_j1728_phi W p F cip Q).
Proof.
  intros W p F cip cA P Q HW Hp Hp3 Hfit Hci HcA ip Hip HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct (sbp_glv_j1728_ip_sq p ip Hp ltac:(lia) Hip) as [Hipsq Hipnz].
  assert (Hc0_z : sbp_code_to_z W c_zero = 0)
    by (pose proof (sbp_sent_range W HW) as [Hz _];
        unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
  assert (Hphi_inf : sbp_glv_j1728_phi W p F cip (sbp_ec_inf W) = sbp_ec_inf W).
  { destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j1728_phi. rewrite Hinf_nan, Hinf_inf. reflexivity. }
  pose proof (sbp_glv_j1728_phi_on_curve W p F cip cA P HW Hp Hp3 Hfit Hci Hip HP) as HPp.
  pose proof (sbp_glv_j1728_phi_on_curve W p F cip cA Q HW Hp Hp3 Hfit Hci Hip HQ) as HQp.
  destruct HP as [-> | [[Hvx1 Hbx1] [[Hvy1 Hby1] Heq1]]].
  - rewrite (sbp_ec_add_inf_l W p F cA c_zero Q HW HQ), Hphi_inf, (sbp_ec_add_inf_l W p F cA c_zero _ HW HQp). reflexivity.
  - destruct HQ as [-> | [[Hvx2 Hbx2] [[Hvy2 Hby2] Heq2]]].
    + rewrite (sbp_ec_add_inf_r W p F cA c_zero P HW (or_intror (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)))),
              Hphi_inf, (sbp_ec_add_inf_r W p F cA c_zero _ HW HPp). reflexivity.
    + destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
      set (x1 := sbp_code_to_z W cx1) in *.
      set (y1 := sbp_code_to_z W cy1) in *.
      set (x2 := sbp_code_to_z W cx2) in *.
      set (y2 := sbp_code_to_z W cy2) in *.
      set (A := sbp_code_to_z W cA) in *.
      rewrite Hc0_z in Heq1, Heq2.
      assert (Hneg_z : forall c, sbp_fp_code_valid W p c -> sbp_code_to_z W (sbp_neg h c) = - sbp_code_to_z W c).
      { intros c [Hv Hb].
        assert (Hc : c = sbp_fp_of_Z W p (sbp_code_to_z W c))
          by (unfold sbp_fp_of_Z; rewrite srem_z_small by lia; symmetry; exact (proj1 (sbp_z_code_roundtrip W c HW Hv))).
        rewrite Hc at 1. unfold h. rewrite (sbp_fp_of_Z_neg W p _ HW Hp ltac:(lia) Hfit).
        unfold sbp_fp_of_Z. rewrite srem_z_small by lia.
        exact (proj2 (sbp_z_roundtrip W (- sbp_code_to_z W c) HW ltac:(pose proof (sbp_full_pow2 W HW) as Hf; unfold full in Hf; lia))). }
      destruct (sbp_ec_disjoint W p cx1 cy1 HW (conj Hvx1 Hbx1) (conj Hvy1 Hby1)) as [Hi1 [Hn1 _]].
      destruct (sbp_ec_disjoint W p cx2 cy2 HW (conj Hvx2 Hbx2) (conj Hvy2 Hby2)) as [Hi2 [Hn2 _]].
      pose proof (sbp_fp_code_valid_neg W p cx1 HW (conj Hvx1 Hbx1)) as Hvx1p.
      pose proof (sbp_fp_code_valid_neg W p cx2 HW (conj Hvx2 Hbx2)) as Hvx2p.
      pose proof (Hneg_z cx1 (conj Hvx1 Hbx1)) as Hrx1p. fold x1 in Hrx1p.
      pose proof (Hneg_z cx2 (conj Hvx2 Hbx2)) as Hrx2p. fold x2 in Hrx2p.
      destruct (fp_mul_spec W p F cip cy1 Hci (conj Hvy1 Hby1)) as [Hvy1p Hry1p].
      destruct (fp_mul_spec W p F cip cy2 Hci (conj Hvy2 Hby2)) as [Hvy2p Hry2p].
      fold ip y1 in Hry1p. fold ip y2 in Hry2p.
      set (cx1p := sbp_neg h cx1) in *.
      set (cx2p := sbp_neg h cx2) in *.
      set (cy1p := fp_mul W p F cip cy1) in *.
      set (cy2p := fp_mul W p F cip cy2) in *.
      destruct (sbp_ec_disjoint W p cx1p cy1p HW Hvx1p Hvy1p) as [Hi1p [Hn1p _]].
      destruct (sbp_ec_disjoint W p cx2p cy2p HW Hvx2p Hvy2p) as [Hi2p [Hn2p _]].
      pose proof (sbp_z_code_range W cx1 HW Hvx1) as Hcx1_rng.
      pose proof (sbp_z_code_range W cx2 HW Hvx2) as Hcx2_rng.
      pose proof (sbp_z_code_range W cy2 HW Hvy2) as Hcy2_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy1) HW (proj1 (sbp_fp_code_valid_neg W p cy1 HW (conj Hvy1 Hby1)))) as Hny1_rng.
      pose proof (sbp_z_code_range W cx1p HW (proj1 Hvx1p)) as Hcx1p_rng.
      pose proof (sbp_z_code_range W cx2p HW (proj1 Hvx2p)) as Hcx2p_rng.
      pose proof (sbp_z_code_range W cy2p HW (proj1 Hvy2p)) as Hcy2p_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy1p) HW (proj1 (sbp_fp_code_valid_neg W p cy1p HW Hvy1p))) as Hny1p_rng.
      assert (Hxeq_iff : cx1 = cx2 <-> cx1p = cx2p).
      { split.
        - intro E; subst cx2; reflexivity.
        - intro E. unfold cx1p, cx2p in E.
          pose proof (sbp_half_ge4 W HW) as Hh.
          rewrite <- (neg_involutive h cx1), <- (neg_involutive h cx2);
            try (destruct Hvx1 as [-> | [H0 | H1]]; unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia);
            try (destruct Hvx2 as [-> | [H0 | H1]]; unfold is_code, is_finite_neg, is_finite_pos, c_zero, full in *; lia).
          rewrite E. reflexivity. }
      unfold sbp_glv_j1728_phi at 2 3. fold h. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd]. fold cx1p cx2p cy1p cy2p.
      unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2, Hn1p, Hn2p, Hi1p, Hi2p. cbn [fst snd orb].
      rewrite (sbp_xor_clz_match_bool W cx1 cx2 Hcx1_rng Hcx2_rng).
      rewrite (sbp_xor_clz_match_bool W cx1p cx2p Hcx1p_rng Hcx2p_rng).
      rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) Hcy2_rng Hny1_rng).
      rewrite (sbp_xor_clz_match_bool W cy2p (sbp_neg h cy1p) Hcy2p_rng Hny1p_rng).
      destruct (Z.eqb_spec cx1 cx2) as [Hxeq | Hxne].
      * assert (Hxeqp : cx1p = cx2p) by (apply Hxeq_iff; exact Hxeq).
        rewrite (proj2 (Z.eqb_eq _ _) Hxeqp).
        assert (Hsum_iff : (y1 + y2) mod p = 0 <-> (sbp_code_to_z W cy1p + sbp_code_to_z W cy2p) mod p = 0).
        { assert (Hres_s : res_eq p (sbp_code_to_z W cy1p + sbp_code_to_z W cy2p) (ip * (y1 + y2))).
          { eapply res_eq_trans; [apply res_add_compat; [lia | exact Hry1p | exact Hry2p] |].
            replace (ip * y1 + ip * y2) with (ip * (y1 + y2)) by ring; apply res_eq_refl. }
          split; intro H0.
          - rewrite <- res_eq_zero_iff_mod.
            eapply res_eq_trans; [exact Hres_s | eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | rewrite res_eq_zero_iff_mod; exact H0] |]].
            replace (ip * 0) with 0 by ring; apply res_eq_refl.
          - assert (Hmul0 : (ip * (y1 + y2)) mod p = 0)
              by (rewrite <- res_eq_zero_iff_mod; eapply res_eq_trans; [apply res_eq_sym; exact Hres_s | rewrite res_eq_zero_iff_mod; exact H0]).
            destruct (prime_mod_mul_zero p ip (y1 + y2) Hp Hmul0) as [Hbad | Hok]; [contradiction | exact Hok]. }
        assert (Hinv_iff : cy2 = sbp_neg h cy1 <-> cy2p = sbp_neg h cy1p).
        { unfold h.
          rewrite (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2)).
          rewrite (sbp_fp_neg_match_iff W p cy1p cy2p HW Hp ltac:(lia) Hfit Hvy1p Hvy2p).
          exact Hsum_iff. }
        destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [Hyn | Hyn].
        -- rewrite (proj2 (Z.eqb_eq _ _) (proj1 Hinv_iff Hyn)). exact Hphi_inf.
        -- assert (Hynp : cy2p <> sbp_neg h cy1p) by (intro E; apply Hyn; apply Hinv_iff; exact E).
           rewrite (proj2 (Z.eqb_neq _ _) Hynp).
           assert (Hys : (y1 + y2) mod p <> 0)
             by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2)) H0)).
           clear Hvx2p Hrx2p Hi2p Hn2p Hxeq_iff Hxeqp Hcx2_rng Hcx2p_rng Hinv_iff Hynp.
           subst cx2. change x2 with x1 in Heq2, Hbx2.
           assert (Hyeq : y1 = y2).
           { assert (Hdiff : res_eq p ((y1 - y2) * (y1 + y2)) 0).
             { replace ((y1 - y2) * (y1 + y2)) with (y1 * y1 - y2 * y2) by ring.
               eapply res_eq_trans; [apply res_sub_compat; [lia | exact Heq1 | exact Heq2] |].
               replace (x1 * x1 * x1 + A * x1 + 0 - (x1 * x1 * x1 + A * x1 + 0)) with 0 by ring; apply res_eq_refl. }
             apply res_eq_zero_iff_mod in Hdiff.
             destruct (prime_mod_mul_zero p (y1 - y2) (y1 + y2) Hp Hdiff) as [Hd | Hs]; [| contradiction].
             exact (srem_z_unique_odd p y1 y2 Hp ltac:(lia)
                      (proj2 (res_eq_iff_divide p y1 y2 ltac:(lia)) (proj1 (Z.mod_divide (y1 - y2) p ltac:(lia)) Hd))
                      Hby1 Hby2). }
           rewrite <- Hyeq in Hys.
           assert (H2y_nz : (2 * y1) mod p <> 0) by (intro H0; apply Hys; replace (y1 + y1) with (2 * y1) by ring; exact H0).
           pose proof (fp_mul_spec W p F cx1 cx1 (conj Hvx1 Hbx1) (conj Hvx1 Hbx1)) as [Hsq_v Hsq_r].
           pose proof (fp_add_spec W p F _ _ Hsq_v Hsq_v) as [H2sq_v _].
           pose proof (fp_add_res F ltac:(lia) _ _ Hsq_v Hsq_v) as H2sq_r.
           pose proof (fp_add_spec W p F _ _ H2sq_v Hsq_v) as [H3sq_v _].
           pose proof (fp_add_res F ltac:(lia) _ _ H2sq_v Hsq_v) as H3sq_r.
           pose proof (fp_add_spec W p F _ cA H3sq_v HcA) as [Hnum_v _].
           pose proof (fp_add_res F ltac:(lia) _ cA H3sq_v HcA) as Hnum_r.
           pose proof (fp_add_spec W p F cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as [Hden_v _].
           pose proof (fp_add_res F ltac:(lia) cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as Hden_r.
           set (cnum := fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx1 cx1) (fp_mul W p F cx1 cx1)) (fp_mul W p F cx1 cx1)) cA) in *.
           set (cden := fp_add W p F cy1 cy1) in *.
           fold x1 in Hsq_r. fold y1 in Hden_r. fold A in Hnum_r.
           assert (Hden_res : res_eq p (sbp_code_to_z W cden) (2 * y1))
             by (eapply res_eq_trans; [exact Hden_r | replace (y1 + y1) with (2 * y1) by ring; apply res_eq_refl]).
           assert (Hden_nz : sbp_code_to_z W cden mod p <> 0) by (unfold res_eq, res_red in Hden_res; congruence).
           assert (Hnum_res : res_eq p (sbp_code_to_z W cnum) (3 * x1 * x1 + A)).
           { eapply res_eq_trans; [exact Hnum_r | apply res_add_compat; [lia | | apply res_eq_refl]].
             eapply res_eq_trans; [exact H3sq_r |].
             eapply res_eq_trans; [apply res_add_compat; [lia | exact H2sq_r | apply res_eq_refl] |].
             eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsq_r | exact Hsq_r] | exact Hsq_r] |].
             replace (x1 * x1 + x1 * x1 + x1 * x1) with (3 * x1 * x1) by ring; apply res_eq_refl. }
           pose proof (fp_mul_spec W p F cx1p cx1p Hvx1p Hvx1p) as [Hsqp_v Hsqp_r].
           pose proof (fp_add_spec W p F _ _ Hsqp_v Hsqp_v) as [H2sqp_v _].
           pose proof (fp_add_res F ltac:(lia) _ _ Hsqp_v Hsqp_v) as H2sqp_r.
           pose proof (fp_add_spec W p F _ _ H2sqp_v Hsqp_v) as [H3sqp_v _].
           pose proof (fp_add_res F ltac:(lia) _ _ H2sqp_v Hsqp_v) as H3sqp_r.
           pose proof (fp_add_spec W p F _ cA H3sqp_v HcA) as [Hnump_v _].
           pose proof (fp_add_res F ltac:(lia) _ cA H3sqp_v HcA) as Hnump_r.
           pose proof (fp_add_spec W p F cy1p cy1p Hvy1p Hvy1p) as [Hdenp_v _].
           pose proof (fp_add_res F ltac:(lia) cy1p cy1p Hvy1p Hvy1p) as Hdenp_r.
           set (cnump := fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx1p cx1p) (fp_mul W p F cx1p cx1p)) (fp_mul W p F cx1p cx1p)) cA) in *.
           set (cdenp := fp_add W p F cy1p cy1p) in *.
           fold A in Hnump_r.
           assert (Hnump_res : res_eq p (sbp_code_to_z W cnump) (3 * x1 * x1 + A)).
           { eapply res_eq_trans; [exact Hnump_r | apply res_add_compat; [lia | | apply res_eq_refl]].
             eapply res_eq_trans; [exact H3sqp_r |].
             eapply res_eq_trans; [apply res_add_compat; [lia | exact H2sqp_r | apply res_eq_refl] |].
             eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsqp_r | exact Hsqp_r] | exact Hsqp_r] |].
             eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_mul_compat; [lia | rewrite Hrx1p; apply res_eq_refl | rewrite Hrx1p; apply res_eq_refl] | apply res_mul_compat; [lia | rewrite Hrx1p; apply res_eq_refl | rewrite Hrx1p; apply res_eq_refl]] | apply res_mul_compat; [lia | rewrite Hrx1p; apply res_eq_refl | rewrite Hrx1p; apply res_eq_refl]] |].
             replace ((- x1) * (- x1) + (- x1) * (- x1) + (- x1) * (- x1)) with (3 * x1 * x1) by ring; apply res_eq_refl. }
           assert (Hdenp_res : res_eq p (sbp_code_to_z W cdenp) (ip * (2 * y1))).
           { eapply res_eq_trans; [exact Hdenp_r |].
             eapply res_eq_trans; [apply res_add_compat; [lia | exact Hry1p | exact Hry1p] |].
             replace (ip * y1 + ip * y1) with (ip * (2 * y1)) by ring; apply res_eq_refl. }
           assert (Hdenp_nz : sbp_code_to_z W cdenp mod p <> 0).
           { intro H0.
             assert (Hi0 : (ip * (2 * y1)) mod p = 0)
               by (rewrite <- res_eq_zero_iff_mod; eapply res_eq_trans; [apply res_eq_sym; exact Hdenp_res | rewrite res_eq_zero_iff_mod; exact H0]).
             destruct (prime_mod_mul_zero p ip (2 * y1) Hp Hi0); contradiction. }
           pose proof (fp_div_spec W p F cnum cden Hnum_v Hden_v Hden_nz) as [Hm_v _].
           pose proof (fp_div_spec W p F cnump cdenp Hnump_v Hdenp_v Hdenp_nz) as [Hmp_v _].
           set (cm := fp_div W p F cnum cden) in *.
           set (cmp := fp_div W p F cnump cdenp) in *.
           set (m := sbp_code_to_z W cm) in *.
           set (mp := sbp_code_to_z W cmp) in *.
           assert (Hmp_eq : res_eq p mp (- ip * m)).
           { apply (fp_div_res_scale F Hp ltac:(lia) cnum cden cnump cdenp (- ip) Hnum_v Hden_v Hnump_v Hdenp_v Hden_nz Hdenp_nz).
             eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hnump_res | exact Hden_res] |].
             eapply res_eq_trans with (b := (- (ip * ip)) * ((3 * x1 * x1 + A) * (2 * y1))).
             - apply res_eq_sym.
               eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_neg_compat; [lia | exact Hipsq] | apply res_eq_refl] |].
               replace (- - 1 * ((3 * x1 * x1 + A) * (2 * y1))) with ((3 * x1 * x1 + A) * (2 * y1)) by ring; apply res_eq_refl.
             - replace (- (ip * ip) * ((3 * x1 * x1 + A) * (2 * y1)))
                 with (- ip * ((3 * x1 * x1 + A) * (ip * (2 * y1)))) by ring.
               apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_sym; exact Hnum_res | apply res_eq_sym; exact Hdenp_res]]. }
           pose proof (fp_mul_spec W p F cm cm Hm_v Hm_v) as [Hmm_v Hmm_r].
           pose proof (fp_sub_spec W p F _ cx1 Hmm_v (conj Hvx1 Hbx1)) as [Ht1_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cx1 Hmm_v (conj Hvx1 Hbx1)) as Ht1_r.
           pose proof (fp_sub_spec W p F _ cx1 Ht1_v (conj Hvx1 Hbx1)) as [Hx3_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cx1 Ht1_v (conj Hvx1 Hbx1)) as Hx3_r.
           set (cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx1) in *.
           pose proof (fp_sub_spec W p F cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as [Hdx_v _].
           pose proof (fp_sub_res F ltac:(lia) cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as Hdx_r.
           pose proof (fp_mul_spec W p F cm _ Hm_v Hdx_v) as [Hmd_v Hmd_r].
           pose proof (fp_sub_spec W p F _ cy1 Hmd_v (conj Hvy1 Hby1)) as [Hy3_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cy1 Hmd_v (conj Hvy1 Hby1)) as Hy3_r.
           set (cy3 := fp_sub W p F (fp_mul W p F cm (fp_sub W p F cx1 cx3)) cy1) in *.
           pose proof (fp_mul_spec W p F cmp cmp Hmp_v Hmp_v) as [Hmmp_v Hmmp_r].
           pose proof (fp_sub_spec W p F _ cx1p Hmmp_v Hvx1p) as [Ht1p_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cx1p Hmmp_v Hvx1p) as Ht1p_r.
           pose proof (fp_sub_spec W p F _ cx1p Ht1p_v Hvx1p) as [Hx3p_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cx1p Ht1p_v Hvx1p) as Hx3p_r.
           set (cx3p := fp_sub W p F (fp_sub W p F (fp_mul W p F cmp cmp) cx1p) cx1p) in *.
           pose proof (fp_sub_spec W p F cx1p cx3p Hvx1p Hx3p_v) as [Hdxp_v _].
           pose proof (fp_sub_res F ltac:(lia) cx1p cx3p Hvx1p Hx3p_v) as Hdxp_r.
           pose proof (fp_mul_spec W p F cmp _ Hmp_v Hdxp_v) as [Hmdp_v Hmdp_r].
           pose proof (fp_sub_spec W p F _ cy1p Hmdp_v Hvy1p) as [Hy3p_v _].
           pose proof (fp_sub_res F ltac:(lia) _ cy1p Hmdp_v Hvy1p) as Hy3p_r.
           set (cy3p := fp_sub W p F (fp_mul W p F cmp (fp_sub W p F cx1p cx3p)) cy1p) in *.
           destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
           unfold sbp_glv_j1728_phi. fold h. rewrite Hn3, Hi3. cbn [fst snd].
           destruct (fp_mul_spec W p F cip cy3 Hci Hy3_v) as [Hiy3_v Hiy3_r].
           fold ip in Hiy3_r. fold m x1 in Hmm_r, Ht1_r, Hx3_r, Hdx_r, Hmd_r. fold y1 in Hy3_r.
           fold mp in Hmmp_r, Hmdp_r.
           assert (Hx3_res : res_eq p (sbp_code_to_z W cx3) (m * m - 2 * x1)).
           { eapply res_eq_trans; [exact Hx3_r |].
             eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
             eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl] |].
             replace (m * m - x1 - x1) with (m * m - 2 * x1) by ring; apply res_eq_refl. }
           assert (Hx3p_res : res_eq p (sbp_code_to_z W cx3p) (- sbp_code_to_z W cx3)).
           { eapply res_eq_trans; [exact Hx3p_r |].
             eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1p_r | apply res_eq_refl] |].
             eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmmp_r | apply res_eq_refl] | apply res_eq_refl] |].
             eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hmp_eq | exact Hmp_eq] | rewrite Hrx1p; apply res_eq_refl] | rewrite Hrx1p; apply res_eq_refl] |].
             replace ((- ip * m) * (- ip * m) - - x1 - - x1) with ((ip * ip) * (m * m) + 2 * x1) by ring.
             eapply res_eq_trans; [apply res_add_compat; [lia | apply res_mul_compat; [lia | exact Hipsq | apply res_eq_refl] | apply res_eq_refl] |].
             replace (- 1 * (m * m) + 2 * x1) with (- (m * m - 2 * x1)) by ring.
             apply res_neg_compat; [lia | apply res_eq_sym; exact Hx3_res]. }
           f_equal.
           ++ apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) (sbp_fp_code_valid_neg W p cx3 HW Hx3_v) Hx3p_v).
              fold h. rewrite (Hneg_z cx3 Hx3_v). apply res_eq_sym; exact Hx3p_res.
           ++ apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hiy3_v Hy3p_v).
              eapply res_eq_trans; [exact Hiy3_r |].
              eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | eapply res_eq_trans; [exact Hy3_r | apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]] | apply res_eq_refl]]] |].
              apply res_eq_sym.
              eapply res_eq_trans; [exact Hy3p_r |].
              replace (ip * (m * (x1 - sbp_code_to_z W cx3) - y1))
                with (ip * (m * (x1 - sbp_code_to_z W cx3)) - ip * y1) by ring.
              apply res_sub_compat; [lia | | exact Hry1p].
              eapply res_eq_trans; [exact Hmdp_r |].
              eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hmp_eq | eapply res_eq_trans; [exact Hdxp_r | apply res_sub_compat; [lia | rewrite Hrx1p; apply res_eq_refl | exact Hx3p_res]]] |].
              replace (- ip * m * (- x1 - - sbp_code_to_z W cx3)) with (ip * (m * (x1 - sbp_code_to_z W cx3))) by ring; apply res_eq_refl.
      * assert (Hxnep : cx1p <> cx2p) by (intro E; apply Hxne; apply Hxeq_iff; exact E).
        rewrite (proj2 (Z.eqb_neq _ _) Hxnep).
        assert (Hdx_nz : (x2 - x1) mod p <> 0).
        { intro H0. apply Hxne.
          apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)).
          apply res_eq_sym, res_eq_iff_divide; [lia | apply Z.mod_divide; [lia | exact H0]]. }
        pose proof (fp_sub_spec W p F cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as [Hdy_v _].
        pose proof (fp_sub_res F ltac:(lia) cy2 cy1 (conj Hvy2 Hby2) (conj Hvy1 Hby1)) as Hdy_r.
        pose proof (fp_sub_spec W p F cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as [Hdx0_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2 cx1 (conj Hvx2 Hbx2) (conj Hvx1 Hbx1)) as Hdx0_r.
        pose proof (fp_sub_spec W p F cy2p cy1p Hvy2p Hvy1p) as [Hdyp_v _].
        pose proof (fp_sub_res F ltac:(lia) cy2p cy1p Hvy2p Hvy1p) as Hdyp_r.
        pose proof (fp_sub_spec W p F cx2p cx1p Hvx2p Hvx1p) as [Hdx0p_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2p cx1p Hvx2p Hvx1p) as Hdx0p_r.
        set (cdy := fp_sub W p F cy2 cy1) in *. set (cdx0 := fp_sub W p F cx2 cx1) in *.
        set (cdyp := fp_sub W p F cy2p cy1p) in *. set (cdx0p := fp_sub W p F cx2p cx1p) in *.
        fold x1 y1 x2 y2 in Hdy_r, Hdx0_r.
        assert (Hdx0_nz : sbp_code_to_z W cdx0 mod p <> 0) by (unfold res_eq, res_red in Hdx0_r; congruence).
        assert (Hdx0p_res : res_eq p (sbp_code_to_z W cdx0p) (- (x2 - x1))).
        { eapply res_eq_trans; [exact Hdx0p_r |].
          rewrite Hrx2p, Hrx1p.
          replace (- x2 - - x1) with (- (x2 - x1)) by ring; apply res_eq_refl. }
        assert (Hdx0p_nz : sbp_code_to_z W cdx0p mod p <> 0).
        { intro H0. apply Hdx_nz.
          assert (Hr : res_eq p (- (x2 - x1)) 0)
            by (eapply res_eq_trans; [apply res_eq_sym; exact Hdx0p_res | rewrite res_eq_zero_iff_mod; exact H0]).
          apply res_eq_zero_iff_mod.
          replace (x2 - x1) with (- - (x2 - x1)) by ring.
          apply res_neg_compat with (m := p) in Hr; [| lia].
          replace (- 0) with 0 in Hr by ring. exact Hr. }
        assert (Hdyp_res : res_eq p (sbp_code_to_z W cdyp) (ip * (y2 - y1))).
        { eapply res_eq_trans; [exact Hdyp_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Hry2p | exact Hry1p] |].
          replace (ip * y2 - ip * y1) with (ip * (y2 - y1)) by ring; apply res_eq_refl. }
        pose proof (fp_div_spec W p F cdy cdx0 Hdy_v Hdx0_v Hdx0_nz) as [Hm_v _].
        pose proof (fp_div_spec W p F cdyp cdx0p Hdyp_v Hdx0p_v Hdx0p_nz) as [Hmp_v _].
        set (cm := fp_div W p F cdy cdx0) in *. set (cmp := fp_div W p F cdyp cdx0p) in *.
        set (m := sbp_code_to_z W cm) in *. set (mp := sbp_code_to_z W cmp) in *.
        assert (Hmp_eq : res_eq p mp (- ip * m)).
        { apply (fp_div_res_scale F Hp ltac:(lia) cdy cdx0 cdyp cdx0p (- ip) Hdy_v Hdx0_v Hdyp_v Hdx0p_v Hdx0_nz Hdx0p_nz).
          eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hdyp_res | exact Hdx0_r] |].
          replace (ip * (y2 - y1) * (x2 - x1)) with (- ip * ((y2 - y1) * - (x2 - x1))) by ring.
          apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_sym; exact Hdy_r | apply res_eq_sym; exact Hdx0p_res]]. }
        pose proof (fp_mul_spec W p F cm cm Hm_v Hm_v) as [Hmm_v Hmm_r].
        pose proof (fp_sub_spec W p F _ cx1 Hmm_v (conj Hvx1 Hbx1)) as [Ht1_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx1 Hmm_v (conj Hvx1 Hbx1)) as Ht1_r.
        pose proof (fp_sub_spec W p F _ cx2 Ht1_v (conj Hvx2 Hbx2)) as [Hx3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx2 Ht1_v (conj Hvx2 Hbx2)) as Hx3_r.
        set (cx3 := fp_sub W p F (fp_sub W p F (fp_mul W p F cm cm) cx1) cx2) in *.
        pose proof (fp_sub_spec W p F cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as [Hdx_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx3 (conj Hvx1 Hbx1) Hx3_v) as Hdx_r.
        pose proof (fp_mul_spec W p F cm _ Hm_v Hdx_v) as [Hmd_v Hmd_r].
        pose proof (fp_sub_spec W p F _ cy1 Hmd_v (conj Hvy1 Hby1)) as [Hy3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy1 Hmd_v (conj Hvy1 Hby1)) as Hy3_r.
        set (cy3 := fp_sub W p F (fp_mul W p F cm (fp_sub W p F cx1 cx3)) cy1) in *.
        pose proof (fp_mul_spec W p F cmp cmp Hmp_v Hmp_v) as [Hmmp_v Hmmp_r].
        pose proof (fp_sub_spec W p F _ cx1p Hmmp_v Hvx1p) as [Ht1p_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx1p Hmmp_v Hvx1p) as Ht1p_r.
        pose proof (fp_sub_spec W p F _ cx2p Ht1p_v Hvx2p) as [Hx3p_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx2p Ht1p_v Hvx2p) as Hx3p_r.
        set (cx3p := fp_sub W p F (fp_sub W p F (fp_mul W p F cmp cmp) cx1p) cx2p) in *.
        pose proof (fp_sub_spec W p F cx1p cx3p Hvx1p Hx3p_v) as [Hdxp_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1p cx3p Hvx1p Hx3p_v) as Hdxp_r.
        pose proof (fp_mul_spec W p F cmp _ Hmp_v Hdxp_v) as [Hmdp_v Hmdp_r].
        pose proof (fp_sub_spec W p F _ cy1p Hmdp_v Hvy1p) as [Hy3p_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy1p Hmdp_v Hvy1p) as Hy3p_r.
        set (cy3p := fp_sub W p F (fp_mul W p F cmp (fp_sub W p F cx1p cx3p)) cy1p) in *.
        destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
        unfold sbp_glv_j1728_phi. fold h. rewrite Hn3, Hi3. cbn [fst snd].
        destruct (fp_mul_spec W p F cip cy3 Hci Hy3_v) as [Hiy3_v Hiy3_r].
        fold ip in Hiy3_r. fold m x1 x2 in Hmm_r, Ht1_r, Hx3_r, Hdx_r, Hmd_r. fold y1 in Hy3_r.
        fold mp in Hmmp_r, Hmdp_r.
        assert (Hx3_res : res_eq p (sbp_code_to_z W cx3) (m * m - x1 - x2)).
        { eapply res_eq_trans; [exact Hx3_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl]. }
        assert (Hx3p_res : res_eq p (sbp_code_to_z W cx3p) (- sbp_code_to_z W cx3)).
        { eapply res_eq_trans; [exact Hx3p_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1p_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmmp_r | apply res_eq_refl] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hmp_eq | exact Hmp_eq] | rewrite Hrx1p; apply res_eq_refl] | rewrite Hrx2p; apply res_eq_refl] |].
          replace ((- ip * m) * (- ip * m) - - x1 - - x2) with ((ip * ip) * (m * m) + x1 + x2) by ring.
          eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_mul_compat; [lia | exact Hipsq | apply res_eq_refl] | apply res_eq_refl] | apply res_eq_refl] |].
          replace (- 1 * (m * m) + x1 + x2) with (- (m * m - x1 - x2)) by ring.
          apply res_neg_compat; [lia | apply res_eq_sym; exact Hx3_res]. }
        f_equal.
        ++ apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) (sbp_fp_code_valid_neg W p cx3 HW Hx3_v) Hx3p_v).
           fold h. rewrite (Hneg_z cx3 Hx3_v). apply res_eq_sym; exact Hx3p_res.
        ++ apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hiy3_v Hy3p_v).
           eapply res_eq_trans; [exact Hiy3_r |].
           eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | eapply res_eq_trans; [exact Hy3_r | apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]] | apply res_eq_refl]]] |].
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hy3p_r |].
           replace (ip * (m * (x1 - sbp_code_to_z W cx3) - y1))
             with (ip * (m * (x1 - sbp_code_to_z W cx3)) - ip * y1) by ring.
           apply res_sub_compat; [lia | | exact Hry1p].
           eapply res_eq_trans; [exact Hmdp_r |].
           eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hmp_eq | eapply res_eq_trans; [exact Hdxp_r | apply res_sub_compat; [lia | rewrite Hrx1p; apply res_eq_refl | exact Hx3p_res]]] |].
           replace (- ip * m * (- x1 - - sbp_code_to_z W cx3)) with (ip * (m * (x1 - sbp_code_to_z W cx3))) by ring; apply res_eq_refl.
Qed.

(** Zero-multiply 1D SBP Complex Number Line ([N07_ComplexLine]) embodiment
    of the j = 1728 GLV endomorphism: [x |-> cx_neg x], [y |-> cx_rot90 y]. *)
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
  destruct (cx_neg_exact Q lnB Wr Wt HWr HWt wx Hx) as [Hnxr Hnxi].
  destruct (cx_rot90_exact Q lnB Wr Wt HWr HWt wy Hy) as [Hryr Hryi].
  unfold sbp_cx_glv_j1728_phi; cbn [fst snd].
  split.
  - f_equal.
    + unfold cx_neg. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
    + exact (proj1 (cx_rot90_laws Wt wy HWt Hy0)).
  - tauto.
Qed.
