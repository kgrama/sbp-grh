(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126d_GlvEndoJ0.v — SBP-Native GLV Family I: j = 0 Hexagonal / Eisenstein
 *   Endomorphism [phi_beta(cx, cy) = (fp_mul F cbeta cx, cy)], Z[omega] Bridge,
 *   and P00G Multiplicative-Reading Order-3 Exponent Shift.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Znumtheory Bool Lia.
From SBP Require Import P00_NumberLine P00C_Integers P00E_NumberLineOps
                        P00G_ReadingDomains N19_ResidueModLine
                        N21a_EisensteinNormParityLine P96d_CFChainSelect
                        P126a_SbpFpIntegerLine P126b_TwoReadingsField
                        P126c_SbpEllipticCurve.

Open Scope Z_scope.

(** ========================================================================= *)
(** 3. SBP-NATIVE GLV FAMILY I: j = 0 HEXAGONAL / EISENSTEIN Z[omega]         *)
(** ========================================================================= *)

(** 100% SBP-native endomorphism on [y^2 = x^3 + B]: zero [sbp_code_to_z],
    zero [sbp_fp_of_Z] inside the kernel. *)
Definition sbp_glv_j0_phi (W : nat) (p : Z) (F : SbpTwoReadingFp W p) (cbeta : Z) (P : Z * Z) : Z * Z :=
  if sbp_ec_is_nan W P then sbp_ec_nan W
  else if sbp_ec_is_inf W P then sbp_ec_inf W
  else (fp_mul W p F cbeta (fst P), snd P).

Lemma sbp_glv_j0_beta_cube : forall p beta,
  Z.prime p -> 2 < p ->
  res_eq p (beta * beta + beta + 1) 0 ->
  res_eq p (beta * beta * beta) 1 /\ beta mod p <> 0.
Proof.
  intros p beta Hp Hp2 Hb.
  assert (Hcube : res_eq p (beta * beta * beta) 1).
  { eapply res_eq_trans with (b := (beta - 1) * (beta * beta + beta + 1) + 1).
    - replace ((beta - 1) * (beta * beta + beta + 1) + 1) with (beta * beta * beta) by ring; apply res_eq_refl.
    - eapply res_eq_trans; [apply res_add_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | exact Hb] | apply res_eq_refl] |].
      replace ((beta - 1) * 0 + 1) with 1 by ring; apply res_eq_refl. }
  split; [exact Hcube |].
  intro H0.
  apply res_eq_iff_divide in Hcube; [| lia].
  destruct Hcube as [k Hk].
  apply Z.mod_divide in H0; [| lia]. destruct H0 as [q Hq].
  assert (H1 : (p | 1)) by (exists (q * q * q * p * p - k); clear - Hk Hq; nia).
  destruct H1 as [r Hr]. clear - Hp2 Hr. assert (r <= - 1 \/ r = 0 \/ 1 <= r) by lia. intuition nia.
Qed.

(** P00G multiplicative-reading order-3 exponent shift: when [3 * e_beta = p - 1],
    applying [sbp_fp_mul_exp] by [e_beta] three times is identity on [rd_ang_mod (p - 1)]. *)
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
  intros W p F cbeta cB P HW Hp Hp3 Hfit Hcb beta Hb [-> | [[Hvx Hbx] [[Hvy Hby] Heq]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j0_phi. rewrite Hinf_nan, Hinf_inf. left; reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx Hcb (conj Hvx Hbx)) as [Hvx' Hrx'].
    fold beta in Hrx'.
    destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube _].
    assert (Hc0_z : sbp_code_to_z W c_zero = 0)
      by (pose proof (sbp_sent_range W HW) as [Hz _];
          unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
    right. split; [exact Hvx' | split; [exact (conj Hvy Hby) |]].
    rewrite Hc0_z in Heq |- *.
    eapply res_eq_trans; [exact Heq |].
    apply res_eq_sym.
    set (x := sbp_code_to_z W cx) in *.
    set (B := sbp_code_to_z W cB) in *.
    eapply res_eq_trans.
    + apply res_add_compat; [lia | apply res_add_compat; [lia |
        apply res_mul_compat; [lia | apply res_mul_compat; [lia | exact Hrx' | exact Hrx'] | exact Hrx'] |
        apply res_mul_compat; [lia | apply res_eq_refl | exact Hrx']] | apply res_eq_refl].
    + replace (beta * x * (beta * x) * (beta * x) + 0 * (beta * x) + B)
        with ((beta * beta * beta) * (x * x * x) + B) by ring.
      eapply res_eq_trans.
      * apply res_add_compat; [lia | apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] | apply res_eq_refl].
      * replace (1 * (x * x * x) + B) with (x * x * x + 0 * x + B) by ring; apply res_eq_refl.
Qed.

Theorem sbp_glv_j0_phi_neg : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  sbp_ec_on_curve W p c_zero cB P ->
  sbp_glv_j0_phi W p F cbeta (sbp_ec_neg W P) =
    sbp_ec_neg W (sbp_glv_j0_phi W p F cbeta P).
Proof.
  intros W p F cbeta cB P HW Hp Hp3 Hfit Hcb [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j0_phi, sbp_ec_neg. rewrite Hinf_nan, Hinf_inf, Hinf_nan, Hinf_inf. reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_ec_neg, sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd].
    destruct (sbp_ec_disjoint W p cx (sbp_neg (2 ^ (Z.of_nat W - 1)) cy) HW
                (conj Hvx Hbx) (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))) as [Hi1 [Hn1 _]].
    destruct (fp_mul_spec W p F cbeta cx Hcb (conj Hvx Hbx)) as [Hvx' _].
    destruct (sbp_ec_disjoint W p (fp_mul W p F cbeta cx) cy HW Hvx' (conj Hvy Hby)) as [Hi2 [Hn2 _]].
    rewrite Hn1, Hi1, Hn2, Hi2. reflexivity.
Qed.

Theorem sbp_glv_j0_phi_order3 : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 ->
  sbp_ec_on_curve W p c_zero cB P ->
  sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta P)) = P.
Proof.
  intros W p F cbeta cB P HW Hp Hp3 Hfit Hcb beta Hb Hon.
  destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube _].
  destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] _]]].
  - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j0_phi. repeat (rewrite Hinf_nan || rewrite Hinf_inf). reflexivity.
  - destruct P as [cx cy]; cbn [fst snd] in *.
    destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
    unfold sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta cx Hcb (conj Hvx Hbx)) as [Hv1 Hr1].
    destruct (sbp_ec_disjoint W p _ cy HW Hv1 (conj Hvy Hby)) as [Hi1 [Hn1 _]].
    rewrite Hn1, Hi1. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta _ Hcb Hv1) as [Hv2 Hr2].
    destruct (sbp_ec_disjoint W p _ cy HW Hv2 (conj Hvy Hby)) as [Hi2 [Hn2 _]].
    rewrite Hn2, Hi2. cbn [fst snd].
    destruct (fp_mul_spec W p F cbeta _ Hcb Hv2) as [Hv3 Hr3].
    fold beta in Hr1, Hr2, Hr3.
    f_equal.
    apply (sbp_fp_code_inj W p _ cx HW Hp ltac:(lia) Hv3 (conj Hvx Hbx)).
    eapply res_eq_trans; [exact Hr3 |].
    eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | exact Hr2] |].
    eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_refl | exact Hr1]] |].
    replace (beta * (beta * (beta * sbp_code_to_z W cx))) with ((beta * beta * beta) * sbp_code_to_z W cx) by ring.
    eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] |].
    replace (1 * sbp_code_to_z W cx) with (sbp_code_to_z W cx) by ring; apply res_eq_refl.
Qed.

Theorem sbp_glv_j0_phi_hom : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P Q,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 ->
  sbp_ec_on_curve W p c_zero cB P ->
  sbp_ec_on_curve W p c_zero cB Q ->
  sbp_glv_j0_phi W p F cbeta (sbp_ec_add W p F c_zero P Q) =
    sbp_ec_add W p F c_zero (sbp_glv_j0_phi W p F cbeta P) (sbp_glv_j0_phi W p F cbeta Q).
Proof.
  intros W p F cbeta cB P Q HW Hp Hp3 Hfit Hcb beta Hb HP HQ.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  destruct (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube Hbnz].
  assert (Hc0_z : sbp_code_to_z W c_zero = 0)
    by (pose proof (sbp_sent_range W HW) as [Hz _];
        unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
  assert (Hc0_v : sbp_fp_code_valid W p c_zero)
    by (split; [left; reflexivity | rewrite Hc0_z; lia]).
  assert (Hphi_inf : sbp_glv_j0_phi W p F cbeta (sbp_ec_inf W) = sbp_ec_inf W).
  { destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
    unfold sbp_glv_j0_phi. rewrite Hinf_nan, Hinf_inf. reflexivity. }
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB P HW Hp Hp3 Hfit Hcb Hb HP) as HPp.
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB Q HW Hp Hp3 Hfit Hcb Hb HQ) as HQp.
  destruct HP as [-> | [[Hvx1 Hbx1] [[Hvy1 Hby1] Heq1]]].
  - rewrite (sbp_ec_add_inf_l W p F c_zero cB Q HW HQ), Hphi_inf,
            (sbp_ec_add_inf_l W p F c_zero cB _ HW HQp). reflexivity.
  - destruct HQ as [-> | [[Hvx2 Hbx2] [[Hvy2 Hby2] Heq2]]].
    + rewrite (sbp_ec_add_inf_r W p F c_zero cB P HW (or_intror (conj (conj Hvx1 Hbx1) (conj (conj Hvy1 Hby1) Heq1)))),
              Hphi_inf, (sbp_ec_add_inf_r W p F c_zero cB _ HW HPp). reflexivity.
    + destruct P as [cx1 cy1], Q as [cx2 cy2]; cbn [fst snd] in *.
      set (x1 := sbp_code_to_z W cx1) in *.
      set (y1 := sbp_code_to_z W cy1) in *.
      set (x2 := sbp_code_to_z W cx2) in *.
      set (y2 := sbp_code_to_z W cy2) in *.
      set (B := sbp_code_to_z W cB) in *.
      rewrite Hc0_z in Heq1, Heq2.
      destruct (sbp_ec_disjoint W p cx1 cy1 HW (conj Hvx1 Hbx1) (conj Hvy1 Hby1)) as [Hi1 [Hn1 _]].
      destruct (sbp_ec_disjoint W p cx2 cy2 HW (conj Hvx2 Hbx2) (conj Hvy2 Hby2)) as [Hi2 [Hn2 _]].
      destruct (fp_mul_spec W p F cbeta cx1 Hcb (conj Hvx1 Hbx1)) as [Hvx1p Hrx1p].
      destruct (fp_mul_spec W p F cbeta cx2 Hcb (conj Hvx2 Hbx2)) as [Hvx2p Hrx2p].
      fold beta x1 in Hrx1p. fold beta x2 in Hrx2p.
      set (cx1p := fp_mul W p F cbeta cx1) in *.
      set (cx2p := fp_mul W p F cbeta cx2) in *.
      set (xp1 := sbp_code_to_z W cx1p) in *.
      set (xp2 := sbp_code_to_z W cx2p) in *.
      destruct (sbp_ec_disjoint W p cx1p cy1 HW Hvx1p (conj Hvy1 Hby1)) as [Hi1p [Hn1p _]].
      destruct (sbp_ec_disjoint W p cx2p cy2 HW Hvx2p (conj Hvy2 Hby2)) as [Hi2p [Hn2p _]].
      pose proof (sbp_z_code_range W cx1 HW Hvx1) as Hcx1_rng.
      pose proof (sbp_z_code_range W cx2 HW Hvx2) as Hcx2_rng.
      pose proof (sbp_z_code_range W cx1p HW (proj1 Hvx1p)) as Hcx1p_rng.
      pose proof (sbp_z_code_range W cx2p HW (proj1 Hvx2p)) as Hcx2p_rng.
      pose proof (sbp_z_code_range W cy2 HW Hvy2) as Hcy2_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy1) HW
                    (proj1 (sbp_fp_code_valid_neg W p cy1 HW (conj Hvy1 Hby1)))) as Hny1_rng.
      assert (Hxeq_iff : cx1 = cx2 <-> cx1p = cx2p).
      { split.
        - intro E; subst cx2; reflexivity.
        - intro E. apply (sbp_fp_code_inj W p cx1 cx2 HW Hp ltac:(lia) (conj Hvx1 Hbx1) (conj Hvx2 Hbx2)).
          apply (prime_mod_cancel_l p beta x1 x2 Hp Hbnz).
          eapply res_eq_trans; [apply res_eq_sym; exact Hrx1p |].
          unfold xp1, xp2, cx1p, cx2p in *. rewrite E. exact Hrx2p. }
      unfold sbp_glv_j0_phi at 2 3. rewrite Hn1, Hn2, Hi1, Hi2. cbn [fst snd]. try fold cx1p cx2p.
      unfold sbp_ec_add. fold h. rewrite Hn1, Hn2, Hi1, Hi2, Hn1p, Hn2p, Hi1p, Hi2p. cbn [fst snd orb].
      rewrite (sbp_xor_clz_match_bool W cx1 cx2 Hcx1_rng Hcx2_rng).
      rewrite (sbp_xor_clz_match_bool W cx1p cx2p Hcx1p_rng Hcx2p_rng).
      rewrite (sbp_xor_clz_match_bool W cy2 (sbp_neg h cy1) Hcy2_rng Hny1_rng).
      destruct (Z.eqb_spec cx1 cx2) as [Hxeq | Hxne].
      * assert (Hxeqp : cx1p = cx2p) by (apply Hxeq_iff; exact Hxeq).
        rewrite (proj2 (Z.eqb_eq _ _) Hxeqp).
        destruct (Z.eqb_spec cy2 (sbp_neg h cy1)) as [Hyn | Hyn]; [exact Hphi_inf |].
        assert (Hys : (y1 + y2) mod p <> 0)
          by (intro H0; apply Hyn; exact (proj2 (sbp_fp_neg_match_iff W p cy1 cy2 HW Hp ltac:(lia) Hfit (conj Hvy1 Hby1) (conj Hvy2 Hby2)) H0)).
        subst cx2. change x2 with x1 in Heq2, Hbx2.
        assert (Hyeq : y1 = y2).
        { assert (Hdiff : res_eq p ((y1 - y2) * (y1 + y2)) 0).
          { replace ((y1 - y2) * (y1 + y2)) with (y1 * y1 - y2 * y2) by ring.
            eapply res_eq_trans; [apply res_sub_compat; [lia | exact Heq1 | exact Heq2] |].
            replace (x1 * x1 * x1 + 0 * x1 + B - (x1 * x1 * x1 + 0 * x1 + B)) with 0 by ring; apply res_eq_refl. }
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
        pose proof (fp_add_spec W p F _ c_zero H3sq_v Hc0_v) as [Hnum_v _].
        pose proof (fp_add_res F ltac:(lia) _ c_zero H3sq_v Hc0_v) as Hnum_r.
        pose proof (fp_add_spec W p F cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as [Hden_v _].
        pose proof (fp_add_res F ltac:(lia) cy1 cy1 (conj Hvy1 Hby1) (conj Hvy1 Hby1)) as Hden_r.
        set (cnum := fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx1 cx1) (fp_mul W p F cx1 cx1)) (fp_mul W p F cx1 cx1)) c_zero) in *.
        set (cden := fp_add W p F cy1 cy1) in *.
        fold x1 in Hsq_r. fold y1 in Hden_r. rewrite Hc0_z in Hnum_r.
        assert (Hden_res : res_eq p (sbp_code_to_z W cden) (2 * y1))
          by (eapply res_eq_trans; [exact Hden_r | replace (y1 + y1) with (2 * y1) by ring; apply res_eq_refl]).
        assert (Hden_nz : sbp_code_to_z W cden mod p <> 0) by (unfold res_eq, res_red in Hden_res; congruence).
        assert (Hnum_res : res_eq p (sbp_code_to_z W cnum) (3 * x1 * x1)).
        { eapply res_eq_trans; [exact Hnum_r |].
          eapply res_eq_trans; [apply res_add_compat; [lia | eapply res_eq_trans; [exact H3sq_r | apply res_add_compat; [lia | exact H2sq_r | apply res_eq_refl]] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsq_r | exact Hsq_r] | exact Hsq_r] | apply res_eq_refl] |].
          replace (x1 * x1 + x1 * x1 + x1 * x1 + 0) with (3 * x1 * x1) by ring; apply res_eq_refl. }
        pose proof (fp_mul_spec W p F cx1p cx1p Hvx1p Hvx1p) as [Hsqp_v Hsqp_r].
        pose proof (fp_add_spec W p F _ _ Hsqp_v Hsqp_v) as [H2sqp_v _].
        pose proof (fp_add_res F ltac:(lia) _ _ Hsqp_v Hsqp_v) as H2sqp_r.
        pose proof (fp_add_spec W p F _ _ H2sqp_v Hsqp_v) as [H3sqp_v _].
        pose proof (fp_add_res F ltac:(lia) _ _ H2sqp_v Hsqp_v) as H3sqp_r.
        pose proof (fp_add_spec W p F _ c_zero H3sqp_v Hc0_v) as [Hnump_v _].
        pose proof (fp_add_res F ltac:(lia) _ c_zero H3sqp_v Hc0_v) as Hnump_r.
        set (cnump := fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx1p cx1p) (fp_mul W p F cx1p cx1p)) (fp_mul W p F cx1p cx1p)) c_zero) in *.
        fold xp1 in Hsqp_r. rewrite Hc0_z in Hnump_r.
        assert (Hnump_res : res_eq p (sbp_code_to_z W cnump) (3 * xp1 * xp1)).
        { eapply res_eq_trans; [exact Hnump_r |].
          eapply res_eq_trans; [apply res_add_compat; [lia | eapply res_eq_trans; [exact H3sqp_r | apply res_add_compat; [lia | exact H2sqp_r | apply res_eq_refl]] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsqp_r | exact Hsqp_r] | exact Hsqp_r] | apply res_eq_refl] |].
          replace (xp1 * xp1 + xp1 * xp1 + xp1 * xp1 + 0) with (3 * xp1 * xp1) by ring; apply res_eq_refl. }
        pose proof (fp_div_spec W p F cnum cden Hnum_v Hden_v Hden_nz) as [Hm_v Hm_r].
        pose proof (fp_div_spec W p F cnump cden Hnump_v Hden_v Hden_nz) as [Hmp_v Hmp_r].
        set (cm := fp_div W p F cnum cden) in *.
        set (cmp := fp_div W p F cnump cden) in *.
        set (m := sbp_code_to_z W cm) in *.
        set (mp := sbp_code_to_z W cmp) in *.
        assert (Hmp_eq : res_eq p mp (beta * beta * m)).
        { apply (fp_div_res_scale F Hp ltac:(lia) cnum cden cnump cden (beta * beta) Hnum_v Hden_v Hnump_v Hden_v Hden_nz Hden_nz).
          eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hnump_res | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_mul_compat; [lia | apply res_mul_compat; [lia | apply res_eq_refl | exact Hrx1p] | exact Hrx1p] | apply res_eq_refl] |].
          replace (3 * (beta * x1) * (beta * x1) * sbp_code_to_z W cden)
            with (beta * beta * (3 * x1 * x1 * sbp_code_to_z W cden)) by ring.
          apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_sym; exact Hnum_res | apply res_eq_refl]]. }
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
        pose proof (fp_sub_spec W p F _ cy1 Hmdp_v (conj Hvy1 Hby1)) as [Hy3p_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy1 Hmdp_v (conj Hvy1 Hby1)) as Hy3p_r.
        set (cy3p := fp_sub W p F (fp_mul W p F cmp (fp_sub W p F cx1p cx3p)) cy1) in *.
        destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
        unfold sbp_glv_j0_phi. rewrite Hn3, Hi3. cbn [fst snd].
        destruct (fp_mul_spec W p F cbeta cx3 Hcb Hx3_v) as [Hbx3_v Hbx3_r].
        fold beta in Hbx3_r. fold m x1 in Hmm_r, Ht1_r, Hx3_r, Hdx_r, Hmd_r. fold y1 in Hy3_r.
        fold mp xp1 in Hmmp_r, Ht1p_r, Hx3p_r, Hdxp_r, Hmdp_r. fold y1 in Hy3p_r.
        assert (Hx3_res : res_eq p (sbp_code_to_z W cx3) (m * m - 2 * x1)).
        { eapply res_eq_trans; [exact Hx3_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl] |].
          replace (m * m - x1 - x1) with (m * m - 2 * x1) by ring; apply res_eq_refl. }
        assert (Hx3p_res : res_eq p (sbp_code_to_z W cx3p) (beta * sbp_code_to_z W cx3)).
        { eapply res_eq_trans; [exact Hx3p_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1p_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmmp_r | apply res_eq_refl] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hmp_eq | exact Hmp_eq] | exact Hrx1p] | exact Hrx1p] |].
          replace (beta * beta * m * (beta * beta * m) - beta * x1 - beta * x1)
            with ((beta * beta * beta) * (beta * m * m) - 2 * beta * x1) by ring.
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] | apply res_eq_refl] |].
          replace (1 * (beta * m * m) - 2 * beta * x1) with (beta * (m * m - 2 * x1)) by ring.
          apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hx3_res]. }
        f_equal.
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hbx3_v Hx3p_v).
           eapply res_eq_trans; [exact Hbx3_r | apply res_eq_sym; exact Hx3p_res].
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v Hy3p_v).
           eapply res_eq_trans; [exact Hy3_r |].
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hy3p_r |].
           apply res_sub_compat; [lia | | apply res_eq_refl].
           eapply res_eq_trans; [exact Hmdp_r |].
           eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hmp_eq | eapply res_eq_trans; [exact Hdxp_r | apply res_sub_compat; [lia | exact Hrx1p | exact Hx3p_res]]] |].
           replace (beta * beta * m * (beta * x1 - beta * sbp_code_to_z W cx3))
             with ((beta * beta * beta) * (m * (x1 - sbp_code_to_z W cx3))) by ring.
           eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] |].
           replace (1 * (m * (x1 - sbp_code_to_z W cx3))) with (m * (x1 - sbp_code_to_z W cx3)) by ring.
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]].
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
        pose proof (fp_sub_spec W p F cx2p cx1p Hvx2p Hvx1p) as [Hdx0p_v _].
        pose proof (fp_sub_res F ltac:(lia) cx2p cx1p Hvx2p Hvx1p) as Hdx0p_r.
        set (cdy := fp_sub W p F cy2 cy1) in *.
        set (cdx0 := fp_sub W p F cx2 cx1) in *.
        set (cdx0p := fp_sub W p F cx2p cx1p) in *.
        fold x1 y1 x2 y2 in Hdy_r, Hdx0_r. fold xp1 xp2 in Hdx0p_r.
        assert (Hdx0_nz : sbp_code_to_z W cdx0 mod p <> 0) by (unfold res_eq, res_red in Hdx0_r; congruence).
        assert (Hdx0p_res : res_eq p (sbp_code_to_z W cdx0p) (beta * (x2 - x1))).
        { eapply res_eq_trans; [exact Hdx0p_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Hrx2p | exact Hrx1p] |].
          replace (beta * x2 - beta * x1) with (beta * (x2 - x1)) by ring; apply res_eq_refl. }
        assert (Hdx0p_nz : sbp_code_to_z W cdx0p mod p <> 0).
        { intro H0.
          assert (Hb0 : (beta * (x2 - x1)) mod p = 0)
            by (rewrite <- res_eq_zero_iff_mod; eapply res_eq_trans; [apply res_eq_sym; exact Hdx0p_res | rewrite res_eq_zero_iff_mod; exact H0]).
          destruct (prime_mod_mul_zero p beta (x2 - x1) Hp Hb0); contradiction. }
        pose proof (fp_div_spec W p F cdy cdx0 Hdy_v Hdx0_v Hdx0_nz) as [Hm_v _].
        pose proof (fp_div_spec W p F cdy cdx0p Hdy_v Hdx0p_v Hdx0p_nz) as [Hmp_v _].
        set (cm := fp_div W p F cdy cdx0) in *.
        set (cmp := fp_div W p F cdy cdx0p) in *.
        set (m := sbp_code_to_z W cm) in *.
        set (mp := sbp_code_to_z W cmp) in *.
        assert (Hmp_eq : res_eq p mp (beta * beta * m)).
        { apply (fp_div_res_scale F Hp ltac:(lia) cdy cdx0 cdy cdx0p (beta * beta) Hdy_v Hdx0_v Hdy_v Hdx0p_v Hdx0_nz Hdx0p_nz).
          eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx0_r] |].
          eapply res_eq_trans with (b := (beta * beta * beta) * (sbp_code_to_z W cdy * (x2 - x1))).
          - apply res_eq_sym.
            eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] |].
            replace (1 * (sbp_code_to_z W cdy * (x2 - x1))) with (sbp_code_to_z W cdy * (x2 - x1)) by ring; apply res_eq_refl.
          - replace (beta * beta * beta * (sbp_code_to_z W cdy * (x2 - x1)))
              with (beta * beta * (sbp_code_to_z W cdy * (beta * (x2 - x1)))) by ring.
            apply res_mul_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hdx0p_res]]. }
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
        pose proof (fp_sub_spec W p F _ cy1 Hmdp_v (conj Hvy1 Hby1)) as [Hy3p_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy1 Hmdp_v (conj Hvy1 Hby1)) as Hy3p_r.
        set (cy3p := fp_sub W p F (fp_mul W p F cmp (fp_sub W p F cx1p cx3p)) cy1) in *.
        destruct (sbp_ec_disjoint W p cx3 cy3 HW Hx3_v Hy3_v) as [Hi3 [Hn3 _]].
        unfold sbp_glv_j0_phi. rewrite Hn3, Hi3. cbn [fst snd].
        destruct (fp_mul_spec W p F cbeta cx3 Hcb Hx3_v) as [Hbx3_v Hbx3_r].
        fold beta in Hbx3_r. fold m x1 x2 in Hmm_r, Ht1_r, Hx3_r, Hdx_r, Hmd_r. fold y1 in Hy3_r.
        fold mp xp1 xp2 in Hmmp_r, Ht1p_r, Hx3p_r, Hdxp_r, Hmdp_r. fold y1 in Hy3p_r.
        assert (Hx3_res : res_eq p (sbp_code_to_z W cx3) (m * m - x1 - x2)).
        { eapply res_eq_trans; [exact Hx3_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1_r | apply res_eq_refl] |].
          apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmm_r | apply res_eq_refl] | apply res_eq_refl]. }
        assert (Hx3p_res : res_eq p (sbp_code_to_z W cx3p) (beta * sbp_code_to_z W cx3)).
        { eapply res_eq_trans; [exact Hx3p_r |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | exact Ht1p_r | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | exact Hmmp_r | apply res_eq_refl] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hmp_eq | exact Hmp_eq] | exact Hrx1p] | exact Hrx2p] |].
          replace (beta * beta * m * (beta * beta * m) - beta * x1 - beta * x2)
            with ((beta * beta * beta) * (beta * m * m) - beta * x1 - beta * x2) by ring.
          eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_sub_compat; [lia | apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] | apply res_eq_refl] | apply res_eq_refl] |].
          replace (1 * (beta * m * m) - beta * x1 - beta * x2) with (beta * (m * m - x1 - x2)) by ring.
          apply res_mul_compat; [lia | apply res_eq_refl | apply res_eq_sym; exact Hx3_res]. }
        f_equal.
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hbx3_v Hx3p_v).
           eapply res_eq_trans; [exact Hbx3_r | apply res_eq_sym; exact Hx3p_res].
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v Hy3p_v).
           eapply res_eq_trans; [exact Hy3_r |].
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hy3p_r |].
           apply res_sub_compat; [lia | | apply res_eq_refl].
           eapply res_eq_trans; [exact Hmdp_r |].
           eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hmp_eq | eapply res_eq_trans; [exact Hdxp_r | apply res_sub_compat; [lia | exact Hrx1p | exact Hx3p_res]]] |].
           replace (beta * beta * m * (beta * x1 - beta * sbp_code_to_z W cx3))
             with ((beta * beta * beta) * (m * (x1 - sbp_code_to_z W cx3))) by ring.
           eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hcube | apply res_eq_refl] |].
           replace (1 * (m * (x1 - sbp_code_to_z W cx3))) with (m * (x1 - sbp_code_to_z W cx3)) by ring.
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hmd_r | apply res_mul_compat; [lia | apply res_eq_refl | exact Hdx_r]].
Qed.

(** Characteristic polynomial on the curve: [P + phi(P) + phi^2(P) = O]. *)
Theorem sbp_glv_j0_phi_char_poly : forall (W : nat) p (F : SbpTwoReadingFp W p) cbeta cB P,
  (3 <= W)%nat -> Z.prime p -> 3 < p -> p <= 2 ^ Z.of_nat W - 3 ->
  sbp_fp_code_valid W p cbeta ->
  let beta := sbp_code_to_z W cbeta in
  res_eq p (beta * beta + beta + 1) 0 ->
  beta mod p <> 1 -> sbp_code_to_z W cB mod p <> 0 ->
  sbp_ec_on_curve W p c_zero cB P ->
  sbp_ec_add W p F c_zero
    (sbp_ec_add W p F c_zero P (sbp_glv_j0_phi W p F cbeta P))
    (sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta P)) =
  sbp_ec_inf W.
Proof.
  intros W p F cbeta cB P HW Hp Hp3 Hfit Hcb beta Hb Hb1 HB Hon.
  set (h := 2 ^ (Z.of_nat W - 1)) in *.
  assert (Hc0_z : sbp_code_to_z W c_zero = 0)
    by (pose proof (sbp_sent_range W HW) as [Hz _];
        unfold sbp_code_to_z; rewrite (sbp_xor_clz_match_bool W c_zero c_zero Hz Hz), Z.eqb_refl; reflexivity).
  assert (Hc0_v : sbp_fp_code_valid W p c_zero)
    by (split; [left; reflexivity | rewrite Hc0_z; lia]).
  pose proof (sbp_glv_j0_beta_cube p beta Hp ltac:(lia) Hb) as [Hcube Hbnz].
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB P HW Hp Hp3 Hfit Hcb Hb Hon) as HP1.
  pose proof (sbp_glv_j0_phi_on_curve W p F cbeta cB _ HW Hp Hp3 Hfit Hcb Hb HP1) as HP2.
  assert (Hsum_inf : sbp_ec_add W p F c_zero P (sbp_glv_j0_phi W p F cbeta P) =
                     sbp_ec_neg W (sbp_glv_j0_phi W p F cbeta (sbp_glv_j0_phi W p F cbeta P))).
  { destruct Hon as [-> | [[Hvx Hbx] [[Hvy Hby] Heq]]].
    - destruct (sbp_ec_inf_flags W HW) as [Hinf_nan Hinf_inf].
      unfold sbp_glv_j0_phi, sbp_ec_neg. repeat (rewrite Hinf_nan || rewrite Hinf_inf).
      apply sbp_ec_add_inf_l with (cB := cB); [exact HW | left; reflexivity].
    - destruct P as [cx cy]; cbn [fst snd] in *.
      set (x := sbp_code_to_z W cx) in *.
      set (y := sbp_code_to_z W cy) in *.
      rewrite Hc0_z in Heq.
      destruct (sbp_ec_disjoint W p cx cy HW (conj Hvx Hbx) (conj Hvy Hby)) as [Hi [Hn _]].
      destruct (fp_mul_spec W p F cbeta cx Hcb (conj Hvx Hbx)) as [Hv1 Hr1].
      set (cx1 := fp_mul W p F cbeta cx) in *.
      set (x1 := sbp_code_to_z W cx1) in *.
      fold beta x in Hr1.
      destruct (sbp_ec_disjoint W p cx1 cy HW Hv1 (conj Hvy Hby)) as [Hi1 [Hn1 _]].
      destruct (fp_mul_spec W p F cbeta cx1 Hcb Hv1) as [Hv2 Hr2].
      set (cx2 := fp_mul W p F cbeta cx1) in *.
      fold beta x1 in Hr2.
      destruct (sbp_ec_disjoint W p cx2 cy HW Hv2 (conj Hvy Hby)) as [Hi2 [Hn2 _]].
      pose proof (sbp_z_code_range W cx HW Hvx) as Hcx_rng.
      pose proof (sbp_z_code_range W cx1 HW (proj1 Hv1)) as Hcx1_rng.
      pose proof (sbp_z_code_range W cy HW Hvy) as Hcy_rng.
      pose proof (sbp_z_code_range W (sbp_neg h cy) HW
                    (proj1 (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby)))) as Hny_rng.
      assert (Hcy_neg : sbp_code_to_z W (sbp_neg h cy) = - y).
      { assert (Hcy : cy = sbp_fp_of_Z W p y)
          by (unfold sbp_fp_of_Z; rewrite srem_z_small by lia; symmetry; exact (proj1 (sbp_z_code_roundtrip W cy HW Hvy))).
        rewrite Hcy. unfold h. rewrite (sbp_fp_of_Z_neg W p y HW Hp ltac:(lia) Hfit).
        unfold sbp_fp_of_Z. rewrite srem_z_small by lia.
        exact (proj2 (sbp_z_roundtrip W (- y) HW ltac:(pose proof (sbp_full_pow2 W HW) as Hf; unfold full in Hf; lia))). }
      unfold sbp_glv_j0_phi. rewrite Hn, Hi. cbn [fst snd]. fold cx1. rewrite Hn1, Hi1. cbn [fst snd]. fold cx2.
      unfold sbp_ec_neg. fold h. rewrite Hn2, Hi2. cbn [fst snd].
      unfold sbp_ec_add. fold h. rewrite Hn, Hn1, Hi, Hi1. cbn [fst snd orb].
      rewrite (sbp_xor_clz_match_bool W cx cx1 Hcx_rng Hcx1_rng).
      rewrite (sbp_xor_clz_match_bool W cy (sbp_neg h cy) Hcy_rng Hny_rng).
      destruct (Z.eq_dec x 0) as [Hx0 | Hxnz].
      * assert (Hcx0 : cx = cx1).
        { apply (sbp_fp_code_inj W p cx cx1 HW Hp ltac:(lia) (conj Hvx Hbx) Hv1).
          fold x x1. eapply res_eq_trans; [| apply res_eq_sym; exact Hr1].
          rewrite Hx0. replace (beta * 0) with 0 by ring; apply res_eq_refl. }
        rewrite (proj2 (Z.eqb_eq _ _) Hcx0).
        assert (Hcy_ne : cy <> sbp_neg h cy).
        { intro E.
          pose proof (proj1 (sbp_fp_neg_match_iff W p cy cy HW Hp ltac:(lia) Hfit (conj Hvy Hby) (conj Hvy Hby)) E) as H0.
          apply HB. rewrite <- res_eq_zero_iff_mod. fold y in H0.
          replace (y + y) with (2 * y) in H0 by ring.
          destruct (prime_mod_mul_zero p 2 y Hp H0) as [H2 | Hy0].
          - apply Z.mod_divide in H2; [| lia]. destruct H2 as [q Hq].
            clear - Hp3 Hq. assert (q <= - 1 \/ q = 0 \/ 1 <= q) by lia. intuition nia.
          - rewrite Hx0 in Heq. replace (0 * 0 * 0 + 0 * 0 + sbp_code_to_z W cB) with (sbp_code_to_z W cB) in Heq by ring.
            eapply res_eq_trans; [apply res_eq_sym; exact Heq |].
            eapply res_eq_trans; [apply res_mul_compat; [lia | rewrite res_eq_zero_iff_mod; exact Hy0 | rewrite res_eq_zero_iff_mod; exact Hy0] |].
            replace (0 * 0) with 0 by ring; apply res_eq_refl. }
        rewrite (proj2 (Z.eqb_neq _ _) Hcy_ne).
        pose proof (fp_mul_spec W p F cx cx (conj Hvx Hbx) (conj Hvx Hbx)) as [Hsq_v Hsq_r].
        pose proof (fp_add_spec W p F _ _ Hsq_v Hsq_v) as [H2sq_v _].
        pose proof (fp_add_res F ltac:(lia) _ _ Hsq_v Hsq_v) as H2sq_r.
        pose proof (fp_add_spec W p F _ _ H2sq_v Hsq_v) as [H3sq_v _].
        pose proof (fp_add_res F ltac:(lia) _ _ H2sq_v Hsq_v) as H3sq_r.
        pose proof (fp_add_spec W p F _ c_zero H3sq_v Hc0_v) as [Hnum_v _].
        pose proof (fp_add_res F ltac:(lia) _ c_zero H3sq_v Hc0_v) as Hnum_r.
        pose proof (fp_add_spec W p F cy cy (conj Hvy Hby) (conj Hvy Hby)) as [Hden_v _].
        pose proof (fp_add_res F ltac:(lia) cy cy (conj Hvy Hby) (conj Hvy Hby)) as Hden_r.
        fold x in Hsq_r. fold y in Hden_r. rewrite Hc0_z in Hnum_r.
        assert (H2y_nz : (2 * y) mod p <> 0)
          by (intro H0; apply Hcy_ne; apply (proj2 (sbp_fp_neg_match_iff W p cy cy HW Hp ltac:(lia) Hfit (conj Hvy Hby) (conj Hvy Hby)));
              fold y; replace (y + y) with (2 * y) by ring; exact H0).
        assert (Hden_nz : sbp_code_to_z W (fp_add W p F cy cy) mod p <> 0)
          by (unfold res_eq, res_red in Hden_r; replace (y + y) with (2 * y) in Hden_r by ring; congruence).
        assert (Hnum0 : res_eq p (sbp_code_to_z W (fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx cx) (fp_mul W p F cx cx)) (fp_mul W p F cx cx)) c_zero)) 0).
        { eapply res_eq_trans; [exact Hnum_r |].
          eapply res_eq_trans; [apply res_add_compat; [lia | eapply res_eq_trans; [exact H3sq_r | apply res_add_compat; [lia | exact H2sq_r | apply res_eq_refl]] | apply res_eq_refl] |].
          eapply res_eq_trans; [apply res_add_compat; [lia | apply res_add_compat; [lia | apply res_add_compat; [lia | exact Hsq_r | exact Hsq_r] | exact Hsq_r] | apply res_eq_refl] |].
          rewrite Hx0; apply res_eq_refl. }
        set (cnum := fp_add W p F (fp_add W p F (fp_add W p F (fp_mul W p F cx cx) (fp_mul W p F cx cx)) (fp_mul W p F cx cx)) c_zero) in *.
        set (cden := fp_add W p F cy cy) in *.
        pose proof (fp_div_spec W p F cnum cden Hnum_v Hden_v Hden_nz) as [Hm_v Hm_r].
        set (cm := fp_div W p F cnum cden) in *.
        assert (Hm0 : res_eq p (sbp_code_to_z W cm) 0).
        { apply (prime_mod_cancel_l p (sbp_code_to_z W cden) _ _ Hp Hden_nz).
          replace (sbp_code_to_z W cden * sbp_code_to_z W cm)
            with (sbp_code_to_z W cm * sbp_code_to_z W cden) by ring.
          replace (sbp_code_to_z W cden * 0) with 0 by ring.
          eapply res_eq_trans; [exact Hm_r | exact Hnum0]. }
        pose proof (fp_mul_spec W p F _ _ Hm_v Hm_v) as [Hmm_v Hmm_r].
        pose proof (fp_sub_spec W p F _ cx Hmm_v (conj Hvx Hbx)) as [Ht_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx Hmm_v (conj Hvx Hbx)) as Ht_r.
        pose proof (fp_sub_spec W p F _ cx Ht_v (conj Hvx Hbx)) as [Hx3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx Ht_v (conj Hvx Hbx)) as Hx3_r.
        pose proof (fp_sub_spec W p F cx _ (conj Hvx Hbx) Hx3_v) as [Hdx_v _].
        pose proof (fp_mul_spec W p F _ _ Hm_v Hdx_v) as [Hmd_v Hmd_r].
        pose proof (fp_sub_spec W p F _ cy Hmd_v (conj Hvy Hby)) as [Hy3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy Hmd_v (conj Hvy Hby)) as Hy3_r.
        fold x in Ht_r, Hx3_r. fold y in Hy3_r.
        f_equal.
        -- apply (sbp_fp_code_inj W p _ cx2 HW Hp ltac:(lia) Hx3_v Hv2).
           eapply res_eq_trans; [exact Hx3_r |].
           eapply res_eq_trans; [apply res_sub_compat; [lia | eapply res_eq_trans; [exact Ht_r | apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hmm_r | apply res_mul_compat; [lia | exact Hm0 | exact Hm0]] | apply res_eq_refl]] | apply res_eq_refl] |].
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hr2 | eapply res_eq_trans; [apply res_mul_compat; [lia | apply res_eq_refl | exact Hr1] |]].
           rewrite Hx0; replace (0 * 0 - 0 - 0) with (beta * (beta * 0)) by ring; apply res_eq_refl.
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))).
           fold h. rewrite Hcy_neg.
           eapply res_eq_trans; [exact Hy3_r | replace (- y) with (0 - y) by ring].
           apply res_sub_compat; [lia | | apply res_eq_refl].
           eapply res_eq_trans; [exact Hmd_r | eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hm0 | apply res_eq_refl] |]].
           rewrite Z.mul_0_l; apply res_eq_refl.
      * assert (Hx_nz_mod : x mod p <> 0)
          by (intro H0; apply Hxnz; apply (srem_z_unique_odd p x 0 Hp ltac:(lia)); [rewrite res_eq_zero_iff_mod; exact H0 | exact Hbx | lia]).
        assert (Hcxne : cx <> cx1).
        { intro E. apply Hb1.
          assert (Hbx_eq : res_eq p x (beta * x)) by (unfold x1 in Hr1; rewrite <- E in Hr1; exact Hr1).
          assert (Hb_eq : res_eq p 1 beta)
            by (apply (prime_mod_cancel_l p x 1 beta Hp Hx_nz_mod); replace (x * 1) with x by ring; replace (x * beta) with (beta * x) by ring; exact Hbx_eq).
          unfold res_eq, res_red in Hb_eq. rewrite Z.mod_small in Hb_eq by lia. congruence. }
        rewrite (proj2 (Z.eqb_neq _ _) Hcxne).
        pose proof (fp_sub_spec W p F cy cy (conj Hvy Hby) (conj Hvy Hby)) as [Hdy_v _].
        pose proof (fp_sub_res F ltac:(lia) cy cy (conj Hvy Hby) (conj Hvy Hby)) as Hdy_r.
        pose proof (fp_sub_spec W p F cx1 cx Hv1 (conj Hvx Hbx)) as [Hdx0_v _].
        pose proof (fp_sub_res F ltac:(lia) cx1 cx Hv1 (conj Hvx Hbx)) as Hdx0_r.
        fold x x1 in Hdx0_r.
        assert (Hdx0_nz : sbp_code_to_z W (fp_sub W p F cx1 cx) mod p <> 0).
        { intro H0. apply Hcxne.
          apply (sbp_fp_code_inj W p cx cx1 HW Hp ltac:(lia) (conj Hvx Hbx) Hv1).
          apply res_eq_sym, res_eq_iff_divide; [lia | apply Z.mod_divide; [lia |]].
          rewrite <- res_eq_zero_iff_mod.
          eapply res_eq_trans; [apply res_eq_sym; exact Hdx0_r | rewrite res_eq_zero_iff_mod; exact H0]. }
        set (cdy := fp_sub W p F cy cy) in *.
        set (cdx0 := fp_sub W p F cx1 cx) in *.
        pose proof (fp_div_spec W p F cdy cdx0 Hdy_v Hdx0_v Hdx0_nz) as [Hm_v Hm_r].
        set (cm := fp_div W p F cdy cdx0) in *.
        assert (Hm0 : res_eq p (sbp_code_to_z W cm) 0).
        { apply (prime_mod_cancel_l p (sbp_code_to_z W cdx0) _ _ Hp Hdx0_nz).
          replace (sbp_code_to_z W cdx0 * sbp_code_to_z W cm)
            with (sbp_code_to_z W cm * sbp_code_to_z W cdx0) by ring.
          replace (sbp_code_to_z W cdx0 * 0) with 0 by ring.
          eapply res_eq_trans; [exact Hm_r | eapply res_eq_trans; [exact Hdy_r | replace (sbp_code_to_z W cy - sbp_code_to_z W cy) with 0 by ring; apply res_eq_refl]]. }
        pose proof (fp_mul_spec W p F _ _ Hm_v Hm_v) as [Hmm_v Hmm_r].
        pose proof (fp_sub_spec W p F _ cx Hmm_v (conj Hvx Hbx)) as [Ht_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx Hmm_v (conj Hvx Hbx)) as Ht_r.
        pose proof (fp_sub_spec W p F _ cx1 Ht_v Hv1) as [Hx3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cx1 Ht_v Hv1) as Hx3_r.
        pose proof (fp_sub_spec W p F cx _ (conj Hvx Hbx) Hx3_v) as [Hdx_v _].
        pose proof (fp_mul_spec W p F _ _ Hm_v Hdx_v) as [Hmd_v Hmd_r].
        pose proof (fp_sub_spec W p F _ cy Hmd_v (conj Hvy Hby)) as [Hy3_v _].
        pose proof (fp_sub_res F ltac:(lia) _ cy Hmd_v (conj Hvy Hby)) as Hy3_r.
        fold x x1 in Ht_r, Hx3_r. fold y in Hy3_r.
        f_equal.
        -- apply (sbp_fp_code_inj W p _ cx2 HW Hp ltac:(lia) Hx3_v Hv2).
           eapply res_eq_trans; [exact Hx3_r |].
           eapply res_eq_trans; [apply res_sub_compat; [lia | eapply res_eq_trans; [exact Ht_r | apply res_sub_compat; [lia | eapply res_eq_trans; [exact Hmm_r | apply res_mul_compat; [lia | exact Hm0 | exact Hm0]] | apply res_eq_refl]] | exact Hr1] |].
           replace (0 * 0 - x - beta * x) with (beta * (beta * x) - x * (beta * beta + beta + 1)) by ring.
           eapply res_eq_trans; [apply res_sub_compat; [lia | apply res_eq_refl | apply res_mul_compat; [lia | apply res_eq_refl | exact Hb]] |].
           replace (beta * (beta * x) - x * 0) with (beta * (beta * x)) by ring.
           apply res_eq_sym.
           eapply res_eq_trans; [exact Hr2 | apply res_mul_compat; [lia | apply res_eq_refl | exact Hr1]].
        -- apply (sbp_fp_code_inj W p _ _ HW Hp ltac:(lia) Hy3_v (sbp_fp_code_valid_neg W p cy HW (conj Hvy Hby))).
           fold h. rewrite Hcy_neg.
           eapply res_eq_trans; [exact Hy3_r | replace (- y) with (0 - y) by ring].
           apply res_sub_compat; [lia | | apply res_eq_refl].
           eapply res_eq_trans; [exact Hmd_r | eapply res_eq_trans; [apply res_mul_compat; [lia | exact Hm0 | apply res_eq_refl] |]].
           rewrite Z.mul_0_l; apply res_eq_refl. }
  rewrite Hsum_inf.
  rewrite (sbp_ec_add_comm W p F c_zero cB _ _ HW Hp Hp3 Hfit (sbp_ec_neg_on_curve W p c_zero cB _ HW Hp Hp3 Hfit HP2) HP2).
  apply sbp_ec_add_neg_r with (cB := cB); assumption.
Qed.

(** Direct Eisenstein integer ring [N21a_EisensteinNormParityLine.eis_int]
    evaluation homomorphism onto [Z / nZ] at root [lam] of [lam^2 + lam + 1 = 0]. *)
Definition eis_eval (lam : Z) (z : eis_int) : Z :=
  eis_a z + eis_b z * lam.

Theorem eis_eval_ring_hom : forall n lam z1 z2,
  0 < n ->
  res_eq n (lam * lam + lam + 1) 0 ->
  res_eq n (eis_eval lam (eis_add z1 z2)) (eis_eval lam z1 + eis_eval lam z2) /\
  res_eq n (eis_eval lam (eis_mul z1 z2)) (eis_eval lam z1 * eis_eval lam z2) /\
  res_eq n (eis_eval lam (eis_add (eis_add (eis_mul eis_omega eis_omega) eis_omega) eis_one)) 0 /\
  res_eq n (eis_eval lam z1 * eis_eval lam (eis_conj z1)) (eis_norm z1) /\
  ((n | eis_eval lam z1) -> (n | eis_norm z1)).
Proof.
  intros n lam [a1 b1] [a2 b2] Hn Hl.
  repeat split.
  - unfold eis_eval, eis_add; cbn [eis_a eis_b].
    replace (a1 + a2 + (b1 + b2) * lam) with (a1 + b1 * lam + (a2 + b2 * lam)) by ring; apply res_eq_refl.
  - unfold eis_eval, eis_mul; cbn [eis_a eis_b].
    replace (a1 * a2 - b1 * b2 + (a1 * b2 + b1 * a2 - b1 * b2) * lam)
      with ((a1 + b1 * lam) * (a2 + b2 * lam) - b1 * b2 * (lam * lam + lam + 1)) by ring.
    eapply res_eq_trans; [apply res_sub_compat; [exact Hn | apply res_eq_refl | apply res_mul_compat; [exact Hn | apply res_eq_refl | exact Hl]] |].
    replace ((a1 + b1 * lam) * (a2 + b2 * lam) - b1 * b2 * 0) with ((a1 + b1 * lam) * (a2 + b2 * lam)) by ring; apply res_eq_refl.
  - unfold eis_eval, eis_conj, eis_norm; cbn [eis_a eis_b].
    replace ((a1 + b1 * lam) * (a1 - b1 + - b1 * lam))
      with ((a1 * a1 - a1 * b1 + b1 * b1) - b1 * b1 * (lam * lam + lam + 1)) by ring.
    eapply res_eq_trans; [apply res_sub_compat; [exact Hn | apply res_eq_refl | apply res_mul_compat; [exact Hn | apply res_eq_refl | exact Hl]] |].
    replace (a1 * a1 - a1 * b1 + b1 * b1 - b1 * b1 * 0) with (a1 * a1 - a1 * b1 + b1 * b1) by ring; apply res_eq_refl.
  - intro Hdiv.
    assert (Hnorm_eq : res_eq n (eis_eval lam (mk_eis a1 b1) * eis_eval lam (eis_conj (mk_eis a1 b1))) (eis_norm (mk_eis a1 b1))).
    { unfold eis_eval, eis_conj, eis_norm; cbn [eis_a eis_b].
      replace ((a1 + b1 * lam) * (a1 - b1 + - b1 * lam))
        with ((a1 * a1 - a1 * b1 + b1 * b1) - b1 * b1 * (lam * lam + lam + 1)) by ring.
      eapply res_eq_trans; [apply res_sub_compat; [exact Hn | apply res_eq_refl | apply res_mul_compat; [exact Hn | apply res_eq_refl | exact Hl]] |].
      replace (a1 * a1 - a1 * b1 + b1 * b1 - b1 * b1 * 0) with (a1 * a1 - a1 * b1 + b1 * b1) by ring; apply res_eq_refl. }
    apply res_eq_iff_divide in Hnorm_eq; [| exact Hn].
    replace (eis_norm (mk_eis a1 b1)) with
      (eis_eval lam (mk_eis a1 b1) * eis_eval lam (eis_conj (mk_eis a1 b1)) -
       (eis_eval lam (mk_eis a1 b1) * eis_eval lam (eis_conj (mk_eis a1 b1)) - eis_norm (mk_eis a1 b1))) by ring.
    apply Z.divide_sub_r; [apply Z.divide_mul_l; exact Hdiv | exact Hnorm_eq].
Qed.
