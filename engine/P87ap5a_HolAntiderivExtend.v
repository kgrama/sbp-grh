(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap5a_HolAntiderivExtend.v — Half-plane extension of [P' + W = 0].

    For holomorphic pairs [(P, P')] and [(W, W')] on [Re > sig0], the relation
    [P' + W = 0] on [Re > sg1] extends to [Re > sig0].  The proof uses dyadic
    Riemann sums of [W] along the real direction (the mild form
    [P(z + d) - P(z) + I_d(z) = 0]), so no derivative of [P'] is required.

    Zero [Axiom], zero [Parameter], zero [Admitted]. *)

From Stdlib Require Import Arith PeanoNat List Lia Reals Lra Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine N09b_RiemannCalculusLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P87ap2a_HolomorphicBoxCore P87ap2_HolomorphicBoxIdentity
                        P87ap3a_DirichletLogDerivHol
                        P87ap4_PrimeRemainderAbelCont
                        P85f1_ComplexSeriesCore P87ao2a_TwistedThetaCore.

Open Scope R_scope.

Ltac c_eq_p5 :=
  apply injective_projections;
  unfold c_add, c_sub, c_mul, c_scale, c_zero, c_one; cbn [fst snd]; field.

(** ========================================================================= *)
(** 1. LIMIT CHOICE, REAL SHIFTS, DYADIC SUMS                                 *)
(** ========================================================================= *)

Lemma c_lim_choice_halfplane : forall (sig0 : R) (u : C -> nat -> C),
  (forall z, sig0 < fst z -> exists L, c_lim (u z) L) ->
  exists F : C -> C, forall z, sig0 < fst z -> c_lim (u z) (F z).
Proof.
  intros sig0 u Hex.
  assert (HC : forall z, sig0 < fst z ->
    Cauchy_crit (fun n => fst (u z n)) /\ Cauchy_crit (fun n => snd (u z n))).
  { intros z Hz. destruct (Hex z Hz) as [L [H1 H2]].
    split; eapply un_cv_implies_cauchy; eassumption. }
  exists (fun z => match Rlt_le_dec sig0 (fst z) with
                   | left H => (proj1_sig (R_complete _ (proj1 (HC z H))),
                                proj1_sig (R_complete _ (proj2 (HC z H))))
                   | right _ => c_zero
                   end).
  intros z Hz. destruct (Rlt_le_dec sig0 (fst z)) as [Hp |]; [| exfalso; lra].
  destruct (R_complete _ (proj1 (HC z Hp))) as [a Ha],
           (R_complete _ (proj2 (HC z Hp))) as [b Hb]; cbn [proj1_sig].
  split; cbn [fst snd]; assumption.
Qed.

Lemma c_abs_real_p5 : forall r, c_abs (r, 0) = Rabs r.
Proof.
  intro r. replace (r, 0) with (c_scale r c_one)
    by (unfold c_scale, c_one; cbn [fst snd]; f_equal; ring).
  rewrite c_abs_scale, c_abs_one; ring.
Qed.

Lemma half_pow_cv_0 : Un_cv (fun k : nat => (/ 2) ^ k) 0.
Proof.
  intros eps He.
  destruct (pow_lt_1_zero (/ 2) ltac:(rewrite Rabs_pos_eq; lra) eps He) as [N HN].
  exists N; intros n Hn; unfold R_dist; rewrite Rminus_0_r; apply HN; exact Hn.
Qed.

Lemma c_lim_of_abs_bound : forall (u : nat -> C) (L : C) (v : nat -> R) (M : R),
  (forall n, c_abs (c_sub (u n) L) <= M * v n) -> Un_cv v 0 -> c_lim u L.
Proof.
  intros u L v M Hb Hv.
  pose proof (c_lim_zero_of_abs_bound (fun n => c_sub (u n) L) v M Hb Hv) as H0.
  pose proof (c_lim_add _ _ _ _ H0 (c_lim_const L)) as H1.
  assert (E : c_add c_zero L = L) by c_eq_p5.
  rewrite E in H1.
  eapply c_lim_ext; [| exact H1]. intro n; cbn beta; c_eq_p5.
Qed.

Definition sh (x : R) (z : C) : C := (fst z + x, snd z).

Lemma sh_0 : forall z, sh 0 z = z.
Proof. intros [a b]; unfold sh; cbn [fst snd]; f_equal; ring. Qed.

Lemma sh_add : forall x z h, sh x (c_add z h) = c_add (sh x z) h.
Proof. intros; unfold sh, c_add; cbn [fst snd]; f_equal; ring. Qed.

Lemma sh_real : forall x y z, sh y z = c_add (sh x z) (y - x, 0).
Proof. intros; unfold sh, c_add; cbn [fst snd]; f_equal; ring. Qed.

Fixpoint rsum (g : C -> C) (k : nat) (x len : R) (z : C) : C :=
  match k with
  | O => c_scale len (g (sh x z))
  | S k' => c_add (rsum g k' x (len / 2) z) (rsum g k' (x + len / 2) (len / 2) z)
  end.

Lemma rsum_S : forall g k x len z,
  rsum g (S k) x len z =
  c_add (rsum g k x (len / 2) z) (rsum g k (x + len / 2) (len / 2) z).
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** 2. BOX BOUNDS FOR SHIFTS, DYADIC SUMS AND POINTWISE LIMITS                *)
(** ========================================================================= *)

Lemma hol_box_wbox : forall F F' a b c d,
  is_hol_box F F' a b c d -> exists K, 0 <= K /\ wbox a b c d K F F'.
Proof.
  intros F F' a b c d [K [HK [H1 H2]]]. exists K; split; [exact HK |].
  intros z h Hz Hzh. destruct (H1 z Hz) as [A B], (H2 z h Hz Hzh) as [C0 D].
  split; [exact A | split; [exact B | split; [exact C0 | exact D]]].
Qed.

Lemma wbox_sh : forall a b c d Q F F' x,
  0 <= x <= 1 -> wbox a (b + 1) c d Q F F' ->
  wbox a b c d Q (fun z => F (sh x z)) (fun z => F' (sh x z)).
Proof.
  intros a b c d Q F F' x Hx Hw z h Hz Hzh.
  assert (H1 : in_box a (b + 1) c d (sh x z)).
  { destruct Hz as [[? ?] [? ?]]; unfold in_box, sh; cbn [fst snd]; repeat split; lra. }
  assert (H2 : in_box a (b + 1) c d (c_add (sh x z) h)).
  { rewrite <- sh_add. destruct Hzh as [[? ?] [? ?]]; unfold in_box, sh; cbn [fst snd];
      repeat split; lra. }
  cbn beta. rewrite sh_add. exact (Hw (sh x z) h H1 H2).
Qed.

Lemma wbox_rsum : forall a b c d Q F F',
  wbox a (b + 1) c d Q F F' ->
  forall k x len, 0 <= x -> 0 <= len -> x + len <= 1 ->
    wbox a b c d (len * Q) (rsum F k x len) (rsum F' k x len).
Proof.
  intros a b c d Q F F' Hw.
  induction k as [| k IH]; intros x len Hx Hl Hxl.
  - pose proof (wbox_scale a b c d Q len _ _ (wbox_sh a b c d Q F F' x ltac:(lra) Hw)) as H.
    rewrite Rabs_pos_eq in H by exact Hl. exact H.
  - eapply wbox_weaken;
      [| exact (wbox_add a b c d _ _ _ _ _ _
                  (IH x (len / 2) ltac:(lra) ltac:(lra) ltac:(lra))
                  (IH (x + len / 2) (len / 2) ltac:(lra) ltac:(lra) ltac:(lra)))].
    right; field.
Qed.

Lemma wbox_lim : forall a b c d Q (Fk Fk' : nat -> C -> C) F F',
  (forall k, wbox a b c d Q (Fk k) (Fk' k)) ->
  (forall z, in_box a b c d z ->
     c_lim (fun k => Fk k z) (F z) /\ c_lim (fun k => Fk' k z) (F' z)) ->
  wbox a b c d Q F F'.
Proof.
  intros a b c d Q Fk Fk' F F' Hw Hl z h Hz Hzh.
  destruct (Hl z Hz) as [L1 L1'], (Hl _ Hzh) as [L2 L2'].
  split; [| split; [| split]].
  - apply (c_lim_le_const (fun k => Fk k z) _ _ L1).
    intro N; exact (proj1 (Hw N z h Hz Hzh)).
  - apply (c_lim_le_const (fun k => Fk' k z) _ _ L1').
    intro N; exact (proj1 (proj2 (Hw N z h Hz Hzh))).
  - apply (c_lim_le_const
             (fun k => c_sub (c_sub (Fk k (c_add z h)) (Fk k z)) (c_mul (Fk' k z) h))).
    + apply c_lim_sub; [apply c_lim_sub; assumption |].
      apply (c_lim_ext (fun k => c_mul h (Fk' k z))); [intro; c_eq_p5 |].
      replace (c_mul (F' z) h) with (c_mul h (F' z)) by c_eq_p5.
      apply c_lim_mul_l; exact L1'.
    + intro N; exact (proj1 (proj2 (proj2 (Hw N z h Hz Hzh)))).
  - apply (c_lim_le_const (fun k => c_sub (Fk' k (c_add z h)) (Fk' k z)));
      [apply c_lim_sub; assumption
      | intro N; exact (proj2 (proj2 (proj2 (Hw N z h Hz Hzh))))].
Qed.

Lemma hol_halfplane_sh : forall sig0 F F' x,
  0 <= x -> is_hol_halfplane sig0 F F' ->
  is_hol_halfplane sig0 (fun z => F (sh x z)) (fun z => F' (sh x z)).
Proof.
  intros sig0 F F' x Hx H a b c d Ha Hab Hcd.
  destruct (H a (b + x) c d Ha ltac:(lra) Hcd) as [K [HK [H1 H2]]].
  assert (Hin : forall z, in_box a b c d z -> in_box a (b + x) c d (sh x z)).
  { intros z [[? ?] [? ?]]; unfold in_box, sh; cbn [fst snd]; repeat split; lra. }
  exists K; split; [exact HK | split].
  - intros z Hz; exact (H1 _ (Hin z Hz)).
  - intros z h Hz Hzh; cbn beta. rewrite sh_add.
    apply H2; [exact (Hin z Hz) | rewrite <- sh_add; exact (Hin _ Hzh)].
Qed.

(** ========================================================================= *)
(** 3. SEGMENT LIPSCHITZ DATA AND CONVERGENCE OF DYADIC SUMS                  *)
(** ========================================================================= *)

Definition seg_lip (g : C -> C) (z : C) (Lp : R) : Prop :=
  forall x y, 0 <= x -> x <= y -> y <= 1 ->
    c_abs (c_sub (g (sh y z)) (g (sh x z))) <= Lp * (y - x).

Lemma seg_in_box : forall z x, 0 <= x <= 1 ->
  in_box (fst z) (fst z + 1) (snd z) (snd z) (sh x z).
Proof. intros z x Hx; unfold in_box, sh; cbn [fst snd]; repeat split; lra. Qed.

Lemma hol_halfplane_seg : forall sig0 F F',
  is_hol_halfplane sig0 F F' -> forall z, sig0 < fst z ->
  exists K, 0 <= K /\ wbox (fst z) (fst z + 1) (snd z) (snd z) K F F'.
Proof.
  intros sig0 F F' H z Hz.
  exact (hol_box_wbox _ _ _ _ _ _ (H (fst z) (fst z + 1) (snd z) (snd z) Hz ltac:(lra) ltac:(lra))).
Qed.

Lemma wbox_seg_lip : forall F F' z K,
  0 <= K -> wbox (fst z) (fst z + 1) (snd z) (snd z) K F F' ->
  seg_lip F z (2 * K) /\ seg_lip F' z (2 * K).
Proof.
  intros F F' z K HK Hw.
  assert (Hpt : forall x y, 0 <= x -> x <= y -> y <= 1 ->
    c_abs (c_sub (F (sh y z)) (F (sh x z))) <= 2 * K * (y - x) /\
    c_abs (c_sub (F' (sh y z)) (F' (sh x z))) <= 2 * K * (y - x)).
  { intros x y Hx Hxy Hy.
    pose proof (seg_in_box z x ltac:(lra)) as Hin1.
    pose proof (seg_in_box z y ltac:(lra)) as Hin2.
    rewrite (sh_real x y z) in Hin2 |- *.
    destruct (Hw (sh x z) (y - x, 0) Hin1 Hin2) as [_ [B1 [B2 B3]]].
    rewrite c_abs_real_p5, Rabs_pos_eq in B2, B3 by lra.
    assert (Hk0 : 0 <= K * (y - x)) by (apply Rmult_le_pos; lra).
    split; [| lra].
    replace (c_sub (F (c_add (sh x z) (y - x, 0))) (F (sh x z)))
      with (c_add (c_sub (c_sub (F (c_add (sh x z) (y - x, 0))) (F (sh x z)))
                         (c_mul (F' (sh x z)) (y - x, 0)))
                  (c_mul (F' (sh x z)) (y - x, 0))) by c_eq_p5.
    eapply Rle_trans; [apply c_abs_triang |].
    rewrite c_abs_mul, c_abs_real_p5, Rabs_pos_eq by lra.
    pose proof (c_abs_nonneg' (F' (sh x z))) as Hnn.
    assert (Hm : c_abs (F' (sh x z)) * (y - x) <= K * (y - x))
      by (apply Rmult_le_compat_r; lra).
    assert (Hsq : K * ((y - x) * (y - x)) <= K * (y - x)).
    { apply Rmult_le_compat_l; [exact HK |].
      rewrite <- (Rmult_1_r (y - x)) at 3. apply Rmult_le_compat_l; lra. }
    lra. }
  split; intros x y Hx Hxy Hy; apply Hpt; assumption.
Qed.

Lemma rsum_step_bound : forall g z Lp,
  seg_lip g z Lp ->
  forall k x len, 0 <= x -> 0 <= len -> x + len <= 1 ->
    c_abs (c_sub (rsum g (S k) x len z) (rsum g k x len z)) <=
    Lp * len * len / 4 * (/ 2) ^ k.
Proof.
  intros g z Lp Hlip.
  induction k as [| k IH]; intros x len Hx Hl Hxl.
  - rewrite pow_O. cbn [rsum].
    replace (c_sub (c_add (c_scale (len / 2) (g (sh x z)))
                          (c_scale (len / 2) (g (sh (x + len / 2) z))))
                   (c_scale len (g (sh x z))))
      with (c_scale (len / 2) (c_sub (g (sh (x + len / 2) z)) (g (sh x z)))) by c_eq_p5.
    rewrite c_abs_scale, Rabs_pos_eq by lra.
    eapply Rle_trans;
      [apply Rmult_le_compat_l; [lra | apply (Hlip x (x + len / 2)); lra] |].
    right; field.
  - rewrite (rsum_S g (S k)), (rsum_S g k x len).
    replace (c_sub (c_add (rsum g (S k) x (len / 2) z) (rsum g (S k) (x + len / 2) (len / 2) z))
                   (c_add (rsum g k x (len / 2) z) (rsum g k (x + len / 2) (len / 2) z)))
      with (c_add (c_sub (rsum g (S k) x (len / 2) z) (rsum g k x (len / 2) z))
                  (c_sub (rsum g (S k) (x + len / 2) (len / 2) z)
                         (rsum g k (x + len / 2) (len / 2) z))) by c_eq_p5.
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans;
      [apply Rplus_le_compat;
         [apply (IH x (len / 2)); lra | apply (IH (x + len / 2) (len / 2)); lra] |].
    right; cbn [pow]; field.
Qed.

Lemma rsum_converges : forall g z Lp x len,
  0 <= Lp -> seg_lip g z Lp -> 0 <= x -> 0 <= len -> x + len <= 1 ->
  exists L, c_lim (fun k => rsum g k x len z) L.
Proof.
  intros g z Lp x len HLp Hlip Hx Hl Hxl.
  set (u := fun k => rsum g k x len z).
  assert (HB : 0 <= Lp * len * len / 4).
  { apply Rmult_le_pos; [| lra]. apply Rmult_le_pos; [apply Rmult_le_pos |]; lra. }
  assert (Hstep : forall k, c_abs (c_sub (u (S k)) (u k)) <= Lp * len * len / 4 * (/ 2) ^ k)
    by (intro k; apply (rsum_step_bound g z Lp Hlip k x len Hx Hl Hxl)).
  assert (Hcv : forall (pr : C -> R),
    (forall w, Rabs (pr w) <= c_abs w) ->
    (forall a b, pr (c_sub a b) = pr a - pr b) ->
    exists L, Un_cv (fun n => pr (u n)) L).
  { intros pr Hpr Hsub.
    destruct (Rsum_nat_converges_of_geom_dom (fun k => pr (u (S k)) - pr (u k))
                (Lp * len * len / 4) (/ 2) HB ltac:(lra) ltac:(lra)) as [L HL].
    { intro k. rewrite <- Hsub. eapply Rle_trans; [apply Hpr | apply Hstep]. }
    exists (L + pr (u 0%nat)). intros eps He. destruct (HL eps He) as [N HN].
    exists N; intros n Hn. specialize (HN n Hn). unfold R_dist in *.
    pose proof (Rsum_nat_rebase_disc_ftc (fun k => pr (u k)) n) as E; cbn beta in E.
    rewrite E in HN.
    replace (pr (u n) - (L + pr (u 0%nat))) with (pr (u n) - pr (u 0%nat) - L) by ring.
    exact HN. }
  destruct (Hcv fst (fun w => proj1 (c_abs_components w)) (fun a b => eq_refl)) as [L1 H1].
  destruct (Hcv snd (fun w => proj1 (proj2 (c_abs_components w))) (fun a b => eq_refl)) as [L2 H2].
  exists (L1, L2); split; cbn [fst snd]; assumption.
Qed.

Lemma rsum_endpoint_bound : forall g z Lp,
  0 <= Lp -> seg_lip g z Lp ->
  forall k x len, 0 <= x -> 0 <= len -> x + len <= 1 ->
    c_abs (c_sub (rsum g k x len z) (c_scale len (g (sh x z)))) <= Lp * len * len.
Proof.
  intros g z Lp HLp Hlip.
  induction k as [| k IH]; intros x len Hx Hl Hxl.
  - cbn [rsum].
    replace (c_sub (c_scale len (g (sh x z))) (c_scale len (g (sh x z)))) with c_zero by c_eq_p5.
    rewrite c_abs_zero. apply Rmult_le_pos; [apply Rmult_le_pos |]; lra.
  - rewrite rsum_S.
    replace (c_sub (c_add (rsum g k x (len / 2) z) (rsum g k (x + len / 2) (len / 2) z))
                   (c_scale len (g (sh x z))))
      with (c_add (c_add (c_sub (rsum g k x (len / 2) z) (c_scale (len / 2) (g (sh x z))))
                         (c_sub (rsum g k (x + len / 2) (len / 2) z)
                                (c_scale (len / 2) (g (sh (x + len / 2) z)))))
                  (c_scale (len / 2) (c_sub (g (sh (x + len / 2) z)) (g (sh x z))))) by c_eq_p5.
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat_r; apply c_abs_triang |].
    pose proof (IH x (len / 2) ltac:(lra) ltac:(lra) ltac:(lra)) as B1.
    pose proof (IH (x + len / 2) (len / 2) ltac:(lra) ltac:(lra) ltac:(lra)) as B2.
    rewrite c_abs_scale, Rabs_pos_eq by lra.
    assert (B3 : len / 2 * c_abs (c_sub (g (sh (x + len / 2) z)) (g (sh x z))) <=
                 len / 2 * (Lp * (x + len / 2 - x)))
      by (apply Rmult_le_compat_l; [lra | apply Hlip; lra]).
    assert (Hnn : 0 <= Lp * len * len)
      by (apply Rmult_le_pos; [apply Rmult_le_pos |]; lra).
    replace (Lp * (len / 2) * (len / 2)) with (Lp * len * len / 4) in B1, B2 by field.
    replace (len / 2 * (Lp * (x + len / 2 - x))) with (Lp * len * len / 4) in B3 by field.
    lra.
Qed.

Lemma rsum_ftc_bound : forall (g P : C -> C) z K,
  (forall x h, 0 <= x -> 0 <= h -> x + h <= 1 ->
     c_abs (c_add (c_sub (P (sh (x + h) z)) (P (sh x z))) (c_scale h (g (sh x z)))) <=
     K * (h * h)) ->
  forall k x len, 0 <= x -> 0 <= len -> x + len <= 1 ->
    c_abs (c_add (c_sub (P (sh (x + len) z)) (P (sh x z))) (rsum g k x len z)) <=
    K * len * len * (/ 2) ^ k.
Proof.
  intros g P z K Hq.
  induction k as [| k IH]; intros x len Hx Hl Hxl.
  - rewrite pow_O. cbn [rsum]. eapply Rle_trans; [apply Hq; assumption | right; ring].
  - rewrite rsum_S.
    pose proof (IH x (len / 2) ltac:(lra) ltac:(lra) ltac:(lra)) as B1.
    pose proof (IH (x + len / 2) (len / 2) ltac:(lra) ltac:(lra) ltac:(lra)) as B2.
    replace (x + len / 2 + len / 2) with (x + len) in B2 by field.
    replace (c_add (c_sub (P (sh (x + len) z)) (P (sh x z)))
                   (c_add (rsum g k x (len / 2) z) (rsum g k (x + len / 2) (len / 2) z)))
      with (c_add (c_add (c_sub (P (sh (x + len / 2) z)) (P (sh x z))) (rsum g k x (len / 2) z))
                  (c_add (c_sub (P (sh (x + len) z)) (P (sh (x + len / 2) z)))
                         (rsum g k (x + len / 2) (len / 2) z))) by c_eq_p5.
    eapply Rle_trans; [apply c_abs_triang |].
    eapply Rle_trans; [apply Rplus_le_compat; [exact B1 | exact B2] |].
    right; cbn [pow]; field.
Qed.

(** ========================================================================= *)
(** 4. MILD FORM ON THE HALF-PLANE AND THE EXTENSION THEOREM                  *)
(** ========================================================================= *)

Lemma hol_mild_form : forall sig0 sg1 P P' W W',
  sig0 < sg1 ->
  is_hol_halfplane sig0 P P' -> is_hol_halfplane sig0 W W' ->
  (forall z, sg1 < fst z -> c_add (P' z) (W z) = c_zero) ->
  forall dl, 0 < dl <= 1 ->
  forall z, sig0 < fst z ->
    exists I, c_lim (fun k => rsum W k 0 dl z) I /\
              c_add (c_sub (P (sh dl z)) (P z)) I = c_zero.
Proof.
  intros sig0 sg1 P P' W W' Hsg HP HW Hode dl Hdl.
  assert (Hex : forall (F F' : C -> C), is_hol_halfplane sig0 F F' ->
    forall z, sig0 < fst z -> exists L, c_lim (fun k => rsum F k 0 dl z) L).
  { intros F F' HF z Hz.
    destruct (hol_halfplane_seg sig0 F F' HF z Hz) as [K [HK Hw]].
    destruct (wbox_seg_lip F F' z K HK Hw) as [Hl _].
    apply (rsum_converges F z (2 * K) 0 dl); [lra | exact Hl | lra | lra | lra]. }
  assert (Hex' : forall z, sig0 < fst z -> exists L, c_lim (fun k => rsum W' k 0 dl z) L).
  { intros z Hz.
    destruct (hol_halfplane_seg sig0 W W' HW z Hz) as [K [HK Hw]].
    destruct (wbox_seg_lip W W' z K HK Hw) as [_ Hl].
    apply (rsum_converges W' z (2 * K) 0 dl); [lra | exact Hl | lra | lra | lra]. }
  destruct (c_lim_choice_halfplane sig0 (fun z k => rsum W k 0 dl z) (Hex W W' HW)) as [I HI].
  destruct (c_lim_choice_halfplane sig0 (fun z k => rsum W' k 0 dl z) Hex') as [I' HI'].
  assert (HIhol : is_hol_halfplane sig0 I I').
  { intros a b c d Ha Hab Hcd.
    destruct (hol_box_wbox _ _ _ _ _ _ (HW a (b + 1) c d Ha ltac:(lra) Hcd)) as [K [HK Hw]].
    apply (wbox_hol_box a b c d (dl * K)); [apply Rmult_le_pos; lra |].
    apply (wbox_lim a b c d (dl * K) (fun k => rsum W k 0 dl) (fun k => rsum W' k 0 dl)).
    - intro k; apply (wbox_rsum a b c d K W W' Hw k 0 dl); lra.
    - intros z [[Hz1 _] _]; split; [apply HI | apply HI']; lra. }
  set (F := fun z => c_add (c_sub (P (sh dl z)) (P z)) (I z)).
  set (F' := fun z => c_add (c_sub (P' (sh dl z)) (P' z)) (I' z)).
  assert (HFhol : is_hol_halfplane sig0 F F').
  { unfold F, F'.
    apply (hol_halfplane_add sig0 (fun z => c_sub (P (sh dl z)) (P z))
             (fun z => c_sub (P' (sh dl z)) (P' z)) I I'); [| exact HIhol].
    apply (hol_halfplane_sub sig0 (fun z => P (sh dl z)) (fun z => P' (sh dl z)) P P');
      [apply hol_halfplane_sh; [lra | exact HP] | exact HP]. }
  assert (HF0 : forall z, sg1 < fst z -> F z = c_zero).
  { intros z Hz.
    destruct (hol_halfplane_seg sig0 P P' HP z ltac:(lra)) as [K [HK Hw]].
    assert (Hq : forall x h, 0 <= x -> 0 <= h -> x + h <= 1 ->
      c_abs (c_add (c_sub (P (sh (x + h) z)) (P (sh x z))) (c_scale h (W (sh x z)))) <=
      K * (h * h)).
    { intros x h Hx Hh Hxh.
      pose proof (seg_in_box z x ltac:(lra)) as Hin1.
      pose proof (seg_in_box z (x + h) ltac:(lra)) as Hin2.
      rewrite (sh_real x (x + h) z) in Hin2 |- *.
      replace (x + h - x) with h in Hin2 |- * by ring.
      destruct (Hw (sh x z) (h, 0) Hin1 Hin2) as [_ [_ [B2 _]]].
      rewrite c_abs_real_p5, Rabs_pos_eq in B2 by lra.
      assert (EW : W (sh x z) = c_sub c_zero (P' (sh x z))).
      { pose proof (Hode (sh x z) ltac:(unfold sh; cbn [fst]; lra)) as E.
        apply injective_projections;
          [apply (f_equal fst) in E | apply (f_equal snd) in E];
          unfold c_add, c_sub, c_zero in *; cbn [fst snd] in *; lra. }
      rewrite EW.
      replace (c_add (c_sub (P (c_add (sh x z) (h, 0))) (P (sh x z)))
                     (c_scale h (c_sub c_zero (P' (sh x z)))))
        with (c_sub (c_sub (P (c_add (sh x z) (h, 0))) (P (sh x z)))
                    (c_mul (P' (sh x z)) (h, 0))) by c_eq_p5.
      exact B2. }
    pose proof (rsum_ftc_bound W P z K Hq) as Hb.
    assert (Hlim : c_lim (fun k => rsum W k 0 dl z) (c_sub (P z) (P (sh dl z)))).
    { apply (c_lim_of_abs_bound _ _ (fun k => (/ 2) ^ k) (K * dl * dl)); [| exact half_pow_cv_0].
      intro k. pose proof (Hb k 0 dl ltac:(lra) ltac:(lra) ltac:(lra)) as B.
      rewrite Rplus_0_l, sh_0 in B.
      replace (c_sub (rsum W k 0 dl z) (c_sub (P z) (P (sh dl z))))
        with (c_add (c_sub (P (sh dl z)) (P z)) (rsum W k 0 dl z)) by c_eq_p5.
      exact B. }
    pose proof (c_lim_unique _ _ _ (HI z ltac:(lra)) Hlim) as E.
    unfold F; rewrite E; c_eq_p5. }
  intros z Hz. exists (I z); split; [exact (HI z Hz) |].
  exact (holomorphic_identity_halfplane sig0 sg1 F F' Hsg HFhol HF0 z Hz).
Qed.

Theorem hol_antideriv_extend : forall sig0 sg1 P P' W W',
  sig0 < sg1 ->
  is_hol_halfplane sig0 P P' -> is_hol_halfplane sig0 W W' ->
  (forall z, sg1 < fst z -> c_add (P' z) (W z) = c_zero) ->
  forall z, sig0 < fst z -> c_add (P' z) (W z) = c_zero.
Proof.
  intros sig0 sg1 P P' W W' Hsg HP HW Hode z Hz.
  destruct (hol_halfplane_seg sig0 P P' HP z Hz) as [KP [HKP HwP]].
  destruct (hol_halfplane_seg sig0 W W' HW z Hz) as [KW [HKW HwW]].
  destruct (wbox_seg_lip W W' z KW HKW HwW) as [HlipW _].
  set (X := c_add (P' z) (W z)).
  set (Cb := KP + 2 * KW).
  assert (HCb : 0 <= Cb) by (unfold Cb; lra).
  assert (Hbd : forall dl, 0 < dl <= 1 -> c_abs X <= Cb * dl).
  { intros dl Hdl.
    destruct (hol_mild_form sig0 sg1 P P' W W' Hsg HP HW Hode dl Hdl z Hz) as [I [HI HE]].
    pose proof (seg_in_box z 0 ltac:(lra)) as Hin1.
    pose proof (seg_in_box z dl ltac:(lra)) as Hin2.
    rewrite (sh_real 0 dl z) in Hin2. rewrite sh_0 in Hin1, Hin2.
    replace (dl - 0) with dl in Hin2 by ring.
    destruct (HwP z (dl, 0) Hin1 Hin2) as [_ [_ [B2 _]]].
    rewrite c_abs_real_p5, Rabs_pos_eq in B2 by lra.
    assert (BI : c_abs (c_sub I (c_scale dl (W z))) <= 2 * KW * dl * dl).
    { apply (c_lim_le_const (fun k => c_sub (rsum W k 0 dl z) (c_scale dl (W z)))).
      - apply c_lim_sub; [exact HI | apply c_lim_const].
      - intro N.
        pose proof (rsum_endpoint_bound W z (2 * KW) ltac:(lra) HlipW N 0 dl
                      ltac:(lra) ltac:(lra) ltac:(lra)) as B.
        rewrite sh_0 in B. exact B. }
    assert (EP : sh dl z = c_add z (dl, 0))
      by (rewrite (sh_real 0 dl z), sh_0; f_equal; f_equal; ring).
    rewrite EP in HE.
    assert (EX : c_scale dl X =
                 c_sub c_zero
                   (c_add (c_sub (c_sub (P (c_add z (dl, 0))) (P z)) (c_mul (P' z) (dl, 0)))
                          (c_sub I (c_scale dl (W z))))).
    { unfold X.
      apply injective_projections;
        [apply (f_equal fst) in HE | apply (f_equal snd) in HE];
        unfold c_add, c_sub, c_mul, c_scale, c_zero in *; cbn [fst snd] in *; lra. }
    assert (HsX : dl * c_abs X <= Cb * (dl * dl)).
    { rewrite <- (Rabs_pos_eq dl) at 1 by lra. rewrite <- c_abs_scale, EX, c_abs_opp.
      eapply Rle_trans; [apply c_abs_triang |]. unfold Cb; lra. }
    apply Rmult_le_reg_l with dl; [lra |].
    replace (dl * (Cb * dl)) with (Cb * (dl * dl)) by ring. exact HsX. }
  assert (HX0 : c_abs X = 0).
  { pose proof (c_abs_nonneg' X) as Hnn.
    destruct (Rle_lt_dec (c_abs X) 0) as [Hle | Hpos]; [lra | exfalso].
    set (m := c_abs X) in *.
    set (dl := Rmin 1 (m / (2 * (Cb + 1)))).
    assert (Hq : 0 < m / (2 * (Cb + 1))) by (apply Rdiv_lt_0_compat; lra).
    assert (Hdl : 0 < dl <= 1) by (unfold dl; split; [apply Rmin_pos; lra | apply Rmin_l]).
    assert (Hdl2 : dl <= m / (2 * (Cb + 1))) by (unfold dl; apply Rmin_r).
    pose proof (Hbd dl Hdl) as B.
    assert (B' : Cb * dl <= Cb * (m / (2 * (Cb + 1))))
      by (apply Rmult_le_compat_l; assumption).
    assert (E : Cb * (m / (2 * (Cb + 1))) = m * (Cb / (2 * (Cb + 1)))) by (field; lra).
    assert (Hlt : Cb / (2 * (Cb + 1)) < 1).
    { apply Rmult_lt_reg_r with (2 * (Cb + 1)); [lra |].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra. lra. }
    assert (Hm : m * (Cb / (2 * (Cb + 1))) < m * 1) by (apply Rmult_lt_compat_l; assumption).
    lra. }
  exact (proj2 (proj2 (c_is_zero_iff_norm X)) HX0).
Qed.
