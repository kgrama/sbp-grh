(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap4c_BetaAbelCont.v — Generalized Beta Analytic Continuation of the
    Prime-Progression Remainder [V_val_beta] to [Re(s) > beta] via 2nd-Order
    Abel Summation (for any [0 < beta < 1]).

    Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
    zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N12_QuadraticLine N15_VonMangoldtLine
                        P00A_WordStructure P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3_ZetaRegAndDirichletHol
                        P87ap4a_EulerGammaAbelSum
                        P87ap4_PrimeRemainderAbelCont.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERALIZED BETA DECAY HYPOTHESIS & B_tilde GROWTH BOUND               *)
(** ========================================================================= *)

Definition Hdec_beta_prop (q_n : nat) (phi_q c_q beta : R) : Prop :=
  0 < phi_q /\
  0 < beta /\ beta < 1 /\
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z q_n X phi_q c_q) <=
         C0 * exp ((beta - 1 + eps) * ln (INR X))).

Lemma Hdec_prop_iff_half : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q <-> Hdec_beta_prop q_n phi_q c_q (1 / 2).
Proof.
  intros q_n phi_q c_q; unfold Hdec_prop, Hdec_beta_prop.
  split.
  - intros [Hphi Hrem]; repeat split; try lra.
    intros eps Heps; destruct (Hrem eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX; pose proof (Hbd X HX) as H.
    replace (1 / 2 - 1 + eps) with (eps - 1 / 2) by field; exact H.
  - intros [Hphi [_ [_ Hrem]]]; split; [exact Hphi |].
    intros eps Heps; destruct (Hrem eps Heps) as [C0 [HC0 Hbd]].
    exists C0; split; [exact HC0 |].
    intros X HX; pose proof (Hbd X HX) as H.
    replace (eps - 1 / 2) with (1 / 2 - 1 + eps) by field; exact H.
Qed.

Theorem B_tilde_growth_bound_beta : forall q_n phi_q c_q beta,
  0 < phi_q -> 0 < beta ->
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z q_n X phi_q c_q) <=
         C0 * exp ((beta - 1 + eps) * ln (INR X))) ->
  forall eps, 0 < eps ->
    exists C1, 0 <= C1 /\
      forall X, (1 <= X)%nat ->
        Rabs (B_tilde q_n phi_q c_q X) <= C1 * exp ((beta + eps) * ln (INR X)).
Proof.
  intros q_n phi_q c_q beta Hphi Hbeta Hrem eps Heps.
  destruct (Hrem eps Heps) as [C0 [HC0 Hbd]].
  exists (C0 + / phi_q + Rabs (C_const phi_q c_q)).
  assert (Hiphi : 0 < / phi_q) by (apply Rinv_0_lt_compat; exact Hphi).
  split; [pose proof (Rabs_pos (C_const phi_q c_q)); lra |].
  intros X HX.
  assert (HX0 : 0 < INR X) by (apply lt_0_INR; lia).
  rewrite (B_tilde_remainder_form q_n phi_q c_q X Hphi HX).
  pose proof (euler_gamma_bounds X HX) as [Hg0 Hg1].
  pose proof (Hbd X HX) as HR.
  set (Rm := prime_remainder 1%Z q_n X phi_q c_q) in *.
  set (g := harmonic X - ln (INR X) - euler_gamma) in *.
  set (Cc := C_const phi_q c_q) in *.
  assert (Hpow : INR X * exp ((beta - 1 + eps) * ln (INR X)) = exp ((beta + eps) * ln (INR X))).
  { transitivity (exp (ln (INR X)) * exp ((beta - 1 + eps) * ln (INR X)));
      [rewrite exp_ln by exact HX0; reflexivity | rewrite <- exp_plus; f_equal; ring]. }
  assert (Hln0 : 0 <= ln (INR X)).
  { rewrite <- ln_1. apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity. apply le_INR; lia. }
  assert (Hge1 : 1 <= exp ((beta + eps) * ln (INR X))).
  { pose proof (exp_ineq1_le ((beta + eps) * ln (INR X))) as Hexp.
    assert (0 <= (beta + eps) * ln (INR X)) by nra. lra. }
  assert (Hgx : 0 <= INR X * g <= 1).
  { split; [apply Rmult_le_pos; lra |].
    apply (Rmult_le_reg_l (/ INR X)); [apply Rinv_0_lt_compat; exact HX0 |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l, Rmult_1_r by lra. exact Hg1. }
  set (E := exp ((beta + eps) * ln (INR X))) in *.
  assert (H1 : Rabs (INR X * Rm) <= C0 * E).
  { rewrite Rabs_mult, (Rabs_pos_eq (INR X)) by lra. rewrite <- Hpow.
    replace (C0 * (INR X * exp ((beta - 1 + eps) * ln (INR X))))
      with (INR X * (C0 * exp ((beta - 1 + eps) * ln (INR X)))) by ring.
    apply Rmult_le_compat_l; [lra | exact HR]. }
  assert (H2 : Rabs (INR X * g / phi_q) <= / phi_q).
  { unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ phi_q)) by lra.
    rewrite Rabs_pos_eq by lra.
    rewrite <- (Rmult_1_l (/ phi_q)) at 2. apply Rmult_le_compat_r; lra. }
  pose proof (Rabs_triang3_p4a (INR X * Rm) (INR X * g / phi_q) Cc) as H3.
  pose proof (Rabs_pos Cc) as HCc.
  nra.
Qed.

(** ========================================================================= *)
(** 2. WEIGHTED BOX BOUNDS & HOLOMORPHIC [G_val_beta], [V_val_beta] ON Re>beta*)
(** ========================================================================= *)

Lemma G_term_wbox_beta : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta ->
  forall a b c d, beta < a -> a <= b -> c <= d ->
  exists K, 0 <= K /\
    forall k, wbox a b c d (K * lnw ((a - beta) / 2) k)
                (G_term q_n phi_q c_q k) (G_term' q_n phi_q c_q k).
Proof.
  intros q_n phi_q c_q beta [Hphi [Hb0 [Hb1 Hrem]]] a b c d Ha Hab Hcd.
  set (eps := (a - beta) / 2). assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (B_tilde_growth_bound_beta q_n phi_q c_q beta Hphi Hb0 Hrem eps Heps) as [C1 [HC1 HB]].
  destruct (d2w_weight_wbox a b c d ltac:(lra) Hab Hcd) as [K0 [HK0 Hw]].
  set (p := beta + eps) in *. set (D := exp (p * ln 2)).
  assert (HD : 0 < D) by apply exp_pos.
  exists (C1 * D * K0); split; [apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact HK0] |].
  intro k.
  apply (wbox_weaken a b c d (Rabs (B_tilde q_n phi_q c_q (S (S k))) * (K0 * lnw a k)));
    [| exact (wbox_scale _ _ _ _ _ _ _ _ (Hw k))].
  pose proof (HB (S (S k)) ltac:(lia)) as HBk.
  pose proof (exp_pow_succ_le p k ltac:(unfold p; lra)) as Hsucc. fold D in Hsucc.
  unfold lnw.
  set (L := ln (INR (S (S k))) * ln (INR (S (S k))) + 1).
  assert (HL : 0 <= L) by (unfold L; nra).
  set (l1 := ln (INR (S k))) in *.
  assert (HEe : exp (p * l1) * exp (- (a + 1) * l1) = exp (- (eps + 1) * l1)).
  { rewrite <- exp_plus; f_equal; unfold p, eps; field. }
  pose proof (exp_pos (p * l1)) as HE1. pose proof (exp_pos (- (a + 1) * l1)) as HEa.
  assert (HBk' : Rabs (B_tilde q_n phi_q c_q (S (S k))) <= C1 * D * exp (p * l1)).
  { eapply Rle_trans; [exact HBk |]. rewrite Rmult_assoc.
    apply Rmult_le_compat_l; assumption. }
  apply Rle_trans with ((C1 * D * exp (p * l1)) * (K0 * (L * exp (- (a + 1) * l1)))).
  - apply Rmult_le_compat_r; [| exact HBk'].
    apply Rmult_le_pos; [exact HK0 | apply Rmult_le_pos; lra].
  - right. rewrite <- HEe. ring.
Qed.

Lemma G_val_beta_cauchy_all : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta ->
  forall s, beta < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (G_term q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => snd (G_term q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => fst (G_term' q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => snd (G_term' q_n phi_q c_q k s))).
Proof.
  intros q_n phi_q c_q beta Hdec [sg t] Hsg; cbn [fst] in Hsg.
  set (a := (sg + beta) / 2).
  destruct (G_term_wbox_beta q_n phi_q c_q beta Hdec a sg t t
              ltac:(unfold a; lra) ltac:(unfold a; lra) ltac:(lra)) as [K [HK Hw]].
  set (e := (a - beta) / 2) in *.
  assert (He : 0 < e) by (unfold e, a; lra).
  destruct (ln_pow2_pseries_converges e He) as [_ [_ Hlog]].
  destruct (Hlog 1 Rlt_0_1) as [Cm [HCm Hlb]].
  assert (Hin : in_box a sg t t (sg, t)) by (unfold in_box, a; cbn [fst snd]; lra).
  assert (Hbd : forall n,
    c_abs (G_term q_n phi_q c_q n (sg, t)) <= K * Cm * radial_decay (1 + e / 2) n /\
    c_abs (G_term' q_n phi_q c_q n (sg, t)) <= K * Cm * radial_decay (1 + e / 2) n).
  { intro n. destruct (wbox_pt _ _ _ _ _ _ _ (Hw n) (sg, t) Hin) as [B1 B2].
    pose proof (Hlb n) as Hl. rewrite Rmult_assoc.
    split; (eapply Rle_trans; [eassumption | apply Rmult_le_compat_l; [exact HK | exact Hl]]). }
  assert (HKCm : 0 <= K * Cm) by (apply Rmult_le_pos; assumption).
  repeat split.
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + e / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (proj1 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + e / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (proj1 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + e / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (c_abs_components _)) (proj2 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
  - destruct (Rsum_nat_converges_of_pseries_dom _ (K * Cm) (1 + e / 2) HKCm ltac:(lra)
                (fun n => Rle_trans _ _ _ (proj1 (proj2 (c_abs_components _))) (proj2 (Hbd n)))) as [L HL].
    exact (un_cv_implies_cauchy _ L HL).
Qed.

Lemma G_val_beta_re_cauchy : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta -> forall s, beta < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (G_term q_n phi_q c_q k s))).
Proof. intros q_n phi_q c_q beta Hd s Hs; exact (proj1 (G_val_beta_cauchy_all q_n phi_q c_q beta Hd s Hs)). Qed.

Lemma G_val_beta_im_cauchy : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta -> forall s, beta < fst s ->
  Cauchy_crit (Rsum_nat (fun k => snd (G_term q_n phi_q c_q k s))).
Proof. intros q_n phi_q c_q beta Hd s Hs; exact (proj1 (proj2 (G_val_beta_cauchy_all q_n phi_q c_q beta Hd s Hs))). Qed.

Lemma G_val_beta'_re_cauchy : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta -> forall s, beta < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (G_term' q_n phi_q c_q k s))).
Proof. intros q_n phi_q c_q beta Hd s Hs; exact (proj1 (proj2 (proj2 (G_val_beta_cauchy_all q_n phi_q c_q beta Hd s Hs)))). Qed.

Lemma G_val_beta'_im_cauchy : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta -> forall s, beta < fst s ->
  Cauchy_crit (Rsum_nat (fun k => snd (G_term' q_n phi_q c_q k s))).
Proof. intros q_n phi_q c_q beta Hd s Hs; exact (proj2 (proj2 (proj2 (G_val_beta_cauchy_all q_n phi_q c_q beta Hd s Hs)))). Qed.

Definition G_val_beta (q_n : nat) (phi_q c_q beta : R)
  (Hdec : Hdec_beta_prop q_n phi_q c_q beta) (s : C) : C :=
  match Rlt_le_dec beta (fst s) with
  | left Hgt =>
      (proj1_sig (R_complete _ (G_val_beta_re_cauchy q_n phi_q c_q beta Hdec s Hgt)),
       proj1_sig (R_complete _ (G_val_beta_im_cauchy q_n phi_q c_q beta Hdec s Hgt)))
  | right _ => c_zero
  end.

Definition G_val_beta' (q_n : nat) (phi_q c_q beta : R)
  (Hdec : Hdec_beta_prop q_n phi_q c_q beta) (s : C) : C :=
  match Rlt_le_dec beta (fst s) with
  | left Hgt =>
      (proj1_sig (R_complete _ (G_val_beta'_re_cauchy q_n phi_q c_q beta Hdec s Hgt)),
       proj1_sig (R_complete _ (G_val_beta'_im_cauchy q_n phi_q c_q beta Hdec s Hgt)))
  | right _ => c_zero
  end.

Definition V_val_beta (q_n : nat) (phi_q c_q beta : R)
  (Hdec : Hdec_beta_prop q_n phi_q c_q beta) (s : C) : C :=
  c_add (c_scale phi_q (G_val_beta q_n phi_q c_q beta Hdec s))
        (c_add (zeta_reg s) (phi_q * C_const phi_q c_q, 0)).

Definition V_val_beta' (q_n : nat) (phi_q c_q beta : R)
  (Hdec : Hdec_beta_prop q_n phi_q c_q beta) (s : C) : C :=
  c_add (c_scale phi_q (G_val_beta' q_n phi_q c_q beta Hdec s)) (zeta_reg' s).

Lemma G_val_beta_spec : forall q_n phi_q c_q beta Hdec s, beta < fst s ->
  c_lim (fun N => c_sum (fun k => G_term q_n phi_q c_q k s) N)
        (G_val_beta q_n phi_q c_q beta Hdec s) /\
  c_lim (fun N => c_sum (fun k => G_term' q_n phi_q c_q k s) N)
        (G_val_beta' q_n phi_q c_q beta Hdec s).
Proof.
  intros q_n phi_q c_q beta Hdec s Hs; unfold G_val_beta, G_val_beta'.
  destruct (Rlt_le_dec beta (fst s)) as [Hp |]; [| exfalso; lra].
  destruct (R_complete _ (G_val_beta_re_cauchy q_n phi_q c_q beta Hdec s Hp)) as [Gr HGr],
           (R_complete _ (G_val_beta_im_cauchy q_n phi_q c_q beta Hdec s Hp)) as [Gi HGi],
           (R_complete _ (G_val_beta'_re_cauchy q_n phi_q c_q beta Hdec s Hp)) as [Dr HDr],
           (R_complete _ (G_val_beta'_im_cauchy q_n phi_q c_q beta Hdec s Hp)) as [Di HDi];
    cbn [proj1_sig].
  split; split; cbn [fst snd]; intros eps Heps;
    [destruct (HGr eps Heps) as [N HN] | destruct (HGi eps Heps) as [N HN]
    | destruct (HDr eps Heps) as [N HN] | destruct (HDi eps Heps) as [N HN]];
    exists N; intros n Hn;
    [rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))
    | rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))];
    exact (HN n Hn).
Qed.

Theorem G_val_beta_hol_halfplane : forall q_n phi_q c_q beta Hdec,
  is_hol_halfplane beta (G_val_beta q_n phi_q c_q beta Hdec)
                        (G_val_beta' q_n phi_q c_q beta Hdec).
Proof.
  intros q_n phi_q c_q beta Hdec a b c d Ha Hab Hcd.
  destruct (G_term_wbox_beta q_n phi_q c_q beta Hdec a b c d Ha Hab Hcd) as [K [HK Hw]].
  set (e := (a - beta) / 2) in *.
  destruct (ln_pow2_pseries_converges e ltac:(unfold e; lra)) as [S_lim [HS_lim _]].
  apply (hol_box_series_limit (G_term q_n phi_q c_q) (G_term' q_n phi_q c_q) _ _
           (fun k => K * lnw e k) (K * S_lim) a b c d).
  - intro k; apply Rmult_le_pos; [exact HK | apply lnw_nonneg].
  - exact (Rsum_nat_scale_cv (lnw e) K S_lim HS_lim).
  - intros k z Hz; exact (wbox_pt _ _ _ _ _ _ _ (Hw k) z Hz).
  - intros k z h Hz Hzh; destruct (Hw k z h Hz Hzh) as [_ [_ [B3 B4]]]; split; assumption.
  - intros z [[Hza _] _]; apply G_val_beta_spec; lra.
Qed.

Theorem V_val_beta_hol_halfplane : forall q_n phi_q c_q beta Hdec,
  is_hol_halfplane beta (V_val_beta q_n phi_q c_q beta Hdec)
                        (V_val_beta' q_n phi_q c_q beta Hdec).
Proof.
  intros q_n phi_q c_q beta Hdec.
  pose proof (proj1 (proj2 Hdec)) as Hb0.
  assert (Hz : is_hol_halfplane beta zeta_reg zeta_reg')
    by (intros a b c d Ha; apply zeta_reg_hol_re_pos; lra).
  apply (hol_halfplane_ext_p4 beta
           (fun z => c_add (c_scale phi_q (G_val_beta q_n phi_q c_q beta Hdec z))
                           (c_add (zeta_reg z) (phi_q * C_const phi_q c_q, 0)))
           (fun z => c_add (c_scale phi_q (G_val_beta' q_n phi_q c_q beta Hdec z))
                           (c_add (zeta_reg' z) c_zero))).
  - intro z; reflexivity.
  - intro z; unfold V_val_beta'; c_ring_p4.
  - exact (hol_halfplane_add beta _ _ _ _
             (hol_halfplane_scale beta phi_q _ _ (G_val_beta_hol_halfplane q_n phi_q c_q beta Hdec))
             (hol_halfplane_add beta _ _ _ _ Hz
                (hol_halfplane_const beta (phi_q * C_const phi_q c_q, 0)))).
Qed.

(** ========================================================================= *)
(** 3. GENERALIZED BETA TAIL IDENTITY ON Re(s) > 2                            *)
(** ========================================================================= *)

Lemma abel_boundary_beta_cv_0 : forall q_n phi_q c_q beta,
  Hdec_beta_prop q_n phi_q c_q beta -> forall s, 2 < fst s ->
  c_lim (fun K => c_add (c_scale (A_tilde q_n phi_q c_q (S (S K))) (w_weight s (S (S K))))
                        (c_scale (B_tilde q_n phi_q c_q (S (S K))) (dw_weight s (S K))))
        c_zero.
Proof.
  intros q_n phi_q c_q beta [Hphi [Hb0 [Hb1 Hrem]]] s Hs.
  set (eps := (1 - beta) / 2). assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (B_tilde_growth_bound_beta q_n phi_q c_q beta Hphi Hb0 Hrem eps Heps) as [C1 [HC1 HB]].
  set (p := beta + eps) in *. set (D := exp (p * ln 2)).
  assert (HD : 0 < D) by apply exp_pos.
  set (dl := fst s - 1 - p). assert (Hdl : 0 < dl) by (unfold dl, p, eps; lra).
  apply (c_lim_zero_of_abs_bound _ (fun K => exp (- dl * ln (INR (S K))))
           (C1 * (D * D + D) + 2 * C1 * D)); [| apply exp_neg_sg_cv_0; exact Hdl].
  intro K.
  pose proof (exp_pow_succ_le p K ltac:(unfold p; lra)) as H21.
  pose proof (exp_pow_succ_le p (S K) ltac:(unfold p; lra)) as H32.
  pose proof (HB (S (S K)) ltac:(lia)) as HB2. pose proof (HB (S (S (S K))) ltac:(lia)) as HB3.
  fold D in H21, H32.
  set (E1 := exp (p * ln (INR (S K)))) in *.
  set (E2 := exp (p * ln (INR (S (S K))))) in *.
  set (E3 := exp (p * ln (INR (S (S (S K)))))) in *.
  set (W1 := exp ((1 - fst s) * ln (INR (S K)))).
  set (W2 := exp ((1 - fst s) * ln (INR (S (S K))))).
  assert (HE1 : 0 < E1) by apply exp_pos. assert (HE2p : 0 < E2) by apply exp_pos.
  assert (HW1 : 0 < W1) by apply exp_pos. assert (HW2 : 0 < W2) by apply exp_pos.
  assert (HW21 : W2 <= W1) by (apply W.exp_le_mono; pose proof (ln_INR_succ_le (S K) ltac:(lia)); nra).
  assert (HEW : E1 * W1 = exp (- dl * ln (INR (S K))))
    by (unfold E1, W1; rewrite <- exp_plus; f_equal; unfold dl; ring).
  assert (HE3 : E3 <= D * D * E1)
    by (eapply Rle_trans; [exact H32 |]; rewrite Rmult_assoc; apply Rmult_le_compat_l; lra).
  set (Av := A_tilde q_n phi_q c_q (S (S K))) in *.
  set (Bv := B_tilde q_n phi_q c_q (S (S K))) in *.
  assert (HA : Rabs Av <= C1 * E3 + C1 * E2).
  { unfold Av. rewrite <- (B_tilde_step q_n phi_q c_q (S (S K)) ltac:(lia)). fold Bv.
    unfold Rminus. eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  pose proof (Rmult_le_compat_l C1 _ _ HC1 HE3) as Hc3.
  pose proof (Rmult_le_compat_l C1 _ _ HC1 H21) as Hc2.
  assert (T1 : Rabs Av * W2 <= C1 * (D * D + D) * (E1 * W1)).
  { apply Rle_trans with ((C1 * E3 + C1 * E2) * W1);
      [apply Rmult_le_compat; [apply Rabs_pos | lra | exact HA | exact HW21] |].
    replace (C1 * (D * D + D) * (E1 * W1)) with (C1 * (D * D + D) * E1 * W1) by ring.
    apply Rmult_le_compat_r; lra. }
  assert (T2 : Rabs Bv * (W1 + W2) <= 2 * C1 * D * (E1 * W1)).
  { apply Rle_trans with ((C1 * E2) * (2 * W1));
      [apply Rmult_le_compat; [apply Rabs_pos | lra | exact HB2 | lra] |].
    replace (2 * C1 * D * (E1 * W1)) with (C1 * (D * E1) * (2 * W1)) by ring.
    apply Rmult_le_compat_r; lra. }
  assert (Hdw : c_abs (dw_weight s (S K)) <= W1 + W2).
  { unfold dw_weight. eapply Rle_trans; [apply c_abs_sub_triang |].
    rewrite !w_weight_abs by lia. unfold W1, W2; lra. }
  assert (T3 : Rabs Bv * c_abs (dw_weight s (S K)) <= Rabs Bv * (W1 + W2))
    by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdw]).
  rewrite <- HEW. eapply Rle_trans; [apply c_abs_triang |].
  rewrite !c_abs_scale, (w_weight_abs s (S (S K))) by lia. fold W2. lra.
Qed.

Theorem V_val_beta_eq_re_gt_2 : forall q_n phi_q c_q beta Hdec s H,
  2 < fst s ->
  c_lim (prime_prog_dirichlet 1%Z q_n s) H ->
  c_mul (c_sub s c_one) (V_val_beta q_n phi_q c_q beta Hdec s) =
  c_sub (c_mul (c_sub s c_one) (c_scale phi_q H)) c_one.
Proof.
  intros q_n phi_q c_q beta Hdec s H Hs HH.
  pose proof (proj1 Hdec) as Hphi.
  pose proof (proj1 (proj2 (proj2 Hdec))) as Hb1.
  destruct (zeta_converges_re_gt_1 s ltac:(lra)) as [Zv HZ].
  pose proof (c_lim_shift2 _ _ (d_tilde_dirichlet_lim q_n phi_q c_q s H Zv HH HZ)) as HD2.
  pose proof (abel_boundary_beta_cv_0 q_n phi_q c_q beta Hdec s Hs) as Hb.
  pose proof (c_lim_sub _ _ _ _ HD2 Hb) as Hdiff.
  destruct (G_val_beta_spec q_n phi_q c_q beta Hdec s ltac:(lra)) as [HG _].
  assert (HGL : G_val_beta q_n phi_q c_q beta Hdec s =
                c_sub (c_sub (c_sub H (c_scale (/ phi_q) Zv)) (C_const phi_q c_q, 0)) c_zero).
  { apply (c_lim_unique (fun N => c_sum (fun k => G_term q_n phi_q c_q k s) N)); [exact HG |].
    refine (c_lim_ext _ _ _ _ Hdiff).
    intro K; cbn beta.
    pose proof (second_order_abel_sum q_n phi_q c_q s (S (S K)) ltac:(lia)) as E.
    cbn [Nat.sub] in E; rewrite Nat.sub_0_r in E; rewrite E.
    change (c_sum (fun k => G_term q_n phi_q c_q k s) K)
      with (c_sum_from1 (fun n => c_scale (B_tilde q_n phi_q c_q (S n)) (d2w_weight s n)) K).
    apply injective_projections; unfold c_add, c_sub; cbn [fst snd]; ring. }
  unfold V_val_beta; rewrite HGL.
  pose proof (zeta_reg_eq_re_gt_1 s Zv ltac:(lra) HZ) as Hzr.
  assert (Hsc : c_scale phi_q (c_sub (c_sub (c_sub H (c_scale (/ phi_q) Zv))
                                             (C_const phi_q c_q, 0)) c_zero) =
                c_sub (c_sub (c_scale phi_q H) Zv) (phi_q * C_const phi_q c_q, 0))
    by (unfold c_scale, c_sub, c_zero; cbn [fst snd]; f_equal; field; lra).
  rewrite Hsc.
  set (u := c_sub s c_one) in *; set (zr := zeta_reg s) in *; set (pH := c_scale phi_q H) in *.
  apply injective_projections;
    [pose proof (f_equal fst Hzr) as E | pose proof (f_equal snd Hzr) as E];
    unfold c_mul, c_add, c_sub, c_one in E |- *; cbn [fst snd] in E |- *; lra.
Qed.
