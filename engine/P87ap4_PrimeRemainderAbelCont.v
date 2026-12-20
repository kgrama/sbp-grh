(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ap4_PrimeRemainderAbelCont.v — Analytic Continuation of the
    Prime-Progression Remainder [V_val] to [Re(s) > 1/2] via 2nd-Order
    Abel Summation.

    Zero [Axiom], zero [Parameter], zero [vm_compute], zero P108* imports. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        N12_QuadraticLine N15_VonMangoldtLine
                        P00A_WordStructure P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P85n1_PrimeAbelCancel
                        P87ao2a_TwistedThetaCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2_HolomorphicBoxIdentity
                        P87ap3_ZetaRegAndDirichletHol.
From SBP Require Export P87ap4b_SecondDiffWeights.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. WEIGHTED BOUNDS FOR THE TERMS [B_tilde (k + 2) * d2w_weight s (k + 1)] *)
(** ========================================================================= *)

Definition Hdec_prop (q_n : nat) (phi_q c_q : R) : Prop :=
  0 < phi_q /\
  (forall eps, 0 < eps ->
     exists C0, 0 <= C0 /\
       forall X, (1 <= X)%nat ->
         Rabs (prime_remainder 1%Z q_n X phi_q c_q) <=
         C0 * exp ((eps - 1 / 2) * ln (INR X))).

Definition G_term (q_n : nat) (phi_q c_q : R) (k : nat) (s : C) : C :=
  c_scale (B_tilde q_n phi_q c_q (S (S k))) (d2w_weight s (S k)).

Definition G_term' (q_n : nat) (phi_q c_q : R) (k : nat) (s : C) : C :=
  c_scale (B_tilde q_n phi_q c_q (S (S k))) (d2w_weight' s (S k)).

Lemma exp_pow_succ_le : forall p k, 0 <= p ->
  exp (p * ln (INR (S (S k)))) <= exp (p * ln 2) * exp (p * ln (INR (S k))).
Proof.
  intros p k Hp. rewrite <- exp_plus. apply W.exp_le_mono.
  assert (H1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (H2 : INR (S (S k)) = INR (S k) + 1) by apply S_INR.
  assert (Hl : ln (INR (S (S k))) <= ln 2 + ln (INR (S k))).
  { rewrite <- ln_mult by lra. apply ln_le_compat; lra. }
  nra.
Qed.

Lemma wbox_scale : forall a b c d Q r F F',
  wbox a b c d Q F F' ->
  wbox a b c d (Rabs r * Q) (fun z => c_scale r (F z)) (fun z => c_scale r (F' z)).
Proof.
  intros a b c d Q r F F' Hw z h Hz Hzh.
  destruct (Hw z h Hz Hzh) as [A1 [A2 [A3 A4]]]. pose proof (Rabs_pos r) as Hr.
  repeat split.
  - rewrite c_abs_scale; apply Rmult_le_compat_l; assumption.
  - rewrite c_abs_scale; apply Rmult_le_compat_l; assumption.
  - replace (c_sub (c_sub (c_scale r (F (c_add z h))) (c_scale r (F z)))
                   (c_mul (c_scale r (F' z)) h))
      with (c_scale r (c_sub (c_sub (F (c_add z h)) (F z)) (c_mul (F' z) h))) by c_ring_p4.
    rewrite c_abs_scale, Rmult_assoc; apply Rmult_le_compat_l; assumption.
  - replace (c_sub (c_scale r (F' (c_add z h))) (c_scale r (F' z)))
      with (c_scale r (c_sub (F' (c_add z h)) (F' z))) by c_ring_p4.
    rewrite c_abs_scale, Rmult_assoc; apply Rmult_le_compat_l; assumption.
Qed.

Lemma G_term_wbox : forall q_n phi_q c_q, Hdec_prop q_n phi_q c_q ->
  forall a b c d, 1 / 2 < a -> a <= b -> c <= d ->
  exists K, 0 <= K /\
    forall k, wbox a b c d (K * lnw ((a - 1 / 2) / 2) k)
                (G_term q_n phi_q c_q k) (G_term' q_n phi_q c_q k).
Proof.
  intros q_n phi_q c_q [Hphi Hrem] a b c d Ha Hab Hcd.
  set (eps := (a - 1 / 2) / 2). assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct (B_tilde_growth_bound q_n phi_q c_q Hphi Hrem eps Heps) as [C1 [HC1 HB]].
  destruct (d2w_weight_wbox a b c d ltac:(lra) Hab Hcd) as [K0 [HK0 Hw]].
  set (p := 1 / 2 + eps) in *. set (D := exp (p * ln 2)).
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

(** ========================================================================= *)
(** 2. CONSTRUCTIVE G_val, V_val ON Re(s) > 1/2 & TAIL IDENTITY ON Re(s) > 2  *)
(** ========================================================================= *)

Lemma G_val_cauchy_all : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q ->
  forall s, 1 / 2 < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (G_term q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => snd (G_term q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => fst (G_term' q_n phi_q c_q k s))) /\
  Cauchy_crit (Rsum_nat (fun k => snd (G_term' q_n phi_q c_q k s))).
Proof.
  intros q_n phi_q c_q Hdec [sg t] Hsg; cbn [fst] in Hsg.
  set (a := (sg + 1 / 2) / 2).
  destruct (G_term_wbox q_n phi_q c_q Hdec a sg t t
              ltac:(unfold a; lra) ltac:(unfold a; lra) ltac:(lra)) as [K [HK Hw]].
  set (e := (a - 1 / 2) / 2) in *.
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

Lemma G_val_re_cauchy : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q ->
  forall s, 1 / 2 < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (c_scale (B_tilde q_n phi_q c_q (S (S k)))
                                               (d2w_weight s (S k))))).
Proof. intros q_n phi_q c_q Hd s Hs; exact (proj1 (G_val_cauchy_all q_n phi_q c_q Hd s Hs)). Qed.

Lemma G_val_im_cauchy : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q ->
  forall s, 1 / 2 < fst s ->
  Cauchy_crit (Rsum_nat (fun k => snd (c_scale (B_tilde q_n phi_q c_q (S (S k)))
                                               (d2w_weight s (S k))))).
Proof.
  intros q_n phi_q c_q Hd s Hs; exact (proj1 (proj2 (G_val_cauchy_all q_n phi_q c_q Hd s Hs))).
Qed.

Lemma G_val'_re_cauchy : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q ->
  forall s, 1 / 2 < fst s ->
  Cauchy_crit (Rsum_nat (fun k => fst (c_scale (B_tilde q_n phi_q c_q (S (S k)))
                                               (d2w_weight' s (S k))))).
Proof.
  intros q_n phi_q c_q Hd s Hs;
    exact (proj1 (proj2 (proj2 (G_val_cauchy_all q_n phi_q c_q Hd s Hs)))).
Qed.

Lemma G_val'_im_cauchy : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q ->
  forall s, 1 / 2 < fst s ->
  Cauchy_crit (Rsum_nat (fun k => snd (c_scale (B_tilde q_n phi_q c_q (S (S k)))
                                               (d2w_weight' s (S k))))).
Proof.
  intros q_n phi_q c_q Hd s Hs;
    exact (proj2 (proj2 (proj2 (G_val_cauchy_all q_n phi_q c_q Hd s Hs)))).
Qed.

Definition G_val (q_n : nat) (phi_q c_q : R) (Hdec : Hdec_prop q_n phi_q c_q) (s : C) : C :=
  match Rlt_le_dec (1 / 2) (fst s) with
  | left Hgt =>
      (proj1_sig (R_complete _ (G_val_re_cauchy q_n phi_q c_q Hdec s Hgt)),
       proj1_sig (R_complete _ (G_val_im_cauchy q_n phi_q c_q Hdec s Hgt)))
  | right _ => c_zero
  end.

Definition G_val' (q_n : nat) (phi_q c_q : R) (Hdec : Hdec_prop q_n phi_q c_q) (s : C) : C :=
  match Rlt_le_dec (1 / 2) (fst s) with
  | left Hgt =>
      (proj1_sig (R_complete _ (G_val'_re_cauchy q_n phi_q c_q Hdec s Hgt)),
       proj1_sig (R_complete _ (G_val'_im_cauchy q_n phi_q c_q Hdec s Hgt)))
  | right _ => c_zero
  end.

Definition V_val (q_n : nat) (phi_q c_q : R) (Hdec : Hdec_prop q_n phi_q c_q) (s : C) : C :=
  c_add (c_scale phi_q (G_val q_n phi_q c_q Hdec s))
        (c_add (zeta_reg s) (phi_q * C_const phi_q c_q, 0)).

Definition V_val' (q_n : nat) (phi_q c_q : R) (Hdec : Hdec_prop q_n phi_q c_q) (s : C) : C :=
  c_add (c_scale phi_q (G_val' q_n phi_q c_q Hdec s)) (zeta_reg' s).

Lemma G_val_spec : forall q_n phi_q c_q Hdec s, 1 / 2 < fst s ->
  c_lim (fun N => c_sum (fun k => G_term q_n phi_q c_q k s) N) (G_val q_n phi_q c_q Hdec s) /\
  c_lim (fun N => c_sum (fun k => G_term' q_n phi_q c_q k s) N) (G_val' q_n phi_q c_q Hdec s).
Proof.
  intros q_n phi_q c_q Hdec s Hs; unfold G_val, G_val'.
  destruct (Rlt_le_dec (1 / 2) (fst s)) as [Hp |]; [| exfalso; lra].
  destruct (R_complete _ (G_val_re_cauchy q_n phi_q c_q Hdec s Hp)) as [Gr HGr],
           (R_complete _ (G_val_im_cauchy q_n phi_q c_q Hdec s Hp)) as [Gi HGi],
           (R_complete _ (G_val'_re_cauchy q_n phi_q c_q Hdec s Hp)) as [Dr HDr],
           (R_complete _ (G_val'_im_cauchy q_n phi_q c_q Hdec s Hp)) as [Di HDi];
    cbn [proj1_sig].
  split; split; cbn [fst snd]; intros eps Heps;
    [destruct (HGr eps Heps) as [N HN] | destruct (HGi eps Heps) as [N HN]
    | destruct (HDr eps Heps) as [N HN] | destruct (HDi eps Heps) as [N HN]];
    exists N; intros n Hn;
    [rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))
    | rewrite (proj1 (c_sum_components _ n)) | rewrite (proj2 (c_sum_components _ n))];
    exact (HN n Hn).
Qed.

Lemma Rsum_nat_scale_cv : forall (w : nat -> R) K S_lim,
  Un_cv (Rsum_nat w) S_lim -> Un_cv (Rsum_nat (fun k => K * w k)) (K * S_lim).
Proof.
  intros w K S_lim HS.
  assert (Hsc : forall N, Rsum_nat (fun k => K * w k) N = K * Rsum_nat w N)
    by (induction N as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]).
  assert (Hcv : Un_cv (fun N => K * Rsum_nat w N) (K * S_lim))
    by (apply (CV_mult (fun _ => K) (Rsum_nat w) K S_lim);
        [intros eps Heps; exists O; intros n _; unfold R_dist;
         rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact Heps
        | exact HS]).
  intros eps Heps; destruct (Hcv eps Heps) as [N HN]; exists N; intros n Hn.
  rewrite Hsc; exact (HN n Hn).
Qed.

Theorem G_val_hol_halfplane : forall q_n phi_q c_q Hdec,
  is_hol_halfplane (1 / 2) (G_val q_n phi_q c_q Hdec) (G_val' q_n phi_q c_q Hdec).
Proof.
  intros q_n phi_q c_q Hdec a b c d Ha Hab Hcd.
  destruct (G_term_wbox q_n phi_q c_q Hdec a b c d Ha Hab Hcd) as [K [HK Hw]].
  set (e := (a - 1 / 2) / 2) in *.
  destruct (ln_pow2_pseries_converges e ltac:(unfold e; lra)) as [S_lim [HS_lim _]].
  apply (hol_box_series_limit (G_term q_n phi_q c_q) (G_term' q_n phi_q c_q) _ _
           (fun k => K * lnw e k) (K * S_lim) a b c d).
  - intro k; apply Rmult_le_pos; [exact HK | apply lnw_nonneg].
  - exact (Rsum_nat_scale_cv (lnw e) K S_lim HS_lim).
  - intros k z Hz; exact (wbox_pt _ _ _ _ _ _ _ (Hw k) z Hz).
  - intros k z h Hz Hzh; destruct (Hw k z h Hz Hzh) as [_ [_ [B3 B4]]]; split; assumption.
  - intros z [[Hza _] _]; apply G_val_spec; lra.
Qed.

Theorem V_val_hol_halfplane : forall q_n phi_q c_q Hdec,
  is_hol_halfplane (1 / 2) (V_val q_n phi_q c_q Hdec) (V_val' q_n phi_q c_q Hdec).
Proof.
  intros q_n phi_q c_q Hdec.
  assert (Hz : is_hol_halfplane (1 / 2) zeta_reg zeta_reg')
    by (intros a b c d Ha; apply zeta_reg_hol_re_pos; lra).
  apply (hol_halfplane_ext_p4 (1 / 2)
           (fun z => c_add (c_scale phi_q (G_val q_n phi_q c_q Hdec z))
                           (c_add (zeta_reg z) (phi_q * C_const phi_q c_q, 0)))
           (fun z => c_add (c_scale phi_q (G_val' q_n phi_q c_q Hdec z))
                           (c_add (zeta_reg' z) c_zero))).
  - intro z; reflexivity.
  - intro z; unfold V_val'; c_ring_p4.
  - exact (hol_halfplane_add (1 / 2) _ _ _ _
             (hol_halfplane_scale (1 / 2) phi_q _ _ (G_val_hol_halfplane q_n phi_q c_q Hdec))
             (hol_halfplane_add (1 / 2) _ _ _ _ Hz
                (hol_halfplane_const (1 / 2) (phi_q * C_const phi_q c_q, 0)))).
Qed.

(** ========================================================================= *)
(** 3. THE TAIL IDENTITY ON Re(s) > 2                                         *)
(** ========================================================================= *)

Lemma c_lim_eventually : forall (u v : nat -> C) L N0,
  (forall n, (N0 <= n)%nat -> u n = v n) -> c_lim u L -> c_lim v L.
Proof.
  intros u v L N0 E [Hr Hi]; split; intros eps Heps;
    [destruct (Hr eps Heps) as [N HN] | destruct (Hi eps Heps) as [N HN]];
    exists (Nat.max N N0); intros n Hn; rewrite <- (E n ltac:(lia)); apply HN; lia.
Qed.

Lemma c_lim_shift2 : forall (u : nat -> C) L, c_lim u L -> c_lim (fun K => u (S (S K))) L.
Proof.
  intros u L [Hr Hi]; split; intros eps Heps;
    [destruct (Hr eps Heps) as [N HN] | destruct (Hi eps Heps) as [N HN]];
    exists N; intros n Hn; apply HN; lia.
Qed.

Lemma c_lim_zero_of_abs_bound : forall (u : nat -> C) (v : nat -> R) M,
  (forall n, c_abs (u n) <= M * v n) -> Un_cv v 0 -> c_lim u c_zero.
Proof.
  intros u v M Hb Hv.
  assert (Hmv : Un_cv (fun n => M * v n) (M * 0)).
  { apply (CV_mult (fun _ => M) v M 0); [| exact Hv].
    intros eps Heps; exists O; intros n _; unfold R_dist;
      rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; exact Heps. }
  split; intros eps Heps; destruct (Hmv eps Heps) as [N HN]; exists N; intros n Hn;
    specialize (HN n Hn); unfold R_dist in *; unfold c_zero; cbn [fst snd];
    pose proof (Hb n) as Hbn; pose proof (Rle_abs (M * v n)) as Hab;
    replace (M * v n - M * 0) with (M * v n) in HN by ring; rewrite Rminus_0_r.
  - eapply Rle_lt_trans; [apply (proj1 (c_abs_components _)) | lra].
  - eapply Rle_lt_trans; [apply (proj1 (proj2 (c_abs_components _))) | lra].
Qed.

Lemma w_weight_abs : forall s N, (1 <= N)%nat ->
  c_abs (w_weight s N) = exp ((1 - fst s) * ln (INR N)).
Proof.
  intros s N HN. assert (H0 : 0 < INR N) by (apply lt_0_INR; lia).
  unfold w_weight. rewrite c_abs_scale, nat_cpow_neg_abs, Rabs_pos_eq by lra.
  transitivity (exp (ln (INR N)) * exp (- fst s * ln (INR N)));
    [rewrite exp_ln by exact H0; reflexivity | rewrite <- exp_plus; f_equal; ring].
Qed.

Lemma abel_boundary_cv_0 : forall q_n phi_q c_q,
  Hdec_prop q_n phi_q c_q -> forall s, 2 < fst s ->
  c_lim (fun K => c_add (c_scale (A_tilde q_n phi_q c_q (S (S K))) (w_weight s (S (S K))))
                        (c_scale (B_tilde q_n phi_q c_q (S (S K))) (dw_weight s (S K))))
        c_zero.
Proof.
  intros q_n phi_q c_q [Hphi Hrem] s Hs.
  destruct (B_tilde_growth_bound q_n phi_q c_q Hphi Hrem (1 / 4) ltac:(lra)) as [C1 [HC1 HB]].
  set (p := 1 / 2 + 1 / 4) in *. set (D := exp (p * ln 2)).
  assert (HD : 0 < D) by apply exp_pos.
  set (dl := fst s - 1 - p). assert (Hdl : 0 < dl) by (unfold dl, p; lra).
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
  assert (HW21 : W2 <= W1).
  { apply W.exp_le_mono. pose proof (ln_INR_succ_le (S K) ltac:(lia)). nra. }
  assert (HEW : E1 * W1 = exp (- dl * ln (INR (S K)))).
  { unfold E1, W1; rewrite <- exp_plus; f_equal; unfold dl; ring. }
  assert (HE3 : E3 <= D * D * E1).
  { eapply Rle_trans; [exact H32 |]. rewrite Rmult_assoc. apply Rmult_le_compat_l; lra. }
  set (Av := A_tilde q_n phi_q c_q (S (S K))) in *.
  set (Bv := B_tilde q_n phi_q c_q (S (S K))) in *.
  assert (HA : Rabs Av <= C1 * E3 + C1 * E2).
  { unfold Av. rewrite <- (B_tilde_step q_n phi_q c_q (S (S K)) ltac:(lia)). fold Bv.
    unfold Rminus. eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  pose proof (Rmult_le_compat_l C1 _ _ HC1 HE3) as Hc3.
  pose proof (Rmult_le_compat_l C1 _ _ HC1 H21) as Hc2.
  assert (T1 : Rabs Av * W2 <= C1 * (D * D + D) * (E1 * W1)).
  { apply Rle_trans with ((C1 * E3 + C1 * E2) * W1).
    - apply Rmult_le_compat; [apply Rabs_pos | lra | exact HA | exact HW21].
    - replace (C1 * (D * D + D) * (E1 * W1)) with (C1 * (D * D + D) * E1 * W1) by ring.
      apply Rmult_le_compat_r; lra. }
  assert (T2 : Rabs Bv * (W1 + W2) <= 2 * C1 * D * (E1 * W1)).
  { apply Rle_trans with ((C1 * E2) * (2 * W1)).
    - apply Rmult_le_compat; [apply Rabs_pos | lra | exact HB2 | lra].
    - replace (2 * C1 * D * (E1 * W1)) with (C1 * (D * E1) * (2 * W1)) by ring.
      apply Rmult_le_compat_r; lra. }
  assert (Hdw : c_abs (dw_weight s (S K)) <= W1 + W2).
  { unfold dw_weight. eapply Rle_trans; [apply c_abs_sub_triang |].
    rewrite !w_weight_abs by lia. unfold W1, W2; lra. }
  assert (T3 : Rabs Bv * c_abs (dw_weight s (S K)) <= Rabs Bv * (W1 + W2))
    by (apply Rmult_le_compat_l; [apply Rabs_pos | exact Hdw]).
  rewrite <- HEW.
  eapply Rle_trans; [apply c_abs_triang |].
  rewrite !c_abs_scale, (w_weight_abs s (S (S K))) by lia. fold W2. lra.
Qed.

Lemma d_tilde_dirichlet_lim : forall q_n phi_q c_q s H Zv,
  c_lim (prime_prog_dirichlet 1%Z q_n s) H -> c_lim (zeta_partial s) Zv ->
  c_lim (fun N => c_sum_from1 (fun n => c_scale (d_tilde q_n phi_q c_q n) (nat_cpow_neg n s)) N)
        (c_sub (c_sub H (c_scale (/ phi_q) Zv)) (C_const phi_q c_q, 0)).
Proof.
  intros q_n phi_q c_q s H Zv HH HZ.
  assert (Hdelta : forall N, (1 <= N)%nat ->
    c_sum_from1 (fun n => c_scale (if Nat.eqb n 1 then C_const phi_q c_q else 0)
                                  (nat_cpow_neg n s)) N = (C_const phi_q c_q, 0)).
  { intros N HN; induction HN as [| N HN IH].
    - unfold c_sum_from1; cbn [c_sum]. rewrite Nat.eqb_refl. unfold nat_cpow_neg.
      replace (INR 1) with 1 by reflexivity. rewrite ln_1, !Rmult_0_r, c_exp_cyl_0_0.
      c_ring_p4.
    - rewrite c_sum_from1_S_p4a, IH.
      replace (Nat.eqb (S N) 1) with false by (symmetry; apply Nat.eqb_neq; lia).
      c_ring_p4. }
  assert (Hdecomp : forall N,
    c_sum_from1 (fun n => c_scale (d_tilde q_n phi_q c_q n) (nat_cpow_neg n s)) N =
    c_sub (c_sub (prime_prog_dirichlet 1%Z q_n s N) (c_scale (/ phi_q) (zeta_partial s N)))
          (c_sum_from1 (fun n => c_scale (if Nat.eqb n 1 then C_const phi_q c_q else 0)
                                         (nat_cpow_neg n s)) N)).
  { unfold prime_prog_dirichlet, dirichlet_partial, zeta_partial.
    induction N as [| N IH].
    - unfold c_sum_from1; cbn [c_sum]. c_ring_p4.
    - rewrite !c_sum_from1_S_p4a, IH. unfold d_tilde. c_ring_p4. }
  apply (c_lim_eventually
           (fun N => c_sub (c_sub (prime_prog_dirichlet 1%Z q_n s N)
                                  (c_scale (/ phi_q) (zeta_partial s N)))
                           (C_const phi_q c_q, 0)) _ _ 1%nat).
  - intros n Hn; rewrite Hdecomp, (Hdelta n Hn); reflexivity.
  - apply c_lim_sub; [apply c_lim_sub; [exact HH | apply c_lim_scale; exact HZ]
                     | apply c_lim_const].
Qed.

Theorem V_val_eq_re_gt_2 : forall q_n phi_q c_q Hdec s H,
  2 < fst s ->
  c_lim (prime_prog_dirichlet 1%Z q_n s) H ->
  c_mul (c_sub s c_one) (V_val q_n phi_q c_q Hdec s) =
  c_sub (c_mul (c_sub s c_one) (c_scale phi_q H)) c_one.
Proof.
  intros q_n phi_q c_q Hdec s H Hs HH.
  assert (Hphi : 0 < phi_q) by exact (proj1 Hdec).
  destruct (zeta_converges_re_gt_1 s ltac:(lra)) as [Zv HZ].
  pose proof (c_lim_shift2 _ _ (d_tilde_dirichlet_lim q_n phi_q c_q s H Zv HH HZ)) as HD2.
  pose proof (abel_boundary_cv_0 q_n phi_q c_q Hdec s Hs) as Hb.
  pose proof (c_lim_sub _ _ _ _ HD2 Hb) as Hdiff.
  destruct (G_val_spec q_n phi_q c_q Hdec s ltac:(lra)) as [HG _].
  assert (HGL : G_val q_n phi_q c_q Hdec s =
                c_sub (c_sub (c_sub H (c_scale (/ phi_q) Zv)) (C_const phi_q c_q, 0)) c_zero).
  { apply (c_lim_unique (fun N => c_sum (fun k => G_term q_n phi_q c_q k s) N)); [exact HG |].
    refine (c_lim_ext _ _ _ _ Hdiff).
    intro K. cbn beta.
    pose proof (second_order_abel_sum q_n phi_q c_q s (S (S K)) ltac:(lia)) as E.
    cbn [Nat.sub] in E. rewrite Nat.sub_0_r in E. rewrite E.
    change (c_sum (fun k => G_term q_n phi_q c_q k s) K)
      with (c_sum_from1 (fun n => c_scale (B_tilde q_n phi_q c_q (S n)) (d2w_weight s n)) K).
    apply injective_projections; unfold c_add, c_sub; cbn [fst snd]; ring. }
  unfold V_val. rewrite HGL.
  pose proof (zeta_reg_eq_re_gt_1 s Zv ltac:(lra) HZ) as Hzr.
  assert (Hsc : c_scale phi_q (c_sub (c_sub (c_sub H (c_scale (/ phi_q) Zv))
                                             (C_const phi_q c_q, 0)) c_zero) =
                c_sub (c_sub (c_scale phi_q H) Zv) (phi_q * C_const phi_q c_q, 0))
    by (unfold c_scale, c_sub, c_zero; cbn [fst snd]; f_equal; field; lra).
  rewrite Hsc.
  set (u := c_sub s c_one) in *. set (zr := zeta_reg s) in *.
  set (pH := c_scale phi_q H) in *.
  apply injective_projections;
    [pose proof (f_equal fst Hzr) as E | pose proof (f_equal snd Hzr) as E];
    unfold c_mul, c_add, c_sub, c_one in E |- *; cbn [fst snd] in E |- *; lra.
Qed.
