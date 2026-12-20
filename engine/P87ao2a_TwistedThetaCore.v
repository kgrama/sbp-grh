(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao2a_TwistedThetaCore.v — Complex Sum Helpers, Constructive Twisted
    Theta Limits (theta0_val / theta1_val), and Continuity on (0, infty)
    (P87 composed analysis series, strictly below P108/P117).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N09b_RiemannCalculusLine N11_GaussianLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85h1_HeatKernelC1 P87ao1b_PrimitiveGaussSums.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. SMALL ALGEBRA & COMPLEX SUM HELPERS                                    *)
(** ========================================================================= *)

Lemma c_scale_add : forall a z w,
  c_scale a (c_add z w) = c_add (c_scale a z) (c_scale a w).
Proof.
  intros a [z1 z2] [w1 w2]; unfold c_scale, c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_scale_mul_assoc : forall a z w,
  c_scale a (c_mul z w) = c_mul z (c_scale a w).
Proof.
  intros a [z1 z2] [w1 w2]; unfold c_scale, c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_scale_scale : forall a b z,
  c_scale a (c_scale b z) = c_scale (a * b) z.
Proof.
  intros a b [z1 z2]; unfold c_scale; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abs_comp_le : forall z, Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z.
Proof.
  intros [x y]; unfold c_abs, c_norm2; cbn [fst snd]; split;
    rewrite <- sqrt_Rsqr_abs; apply sqrt_le_1_alt; unfold Rsqr; nra.
Qed.

Lemma c_sum_l_app : forall l1 l2,
  c_sum_l (l1 ++ l2) = c_add (c_sum_l l1) (c_sum_l l2).
Proof.
  induction l1 as [| x xs IH]; intros l2; simpl.
  - destruct (c_sum_l l2); unfold c_add, c_zero; simpl; f_equal; ring.
  - rewrite IH. destruct x, (c_sum_l xs), (c_sum_l l2); unfold c_add; simpl; f_equal; ring.
Qed.

Lemma c_sum_l_triangle : forall (l : list C),
  c_abs (c_sum_l l) <= Rsum_l (map c_abs l).
Proof.
  induction l as [| x xs IH]; simpl.
  - unfold c_abs, c_norm2, c_zero; simpl.
    replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra.
  - eapply Rle_trans; [apply c_abs_triang | lra].
Qed.

Lemma c_sum_l_scale : forall {A : Type} c (l : A -> C) xs,
  c_sum_l (map (fun r => c_scale c (l r)) xs) = c_scale c (c_sum_l (map l xs)).
Proof.
  intros A c l xs. induction xs as [| x xs' IH]; simpl.
  - unfold c_scale, c_zero; simpl; f_equal; ring.
  - rewrite IH; destruct (l x), (c_sum_l (map l xs')); unfold c_scale, c_add; simpl; f_equal; ring.
Qed.

Lemma c_sum_l_swap : forall {A B : Type} (f : A -> B -> C) l1 l2,
  c_sum_l (map (fun a => c_sum_l (map (fun b => f a b) l2)) l1) =
  c_sum_l (map (fun b => c_sum_l (map (fun a => f a b) l1)) l2).
Proof.
  intros A B f l1 l2. induction l1 as [| x xs IH]; simpl.
  - induction l2 as [| y ys IHy]; simpl;
      [reflexivity | rewrite <- IHy; destruct (c_sum_l _); unfold c_add, c_zero; simpl; f_equal; ring].
  - rewrite IH, <- c_sum_l_add_ext; f_equal; apply map_ext; intros b; reflexivity.
Qed.

Lemma c_sum_from1_app : forall f a b,
  c_sum_from1 f (a + b)%nat =
  c_add (c_sum_from1 f a) (c_sum_l (map (fun j => f (S a + j)%nat) (seq 0 b))).
Proof.
  intros f a. induction b as [| k IH].
  - simpl. rewrite Nat.add_0_r. destruct (c_sum_from1 f a); unfold c_add, c_zero; simpl; f_equal; ring.
  - replace (a + S k)%nat with (S (a + k))%nat by lia.
    unfold c_sum_from1 in *; cbn [c_sum]; rewrite IH.
    rewrite seq_S, map_app, c_sum_l_app; simpl.
    replace (a + k + 1)%nat with (S a + k)%nat by lia.
    destruct (c_sum (fun j => f (S j)) a),
             (c_sum_l (map (fun j => f (S a + j)%nat) (seq 0 k))),
             (f (S a + k)%nat);
      unfold c_add, c_zero; simpl; f_equal; ring.
Qed.

Lemma c_sum_from1_components : forall f N,
  fst (c_sum_from1 f N) = Rsum_nat (fun k => fst (f (S k))) N /\
  snd (c_sum_from1 f N) = Rsum_nat (fun k => snd (f (S k))) N.
Proof.
  intros f N. unfold c_sum_from1. apply c_sum_components.
Qed.

Lemma c_lim_ext : forall u v L,
  (forall n, u n = v n) -> c_lim u L -> c_lim v L.
Proof.
  intros u v L Hext [Hr Hi]; split; intros eps Heps.
  - destruct (Hr eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- Hext; exact (HN n Hn).
  - destruct (Hi eps Heps) as [N HN]; exists N; intros n Hn; rewrite <- Hext; exact (HN n Hn).
Qed.

Lemma c_lim_scale : forall (u : nat -> C) (a : R) (L : C),
  c_lim u L -> c_lim (fun N => c_scale a (u N)) (c_scale a L).
Proof.
  intros u a [L1 L2] [Hr Hi]; split; intros eps Heps.
  - destruct (Req_dec a 0) as [-> | Ha].
    + exists 0%nat. intros n _. unfold R_dist, c_scale; cbn [fst].
      rewrite !Rmult_0_l, Rminus_0_r, Rabs_R0; exact Heps.
    + assert (Ha_pos : 0 < Rabs a) by (apply Rabs_pos_lt; exact Ha).
      destruct (Hr (eps / Rabs a) ltac:(apply Rdiv_lt_0_compat; assumption)) as [N HN].
      exists N. intros n Hn. specialize (HN n Hn). unfold R_dist, c_scale in *; cbn [fst] in *.
      replace (a * fst (u n) - a * L1) with (a * (fst (u n) - L1)) by ring.
      rewrite Rabs_mult.
      apply Rlt_le_trans with (Rabs a * (eps / Rabs a)); [apply Rmult_lt_compat_l; assumption | right; field; lra].
  - destruct (Req_dec a 0) as [-> | Ha].
    + exists 0%nat. intros n _. unfold R_dist, c_scale; cbn [snd].
      rewrite !Rmult_0_l, Rminus_0_r, Rabs_R0; exact Heps.
    + assert (Ha_pos : 0 < Rabs a) by (apply Rabs_pos_lt; exact Ha).
      destruct (Hi (eps / Rabs a) ltac:(apply Rdiv_lt_0_compat; assumption)) as [N HN].
      exists N. intros n Hn. specialize (HN n Hn). unfold R_dist, c_scale in *; cbn [snd] in *.
      replace (a * snd (u n) - a * L2) with (a * (snd (u n) - L2)) by ring.
      rewrite Rabs_mult.
      apply Rlt_le_trans with (Rabs a * (eps / Rabs a)); [apply Rmult_lt_compat_l; assumption | right; field; lra].
Qed.

Lemma c_lim_scale_R_by_C : forall (u : nat -> R) (L : R) (z : C),
  Un_cv u L -> c_lim (fun n => c_scale (u n) z) (c_scale L z).
Proof.
  intros u L [xr xi] Hu; split; intros eps Heps.
  - destruct (Req_dec xr 0) as [-> | Hxr].
    + exists 0%nat; intros n _; unfold R_dist, c_scale; cbn [fst]; rewrite !Rmult_0_r, Rminus_0_r, Rabs_R0; exact Heps.
    + assert (Hxr_pos : 0 < Rabs xr) by (apply Rabs_pos_lt; exact Hxr).
      destruct (Hu (eps / Rabs xr) ltac:(apply Rdiv_lt_0_compat; assumption)) as [N HN].
      exists N; intros n Hn; specialize (HN n Hn); unfold R_dist, c_scale in *; cbn [fst] in *.
      replace (u n * xr - L * xr) with (xr * (u n - L)) by ring.
      rewrite Rabs_mult.
      apply Rlt_le_trans with (Rabs xr * (eps / Rabs xr)); [apply Rmult_lt_compat_l; assumption | right; field; lra].
  - destruct (Req_dec xi 0) as [-> | Hxi].
    + exists 0%nat; intros n _; unfold R_dist, c_scale; cbn [snd]; rewrite !Rmult_0_r, Rminus_0_r, Rabs_R0; exact Heps.
    + assert (Hxi_pos : 0 < Rabs xi) by (apply Rabs_pos_lt; exact Hxi).
      destruct (Hu (eps / Rabs xi) ltac:(apply Rdiv_lt_0_compat; assumption)) as [N HN].
      exists N; intros n Hn; specialize (HN n Hn); unfold R_dist, c_scale in *; cbn [snd] in *.
      replace (u n * xi - L * xi) with (xi * (u n - L)) by ring.
      rewrite Rabs_mult.
      apply Rlt_le_trans with (Rabs xi * (eps / Rabs xi)); [apply Rmult_lt_compat_l; assumption | right; field; lra].
Qed.

Lemma c_lim_mul_l : forall (u : nat -> C) (w L : C),
  c_lim u L -> c_lim (fun N => c_mul w (u N)) (c_mul w L).
Proof.
  intros u [w1 w2] [L1 L2] [Hr Hi].
  set (M := Rabs w1 + Rabs w2 + 1).
  assert (HM : 0 < M) by (unfold M; pose proof (Rabs_pos w1); pose proof (Rabs_pos w2); lra).
  split; intros eps Heps;
    destruct (Hr (eps / (2 * M)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N1 HN1];
    destruct (Hi (eps / (2 * M)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N2 HN2];
    exists (Nat.max N1 N2); intros n Hn;
    specialize (HN1 n ltac:(lia)); specialize (HN2 n ltac:(lia));
    unfold R_dist, c_mul in *; cbn [fst snd] in *.
  - replace (w1 * fst (u n) - w2 * snd (u n) - (w1 * L1 - w2 * L2))
      with (w1 * (fst (u n) - L1) + - (w2 * (snd (u n) - L2))) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp, !Rabs_mult.
    pose proof (Rabs_pos w1); pose proof (Rabs_pos w2);
    pose proof (Rabs_pos (fst (u n) - L1)); pose proof (Rabs_pos (snd (u n) - L2)).
    assert (He2 : 0 < eps / (2 * M)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hlt : Rabs w1 * Rabs (fst (u n) - L1) + Rabs w2 * Rabs (snd (u n) - L2) <
                  M * (eps / (2 * M)) + M * (eps / (2 * M))) by (unfold M in *; nra).
    replace (M * (eps / (2 * M)) + M * (eps / (2 * M))) with eps in Hlt by (field; lra). exact Hlt.
  - replace (w1 * snd (u n) + w2 * fst (u n) - (w1 * L2 + w2 * L1))
      with (w1 * (snd (u n) - L2) + w2 * (fst (u n) - L1)) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult.
    pose proof (Rabs_pos w1); pose proof (Rabs_pos w2);
    pose proof (Rabs_pos (fst (u n) - L1)); pose proof (Rabs_pos (snd (u n) - L2)).
    assert (He2 : 0 < eps / (2 * M)) by (apply Rdiv_lt_0_compat; lra).
    assert (Hlt : Rabs w1 * Rabs (snd (u n) - L2) + Rabs w2 * Rabs (fst (u n) - L1) <
                  M * (eps / (2 * M)) + M * (eps / (2 * M))) by (unfold M in *; nra).
    replace (M * (eps / (2 * M)) + M * (eps / (2 * M))) with eps in Hlt by (field; lra). exact Hlt.
Qed.

Lemma c_lim_list_sum : forall {A : Type} (l : list A) (f : A -> nat -> C) (L : A -> C),
  (forall a, In a l -> c_lim (f a) (L a)) ->
  c_lim (fun N => c_sum_l (map (fun a => f a N) l)) (c_sum_l (map L l)).
Proof.
  intros A l f L Hall. induction l as [| x xs IH]; simpl.
  - split; intros eps Heps; exists 0%nat; intros _ _; unfold R_dist, c_zero; cbn [fst snd]; rewrite Rminus_0_r, Rabs_R0; exact Heps.
  - apply c_lim_add; [apply Hall; left; reflexivity | apply IH; intros a Ha; apply Hall; right; exact Ha].
Qed.

Lemma one_plus_le_exp : forall x : R, 1 + x <= exp x.
Proof.
  intros x. destruct (Rtotal_order x 0) as [Hlt | [-> | Hgt]].
  - destruct (MVT_cor2 (fun u => exp u - (1 + u)) (fun u => exp u - 1) x 0 Hlt) as [c [Hc [_ Hc2]]].
    + intros u _. apply derivable_pt_lim_minus;
        [apply derivable_pt_lim_exp | intros eps Heps; exists (mkposreal 1 Rlt_0_1); intros h Hh _; replace ((1 + (u + h) - (1 + u)) / h - 1) with 0 by (field; exact Hh); rewrite Rabs_R0; exact Heps].
    + rewrite exp_0 in Hc.
      assert (Hec : exp c < 1) by (rewrite <- exp_0; apply exp_increasing; exact Hc2).
      nra.
  - rewrite exp_0; lra.
  - pose proof (exp_ineq1 x ltac:(lra)); lra.
Qed.

(** ========================================================================= *)
(** 2. TWISTED THETA SERIES theta0 & theta1: CONVERGENCE & CONTINUITY         *)
(** ========================================================================= *)

Definition theta0_partial (q : Z) (phi : Z -> R) (t : R) (N : nat) : C :=
  c_sum_from1 (fun n => c_scale (gauss_kernel (t / IZR q) (INR n))
                                (phase_char_c q phi (Z.of_nat n))) N.

Definition theta1_partial (q : Z) (phi : Z -> R) (t : R) (N : nat) : C :=
  c_sum_from1 (fun n => c_scale (INR n * gauss_kernel (t / IZR q) (INR n))
                                (phase_char_c q phi (Z.of_nat n))) N.

Lemma theta0_converges_sig : forall q phi t,
  (1 < q)%Z -> 0 < t ->
  {L : C | c_lim (theta0_partial q phi t) L}.
Proof.
  intros q phi t Hq Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Htq : 0 < t / IZR q) by (apply Rdiv_lt_0_compat; assumption).
  set (r := exp (- PI * (t / IZR q))).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hdom_re : forall k,
    Rabs (fst (c_scale (gauss_kernel (t / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))) <= r * pow r k).
  { intros k. unfold c_scale, phase_char_c; cbn [fst].
    rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel (t / IZR q) (INR (S k)))) by apply gauss_kernel_nonneg.
    pose proof (proj1 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))).
    pose proof (gauss_decay_le_geom (t / IZR q) k Htq) as Hd.
    cbn [pow] in Hd; fold r in Hd.
    pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))). nra. }
  assert (Hdom_im : forall k,
    Rabs (snd (c_scale (gauss_kernel (t / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))) <= r * pow r k).
  { intros k. unfold c_scale, phase_char_c; cbn [snd].
    rewrite Rabs_mult, (Rabs_pos_eq (gauss_kernel (t / IZR q) (INR (S k)))) by apply gauss_kernel_nonneg.
    pose proof (proj2 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))).
    pose proof (gauss_decay_le_geom (t / IZR q) k Htq) as Hd.
    cbn [pow] in Hd; fold r in Hd.
    pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))). nra. }
  destruct (Rsum_nat_converges_of_geom_dom_sig _ r r ltac:(lra) Hr0 Hr1 Hdom_re) as [Lr HLr].
  destruct (Rsum_nat_converges_of_geom_dom_sig _ r r ltac:(lra) Hr0 Hr1 Hdom_im) as [Li HLi].
  exists (Lr, Li). split.
  - intros eps Heps; destruct (HLr eps Heps) as [N HN]; exists N; intros n Hn.
    unfold theta0_partial; rewrite (proj1 (c_sum_from1_components _ n)); exact (HN n Hn).
  - intros eps Heps; destruct (HLi eps Heps) as [N HN]; exists N; intros n Hn.
    unfold theta0_partial; rewrite (proj2 (c_sum_from1_components _ n)); exact (HN n Hn).
Qed.

Lemma theta1_term_geom_dom : forall q t k,
  (1 < q)%Z -> 0 < t ->
  INR (S k) * gauss_kernel (t / IZR q) (INR (S k)) <=
  (2 * IZR q / (PI * t)) * pow (exp (- PI * (t / IZR q) / 2)) k.
Proof.
  intros q t k Hq Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Ha : 0 < PI * (t / IZR q)) by (apply Rmult_lt_0_compat; [lra | apply Rdiv_lt_0_compat; assumption]).
  unfold gauss_kernel.
  assert (Hk1 : 1 <= INR (S k)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hkk : INR (S k) <= INR (S k) * INR (S k)) by nra.
  assert (Hg_le : exp (- PI * (t / IZR q) * INR (S k) * INR (S k)) <= exp (- (PI * (t / IZR q)) * INR (S k))).
  { assert (He : - PI * (t / IZR q) * INR (S k) * INR (S k) <= - (PI * (t / IZR q)) * INR (S k)) by nra.
    destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  pose proof (exp_half_dom_linear (PI * (t / IZR q)) (INR (S k)) Ha (pos_INR (S k))) as Hlin.
  replace (2 / (PI * (t / IZR q))) with (2 * IZR q / (PI * t)) in Hlin by (field; split; lra).
  assert (Hr_le : exp (- (PI * (t / IZR q)) * INR (S k) / 2) <= pow (exp (- PI * (t / IZR q) / 2)) k).
  { rewrite pow_exp_INR, S_INR.
    left; apply exp_increasing; pose proof (pos_INR k); nra. }
  pose proof (exp_pos (- (PI * (t / IZR q)) * INR (S k) / 2)).
  assert (H0_dom : INR (S k) * exp (- PI * (t / IZR q) * INR (S k) * INR (S k)) <=
               INR (S k) * exp (- (PI * (t / IZR q)) * INR (S k)))
    by (apply Rmult_le_compat_l; [apply pos_INR | exact Hg_le]).
  assert (H2q : 0 < 2 * IZR q / (PI * t)) by (apply Rdiv_lt_0_compat; nra).
  nra.
Qed.

Lemma theta1_converges_sig : forall q phi t,
  (1 < q)%Z -> 0 < t ->
  {L : C | c_lim (theta1_partial q phi t) L}.
Proof.
  intros q phi t Hq Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  set (r2 := exp (- PI * (t / IZR q) / 2)).
  assert (Hr0 : 0 < r2) by (unfold r2; apply exp_pos).
  assert (Hr1 : r2 < 1) by (rewrite <- exp_0; unfold r2; apply exp_increasing; assert (Htq : 0 < t / IZR q) by (apply Rdiv_lt_0_compat; assumption); nra).
  set (B := 2 * IZR q / (PI * t)).
  assert (HB : 0 <= B) by (unfold B; left; apply Rdiv_lt_0_compat; nra).
  assert (Hdom_re : forall k,
    Rabs (fst (c_scale (INR (S k) * gauss_kernel (t / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))) <= B * pow r2 k).
  { intros k. unfold c_scale, phase_char_c; cbn [fst].
    rewrite Rabs_mult, Rabs_pos_eq by (pose proof (pos_INR (S k)); pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))); nra).
    pose proof (proj1 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))).
    pose proof (theta1_term_geom_dom q t k Hq Ht).
    pose proof (pos_INR (S k)). pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))).
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | exact (proj1 (phase_char_abs_le_1 q phi (Z.of_nat (S k))))] |].
    unfold B, r2 in *; lra. }
  assert (Hdom_im : forall k,
    Rabs (snd (c_scale (INR (S k) * gauss_kernel (t / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))) <= B * pow r2 k).
  { intros k. unfold c_scale, phase_char_c; cbn [snd].
    rewrite Rabs_mult, Rabs_pos_eq by (pose proof (pos_INR (S k)); pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))); nra).
    pose proof (proj2 (phase_char_abs_le_1 q phi (Z.of_nat (S k)))).
    pose proof (theta1_term_geom_dom q t k Hq Ht).
    pose proof (pos_INR (S k)). pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S k))).
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | exact (proj2 (phase_char_abs_le_1 q phi (Z.of_nat (S k))))] |].
    unfold B, r2 in *; lra. }
  destruct (Rsum_nat_converges_of_geom_dom_sig _ B r2 HB Hr0 Hr1 Hdom_re) as [Lr HLr].
  destruct (Rsum_nat_converges_of_geom_dom_sig _ B r2 HB Hr0 Hr1 Hdom_im) as [Li HLi].
  exists (Lr, Li). split.
  - intros eps Heps; destruct (HLr eps Heps) as [N HN]; exists N; intros n Hn.
    unfold theta1_partial; rewrite (proj1 (c_sum_from1_components _ n)); exact (HN n Hn).
  - intros eps Heps; destruct (HLi eps Heps) as [N HN]; exists N; intros n Hn.
    unfold theta1_partial; rewrite (proj2 (c_sum_from1_components _ n)); exact (HN n Hn).
Qed.

Definition theta0_val (q : Z) (phi : Z -> R) (t : R) : C :=
  match Z_lt_dec 1 q, Rlt_dec 0 t with
  | left Hq, left Ht => proj1_sig (theta0_converges_sig q phi t Hq Ht)
  | _, _ => c_zero
  end.

Definition theta1_val (q : Z) (phi : Z -> R) (t : R) : C :=
  match Z_lt_dec 1 q, Rlt_dec 0 t with
  | left Hq, left Ht => proj1_sig (theta1_converges_sig q phi t Hq Ht)
  | _, _ => c_zero
  end.

Lemma theta0_val_spec : forall q phi t,
  (1 < q)%Z -> 0 < t -> c_lim (theta0_partial q phi t) (theta0_val q phi t).
Proof.
  intros q phi t Hq Ht. unfold theta0_val.
  destruct (Z_lt_dec 1 q) as [Hq' |]; [| lia].
  destruct (Rlt_dec 0 t) as [Ht' |]; [| lra].
  exact (proj2_sig (theta0_converges_sig q phi t Hq' Ht')).
Qed.

Lemma theta1_val_spec : forall q phi t,
  (1 < q)%Z -> 0 < t -> c_lim (theta1_partial q phi t) (theta1_val q phi t).
Proof.
  intros q phi t Hq Ht. unfold theta1_val.
  destruct (Z_lt_dec 1 q) as [Hq' |]; [| lia].
  destruct (Rlt_dec 0 t) as [Ht' |]; [| lra].
  exact (proj2_sig (theta1_converges_sig q phi t Hq' Ht')).
Qed.

Lemma theta0_val_phi_ext : forall q phi1 phi2 t,
  (1 < q)%Z -> 0 < t ->
  (forall n, phi1 n = phi2 n) ->
  theta0_val q phi1 t = theta0_val q phi2 t.
Proof.
  intros q phi1 phi2 t Hq Ht Hext.
  apply (c_lim_unique (theta0_partial q phi1 t)).
  - exact (theta0_val_spec q phi1 t Hq Ht).
  - apply (c_lim_ext (theta0_partial q phi2 t)); [| exact (theta0_val_spec q phi2 t Hq Ht)].
    intros N. unfold theta0_partial, c_sum_from1. induction N as [| k IH]; [reflexivity |].
    cbn [c_sum]. rewrite IH. do 2 f_equal. unfold phase_char_c, phase_char_re, phase_char_im.
    rewrite !Hext. reflexivity.
Qed.

Lemma theta1_val_phi_ext : forall q phi1 phi2 t,
  (1 < q)%Z -> 0 < t ->
  (forall n, phi1 n = phi2 n) ->
  theta1_val q phi1 t = theta1_val q phi2 t.
Proof.
  intros q phi1 phi2 t Hq Ht Hext.
  apply (c_lim_unique (theta1_partial q phi1 t)).
  - exact (theta1_val_spec q phi1 t Hq Ht).
  - apply (c_lim_ext (theta1_partial q phi2 t)); [| exact (theta1_val_spec q phi2 t Hq Ht)].
    intros N. unfold theta1_partial, c_sum_from1. induction N as [| k IH]; [reflexivity |].
    cbn [c_sum]. rewrite IH. do 2 f_equal. unfold phase_char_c, phase_char_re, phase_char_im.
    rewrite !Hext. reflexivity.
Qed.

Lemma unif_geom_c_lim_cont : forall (f : R -> nat -> C) (L : R -> C) t0 B r,
  0 < t0 -> 0 <= B -> 0 < r -> r < 1 ->
  (forall u k, t0 / 2 <= u -> c_abs (c_sub (f u (S k)) (f u k)) <= B * pow r k) ->
  (forall N, continuity_pt (fun u => fst (f u N)) t0 /\ continuity_pt (fun u => snd (f u N)) t0) ->
  (forall u, t0 / 2 <= u -> c_lim (f u) (L u)) ->
  continuity_pt (fun u => fst (L u)) t0 /\ continuity_pt (fun u => snd (L u)) t0.
Proof.
  intros f L t0 B r Ht0 HB Hr0 Hr1 Hstep Hcont Hlim.
  assert (Htail : forall u N, t0 / 2 <= u ->
    Rabs (fst (L u) - fst (f u N)) <= B * pow r N / (1 - r) /\
    Rabs (snd (L u) - snd (f u N)) <= B * pow r N / (1 - r)).
  { intros u N Hu.
    assert (Hfin : forall M, (N <= M)%nat -> c_abs (c_sub (f u M) (f u N)) <= B * pow r N / (1 - r)).
    { intros M HNM.
      assert (Hsum : c_abs (c_sub (f u M) (f u N)) <=
                     B * (Rsum_nat (fun k => pow r k) M - Rsum_nat (fun k => pow r k) N)).
      { induction M as [| k IH]; [assert (N = O) by lia; subst; unfold c_sub, c_abs, c_norm2; cbn [fst snd]; rewrite !Rminus_diag_eq, !Rmult_0_l, Rplus_0_r, sqrt_0 by reflexivity; lra |].
        destruct (le_lt_dec N k) as [Hle | Hgt].
        - specialize (IH Hle).
          replace (c_sub (f u (S k)) (f u N))
            with (c_add (c_sub (f u k) (f u N)) (c_sub (f u (S k)) (f u k)))
            by (destruct (f u (S k)), (f u k), (f u N); unfold c_add, c_sub; cbn [fst snd]; f_equal; ring).
          eapply Rle_trans; [apply c_abs_triang |].
          pose proof (Hstep u k Hu). cbn [Rsum_nat]. nra.
        - assert (N = S k) by lia; subst; unfold c_sub, c_abs, c_norm2; cbn [fst snd];
            rewrite !Rminus_diag_eq, !Rmult_0_l, Rplus_0_r, sqrt_0 by reflexivity; lra. }
      eapply Rle_trans; [exact Hsum |].
      rewrite !geom_Rsum_bound by assumption.
      replace ((1 - pow r M) / (1 - r) - (1 - pow r N) / (1 - r))
        with ((pow r N - pow r M) / (1 - r)) by (field; lra).
      pose proof (pow_lt r M Hr0). assert (Hi : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
      unfold Rdiv in *.
      replace (B * pow r N * / (1 - r)) with (B * (pow r N * / (1 - r))) by ring.
      apply Rmult_le_compat_l; [exact HB | nra]. }
    pose proof (Hlim u Hu) as [Hlr Hli].
    assert (Hbd_comp : forall (g : nat -> R) gL (Hg : Un_cv g gL),
      (forall M, (N <= M)%nat -> Rabs (g M - g N) <= B * pow r N / (1 - r)) ->
      Rabs (gL - g N) <= B * pow r N / (1 - r)).
    { intros g gL Hg Hfin_g.
      set (Bd := B * pow r N / (1 - r)).
      destruct (Rle_lt_dec (Rabs (gL - g N)) Bd) as [Hle | Hgt]; [exact Hle | exfalso].
      set (e1 := (Rabs (gL - g N) - Bd) / 2).
      destruct (Hg e1 ltac:(unfold e1; lra)) as [M0 HM0].
      set (M := Nat.max N M0).
      pose proof (Hfin_g M ltac:(unfold M; lia)) as HM.
      pose proof (HM0 M ltac:(unfold M; lia)) as HM'.
      unfold R_dist in HM'; rewrite Rabs_minus_sym in HM'.
      pose proof (Rabs_triang (gL - g M) (g M - g N)) as Htr.
      replace ((gL - g M) + (g M - g N)) with (gL - g N) in Htr by ring.
      unfold e1, Bd in *; lra. }
    split.
    - apply (Hbd_comp (fun M => fst (f u M)) (fst (L u)) Hlr).
      intros M HNM. eapply Rle_trans; [| exact (Hfin M HNM)].
      exact (proj1 (c_abs_comp_le (c_sub (f u M) (f u N)))).
    - apply (Hbd_comp (fun M => snd (f u M)) (snd (L u)) Hli).
      intros M HNM. eapply Rle_trans; [| exact (Hfin M HNM)].
      exact (proj2 (c_abs_comp_le (c_sub (f u M) (f u N)))). }
  assert (Hone : forall (proj : C -> R),
    (forall N, continuity_pt (fun u => proj (f u N)) t0) ->
    (forall u N, t0 / 2 <= u -> Rabs (proj (L u) - proj (f u N)) <= B * pow r N / (1 - r)) ->
    continuity_pt (fun u => proj (L u)) t0).
  { intros proj Hcp Htl eps Heps.
    destruct (pow_lt_1_zero r ltac:(rewrite Rabs_pos_eq; lra) ((eps / 3) * (1 - r) / (B + 1))
                ltac:(apply Rdiv_lt_0_compat; nra)) as [N HN].
    assert (Htl_eps : forall u, t0 / 2 <= u -> Rabs (proj (L u) - proj (f u N)) < eps / 3).
    { intros u Hu. pose proof (Htl u N Hu) as Hb.
      pose proof (HN N ltac:(lia)) as Hrn.
      rewrite Rabs_pos_eq in Hrn by (left; apply pow_lt; exact Hr0).
      assert (Hle : B * pow r N / (1 - r) < eps / 3).
      { apply Rmult_lt_reg_r with (1 - r); [lra |].
        replace (B * pow r N / (1 - r) * (1 - r)) with (B * pow r N) by (field; lra).
        assert (H1 : B * pow r N <= (B + 1) * pow r N)
          by (pose proof (pow_lt r N Hr0); nra).
        assert (H2 : (B + 1) * pow r N < (B + 1) * ((eps / 3) * (1 - r) / (B + 1)))
          by (apply Rmult_lt_compat_l; lra).
        replace ((B + 1) * ((eps / 3) * (1 - r) / (B + 1))) with ((eps / 3) * (1 - r)) in H2 by (field; lra).
        lra. }
      lra. }
    destruct (Hcp N (eps / 3) ltac:(lra)) as [d [Hd HcontN]].
    exists (Rmin (t0 / 2) d); split; [apply Rmin_glb_lt; lra |].
    intros u [[_ Hne] Hdu]. unfold R_dist, D_x, no_cond in *.
    assert (Hu_ge : t0 / 2 <= u) by (pose proof (Rmin_l (t0 / 2) d); destruct (Rabs_def2 _ _ Hdu); lra).
    assert (Hu_d : Rabs (u - t0) < d) by (apply Rlt_le_trans with (Rmin (t0 / 2) d); [exact Hdu | apply Rmin_r]).
    pose proof (HcontN u (conj (conj I Hne) Hu_d)) as Hfn.
    cbn in Hfn; unfold R_dist in Hfn.
    pose proof (Htl_eps u Hu_ge) as Htu.
    pose proof (Htl_eps t0 ltac:(lra)) as Htt.
    change (Rabs (proj (L u) - proj (L t0)) < eps).
    replace (proj (L u) - proj (L t0))
      with ((proj (L u) - proj (f u N)) + (proj (f u N) - proj (f t0 N)) + - (proj (L t0) - proj (f t0 N))) by ring.
    pose proof (Rabs_triang ((proj (L u) - proj (f u N)) + (proj (f u N) - proj (f t0 N))) (- (proj (L t0) - proj (f t0 N)))).
    pose proof (Rabs_triang (proj (L u) - proj (f u N)) (proj (f u N) - proj (f t0 N))).
    rewrite Rabs_Ropp in *; lra. }
  split;
    [apply (Hone fst (fun N => proj1 (Hcont N)) (fun u N Hu => proj1 (Htail u N Hu)))
    | apply (Hone snd (fun N => proj2 (Hcont N)) (fun u N Hu => proj2 (Htail u N Hu)))].
Qed.

Lemma gauss_kernel_t_cont : forall c x t0,
  continuity_pt (fun u => gauss_kernel (u / c) x) t0.
Proof.
  intros c x t0. unfold gauss_kernel.
  apply (continuity_pt_comp (fun u => - PI * (u / c) * x * x) exp t0).
  - apply derivable_continuous_pt; exists (- PI * x * x / c).
    intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
    destruct (Req_dec c 0) as [-> | Hc].
    + replace ((- PI * ((t0 + h) / 0) * x * x - - PI * (t0 / 0) * x * x) / h - - PI * x * x / 0)
        with 0 by (unfold Rdiv; rewrite Rinv_0; ring).
      rewrite Rabs_R0; exact Heps.
    + replace ((- PI * ((t0 + h) / c) * x * x - - PI * (t0 / c) * x * x) / h - - PI * x * x / c)
        with 0 by (field; split; assumption).
      rewrite Rabs_R0; exact Heps.
  - apply derivable_continuous_pt; eexists; apply derivable_pt_lim_exp.
Qed.

Theorem theta0_val_cont : forall q phi t0,
  (1 < q)%Z -> 0 < t0 ->
  continuity_pt (fun u => fst (theta0_val q phi u)) t0 /\
  continuity_pt (fun u => snd (theta0_val q phi u)) t0.
Proof.
  intros q phi t0 Hq Ht0.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  set (r := exp (- PI * (t0 / 2 / IZR q))).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; assert (Htq : 0 < t0 / 2 / IZR q) by (apply Rdiv_lt_0_compat; lra); nra).
  apply (unif_geom_c_lim_cont (fun u N => theta0_partial q phi u N) (theta0_val q phi) t0 1 r
           Ht0 ltac:(lra) Hr0 Hr1).
  - intros u k Hu.
    replace (c_sub (theta0_partial q phi u (S k)) (theta0_partial q phi u k))
      with (c_scale (gauss_kernel (u / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))
      by (unfold theta0_partial, c_sum_from1; cbn [c_sum];
          destruct (c_sum (fun j => c_scale (gauss_kernel (u / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k),
                   (c_scale (gauss_kernel (u / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))));
          unfold c_add, c_sub; simpl; f_equal; ring).
    rewrite c_abs_scale, Rabs_pos_eq by apply gauss_kernel_nonneg.
    assert (Hc1 : c_abs (phase_char_c q phi (Z.of_nat (S k))) <= 1).
    { unfold phase_char_c, phase_char_re, phase_char_im, c_abs, c_norm2; cbn [fst snd].
      destruct (Z.eqb (Z.gcd (Z.of_nat (S k)) q) 1%Z).
      - rewrite ccx_unit_re, ccx_unit_im.
        pose proof (sin2_cos2 (phi (Z.of_nat (S k)))) as Hsc; unfold Rsqr in Hsc.
        replace (cos (phi (Z.of_nat (S k))) * cos (phi (Z.of_nat (S k))) +
                 sin (phi (Z.of_nat (S k))) * sin (phi (Z.of_nat (S k)))) with 1 by lra.
        rewrite sqrt_1; lra.
      - replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra. }
    assert (Huq : 0 < u / IZR q) by (apply Rdiv_lt_0_compat; lra).
    pose proof (gauss_decay_le_geom (u / IZR q) k Huq) as Hd.
    assert (Hpow : pow (exp (- PI * (u / IZR q))) (S k) <= pow r k).
    { cbn [pow].
      assert (Heu : exp (- PI * (u / IZR q)) <= r).
      { unfold r. destruct Hu as [Hl | <-]; [left; apply exp_increasing; assert (Hlt_in : t0 / 2 / IZR q < u / IZR q) by (unfold Rdiv; apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HqR | exact Hl]); nra | right; reflexivity]. }
      assert (Hpk : pow (exp (- PI * (u / IZR q))) k <= pow r k).
      { clear - Heu; induction k as [| m IH]; cbn [pow]; [lra |].
        pose proof (exp_pos (- PI * (u / IZR q))).
        pose proof (pow_le (exp (- PI * (u / IZR q))) m ltac:(left; apply exp_pos)).
        pose proof (pow_le r m ltac:(unfold r; left; apply exp_pos)). nra. }
      pose proof (exp_pos (- PI * (u / IZR q))). pose proof (pow_le r k ltac:(left; exact Hr0)). nra. }
    pose proof (gauss_kernel_nonneg (u / IZR q) (INR (S k))).
    assert (Hc0 : 0 <= c_abs (phase_char_c q phi (Z.of_nat (S k)))) by (unfold c_abs; apply sqrt_pos).
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | exact Hc1] |].
    rewrite Rmult_1_r. eapply Rle_trans; [exact Hd |]. nra.
  - intros N. induction N as [| k [IHr IHi]].
    + split; apply continuity_pt_const; intros x y; reflexivity.
    + unfold theta0_partial, c_sum_from1 in *; cbn [c_sum]; unfold c_add, c_scale; cbn [fst snd].
      split; apply continuity_pt_plus;
        [exact IHr
        | apply continuity_pt_mult; [apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]
        | exact IHi
        | apply continuity_pt_mult; [apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]].
  - intros u Hu. apply theta0_val_spec; [exact Hq | lra].
Qed.

Theorem theta1_val_cont : forall q phi t0,
  (1 < q)%Z -> 0 < t0 ->
  continuity_pt (fun u => fst (theta1_val q phi u)) t0 /\
  continuity_pt (fun u => snd (theta1_val q phi u)) t0.
Proof.
  intros q phi t0 Hq Ht0.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  set (r2 := exp (- PI * (t0 / 2 / IZR q) / 2)).
  assert (Hr0 : 0 < r2) by (unfold r2; apply exp_pos).
  assert (Hr1 : r2 < 1) by (rewrite <- exp_0; unfold r2; apply exp_increasing; assert (Htq : 0 < t0 / 2 / IZR q) by (apply Rdiv_lt_0_compat; lra); nra).
  set (B := 2 * IZR q / (PI * (t0 / 2))).
  assert (HB : 0 <= B) by (unfold B; left; apply Rdiv_lt_0_compat; nra).
  apply (unif_geom_c_lim_cont (fun u N => theta1_partial q phi u N) (theta1_val q phi) t0 B r2
           Ht0 HB Hr0 Hr1).
  - intros u k Hu.
    replace (c_sub (theta1_partial q phi u (S k)) (theta1_partial q phi u k))
      with (c_scale (INR (S k) * gauss_kernel (u / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))))
      by (unfold theta1_partial, c_sum_from1; cbn [c_sum];
          destruct (c_sum (fun j => c_scale (INR (S j) * gauss_kernel (u / IZR q) (INR (S j))) (phase_char_c q phi (Z.of_nat (S j)))) k),
                   (c_scale (INR (S k) * gauss_kernel (u / IZR q) (INR (S k))) (phase_char_c q phi (Z.of_nat (S k))));
          unfold c_add, c_sub; simpl; f_equal; ring).
    rewrite c_abs_scale, Rabs_pos_eq by (pose proof (pos_INR (S k)); pose proof (gauss_kernel_nonneg (u / IZR q) (INR (S k))); nra).
    assert (Hc1 : c_abs (phase_char_c q phi (Z.of_nat (S k))) <= 1).
    { unfold phase_char_c, phase_char_re, phase_char_im, c_abs, c_norm2; cbn [fst snd].
      destruct (Z.eqb (Z.gcd (Z.of_nat (S k)) q) 1%Z).
      - rewrite ccx_unit_re, ccx_unit_im.
        pose proof (sin2_cos2 (phi (Z.of_nat (S k)))) as Hsc; unfold Rsqr in Hsc.
        replace (cos (phi (Z.of_nat (S k))) * cos (phi (Z.of_nat (S k))) +
                 sin (phi (Z.of_nat (S k))) * sin (phi (Z.of_nat (S k)))) with 1 by lra.
        rewrite sqrt_1; lra.
      - replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; lra. }
    pose proof (theta1_term_geom_dom q u k Hq ltac:(lra)) as Hd.
    assert (HB_le : 2 * IZR q / (PI * u) <= B).
    { unfold B, Rdiv. apply Rmult_le_compat_l; [lra |]. apply Rinv_le_contravar; nra. }
    assert (Hp_le : pow (exp (- PI * (u / IZR q) / 2)) k <= pow r2 k).
    { assert (Heu : exp (- PI * (u / IZR q) / 2) <= r2).
      { unfold r2. destruct Hu as [Hl | <-]; [left; apply exp_increasing; assert (Hlt_in : t0 / 2 / IZR q < u / IZR q) by (unfold Rdiv; apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HqR | exact Hl]); nra | right; reflexivity]. }
      clear - Heu; induction k as [| m IH]; cbn [pow]; [lra |].
      pose proof (exp_pos (- PI * (u / IZR q) / 2)).
      pose proof (pow_le (exp (- PI * (u / IZR q) / 2)) m ltac:(left; apply exp_pos)).
      pose proof (pow_le r2 m ltac:(unfold r2; left; apply exp_pos)). nra. }
    pose proof (pow_le (exp (- PI * (u / IZR q) / 2)) k ltac:(left; apply exp_pos)).
    pose proof (pow_le r2 k ltac:(left; exact Hr0)).
    assert (HB_pos : 0 < 2 * IZR q / (PI * u)) by (apply Rdiv_lt_0_compat; nra).
    pose proof (pos_INR (S k)). pose proof (gauss_kernel_nonneg (u / IZR q) (INR (S k))).
    assert (Hc0 : 0 <= c_abs (phase_char_c q phi (Z.of_nat (S k)))) by (unfold c_abs; apply sqrt_pos).
    eapply Rle_trans; [apply Rmult_le_compat_l; [nra | exact Hc1] |].
    rewrite Rmult_1_r. eapply Rle_trans; [exact Hd |]. nra.
  - intros N. induction N as [| k [IHr IHi]].
    + split; apply continuity_pt_const; intros x y; reflexivity.
    + unfold theta1_partial, c_sum_from1 in *; cbn [c_sum]; unfold c_add, c_scale; cbn [fst snd].
      split; apply continuity_pt_plus;
        [exact IHr
        | apply continuity_pt_mult; [apply continuity_pt_scal; apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]
        | exact IHi
        | apply continuity_pt_mult; [apply continuity_pt_scal; apply gauss_kernel_t_cont | apply continuity_pt_const; intros x y; reflexivity]].
  - intros u Hu. apply theta1_val_spec; [exact Hq | lra].
Qed.
