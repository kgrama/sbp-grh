(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87ao2b_TwistedThetaBounds.v — Uniform Abel-Summation Tail Bounds &
    Root Numbers for Primitive Characters
    (P87 composed analysis series, strictly below P108/P117).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms,
    zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Rseries SeqProp MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine N11_GaussianLine
                        N15_VonMangoldtLine N19_ResidueModLine N26_ComplexPrimitiveLine
                        P00R_CylinderEquivalence P85f_ComplexDirichlet
                        P85h1_HeatKernelC1 P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder P87an1_ComplexPrimitiveCylCore
                        P87ao1b_PrimitiveGaussSums.
From SBP Require Export P87ao2a_TwistedThetaCore.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ABEL-SUMMATION TAIL BOUNDS FOR ALL t > 0 AND ALL N                     *)
(** ========================================================================= *)

Lemma phase_char_partial_sum_bound : forall q phi M,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  c_abs (c_sum_from1 (fun n => phase_char_c q phi (Z.of_nat n)) M) <= IZR q.
Proof.
  intros q phi M Hq Hprim.
  assert (Heq : c_sum_from1 (fun n => phase_char_c q phi (Z.of_nat n)) M =
                char_sum (phase_char_cyl q phi) M).
  { unfold char_sum, c_sum_from1. induction M as [| k IH]; [reflexivity |].
    cbn [c_sum]. rewrite IH, phase_char_cyl_decode; reflexivity. }
  rewrite Heq.
  pose proof (primitive_gt1_is_nonprincipal q phi Hq Hprim) as Hnp.
  pose proof (phase_char_cyl_is_dirichlet q phi (proj1 Hprim)) as Hchi.
  pose proof (phase_char_cyl_period_sum_zero q phi Hq Hnp) as Hper0.
  pose proof (char_sum_bounded (Z.to_nat q) (phase_char_cyl q phi) Hchi Hper0 M) as Hbd.
  rewrite INR_IZR_INZ, Z2Nat.id in Hbd by lia. exact Hbd.
Qed.

Lemma c_abel_tail_id : forall (a : nat -> C) (w : nat -> R) (N K : nat),
  (N <= K)%nat ->
  let Ssum := fun n => c_sum_from1 a n in
  let T := fun n => c_sub (Ssum n) (Ssum N) in
  c_sub (c_sum_from1 (fun n => c_scale (w n) (a n)) K)
        (c_sum_from1 (fun n => c_scale (w n) (a n)) N) =
  c_add (c_scale (w K) (T K))
        (c_sum_l (map (fun n => c_scale (w n - w (S n)) (T n)) (seq (S N) (K - S N)))).
Proof.
  intros a w N K HNK Ssum T.
  induction K as [| k IH].
  - assert (N = O) by lia; subst; simpl.
    unfold T, Ssum, c_sum_from1, c_sub, c_scale, c_add, c_zero; simpl; f_equal; ring.
  - destruct (le_lt_dec (S N) k) as [Hsn | Hlt].
    + assert (HkN : (N <= k)%nat) by lia.
      specialize (IH HkN).
      replace (S k - S N)%nat with (S (k - S N))%nat by lia.
      rewrite seq_S. replace (S N + (k - S N))%nat with k by lia.
      rewrite map_app, c_sum_l_app. cbn [map c_sum_l].
      unfold c_sum_from1 in *.
      replace (c_sub (c_sum (fun n => c_scale (w (S n)) (a (S n))) (S k))
                     (c_sum (fun n => c_scale (w (S n)) (a (S n))) N))
        with (c_add (c_sub (c_sum (fun n => c_scale (w (S n)) (a (S n))) k)
                           (c_sum (fun n => c_scale (w (S n)) (a (S n))) N))
                    (c_scale (w (S k)) (a (S k))))
        by (cbn [c_sum]; destruct (c_sum (fun n => c_scale (w (S n)) (a (S n))) k),
                                  (c_sum (fun n => c_scale (w (S n)) (a (S n))) N),
                                  (c_scale (w (S k)) (a (S k)));
            unfold c_add, c_sub; simpl; f_equal; ring).
      rewrite IH.
      assert (Ha : a (S k) = c_sub (T (S k)) (T k)).
      { unfold T, Ssum, c_sum_from1; cbn [c_sum];
          destruct (c_sum (fun n => a (S n)) k), (a (S k)), (c_sum (fun n => a (S n)) N);
          unfold c_add, c_sub; simpl; f_equal; ring. }
      rewrite Ha.
      destruct (T k) as [tk1 tk2], (T (S k)) as [tsk1 tsk2],
               (c_sum_l (map (fun n => c_scale (w n - w (S n)) (T n)) (seq (S N) (k - S N)))) as [sl1 sl2].
      unfold c_scale, c_add, c_sub, c_zero; cbn [fst snd]; f_equal; ring.
    + assert (Hk_eq : k = N \/ S k = N) by lia.
      destruct Hk_eq as [-> | Hsk].
      * replace (S N - S N)%nat with O by lia; simpl.
        unfold T, Ssum, c_sum_from1; cbn [c_sum].
        destruct (c_sum (fun n => c_scale (w (S n)) (a (S n))) N),
                 (c_sum (fun n => a (S n)) N), (a (S N));
          unfold c_scale, c_add, c_sub, c_zero; simpl; f_equal; ring.
      * subst N. replace (S k - S (S k))%nat with O by lia; simpl.
        unfold T, c_sub, c_scale, c_add, c_zero.
        destruct (Ssum (S k)); cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_abel_tail_bound : forall q phi (w : nat -> R) N K,
  (1 < q)%Z -> is_primitive_phase_char q phi -> (N <= K)%nat ->
  c_abs (c_sub (c_sum_from1 (fun n => c_scale (w n) (phase_char_c q phi (Z.of_nat n))) K)
               (c_sum_from1 (fun n => c_scale (w n) (phase_char_c q phi (Z.of_nat n))) N)) <=
  2 * IZR q * (Rabs (w K) + Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq (S N) (K - S N)))).
Proof.
  intros q phi w N K Hq Hprim HNK.
  rewrite (c_abel_tail_id (fun n => phase_char_c q phi (Z.of_nat n)) w N K HNK).
  set (Ssum := fun n => c_sum_from1 (fun m => phase_char_c q phi (Z.of_nat m)) n).
  set (T := fun n => c_sub (Ssum n) (Ssum N)).
  assert (HT_bd : forall n, c_abs (T n) <= 2 * IZR q).
  { intros n. unfold T.
    replace (c_sub (Ssum n) (Ssum N)) with (c_add (Ssum n) (c_scale (-1) (Ssum N)))
      by (destruct (Ssum n), (Ssum N); unfold c_sub, c_add, c_scale; simpl; f_equal; ring).
    eapply Rle_trans; [apply c_abs_triang |].
    rewrite c_abs_scale.
    replace (Rabs (-1)) with 1 by (unfold Rabs; destruct (Rcase_abs (-1)); lra).
    rewrite Rmult_1_l.
    pose proof (phase_char_partial_sum_bound q phi n Hq Hprim).
    pose proof (phase_char_partial_sum_bound q phi N Hq Hprim).
    unfold Ssum. lra. }
  eapply Rle_trans; [apply c_abs_triang |].
  rewrite c_abs_scale.
  assert (Hsum_bd : c_abs (c_sum_l (map (fun n => c_scale (w n - w (S n)) (T n)) (seq (S N) (K - S N)))) <=
                    2 * IZR q * Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq (S N) (K - S N)))).
  { eapply Rle_trans; [apply c_sum_l_triangle |].
    rewrite map_map.
    assert (Hterm : forall l,
      Rsum_l (map (fun x => c_abs (c_scale (w x - w (S x)) (T x))) l) <=
      2 * IZR q * Rsum_l (map (fun x => Rabs (w x - w (S x))) l)).
    { clear - HT_bd; induction l as [| n ns IH]; simpl; [lra |].
      rewrite c_abs_scale.
      pose proof (HT_bd n); pose proof (Rabs_pos (w n - w (S n))); nra. }
    apply Hterm. }
  unfold T, Ssum in *.
  pose proof (HT_bd K); pose proof (Rabs_pos (w K)); nra.
Qed.

Lemma Rsum_l_nonneg_diff_telescope : forall (w : nat -> R) a b,
  (a <= b)%nat ->
  (forall n, (a <= n < b)%nat -> w (S n) <= w n) ->
  Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq a (b - a))) = w a - w b.
Proof.
  intros w a b Hab Hdec.
  induction b as [| k IH].
  - assert (a = O) by lia; subst; simpl; ring.
  - destruct (le_lt_dec a k) as [Hle | Hgt].
    + replace (S k - a)%nat with (S (k - a))%nat by lia.
      rewrite seq_S, map_app, Rsum_l_app; simpl.
      replace (a + (k - a))%nat with k by lia.
      rewrite IH by (exact Hle || (intros n Hn; apply Hdec; lia)).
      pose proof (Hdec k ltac:(lia)).
      rewrite Rabs_pos_eq by lra; ring.
    + assert (a = S k) by lia; subst.
      replace (S k - S k)%nat with O by lia; simpl; ring.
Qed.

Lemma c_tail_from_fin : forall (P : nat -> C) L Bd N,
  c_lim P L ->
  (forall K, (N <= K)%nat -> c_abs (c_sub (P K) (P N)) <= Bd) ->
  c_abs (c_sub L (P N)) <= Bd.
Proof.
  intros P L Bd N [Hlr Hli] Hfin.
  destruct (Rle_lt_dec (c_abs (c_sub L (P N))) Bd) as [Hle | Hgt]; [exact Hle | exfalso].
  set (eps := (c_abs (c_sub L (P N)) - Bd) / 2).
  destruct (Hlr (eps / 2) ltac:(unfold eps; lra)) as [K1 HK1].
  destruct (Hli (eps / 2) ltac:(unfold eps; lra)) as [K2 HK2].
  set (K := Nat.max N (Nat.max K1 K2)).
  pose proof (Hfin K ltac:(unfold K; lia)) as Hfk.
  pose proof (HK1 K ltac:(unfold K; lia)) as H1.
  pose proof (HK2 K ltac:(unfold K; lia)) as H2.
  assert (HlimK : c_abs (c_sub L (P K)) < eps).
  { eapply Rle_lt_trans; [apply c_abs_le_re_im |].
    unfold R_dist, c_sub in *; cbn [fst snd] in *.
    rewrite Rabs_minus_sym in H1, H2. lra. }
  assert (Htri : c_abs (c_sub L (P N)) <= c_abs (c_sub L (P K)) + c_abs (c_sub (P K) (P N))).
  { replace (c_sub L (P N)) with (c_add (c_sub L (P K)) (c_sub (P K) (P N)))
      by (destruct L, (P K), (P N); unfold c_add, c_sub; simpl; f_equal; ring).
    apply c_abs_triang. }
  unfold eps in *; lra.
Qed.

Theorem theta0_tail_bound : forall q phi t N,
  (1 < q)%Z -> is_primitive_phase_char q phi -> 0 < t ->
  c_abs (c_sub (theta0_val q phi t) (theta0_partial q phi t N)) <=
  2 * IZR q * gauss_kernel (t / IZR q) (INR (S N)).
Proof.
  intros q phi t N Hq Hprim Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Htq : 0 < t / IZR q) by (apply Rdiv_lt_0_compat; assumption).
  set (w := fun n => gauss_kernel (t / IZR q) (INR n)).
  apply (c_tail_from_fin (theta0_partial q phi t) (theta0_val q phi t)
           (2 * IZR q * w (S N)) N (theta0_val_spec q phi t Hq Ht)).
  intros K HNK.
  assert (HBd_nn : 0 <= 2 * IZR q * w (S N))
    by (unfold w; pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S N))); nra).
  destruct (le_lt_dec (S N) K) as [Hsn | Hlt];
    [| assert (K = N) by lia; subst;
       unfold c_sub, c_abs, c_norm2; cbn [fst snd];
       rewrite !Rminus_diag_eq by reflexivity;
       replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; exact HBd_nn].
  eapply Rle_trans; [apply (c_abel_tail_bound q phi w N K Hq Hprim HNK) |].
  rewrite Rsum_l_nonneg_diff_telescope; [rewrite (Rabs_pos_eq (w K)) by (unfold w; apply gauss_kernel_nonneg); lra | exact Hsn |].
  intros n Hn. unfold w, gauss_kernel.
  assert (Hle : INR n <= INR (S n)) by (rewrite S_INR; lra).
  pose proof (pos_INR n).
  assert (Hc : 0 < PI * (t / IZR q)) by nra.
  assert (Hsq : INR n * INR n <= INR (S n) * INR (S n)) by nra.
  assert (He : - PI * (t / IZR q) * INR (S n) * INR (S n) <= - PI * (t / IZR q) * INR n * INR n).
  { replace (- PI * (t / IZR q) * INR (S n) * INR (S n)) with (- (PI * (t / IZR q)) * (INR (S n) * INR (S n))) by ring.
    replace (- PI * (t / IZR q) * INR n * INR n) with (- (PI * (t / IZR q)) * (INR n * INR n)) by ring.
    nra. }
  destruct He as [Hl | ->]; [left; apply exp_increasing; exact Hl | right; reflexivity].
Qed.

Lemma h_gauss_lin_upper : forall c u,
  0 < c -> 0 <= u -> u * exp (- c * u * u) <= / sqrt (2 * c).
Proof.
  intros c u Hc Hu.
  assert (Hc2 : 0 < 2 * c) by lra.
  assert (Hsq : 0 < sqrt (2 * c)) by (apply sqrt_lt_R0; exact Hc2).
  pose proof (one_plus_le_exp (2 * c * u * u)) as Hex.
  assert (Hsq_le : (u * exp (- c * u * u)) * (u * exp (- c * u * u)) <= (/ sqrt (2 * c)) * (/ sqrt (2 * c))).
  { replace ((u * exp (- c * u * u)) * (u * exp (- c * u * u)))
      with ((2 * c * u * u) * exp (- (2 * c * u * u)) * / (2 * c)).
    - rewrite <- Rinv_mult, sqrt_sqrt by lra.
      assert (Hinv : (2 * c * u * u) * exp (- (2 * c * u * u)) <= 1).
      { rewrite exp_Ropp.
        apply Rmult_le_reg_r with (exp (2 * c * u * u)); [apply exp_pos |].
        rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by (pose proof (exp_pos (2 * c * u * u)); lra).
        nra. }
      assert (Hi : 0 < / (2 * c)) by (apply Rinv_0_lt_compat; lra). nra.
    - replace (- (2 * c * u * u)) with (- c * u * u + - c * u * u) by ring.
      rewrite exp_plus; field; lra. }
  pose proof (exp_pos (- c * u * u)).
  apply Rsqr_incr_0; [exact Hsq_le | nra | left; apply Rinv_0_lt_compat; exact Hsq].
Qed.

Lemma h_gauss_lin_mono : forall c a b,
  0 < c -> 0 <= a -> a <= b ->
  ((2 * c * b * b <= 1 -> a * exp (- c * a * a) <= b * exp (- c * b * b)) /\
   (1 <= 2 * c * a * a -> b * exp (- c * b * b) <= a * exp (- c * a * a))).
Proof.
  intros c a b Hc Ha Hab.
  assert (Hderiv : forall u,
    derivable_pt_lim (fun x => x * exp (- c * x * x)) u ((1 - 2 * c * u * u) * exp (- c * u * u))).
  { intros u.
    assert (He : derivable_pt_lim (fun x => exp (- c * x * x)) u (exp (- c * u * u) * (- 2 * c * u))).
    { apply (derivable_pt_lim_comp (fun x => - c * x * x) exp u); [| apply derivable_pt_lim_exp].
      assert (Hm := derivable_pt_lim_mult (fun x => x) (fun x => x) u 1 1
                     (derivable_pt_lim_id u) (derivable_pt_lim_id u)).
      intros eps Heps; destruct (Hm (eps / c) ltac:(apply Rdiv_lt_0_compat; assumption)) as [d Hd].
      exists d; intros h Hh Hhd; specialize (Hd h Hh Hhd).
      replace ((- c * (u + h) * (u + h) - - c * u * u) / h - - 2 * c * u)
        with (- c * (((u + h) * (u + h) - u * u) / h - (1 * u + u * 1))) by (field; exact Hh).
      rewrite Rabs_mult, Rabs_Ropp, (Rabs_pos_eq c) by lra.
      apply Rlt_le_trans with (c * (eps / c)); [apply Rmult_lt_compat_l; assumption | right; field; lra]. }
    assert (Hm := derivable_pt_lim_mult (fun x => x) (fun x => exp (- c * x * x)) u 1 _
                    (derivable_pt_lim_id u) He).
    intros eps Heps; destruct (Hm eps Heps) as [d Hd]; exists d; intros h Hh Hhd.
    replace ((1 - 2 * c * u * u) * exp (- c * u * u))
      with (1 * exp (- c * u * u) + u * (exp (- c * u * u) * (- 2 * c * u))) by ring.
    apply Hd; assumption. }
  destruct Hab as [Hlt | ->]; [| split; intros _; lra].
  destruct (MVT_cor2 (fun x => x * exp (- c * x * x))
              (fun x => (1 - 2 * c * x * x) * exp (- c * x * x)) a b Hlt
              (fun u _ => Hderiv u)) as [z [Hz [Hz1 Hz2]]].
  pose proof (exp_pos (- c * z * z)).
  split; intros Hcond.
  - assert (Hz_sq : z * z <= b * b) by nra.
    assert (H1m : 0 <= 1 - 2 * c * z * z) by nra.
    assert (H2 : 0 <= (1 - 2 * c * z * z) * exp (- c * z * z)) by nra.
    assert (Hmul : 0 <= (b - a) * ((1 - 2 * c * z * z) * exp (- c * z * z))) by nra.
    lra.
  - assert (Hz_sq : a * a <= z * z) by nra.
    assert (H1m : 1 - 2 * c * z * z <= 0) by nra.
    assert (H2 : (1 - 2 * c * z * z) * exp (- c * z * z) <= 0) by nra.
    assert (Hmul : (b - a) * ((1 - 2 * c * z * z) * exp (- c * z * z)) <= 0) by nra.
    lra.
Qed.

Theorem theta1_tail_bound : forall q phi t N,
  (1 < q)%Z -> is_primitive_phase_char q phi -> 0 < t ->
  c_abs (c_sub (theta1_val q phi t) (theta1_partial q phi t N)) <=
    2 * IZR q * INR (S N) * gauss_kernel (t / IZR q) (INR (S N)) +
    16 * IZR q * sqrt (IZR q / (2 * PI)) * (/ sqrt t) * gauss_kernel (t / IZR q) (INR (S N)).
Proof.
  intros q phi t N Hq Hprim Ht.
  pose proof PI_RGT_0.
  assert (HqR : 0 < IZR q) by (apply IZR_lt; lia).
  set (c := PI * (t / IZR q)).
  assert (Hc : 0 < c) by (unfold c; apply Rmult_lt_0_compat; [lra | apply Rdiv_lt_0_compat; assumption]).
  set (w := fun n => INR n * gauss_kernel (t / IZR q) (INR n)).
  assert (Hw_eq : forall n, w n = INR n * exp (- c * INR n * INR n))
    by (intros n; unfold w, gauss_kernel, c; f_equal; f_equal; ring).
  set (u0 := / sqrt (2 * c)).
  assert (Hu0_pos : 0 < u0) by (unfold u0; apply Rinv_0_lt_compat, sqrt_lt_R0; lra).
  assert (Hu0_sq : 2 * c * u0 * u0 = 1).
  { unfold u0. replace (2 * c * / sqrt (2 * c) * / sqrt (2 * c)) with (2 * c * / (sqrt (2 * c) * sqrt (2 * c)))
      by (field; pose proof (sqrt_lt_R0 (2 * c) ltac:(lra)); lra).
    rewrite sqrt_sqrt by lra; field; lra. }
  assert (Hw_u0 : forall n, w n <= u0)
    by (intros n; rewrite Hw_eq; apply h_gauss_lin_upper; [exact Hc | apply pos_INR]).
  assert (Hw_nn : forall n, 0 <= w n)
    by (intros n; unfold w; pose proof (pos_INR n); pose proof (gauss_kernel_nonneg (t / IZR q) (INR n)); nra).
  set (Bd := 2 * IZR q * INR (S N) * gauss_kernel (t / IZR q) (INR (S N)) +
             16 * IZR q * sqrt (IZR q / (2 * PI)) * (/ sqrt t) * gauss_kernel (t / IZR q) (INR (S N))).
  apply (c_tail_from_fin (theta1_partial q phi t) (theta1_val q phi t) Bd N
           (theta1_val_spec q phi t Hq Ht)).
  intros K HNK.
  assert (HBd_nn : 0 <= Bd).
  { unfold Bd.
    pose proof (pos_INR (S N)); pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S N))).
    pose proof (sqrt_pos (IZR q / (2 * PI))); pose proof (Rinv_0_lt_compat (sqrt t) (sqrt_lt_R0 t Ht)).
    apply Rplus_le_le_0_compat; repeat apply Rmult_le_pos; lra. }
  destruct (le_lt_dec (S N) K) as [Hsn | Hlt];
    [| assert (K = N) by lia; subst;
       unfold c_sub, c_abs, c_norm2; cbn [fst snd];
       rewrite !Rminus_diag_eq by reflexivity;
       replace (0 * 0 + 0 * 0) with 0 by ring; rewrite sqrt_0; exact HBd_nn].
  eapply Rle_trans; [apply (c_abel_tail_bound q phi w N K Hq Hprim HNK) |].
  destruct (Rle_lt_dec 1 (2 * c * INR (S N) * INR (S N))) as [Hdec_case | Hsplit_case].
  - assert (Hw_dec : forall a b, (S N <= a <= b)%nat -> w b <= w a).
    { intros a b [Ha Hab]. rewrite !Hw_eq.
      apply (proj2 (h_gauss_lin_mono c (INR a) (INR b) Hc (pos_INR a) (le_INR _ _ Hab))).
      assert (Hna : INR (S N) <= INR a) by (apply le_INR; exact Ha).
      pose proof (pos_INR (S N)).
      eapply Rle_trans; [exact Hdec_case |].
      replace (2 * c * INR (S N) * INR (S N)) with (2 * c * (INR (S N) * INR (S N))) by ring.
      replace (2 * c * INR a * INR a) with (2 * c * (INR a * INR a)) by ring.
      apply Rmult_le_compat_l; [lra | nra]. }
    rewrite Rsum_l_nonneg_diff_telescope; [| exact Hsn | intros n Hn; apply Hw_dec; lia].
    rewrite Rabs_pos_eq by apply Hw_nn.
    assert (H2sn : 2 * IZR q * (w K + (w (S N) - w K)) = 2 * IZR q * INR (S N) * gauss_kernel (t / IZR q) (INR (S N)))
      by (unfold w; ring).
    rewrite H2sn.
    assert (Htail_nn : 0 <= 16 * IZR q * sqrt (IZR q / (2 * PI)) * (/ sqrt t) * gauss_kernel (t / IZR q) (INR (S N))).
    { pose proof (sqrt_pos (IZR q / (2 * PI))).
      pose proof (Rinv_0_lt_compat (sqrt t) (sqrt_lt_R0 t Ht)).
      pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S N))).
      repeat apply Rmult_le_pos; lra. }
    unfold Bd; lra.
  - set (k0 := Z.to_nat (Int_part u0)).
    destruct (base_Int_part u0) as [Hip1 Hip2].
    assert (Hk0_gt1 : (-1 < Int_part u0)%Z) by (apply lt_IZR; simpl; lra).
    assert (Hk0_nn : (0 <= Int_part u0)%Z) by lia.
    assert (Hk0_le : INR k0 <= u0) by (unfold k0; rewrite INR_IZR_INZ, Z2Nat.id by exact Hk0_nn; lra).
    assert (Hk0_gt : u0 < INR (S k0)) by (unfold k0; rewrite S_INR, INR_IZR_INZ, Z2Nat.id by exact Hk0_nn; lra).
    assert (Hinc_sum : forall a b, (a <= b <= k0)%nat ->
      Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq a (b - a))) <= u0).
    { intros a b [Hab Hbk0].
      assert (Hinc : forall n, (a <= n < b)%nat -> w n <= w (S n)).
      { intros n Hn. rewrite !Hw_eq.
        apply (proj1 (h_gauss_lin_mono c (INR n) (INR (S n)) Hc (pos_INR n) (le_INR n (S n) ltac:(lia)))).
        assert (Hsn_le : INR (S n) <= u0) by (apply Rle_trans with (INR k0); [apply le_INR; lia | exact Hk0_le]).
        pose proof (pos_INR (S n)). rewrite <- Hu0_sq.
        replace (2 * c * INR (S n) * INR (S n)) with (2 * c * (INR (S n) * INR (S n))) by ring.
        replace (2 * c * u0 * u0) with (2 * c * (u0 * u0)) by ring.
        apply Rmult_le_compat_l; [lra | nra]. }
      assert (Heq : Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq a (b - a))) = w b - w a).
      { induction b as [| m IH]; [assert (a = O) by lia; subst; simpl; ring |].
        destruct (le_lt_dec a m) as [Hle | Hgt].
        - replace (S m - a)%nat with (S (m - a))%nat by lia.
          rewrite seq_S, map_app, Rsum_l_app; simpl.
          replace (a + (m - a))%nat with m by lia.
          rewrite IH by (lia || (intros n Hn; apply Hinc; lia)).
          pose proof (Hinc m ltac:(lia)).
          replace (Rabs (w m - w (S m))) with (w (S m) - w m)
            by (rewrite Rabs_minus_sym, Rabs_pos_eq by lra; reflexivity).
          ring.
        - assert (a = S m) by lia; subst; replace (S m - S m)%nat with O by lia; simpl; ring. }
      rewrite Heq; pose proof (Hw_u0 b); pose proof (Hw_nn a); lra. }
    assert (Hdec_sum : forall a b, (S k0 <= a <= b)%nat ->
      Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq a (b - a))) <= u0).
    { intros a b [Hka Hab].
      rewrite Rsum_l_nonneg_diff_telescope; [pose proof (Hw_u0 a); pose proof (Hw_nn b); lra | exact Hab |].
      intros n Hn. rewrite !Hw_eq.
      apply (proj2 (h_gauss_lin_mono c (INR n) (INR (S n)) Hc (pos_INR n) (le_INR n (S n) ltac:(lia)))).
      assert (Hsn_ge : u0 <= INR n) by (apply Rle_trans with (INR (S k0)); [lra | apply le_INR; lia]).
      assert (Hu_n : u0 <= INR n) by (left; eapply Rlt_le_trans; [exact Hk0_gt | apply le_INR; lia]).
      rewrite <- Hu0_sq.
      replace (2 * c * u0 * u0) with (2 * c * (u0 * u0)) by ring.
      replace (2 * c * INR n * INR n) with (2 * c * (INR n * INR n)) by ring.
      apply Rmult_le_compat_l; [lra | nra]. }
    assert (Hvar_le : Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq (S N) (K - S N))) <= 3 * u0).
    { destruct (le_lt_dec K k0) as [HK_le | HK_gt].
      - pose proof (Hinc_sum (S N) K ltac:(lia)). lra.
      - destruct (le_lt_dec (S k0) (S N)) as [HSN_ge | HSN_lt].
        + pose proof (Hdec_sum (S N) K ltac:(lia)). lra.
        + replace (K - S N)%nat with ((k0 - S N) + 1 + (K - S k0))%nat by lia.
          rewrite !seq_app.
          replace (S N + ((k0 - S N) + 1))%nat with (S k0) by lia.
          replace (S N + (k0 - S N))%nat with k0 by lia.
          rewrite !map_app, !Rsum_l_app; cbn [seq map Rsum_l].
          pose proof (Hinc_sum (S N) k0 ltac:(lia)) as H1.
          pose proof (Hdec_sum (S k0) K ltac:(lia)) as H2.
          assert (Hmid : Rabs (w k0 - w (S k0)) <= u0).
          { pose proof (Hw_u0 k0); pose proof (Hw_nn k0); pose proof (Hw_u0 (S k0)); pose proof (Hw_nn (S k0)).
            apply Rabs_le; lra. }
          lra. }
    assert (Hg_half : 1 / 2 <= gauss_kernel (t / IZR q) (INR (S N))).
    { unfold gauss_kernel.
      replace (- PI * (t / IZR q) * INR (S N) * INR (S N)) with (- (c * INR (S N) * INR (S N))) by (unfold c; ring).
      pose proof (one_plus_le_exp (- (1 / 2))) as H12.
      assert (Hle : - (1 / 2) <= - (c * INR (S N) * INR (S N))) by lra.
      destruct Hle as [Hl | Heq]; [pose proof (exp_increasing _ _ Hl); lra | rewrite <- Heq; lra]. }
    assert (Hu0_eq : u0 = sqrt (IZR q / (2 * PI)) * / sqrt t).
    { pose proof (sqrt_lt_R0 t Ht) as Hsq1.
      assert (H2c_pos : 0 < 2 * (PI * (t / IZR q))) by (assert (0 < t / IZR q) by (apply Rdiv_lt_0_compat; assumption); nra).
      pose proof (sqrt_lt_R0 _ H2c_pos) as Hsq2c.
      apply Rsqr_inj; [left; exact Hu0_pos | apply Rmult_le_pos; [apply sqrt_pos | left; apply Rinv_0_lt_compat; exact Hsq1] |].
      unfold Rsqr, u0, c.
      replace (/ sqrt (2 * (PI * (t / IZR q))) * / sqrt (2 * (PI * (t / IZR q))))
        with (/ (sqrt (2 * (PI * (t / IZR q))) * sqrt (2 * (PI * (t / IZR q))))) by (field; lra).
      replace (sqrt (IZR q / (2 * PI)) * / sqrt t * (sqrt (IZR q / (2 * PI)) * / sqrt t))
        with (sqrt (IZR q / (2 * PI)) * sqrt (IZR q / (2 * PI)) * / (sqrt t * sqrt t)) by (field; lra).
      rewrite !sqrt_sqrt; [field; split; lra | lra | left; apply Rdiv_lt_0_compat; lra | lra]. }
    pose proof (Hw_u0 K) as Hwk. rewrite Rabs_pos_eq by apply Hw_nn.
    assert (H8 : 2 * IZR q * (w K + Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq (S N) (K - S N)))) <=
                 8 * IZR q * u0) by nra.
    assert (H16 : 8 * IZR q * u0 <= 16 * IZR q * u0 * gauss_kernel (t / IZR q) (INR (S N))).
    { replace (16 * IZR q * u0 * gauss_kernel (t / IZR q) (INR (S N)))
        with ((8 * IZR q * u0) * (2 * gauss_kernel (t / IZR q) (INR (S N)))) by ring.
      rewrite <- (Rmult_1_r (8 * IZR q * u0)) at 1.
      apply Rmult_le_compat_l; [nra | lra]. }
    assert (Htot : 2 * IZR q * (w K + Rsum_l (map (fun n => Rabs (w n - w (S n))) (seq (S N) (K - S N)))) <=
                   16 * IZR q * u0 * gauss_kernel (t / IZR q) (INR (S N))) by lra.
    rewrite Hu0_eq in Htot.
    replace (16 * IZR q * (sqrt (IZR q / (2 * PI)) * / sqrt t) * gauss_kernel (t / IZR q) (INR (S N)))
      with (16 * IZR q * sqrt (IZR q / (2 * PI)) * / sqrt t * gauss_kernel (t / IZR q) (INR (S N))) in Htot by ring.
    assert (Hfirst_nn : 0 <= 2 * IZR q * INR (S N) * gauss_kernel (t / IZR q) (INR (S N))).
    { pose proof (pos_INR (S N)); pose proof (gauss_kernel_nonneg (t / IZR q) (INR (S N))); repeat apply Rmult_le_pos; lra. }
    unfold Bd. lra.
Qed.

(** ========================================================================= *)
(** 2. ROOT NUMBERS & NON-VANISHING                                           *)
(** ========================================================================= *)

Definition eps0_chi (q : Z) (phi : Z -> R) : C :=
  c_scale (/ sqrt (IZR q)) (tau_chi q phi).

Definition eps1_chi (q : Z) (phi : Z -> R) : C :=
  c_scale (/ sqrt (IZR q)) (c_mul (0, - 1) (tau_chi q phi)).

Theorem eps0_chi_mul_conj : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = 1 ->
  c_mul (eps0_chi q phi) (eps0_chi q (fun n => - phi n)) = c_one.
Proof.
  intros q phi Hq Hprim Heven.
  assert (Hq_pos : 0 < IZR q) by (apply IZR_lt; lia).
  unfold eps0_chi.
  replace (c_mul (c_scale (/ sqrt (IZR q)) (tau_chi q phi))
                 (c_scale (/ sqrt (IZR q)) (tau_chi q (fun n => - phi n))))
    with (c_scale (/ IZR q) (c_mul (tau_chi q phi) (tau_chi q (fun n => - phi n)))).
  - rewrite (tau_chi_conj_mul q phi Hq Hprim), Heven.
    unfold c_scale, c_one; cbn [fst snd]; f_equal; field; lra.
  - destruct (tau_chi q phi), (tau_chi q (fun n => - phi n));
      unfold c_mul, c_scale; cbn [fst snd].
    replace (/ IZR q) with (/ (sqrt (IZR q) * sqrt (IZR q))) by (rewrite sqrt_sqrt; lra).
    f_equal; field; pose proof (sqrt_lt_R0 (IZR q) Hq_pos); lra.
Qed.

Theorem eps1_chi_mul_conj : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  phase_char_re q phi (- 1)%Z = - 1 ->
  c_mul (eps1_chi q phi) (eps1_chi q (fun n => - phi n)) = c_one.
Proof.
  intros q phi Hq Hprim Hodd.
  assert (Hq_pos : 0 < IZR q) by (apply IZR_lt; lia).
  unfold eps1_chi.
  replace (c_mul (c_scale (/ sqrt (IZR q)) (c_mul (0, - 1) (tau_chi q phi)))
                 (c_scale (/ sqrt (IZR q)) (c_mul (0, - 1) (tau_chi q (fun n => - phi n)))))
    with (c_scale (- / IZR q) (c_mul (tau_chi q phi) (tau_chi q (fun n => - phi n)))).
  - rewrite (tau_chi_conj_mul q phi Hq Hprim), Hodd.
    unfold c_scale, c_one; cbn [fst snd]; f_equal; field; lra.
  - destruct (tau_chi q phi), (tau_chi q (fun n => - phi n));
      unfold c_mul, c_scale; cbn [fst snd].
    replace (/ IZR q) with (/ (sqrt (IZR q) * sqrt (IZR q))) by (rewrite sqrt_sqrt; lra).
    f_equal; field; pose proof (sqrt_lt_R0 (IZR q) Hq_pos); lra.
Qed.

Lemma eps0_chi_nonzero : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi -> eps0_chi q phi <> c_zero.
Proof.
  intros q phi Hq Hprim Heq.
  destruct (tau_chi_norm2_eq_q q phi Hq Hprim) as [_ Hnz].
  assert (Hq_pos : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hsq : 0 < sqrt (IZR q)) by (apply sqrt_lt_R0; exact Hq_pos).
  apply Hnz. unfold eps0_chi, c_scale, c_zero in *.
  destruct (tau_chi q phi); injection Heq as Hr Hi; f_equal;
    apply (Rmult_eq_reg_l (/ sqrt (IZR q)));
    [rewrite Rmult_0_r; exact Hr | apply Rinv_neq_0_compat; lra | rewrite Rmult_0_r; exact Hi | apply Rinv_neq_0_compat; lra].
Qed.

Lemma eps1_chi_nonzero : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi -> eps1_chi q phi <> c_zero.
Proof.
  intros q phi Hq Hprim Heq.
  destruct (tau_chi_norm2_eq_q q phi Hq Hprim) as [_ Hnz].
  assert (Hq_pos : 0 < IZR q) by (apply IZR_lt; lia).
  assert (Hsq : 0 < sqrt (IZR q)) by (apply sqrt_lt_R0; exact Hq_pos).
  apply Hnz. unfold eps1_chi, c_scale, c_mul, c_zero in *.
  destruct (tau_chi q phi); cbn [fst snd] in Heq;
    injection Heq as Hr Hi; f_equal;
    [apply (Rmult_eq_reg_l (- / sqrt (IZR q))); [rewrite Rmult_0_r; lra | apply Ropp_neq_0_compat, Rinv_neq_0_compat; lra]
    | apply (Rmult_eq_reg_l (/ sqrt (IZR q))); [rewrite Rmult_0_r; lra | apply Rinv_neq_0_compat; lra]].
Qed.
