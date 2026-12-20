(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P85m1_PsiEtaKernel.v — Constructive Jacobi Psi & Alternating Eta-Theta
    Kernel psi_eta(t) = psi(t) - 2*psi(4t) (P85 sum/ops series).

    Builds on `N11_GaussianLine`, `P85g1_RiemannCalculus`, and `P85i_JacobiTheta`:
      1. Constructive `psi_val t` for `0 < t` via `Rsum_nat_converges_of_geom_dom_sig`,
         with exponential decay `psi_val t <= exp(-PI*t) / (1 - exp(-PI*t))` and
         continuity `psi_val_cont` on `(0, infty)` via uniform tail domination.
      2. Alternating kernel `psi_eta t := psi_val t - 2 * psi_val (4 * t)`:
         - Continuity `psi_eta_cont` on `(0, infty)`.
         - Even partial sum identity:
             `psi_eta_partial t (2 * M) = psi_partial t (2 * M) - 2 * psi_partial (4 * t) M`.
         - Exact Leibniz alternating tail bound (`psi_eta_tail_bound`):
             `0 <= psi_eta t - psi_eta_partial t (2 * M) <= gauss_kernel t (INR (2 * M + 1))`
           for all `0 < t` and all `M : nat`.
         - Immediate global bound `0 <= psi_eta t <= exp (- PI * t)` for all `0 < t`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N09_RadialDecayLine N11_GaussianLine
                        P85g1_RiemannCalculus P85i_JacobiTheta.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONSTRUCTIVE psi_val, DECAY BOUNDS, AND CONTINUITY ON (0, infty)       *)
(** ========================================================================= *)

Lemma psi_partial_converges_sig : forall t,
  0 < t -> {P : R | Un_cv (psi_partial t) P}.
Proof.
  intros t Ht.
  set (r := exp (- PI * t)).
  pose proof PI_RGT_0.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hdom : forall k, Rabs (gauss_kernel t (INR (S k))) <= r * pow r k).
  { intros k. rewrite Rabs_pos_eq by apply gauss_kernel_nonneg.
    pose proof (gauss_decay_le_geom t k Ht) as Hd.
    cbn [pow] in Hd. exact Hd. }
  exact (Rsum_nat_converges_of_geom_dom_sig _ r r ltac:(lra) Hr0 Hr1 Hdom).
Qed.

Definition psi_val (t : R) : R :=
  match Rlt_dec 0 t with
  | left Ht => proj1_sig (psi_partial_converges_sig t Ht)
  | right _ => 0
  end.

Lemma psi_val_spec : forall t,
  0 < t -> Un_cv (psi_partial t) (psi_val t).
Proof.
  intros t Ht. unfold psi_val. destruct (Rlt_dec 0 t) as [Ht' | Hn]; [| lra].
  exact (proj2_sig (psi_partial_converges_sig t Ht')).
Qed.

Lemma psi_val_unique : forall t P,
  0 < t -> Un_cv (psi_partial t) P -> P = psi_val t.
Proof.
  intros t P Ht HP. exact (UL_sequence _ _ _ HP (psi_val_spec t Ht)).
Qed.

Lemma psi_val_tail_bound : forall t N,
  0 < t ->
  0 <= psi_val t - psi_partial t N <= pow (exp (- PI * t)) (S N) / (1 - exp (- PI * t)).
Proof.
  intros t N Ht.
  set (r := exp (- PI * t)).
  pose proof PI_RGT_0.
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  pose proof (psi_val_spec t Ht) as Hcv.
  assert (Hstep : forall M, (N <= M)%nat ->
    0 <= psi_partial t M - psi_partial t N <= pow r (S N) / (1 - r)).
  { intros M HNM.
    assert (Hnn : 0 <= psi_partial t M - psi_partial t N).
    { pose proof (Rsum_nat_mono (fun k => gauss_kernel t (INR (S k))) N M
                    (fun k => gauss_kernel_nonneg t (INR (S k))) HNM).
      unfold psi_partial; lra. }
    split; [exact Hnn |].
    assert (Hgeom : psi_partial t M - psi_partial t N <=
                    Rsum_nat (fun k => r * pow r k) M - Rsum_nat (fun k => r * pow r k) N).
    { clear Hnn. induction M as [| m IH]; [assert (N = O) by lia; subst; lra |].
      destruct (le_lt_dec N m) as [Hle | Hgt].
      - specialize (IH Hle). unfold psi_partial in *. cbn [Rsum_nat].
        assert (Hd : gauss_kernel t (INR (S m)) <= r * pow r m)
          by (unfold r; exact (gauss_decay_le_geom t m Ht)).
        lra.
      - assert (N = S m) by lia; subst; lra. }
    assert (Hscale : forall K, Rsum_nat (fun k => r * pow r k) K = r * Rsum_nat (fun k => pow r k) K).
    { induction K as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
    rewrite !Hscale, !geom_Rsum_bound in Hgeom by assumption.
    assert (Hpos_pow : 0 < pow r M) by (apply pow_lt; exact Hr0).
    assert (Hinv_pos : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra).
    assert (Hdiff_eq : r * ((1 - pow r M) / (1 - r)) - r * ((1 - pow r N) / (1 - r)) =
                       (pow r (S N) - pow r (S M)) / (1 - r))
      by (cbn [pow]; field; lra).
    rewrite Hdiff_eq in Hgeom.
    assert (Hsm_pos : 0 < pow r (S M)) by (apply pow_lt; exact Hr0).
    unfold Rdiv in *. nra. }
  split.
  - destruct (Rle_lt_dec 0 (psi_val t - psi_partial t N)) as [Hle | Hgt]; [exact Hle | exfalso].
    destruct (Hcv ((psi_partial t N - psi_val t) / 2) ltac:(lra)) as [K HK].
    specialize (HK (Nat.max N K) ltac:(lia)).
    pose proof (proj1 (Hstep (Nat.max N K) ltac:(lia))).
    unfold R_dist in HK; destruct (Rabs_def2 _ _ HK); lra.
  - destruct (Rle_lt_dec (psi_val t - psi_partial t N) (pow r (S N) / (1 - r))) as [Hle | Hgt]; [exact Hle | exfalso].
    set (eps := (psi_val t - psi_partial t N - pow r (S N) / (1 - r)) / 2).
    destruct (Hcv eps ltac:(unfold eps; lra)) as [K HK].
    specialize (HK (Nat.max N K) ltac:(lia)).
    pose proof (proj2 (Hstep (Nat.max N K) ltac:(lia))).
    unfold R_dist in HK; destruct (Rabs_def2 _ _ HK); unfold eps in *; lra.
Qed.

Lemma psi_val_decay : forall t,
  0 < t -> 0 <= psi_val t <= exp (- PI * t) / (1 - exp (- PI * t)).
Proof.
  intros t Ht.
  pose proof (psi_val_tail_bound t 0%nat Ht) as H.
  cbn [psi_partial Rsum_nat pow] in H. rewrite Rminus_0_r, Rmult_1_r in H. exact H.
Qed.

Lemma psi_val_decay_ge1 : forall t,
  1 <= t -> 0 <= psi_val t <= (/ (1 - exp (- PI))) * exp (- PI * t).
Proof.
  intros t Ht. pose proof PI_RGT_0.
  pose proof (psi_val_decay t ltac:(lra)) as [H0 H1].
  split; [exact H0 |].
  assert (He_le : exp (- PI * t) <= exp (- PI)).
  { destruct Ht as [Hlt | <-]; [left; apply exp_increasing; nra | rewrite Rmult_1_r; right; reflexivity]. }
  assert (H1m_pos : 0 < 1 - exp (- PI)) by (rewrite <- exp_0; pose proof (exp_increasing (- PI) 0 ltac:(lra)); lra).
  assert (Hinv_le : / (1 - exp (- PI * t)) <= / (1 - exp (- PI))) by (apply Rinv_le_contravar; lra).
  pose proof (exp_pos (- PI * t)). unfold Rdiv in H1. nra.
Qed.

Lemma psi_partial_cont : forall N t,
  continuity_pt (fun u => psi_partial u N) t.
Proof.
  intros N. induction N as [| k IH]; intros t.
  - unfold psi_partial; cbn [Rsum_nat]. apply continuity_pt_const; intros x y; reflexivity.
  - unfold psi_partial in *; cbn [Rsum_nat].
    apply continuity_pt_plus; [apply IH |].
    unfold gauss_kernel.
    apply (continuity_pt_comp (fun u => - PI * u * INR (S k) * INR (S k)) exp t).
    + apply derivable_continuous_pt. exists (- PI * INR (S k) * INR (S k)).
      intros eps Heps; exists (mkposreal 1 ltac:(lra)); intros h Hh _.
      replace ((- PI * (t + h) * INR (S k) * INR (S k) - - PI * t * INR (S k) * INR (S k)) / h -
               - PI * INR (S k) * INR (S k)) with 0 by (field; exact Hh).
      rewrite Rabs_R0; exact Heps.
    + apply derivable_continuous_pt; exists (exp (- PI * t * INR (S k) * INR (S k))); apply derivable_pt_lim_exp.
Qed.

Lemma pow_cv_0 : forall r,
  0 < r -> r < 1 ->
  forall eps, 0 < eps -> exists N : nat, pow r N < eps.
Proof.
  intros r Hr0 Hr1 eps Heps.
  destruct (Rsum_nat_converges_of_geom_dom_sig (fun k => pow r k) 1 r ltac:(lra) Hr0 Hr1
              (fun k => ltac:(rewrite Rabs_pos_eq by (left; apply pow_lt; exact Hr0); lra))) as [L HL].
  destruct (HL (eps / 2) ltac:(lra)) as [N HN].
  exists N.
  pose proof (HN N ltac:(lia)) as H1.
  pose proof (HN (S N) ltac:(lia)) as H2.
  unfold R_dist in H1, H2. cbn [Rsum_nat] in H2.
  destruct (Rabs_def2 _ _ H1); destruct (Rabs_def2 _ _ H2). lra.
Qed.

Theorem psi_val_cont : forall t,
  0 < t -> continuity_pt psi_val t.
Proof.
  intros t Ht eps Heps.
  set (r0 := exp (- PI * (t / 2))).
  pose proof PI_RGT_0.
  assert (Hr0_pos : 0 < r0) by (unfold r0; apply exp_pos).
  assert (Hr0_lt1 : r0 < 1) by (rewrite <- exp_0; unfold r0; apply exp_increasing; nra).
  destruct (pow_cv_0 r0 Hr0_pos Hr0_lt1 ((eps / 3) * (1 - r0)) ltac:(nra)) as [N HN].
  assert (Htail_u : forall u, t / 2 <= u -> Rabs (psi_val u - psi_partial u N) < eps / 3).
  { intros u Hu.
    pose proof (psi_val_tail_bound u N ltac:(lra)) as [H0 H1].
    rewrite Rabs_pos_eq by exact H0.
    assert (Hru : exp (- PI * u) <= r0).
    { unfold r0; destruct Hu as [Hlt | <-]; [left; apply exp_increasing; nra | right; reflexivity]. }
    assert (Hpow_le : pow (exp (- PI * u)) (S N) <= pow r0 N).
    { cbn [pow].
      assert (Hp1 : pow (exp (- PI * u)) N <= pow r0 N).
      { clear HN H0 H1. induction N as [| m IHm]; cbn [pow]; [lra |].
        pose proof (exp_pos (- PI * u)). pose proof (pow_lt r0 m Hr0_pos).
        assert (Hnn : 0 <= pow (exp (- PI * u)) m) by (apply pow_le; left; apply exp_pos). nra. }
      assert (He1 : exp (- PI * u) <= 1) by lra.
      pose proof (exp_pos (- PI * u)). pose proof (pow_lt r0 N Hr0_pos).
      assert (Hnn : 0 <= pow (exp (- PI * u)) N) by (apply pow_le; left; apply exp_pos). nra. }
    assert (Hinv_le : / (1 - exp (- PI * u)) <= / (1 - r0)) by (apply Rinv_le_contravar; lra).
    assert (Hfrac_lt : pow r0 N / (1 - r0) < eps / 3).
    { apply Rmult_lt_reg_r with (1 - r0); [lra |].
      replace (pow r0 N / (1 - r0) * (1 - r0)) with (pow r0 N) by (field; lra). exact HN. }
    assert (Hnn_p : 0 <= pow (exp (- PI * u)) (S N)) by (apply pow_le; left; apply exp_pos).
    assert (Hinv_pos : 0 < / (1 - exp (- PI * u))) by (apply Rinv_0_lt_compat; lra).
    unfold Rdiv in *.
    assert (H2 : pow (exp (- PI * u)) (S N) * / (1 - exp (- PI * u)) <= pow r0 N * / (1 - r0)) by nra.
    lra. }
  destruct (psi_partial_cont N t (eps / 3) ltac:(lra)) as [d [Hd HcontN]].
  exists (Rmin (t / 2) d). split; [apply Rmin_glb_lt; lra |].
  intros u [[_ Hne] Hdu]. unfold R_dist, D_x, no_cond in *.
  assert (Hu_ge : t / 2 <= u) by (pose proof (Rmin_l (t / 2) d); destruct (Rabs_def2 _ _ Hdu); lra).
  assert (Hu_d : Rabs (u - t) < d) by (apply Rlt_le_trans with (Rmin (t / 2) d); [exact Hdu | apply Rmin_r]).
  assert (Hp_diff : Rabs (psi_partial u N - psi_partial t N) < eps / 3)
    by (apply HcontN; split; [split; [exact I | exact Hne] | exact Hu_d]).
  pose proof (Htail_u u Hu_ge) as Htu.
  pose proof (Htail_u t ltac:(lra)) as Htt.
  change (Rabs (psi_val u - psi_val t) < eps).
  replace (psi_val u - psi_val t)
    with ((psi_val u - psi_partial u N) + (psi_partial u N - psi_partial t N) + - (psi_val t - psi_partial t N)) by ring.
  pose proof (Rabs_triang ((psi_val u - psi_partial u N) + (psi_partial u N - psi_partial t N)) (- (psi_val t - psi_partial t N))).
  pose proof (Rabs_triang (psi_val u - psi_partial u N) (psi_partial u N - psi_partial t N)).
  rewrite Rabs_Ropp in *. lra.
Qed.

(** ========================================================================= *)
(** 2. ALTERNATING KERNEL psi_eta(t) = psi(t) - 2*psi(4t) & TAIL BOUND        *)
(** ========================================================================= *)

Definition psi_eta (t : R) : R :=
  psi_val t - 2 * psi_val (4 * t).

Theorem psi_eta_cont : forall t,
  0 < t -> continuity_pt psi_eta t.
Proof.
  intros t Ht. unfold psi_eta.
  apply continuity_pt_minus; [apply psi_val_cont; exact Ht |].
  apply continuity_pt_scal.
  apply (continuity_pt_comp (fun u => 4 * u) psi_val t).
  - apply continuity_pt_scal; apply derivable_continuous_pt; exists 1; apply derivable_pt_lim_id.
  - apply psi_val_cont; lra.
Qed.

Definition psi_eta_partial (t : R) (N : nat) : R :=
  Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) N.

Lemma pow_neg1_2m : forall m, pow (- 1) (2 * m)%nat = 1.
Proof.
  induction m as [| k IH]; [reflexivity |].
  replace (2 * S k)%nat with (S (S (2 * k))) by lia.
  cbn [pow]. rewrite IH. ring.
Qed.

Lemma pow_neg1_S2m : forall m, pow (- 1) (S (2 * m)) = - 1.
Proof.
  intros m. cbn [pow]. rewrite pow_neg1_2m. ring.
Qed.

Theorem psi_eta_partial_even : forall t M,
  psi_eta_partial t (2 * M)%nat = psi_partial t (2 * M)%nat - 2 * psi_partial (4 * t) M.
Proof.
  intros t M. induction M as [| m IH].
  - unfold psi_eta_partial, psi_partial; simpl; ring.
  - replace (2 * S m)%nat with (S (S (2 * m))) by lia.
    unfold psi_eta_partial, psi_partial in *.
    change (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (S (S (2 * m))))
      with (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (2 * m) +
            pow (- 1) (2 * m) * gauss_kernel t (INR (S (2 * m))) +
            pow (- 1) (S (2 * m)) * gauss_kernel t (INR (S (S (2 * m))))).
    change (Rsum_nat (fun k => gauss_kernel t (INR (S k))) (S (S (2 * m))))
      with (Rsum_nat (fun k => gauss_kernel t (INR (S k))) (2 * m) +
            gauss_kernel t (INR (S (2 * m))) +
            gauss_kernel t (INR (S (S (2 * m))))).
    change (Rsum_nat (fun k => gauss_kernel (4 * t) (INR (S k))) (S m))
      with (Rsum_nat (fun k => gauss_kernel (4 * t) (INR (S k))) m +
            gauss_kernel (4 * t) (INR (S m))).
    rewrite IH, pow_neg1_2m, pow_neg1_S2m.
    assert (Heq : gauss_kernel (4 * t) (INR (S m)) = gauss_kernel t (INR (S (S (2 * m))))).
    { unfold gauss_kernel. f_equal.
      replace (S (S (2 * m))) with (2 * S m)%nat by lia.
      rewrite mult_INR. replace (INR 2) with 2 by (simpl; ring). ring. }
    rewrite Heq. ring.
Qed.

Theorem psi_eta_partial_cv : forall t,
  0 < t -> Un_cv (fun M => psi_eta_partial t (2 * M)%nat) (psi_eta t).
Proof.
  intros t Ht eps Heps.
  destruct (psi_val_spec t Ht (eps / 2) ltac:(lra)) as [N1 HN1].
  destruct (psi_val_spec (4 * t) ltac:(lra) (eps / 4) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros M HM.
  rewrite psi_eta_partial_even. unfold psi_eta, R_dist in *.
  specialize (HN1 (2 * M)%nat ltac:(lia)).
  specialize (HN2 M ltac:(lia)).
  replace (psi_partial t (2 * M) - 2 * psi_partial (4 * t) M - (psi_val t - 2 * psi_val (4 * t)))
    with ((psi_partial t (2 * M) - psi_val t) + - (2 * (psi_partial (4 * t) M - psi_val (4 * t)))) by ring.
  apply Rle_lt_trans with (Rabs (psi_partial t (2 * M) - psi_val t) +
                           Rabs (- (2 * (psi_partial (4 * t) M - psi_val (4 * t)))));
    [apply Rabs_triang |].
  rewrite Rabs_Ropp, Rabs_mult, (Rabs_pos_eq 2) by lra. lra.
Qed.

Lemma gauss_kernel_decr_nat : forall t j k,
  0 < t -> (j <= k)%nat ->
  gauss_kernel t (INR (S k)) <= gauss_kernel t (INR (S j)).
Proof.
  intros t j k Ht Hjk. unfold gauss_kernel.
  pose proof PI_RGT_0.
  assert (Hle : INR (S j) <= INR (S k)) by (apply le_INR; lia).
  assert (Hpos : 0 < INR (S j)) by (apply lt_0_INR; lia).
  assert (Hpit : 0 < PI * t) by nra.
  assert (Hsq : INR (S j) * INR (S j) <= INR (S k) * INR (S k)) by nra.
  assert (Harg : - PI * t * INR (S k) * INR (S k) <= - PI * t * INR (S j) * INR (S j)) by nra.
  destruct Harg as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Leibniz alternating tail bound: for ALL `t > 0` and ALL `M : nat`,
    `0 <= psi_eta t - psi_eta_partial t (2 * M) <= exp(-PI * (2*M+1)^2 * t)`. *)
Theorem psi_eta_tail_bound : forall t M,
  0 < t ->
  0 <= psi_eta t - psi_eta_partial t (2 * M)%nat <= gauss_kernel t (INR (S (2 * M))).
Proof.
  intros t M Ht.
  assert (Hfin : forall K, (M <= K)%nat ->
    0 <= psi_eta_partial t (2 * K)%nat - psi_eta_partial t (2 * M)%nat <=
    gauss_kernel t (INR (S (2 * M))) - gauss_kernel t (INR (S (2 * K)))).
  { intros K HMK.
    assert (Hlo : 0 <= psi_eta_partial t (2 * K)%nat - psi_eta_partial t (2 * M)%nat).
    { induction K as [| j IH]; [assert (M = O) by lia; subst; lra |].
      destruct (le_lt_dec M j) as [Hle | Hgt].
      - specialize (IH Hle).
        replace (2 * S j)%nat with (S (S (2 * j))) by lia.
        unfold psi_eta_partial in *.
        change (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (S (S (2 * j))))
          with (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (2 * j) +
                pow (- 1) (2 * j) * gauss_kernel t (INR (S (2 * j))) +
                pow (- 1) (S (2 * j)) * gauss_kernel t (INR (S (S (2 * j))))).
        rewrite pow_neg1_2m, pow_neg1_S2m.
        pose proof (gauss_kernel_decr_nat t (2 * j) (S (2 * j)) Ht ltac:(lia)). lra.
      - assert (M = S j) by lia; subst; lra. }
    assert (Hhi : psi_eta_partial t (2 * K)%nat - psi_eta_partial t (2 * M)%nat <=
                  gauss_kernel t (INR (S (2 * M))) - gauss_kernel t (INR (S (2 * K)))).
    { clear Hlo. induction K as [| j IH]; [assert (M = O) by lia; subst; lra |].
      destruct (le_lt_dec M j) as [Hle | Hgt].
      - specialize (IH Hle).
        replace (2 * S j)%nat with (S (S (2 * j))) by lia.
        unfold psi_eta_partial in *.
        change (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (S (S (2 * j))))
          with (Rsum_nat (fun k => pow (- 1) k * gauss_kernel t (INR (S k))) (2 * j) +
                pow (- 1) (2 * j) * gauss_kernel t (INR (S (2 * j))) +
                pow (- 1) (S (2 * j)) * gauss_kernel t (INR (S (S (2 * j))))).
        rewrite pow_neg1_2m, pow_neg1_S2m.
        pose proof (gauss_kernel_decr_nat t (S (2 * j)) (S (S (2 * j))) Ht ltac:(lia)).
        lra.
      - assert (M = S j) by lia; subst; lra. }
    split; [exact Hlo | exact Hhi]. }
  pose proof (psi_eta_partial_cv t Ht) as Hcv.
  split.
  - destruct (Rle_lt_dec 0 (psi_eta t - psi_eta_partial t (2 * M))) as [Hle | Hgt]; [exact Hle | exfalso].
    destruct (Hcv ((psi_eta_partial t (2 * M) - psi_eta t) / 2) ltac:(lra)) as [N HN].
    specialize (HN (Nat.max M N) ltac:(lia)).
    pose proof (proj1 (Hfin (Nat.max M N) ltac:(lia))).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
  - destruct (Rle_lt_dec (psi_eta t - psi_eta_partial t (2 * M)) (gauss_kernel t (INR (S (2 * M))))) as [Hle | Hgt]; [exact Hle | exfalso].
    set (eps := (psi_eta t - psi_eta_partial t (2 * M) - gauss_kernel t (INR (S (2 * M)))) / 2).
    destruct (Hcv eps ltac:(unfold eps; lra)) as [N HN].
    specialize (HN (Nat.max M N) ltac:(lia)).
    pose proof (proj2 (Hfin (Nat.max M N) ltac:(lia))) as Hhi.
    pose proof (gauss_kernel_nonneg t (INR (S (2 * Nat.max M N)))).
    unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); unfold eps in *; lra.
Qed.

Corollary psi_eta_global_bound : forall t,
  0 < t -> 0 <= psi_eta t <= exp (- PI * t).
Proof.
  intros t Ht.
  pose proof (psi_eta_tail_bound t 0%nat Ht) as H.
  unfold psi_eta_partial, gauss_kernel in H. simpl in H.
  replace (psi_eta t - 0) with (psi_eta t) in H by ring.
  replace (- PI * t * 1 * 1) with (- PI * t) in H by ring.
  exact H.
Qed.
