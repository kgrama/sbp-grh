(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N09_RadialDecayLine.v — The 1D Mirrored Radial Decay Line.
    Solves the radial-decay axis `radial_decay sg k := exp (- sg * ln (INR (S k)))`
    on the continuous SBP mirrored number line (`N05_ContinuousLine.u_not_sign`:
    `sg |-> 1 - sg`, mirror midpoint `1/2`):

      1. Mirrored Radial Decay Identities:
         - `radial_decay_mirror_product`:
             `radial_decay sg k * radial_decay (u_not_sign sg) k = / INR (S k)`
         - `radial_decay_midpoint_self_mirror`:
             `radial_decay (1/2) k = radial_decay (u_not_sign (1/2)) k`
         - `mirrored_strip_invariance`:
             `0 < sg < 1 <-> 0 < u_not_sign sg < 1`

      2. Real Partial Sums & Dyadic Cauchy Condensation (`1 < sg`):
         - `Rsum_nat`, `Rsum_nat_mono`, `Rsum_nat_block_bound`
         - `pseries_converges_gt_1`:
             `forall sg, 1 < sg -> exists L, Un_cv (Rsum_nat (radial_decay sg)) L`
         - `Rsum_nat_converges_of_pseries_dom`:
             comparison test for any real sequence dominated by `B * radial_decay sg k`.

      3. Vanishing & Step Bounds on the Positive Half-Line (`0 < sg`) and Mirrored Strip:
         - `radial_decay_cv_0`: `0 < sg -> Un_cv (radial_decay sg) 0`
         - `radial_decay_strip_mirror_cv_0`:
             for `0 < sg < 1`, BOTH `radial_decay sg` and `radial_decay (u_not_sign sg)` -> 0.
         - `radial_decay_step_bound`:
             `1 <= a -> a <= c -> exp (- sg * ln c) / c <= exp (- (sg + 1) * ln a)`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N01_SignMirrorLine N02_RadialLogLine N05_ContinuousLine.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. RADIAL DECAY ON THE MIRRORED NUMBER LINE (`u_not_sign sg = 1 - sg`)   *)
(** ========================================================================= *)

Definition radial_decay (sg : R) (k : nat) : R :=
  exp (- sg * ln (INR (S k))).

Lemma radial_decay_pos : forall sg k, 0 < radial_decay sg k.
Proof. intros sg k. unfold radial_decay. apply exp_pos. Qed.

Lemma radial_decay_nonneg : forall sg k, 0 <= radial_decay sg k.
Proof. intros sg k. left. apply radial_decay_pos. Qed.

(** Pairing any point `sg` with its mirror `u_not_sign sg = 1 - sg` collapses
    the radial decay to the universal harmonic axis `1 / (k + 1)`. *)
Theorem radial_decay_mirror_product : forall sg k,
  radial_decay sg k * radial_decay (u_not_sign sg) k = / INR (S k).
Proof.
  intros sg k. unfold radial_decay, u_not_sign.
  rewrite <- exp_plus.
  replace (- sg * ln (INR (S k)) + - (1 - sg) * ln (INR (S k)))
    with (- ln (INR (S k))) by ring.
  rewrite exp_Ropp, exp_ln by (apply lt_0_INR; lia).
  reflexivity.
Qed.

(** At the virtual mirror midpoint `sg = 1/2`, radial decay is self-mirror. *)
Theorem radial_decay_midpoint_self_mirror : forall k,
  radial_decay (1 / 2) k = radial_decay (u_not_sign (1 / 2)) k.
Proof.
  intros k. unfold radial_decay, u_not_sign. f_equal. lra.
Qed.

(** The open unit interval `(0, 1)` is invariant under `u_not_sign`. *)
Theorem mirrored_strip_invariance : forall sg,
  (0 < sg < 1) <-> (0 < u_not_sign sg < 1).
Proof.
  intros sg. unfold u_not_sign. lra.
Qed.

(** ========================================================================= *)
(** 2. REAL PARTIAL SUMS & DYADIC CAUCHY CONDENSATION (`1 < sg`)             *)
(** ========================================================================= *)

Fixpoint Rsum_nat (f : nat -> R) (N : nat) : R :=
  match N with
  | O => 0
  | S k => Rsum_nat f k + f k
  end.

Lemma nat_pow2_pos : forall m : nat, (1 <= Nat.pow 2 m)%nat.
Proof.
  induction m as [| k IH]; cbn [Nat.pow]; lia.
Qed.

Lemma nat_le_pow2_pred : forall N : nat, (N <= Nat.pow 2 N - 1)%nat.
Proof.
  induction N as [| k IH].
  - cbn [Nat.pow]. lia.
  - pose proof (nat_pow2_pos k). cbn [Nat.pow]. lia.
Qed.

Lemma Rsum_nat_mono : forall (f : nat -> R) m n,
  (forall k, 0 <= f k) -> (m <= n)%nat -> Rsum_nat f m <= Rsum_nat f n.
Proof.
  intros f m n Hf Hmn. induction n as [| k IH].
  - assert (m = O) by lia; subst; lra.
  - destruct (le_lt_dec m k) as [Hle | Hgt].
    + cbn [Rsum_nat]. specialize (IH Hle). pose proof (Hf k). lra.
    + assert (m = S k) by lia; subst; lra.
Qed.

Lemma Rsum_nat_block_bound : forall (f : nat -> R) a b M,
  (a <= b)%nat ->
  (forall k, (a <= k < b)%nat -> f k <= M) ->
  Rsum_nat f b - Rsum_nat f a <= INR (b - a) * M.
Proof.
  intros f a b M Hab Hbd. induction b as [| k IH].
  - assert (a = O) by lia; subst; simpl; lra.
  - destruct (le_lt_dec a k) as [Hle | Hgt].
    + cbn [Rsum_nat].
      assert (HIH : Rsum_nat f k - Rsum_nat f a <= INR (k - a) * M)
        by (apply IH; [exact Hle | intros j Hj; apply Hbd; lia]).
      assert (Hk : f k <= M) by (apply Hbd; lia).
      replace (S k - a)%nat with (S (k - a))%nat by lia.
      rewrite S_INR. lra.
    + assert (a = S k) by lia; subst.
      replace (S k - S k)%nat with O by lia. cbn [INR]. lra.
Qed.

(** Full p-series convergence for ALL `1 < sg` via dyadic Cauchy condensation. *)
Theorem pseries_converges_gt_1 : forall sg,
  1 < sg ->
  exists L : R, Un_cv (Rsum_nat (radial_decay sg)) L.
Proof.
  intros sg Hsg.
  set (a := radial_decay sg).
  assert (Ha_pos : forall k, 0 <= a k) by (intros k; apply radial_decay_nonneg).
  set (r := exp ((1 - sg) * ln 2)).
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (rewrite <- exp_0; unfold r; apply exp_increasing; nra).
  assert (Hblock : forall m : nat,
    Rsum_nat a (Nat.pow 2 (S m) - 1)%nat - Rsum_nat a (Nat.pow 2 m - 1)%nat <= pow r m).
  { intros m.
    pose proof (nat_pow2_pos m) as H2m.
    assert (Hlen : ((Nat.pow 2 (S m) - 1) - (Nat.pow 2 m - 1) = Nat.pow 2 m)%nat)
      by (cbn [Nat.pow]; lia).
    assert (Hpow_INR : INR (Nat.pow 2 m) = pow 2 m).
    { clear. induction m as [| k IH]; [reflexivity |].
      cbn [Nat.pow pow]. rewrite mult_INR, IH. replace (INR 2) with 2 by (simpl; lra). ring. }
    assert (Hpow2_eq : pow 2 m = exp (INR m * ln 2)).
    { clear - Hln2. induction m as [| k IH]; cbn [pow].
      - cbn [INR]. replace (0 * ln 2) with 0 by ring. symmetry; apply exp_0.
      - rewrite IH, S_INR.
        replace ((INR k + 1) * ln 2) with (ln 2 + INR k * ln 2) by ring.
        rewrite exp_plus, exp_ln by lra. reflexivity. }
    assert (Hrm : pow r m = exp (INR m * (1 - sg) * ln 2)).
    { clear. induction m as [| k IH]; cbn [pow].
      - cbn [INR]. replace (0 * (1 - sg) * ln 2) with 0 by ring. symmetry; apply exp_0.
      - rewrite IH, S_INR. unfold r.
        rewrite <- exp_plus. f_equal; ring. }
    apply Rle_trans with (INR ((Nat.pow 2 (S m) - 1) - (Nat.pow 2 m - 1)) *
                          exp (- sg * ln (INR (Nat.pow 2 m)))).
    - apply Rsum_nat_block_bound; [cbn [Nat.pow]; lia |].
      intros k [Hk1 Hk2]. unfold a, radial_decay.
      assert (Hge : INR (Nat.pow 2 m) <= INR (S k)) by (apply le_INR; lia).
      assert (H2p : 0 < INR (Nat.pow 2 m)) by (apply lt_0_INR; lia).
      assert (Hln_le : ln (INR (Nat.pow 2 m)) <= ln (INR (S k))).
      { destruct Hge as [Hlt | ->]; [left; apply ln_increasing; assumption | right; reflexivity]. }
      assert (Hexp_le : - sg * ln (INR (S k)) <= - sg * ln (INR (Nat.pow 2 m))) by nra.
      destruct Hexp_le as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
    - rewrite Hlen, Hpow_INR, Hpow2_eq, ln_exp, Hrm, <- exp_plus.
      replace (INR m * ln 2 + - sg * (INR m * ln 2))
        with (INR m * (1 - sg) * ln 2) by ring.
      lra. }
  assert (Hdyad : forall M : nat, Rsum_nat a (Nat.pow 2 M - 1)%nat <= (1 - pow r M) / (1 - r)).
  { induction M as [| m IH].
    - cbn [Nat.pow pow]. replace (1 - 1)%nat with O by lia. cbn [Rsum_nat].
      replace ((1 - 1) / (1 - r)) with 0 by (field; lra). lra.
    - pose proof (Hblock m) as Hb.
      assert (Hstep : (1 - pow r m) / (1 - r) + pow r m = (1 - pow r (S m)) / (1 - r))
        by (cbn [pow]; field; lra).
      lra. }
  assert (Hbound : bound (EUn (Rsum_nat a))).
  { exists (/ (1 - r)). intros x [N ->].
    apply Rle_trans with (Rsum_nat a (Nat.pow 2 N - 1)%nat);
      [apply Rsum_nat_mono; [exact Ha_pos | apply nat_le_pow2_pred] |].
    apply Rle_trans with ((1 - pow r N) / (1 - r)); [apply Hdyad |].
    assert (HrN : 0 < pow r N) by (apply pow_lt; exact Hr0).
    unfold Rdiv. assert (Hinv : 0 < / (1 - r)) by (apply Rinv_0_lt_compat; lra). nra. }
  assert (Hgrow : Un_growing (Rsum_nat a)).
  { intros n. cbn [Rsum_nat]. pose proof (Ha_pos n). lra. }
  destruct (Un_cv_crit (Rsum_nat a) Hgrow Hbound) as [L HL].
  exists L; exact HL.
Qed.

(** Comparison test: any real sequence dominated by `B * radial_decay sg k`
    with `1 < sg` has a convergent partial-sum sequence. *)
Theorem Rsum_nat_converges_of_pseries_dom : forall (f : nat -> R) B sg,
  0 <= B -> 1 < sg ->
  (forall k, Rabs (f k) <= B * radial_decay sg k) ->
  exists L : R, Un_cv (Rsum_nat f) L.
Proof.
  intros f B sg HB Hsg Hdom.
  set (a := radial_decay sg).
  destruct (pseries_converges_gt_1 sg Hsg) as [La HLa].
  pose proof (CV_Cauchy (Rsum_nat a) (exist _ La HLa)) as Hca.
  assert (Hc : Cauchy_crit (Rsum_nat f)); [| destruct (R_complete _ Hc) as [L HL]; exists L; exact HL].
  intros eps Heps.
  destruct (Hca (eps / (B + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
  exists N. intros n m Hn Hm.
  assert (Hmain : forall p q, (N <= p)%nat -> (p <= q)%nat ->
    Rabs (Rsum_nat f q - Rsum_nat f p) < eps).
  { intros p q Hp Hpq.
    apply Rle_lt_trans with (Rsum_nat (fun k => B * a k) q - Rsum_nat (fun k => B * a k) p);
      [|].
    - induction q as [| k IH].
      + assert (p = O) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra.
      + destruct (le_lt_dec p k) as [Hle | Hgt].
        * specialize (IH Hle). cbn [Rsum_nat].
          replace (Rsum_nat f k + f k - Rsum_nat f p)
            with ((Rsum_nat f k - Rsum_nat f p) + f k) by ring.
          apply Rle_trans with (Rabs (Rsum_nat f k - Rsum_nat f p) + Rabs (f k));
            [apply Rabs_triang |].
          pose proof (Hdom k). change (a k) with (radial_decay sg k). lra.
        * assert (p = S k) by lia; subst; rewrite Rminus_diag_eq, Rabs_R0 by reflexivity; lra.
    - assert (Hscale : forall r, Rsum_nat (fun k => B * a k) r = B * Rsum_nat a r).
      { induction r as [| k IH]; cbn [Rsum_nat]; [ring | rewrite IH; ring]. }
      rewrite !Hscale.
      assert (Hdiff : B * Rsum_nat a q - B * Rsum_nat a p = B * (Rsum_nat a q - Rsum_nat a p)) by ring.
      rewrite Hdiff.
      assert (Hnonneg : 0 <= Rsum_nat a q - Rsum_nat a p).
      { assert (Hm2 : Rsum_nat a p <= Rsum_nat a q)
          by (apply Rsum_nat_mono; [intros k; apply radial_decay_nonneg | exact Hpq]).
        lra. }
      pose proof (HN q p ltac:(lia) Hp) as Hq. unfold R_dist in Hq.
      rewrite Rabs_pos_eq in Hq by exact Hnonneg.
      assert (Hlt1 : B * (Rsum_nat a q - Rsum_nat a p) <= B * (eps / (B + 1)))
        by (apply Rmult_le_compat_l; lra).
      assert (Hlt2 : B * (eps / (B + 1)) < eps).
      { unfold Rdiv.
        assert (Hinv : 0 < / (B + 1)) by (apply Rinv_0_lt_compat; lra).
        replace (B * (eps * / (B + 1))) with (eps * (B * / (B + 1))) by ring.
        assert (Hfrac : B * / (B + 1) < 1).
        { apply Rmult_lt_reg_r with (B + 1); [lra |].
          rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra. lra. }
        nra. }
      lra. }
  unfold R_dist. destruct (le_lt_dec m n).
  - apply Hmain; lia.
  - rewrite Rabs_minus_sym. apply Hmain; lia.
Qed.

(** ========================================================================= *)
(** 3. VANISHING & STEP BOUNDS ON `0 < sg` AND THE MIRRORED STRIP             *)
(** ========================================================================= *)

Theorem radial_decay_cv_0 : forall sg,
  0 < sg -> Un_cv (radial_decay sg) 0.
Proof.
  intros sg Hsg eps Heps.
  set (M := exp (- ln eps / sg)).
  destruct (archimed M) as [Hu _].
  exists (Z.to_nat (Z.max 0 (up M))).
  intros n Hn. unfold R_dist, radial_decay. rewrite Rminus_0_r.
  rewrite Rabs_pos_eq by (left; apply exp_pos).
  assert (Hn_gt : M < INR (S n)).
  { apply Rlt_le_trans with (IZR (up M)); [exact Hu |].
    apply Rle_trans with (IZR (Z.max 0 (up M))); [apply IZR_le; lia |].
    rewrite INR_IZR_INZ. apply IZR_le.
    rewrite <- (Z2Nat.id (Z.max 0 (up M))) by lia. lia. }
  assert (HM_pos : 0 < M) by (unfold M; apply exp_pos).
  assert (Hln_gt : - ln eps / sg < ln (INR (S n))).
  { unfold M in Hn_gt. rewrite <- (ln_exp (- ln eps / sg)).
    apply ln_increasing; [apply exp_pos | exact Hn_gt]. }
  assert (Hmul : - sg * ln (INR (S n)) < ln eps).
  { pose proof (Rmult_lt_compat_l sg _ _ Hsg Hln_gt) as Hlt.
    replace (sg * (- ln eps / sg)) with (- ln eps) in Hlt by (field; lra).
    lra. }
  rewrite <- (exp_ln eps Heps). apply exp_increasing. exact Hmul.
Qed.

(** Throughout the mirrored strip `0 < sg < 1`, BOTH `sg` and its mirror
    `u_not_sign sg = 1 - sg` vanish along the radial decay line. *)
Corollary radial_decay_strip_mirror_cv_0 : forall sg,
  0 < sg < 1 ->
  Un_cv (radial_decay sg) 0 /\ Un_cv (radial_decay (u_not_sign sg)) 0.
Proof.
  intros sg Hstrip.
  pose proof (proj1 (mirrored_strip_invariance sg) Hstrip) as Hmir.
  split; apply radial_decay_cv_0; lra.
Qed.

(** Pure 1D radial step bound: dividing by `c >= a >= 1` raises the decay
    exponent from `sg` to `sg + 1 > 1` (lifting from the strip into `Re > 1`!). *)
Lemma radial_decay_step_bound : forall sg a c,
  0 < sg -> 1 <= a -> a <= c ->
  exp (- sg * ln c) / c <= exp (- (sg + 1) * ln a).
Proof.
  intros sg a c Hsg Ha Hc.
  assert (Hcp : 0 < c) by lra.
  replace (exp (- sg * ln c) / c) with (exp (- (sg + 1) * ln c)).
  - assert (Hln_le : ln a <= ln c).
    { destruct Hc as [Hlt | ->]; [left; apply ln_increasing; lra | right; reflexivity]. }
    assert (He : - (sg + 1) * ln c <= - (sg + 1) * ln a) by nra.
    destruct He as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity].
  - replace (- (sg + 1) * ln c) with (- sg * ln c + - ln c) by ring.
    rewrite exp_plus, exp_Ropp, exp_ln by exact Hcp. reflexivity.
Qed.

Lemma exp_neg_sg_cv_0 : forall sg,
  0 < sg -> Un_cv (fun N => exp (- sg * ln (INR (S N)))) 0.
Proof.
  intros sg Hsg e0 He0.
  destruct (archimed (exp (/ sg * ln (/ e0 + 1)))) as [Hu _].
  exists (Z.to_nat (Z.max 0 (up (exp (/ sg * ln (/ e0 + 1)))))).
  intros n Hn; unfold R_dist; rewrite Rminus_0_r, Rabs_pos_eq by (left; apply exp_pos).
  assert (Hbig : exp (/ sg * ln (/ e0 + 1)) < INR (S n)).
  { apply Rlt_le_trans with (IZR (up (exp (/ sg * ln (/ e0 + 1))))); [exact Hu |].
    apply Rle_trans with (IZR (Z.max 0 (up (exp (/ sg * ln (/ e0 + 1)))))); [apply IZR_le; lia |].
    rewrite INR_IZR_INZ; apply IZR_le; rewrite <- (Z2Nat.id (Z.max 0 _)) by lia; lia. }
  assert (Hln : ln (/ e0 + 1) < sg * ln (INR (S n))).
  { apply (Rmult_lt_reg_l (/ sg)); [apply Rinv_0_lt_compat; exact Hsg |].
    rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
    rewrite <- (ln_exp (/ sg * ln (/ e0 + 1))).
    apply ln_increasing; [apply exp_pos | exact Hbig]. }
  apply Rlt_trans with (/ (/ e0 + 1)).
  - replace (- sg * ln (INR (S n))) with (- (sg * ln (INR (S n)))) by ring.
    rewrite exp_Ropp.
    replace (/ (/ e0 + 1)) with (/ exp (ln (/ e0 + 1)))
      by (rewrite exp_ln by (pose proof (Rinv_0_lt_compat e0 He0); lra); reflexivity).
    apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply exp_pos | apply exp_increasing; exact Hln].
  - apply (Rmult_lt_reg_l (/ e0 + 1)); [pose proof (Rinv_0_lt_compat e0 He0); lra |].
    rewrite Rinv_r by (pose proof (Rinv_0_lt_compat e0 He0); lra).
    replace ((/ e0 + 1) * e0) with (1 + e0) by (field; lra); lra.
Qed.

Lemma INR_lt_pow2 : forall n : nat, INR n < pow 2 n.
Proof.
  induction n as [| k IH].
  - cbn; lra.
  - rewrite S_INR. change (pow 2 (S k)) with (2 * pow 2 k).
    assert (H1 : 1 <= pow 2 k)
      by (clear IH; induction k as [| m IH1]; [cbn; lra | change (pow 2 (S m)) with (2 * pow 2 m); lra]).
    lra.
Qed.
