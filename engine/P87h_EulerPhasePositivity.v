(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87h_EulerPhasePositivity.v — Classical 3-4-1 Phase Positivity on the SBP
    Cylinder & Euler-Product Inequality `|zeta(sg)|^3 |zeta(sg+it)|^4 |zeta(sg+2it)| >= 1`
    (P87 composed analysis series).

    Singular file proving the Hadamard-de la Vallee Poussin 3-4-1 inequality
    directly on the SBP cylinder for all `1 < sg` and all `theta : R`:
      1. `trig_341_nonneg`: `0 <= 3 + 4 * cos x + cos (2 * x)`.
      2. `geom_cos_series_lim` & `deriv_341_nonneg`: limit of the non-negative
         cylinder geometric series yields the non-negative 3-4-1 rational derivative.
      3. `poly_341_le_1`: via MVT on `ln`, for all `0 <= r < 1` and `phi : R`,
           `pow ((1 - r) * (1 - r)) 3 * pow (1 - 2 * r * cos phi + r * r) 4 *
            (1 - 2 * r * cos (2 * phi) + r * r) <= 1`.
      4. `euler_factor_341_ge_1` & `euler_partial_341_ge_1`: exact 3-4-1 lower
         bound `>= 1` on every local Euler factor and every finite Euler product.
      5. `zeta_341_ge_1`: passing to the limit via `euler_product_converges_to_zeta`,
           `1 <= pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2`
         for all `1 < sg` and all `theta : R`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List Reals Lra Lia Rseries SeqProp Ranalysis1 MVT.
From SBP Require Import N05_ContinuousLine N09_RadialDecayLine
                        P00R_CylinderEquivalence P85e_EulerSieve
                        P85f_ComplexDirichlet P85m1_PsiEtaKernel.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TRIGONOMETRIC 3-4-1 POSITIVITY & GEOMETRIC COSINE LIMIT                *)
(** ========================================================================= *)

Lemma cos_double : forall x, cos (2 * x) = 2 * cos x * cos x - 1.
Proof.
  intros x. replace (2 * x) with (x + x) by ring.
  rewrite cos_plus. pose proof (sin2_cos2 x) as H. unfold Rsqr in H. lra.
Qed.

Theorem trig_341_nonneg : forall x,
  0 <= 3 + 4 * cos x + cos (2 * x).
Proof.
  intros x. rewrite cos_double.
  replace (3 + 4 * cos x + (2 * cos x * cos x - 1)) with (2 * ((1 + cos x) * (1 + cos x))) by ring.
  pose proof (Rle_0_sqr (1 + cos x)); unfold Rsqr in *; lra.
Qed.

Lemma quad_denom_pos : forall r phi,
  0 <= r < 1 -> 0 < 1 - 2 * r * cos phi + r * r.
Proof.
  intros r phi [Hr0 Hr1].
  pose proof (COS_bound phi) as [Hc1 Hc2].
  assert (Hge : (1 - r) * (1 - r) <= 1 - 2 * r * cos phi + r * r) by nra.
  nra.
Qed.

Lemma c_pow_polar : forall r phi k,
  c_pow (r * cos phi, r * sin phi) k =
    (pow r k * cos (INR k * phi), pow r k * sin (INR k * phi)).
Proof.
  intros r phi. induction k as [| k IH].
  - cbn [c_pow pow INR]. unfold c_one. rewrite Rmult_0_l, cos_0, sin_0. f_equal; ring.
  - cbn [c_pow pow]. rewrite IH. unfold c_mul; cbn [fst snd].
    rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, cos_plus, sin_plus.
    f_equal; ring.
Qed.

Lemma geom_cos_series_lim : forall r phi,
  0 <= r < 1 ->
  Un_cv (fun K => Rsum_nat (fun k => pow r k * cos (INR (S k) * phi)) K)
        ((cos phi - r) / (1 - 2 * r * cos phi + r * r)).
Proof.
  intros r phi [Hr0 Hr1].
  set (z := (r * cos phi, r * sin phi)).
  set (e := (cos phi, sin phi)).
  set (d := 1 - 2 * r * cos phi + r * r).
  assert (Hd : 0 < d) by (apply quad_denom_pos; lra).
  assert (Hsum_eq : forall K,
    Rsum_nat (fun k => pow r k * cos (INR (S k) * phi)) K =
    fst (c_mul e (c_sum (c_pow z) K))).
  { induction K as [| k IH]; cbn [Rsum_nat c_sum].
    - unfold e, c_mul, c_zero; cbn [fst snd]; ring.
    - rewrite IH. destruct (c_sum (c_pow z) k) as [sx sy].
      unfold z, e, c_mul, c_add; rewrite c_pow_polar; cbn [fst snd].
      rewrite S_INR, Rmult_plus_distr_r, Rmult_1_l, cos_plus. ring. }
  assert (Hclosed : forall K,
    fst (c_mul e (c_sum (c_pow z) K)) - (cos phi - r) / d =
    - fst (c_mul (c_mul e (c_inv (c_sub c_one z))) (c_pow z K))).
  { intros K.
    pose proof (c_geom_sum_identity z K) as Hgeom.
    assert (H1mz_nz : c_sub c_one z <> c_zero).
    { intros H0.
      assert (Hn : c_norm2 (c_sub c_one z) = 0) by (rewrite H0; unfold c_norm2, c_zero; simpl; ring).
      assert (Hnd : c_norm2 (c_sub c_one z) = d).
      { unfold c_norm2, c_sub, c_one, z, d; cbn [fst snd].
        pose proof (sin2_cos2 phi) as Hsc; unfold Rsqr in Hsc.
        replace ((1 - r * cos phi) * (1 - r * cos phi) + (0 - r * sin phi) * (0 - r * sin phi))
          with (1 - 2 * r * cos phi + r * r * (sin phi * sin phi + cos phi * cos phi)) by ring.
        rewrite Hsc; ring. }
      lra. }
    assert (Hsum_inv : c_sum (c_pow z) K = c_mul (c_inv (c_sub c_one z)) (c_sub c_one (c_pow z K))).
    { rewrite <- Hgeom.
      destruct (c_inv (c_sub c_one z)) as [ia ib] eqn:Ei,
               (c_sub c_one z) as [da db] eqn:Ed,
               (c_sum (c_pow z) K) as [sa sb] eqn:Es.
      assert (Hmul_id : c_mul (ia, ib) (da, db) = c_one).
      { rewrite <- Ei, <- Ed.
        replace (c_mul (c_inv (c_sub c_one z)) (c_sub c_one z))
          with (c_mul (c_sub c_one z) (c_inv (c_sub c_one z)))
          by (destruct (c_sub c_one z), (c_inv _); unfold c_mul; simpl; f_equal; ring).
        apply c_mul_inv_r; rewrite Ed; exact H1mz_nz. }
      inversion Hmul_id as [[H1 H2]]; unfold c_mul, c_one in *; cbn [fst snd] in *.
      f_equal; [replace (ia * (da * sa - db * sb) - ib * (da * sb + db * sa))
                  with ((ia * da - ib * db) * sa - (ia * db + ib * da) * sb) by ring
               | replace (ia * (da * sb + db * sa) + ib * (da * sa - db * sb))
                  with ((ia * da - ib * db) * sb + (ia * db + ib * da) * sa) by ring];
        rewrite H1, H2; ring. }
    assert (Heinv : fst (c_mul e (c_inv (c_sub c_one z))) = (cos phi - r) / d).
    { assert (Hd' : 0 < 1 - 2 * r * cos phi + r * r) by exact Hd.
      unfold e, c_mul, c_inv, c_norm2, c_sub, c_one, z, d; cbn [fst snd].
      pose proof (sin2_cos2 phi) as Hsc; unfold Rsqr in Hsc.
      replace ((1 - r * cos phi) * (1 - r * cos phi) + (0 - r * sin phi) * (0 - r * sin phi))
        with (1 - 2 * r * cos phi + r * r)
        by (replace ((1 - r * cos phi) * (1 - r * cos phi) + (0 - r * sin phi) * (0 - r * sin phi))
              with (1 - 2 * r * cos phi + r * r * (sin phi * sin phi + cos phi * cos phi)) by ring;
            rewrite Hsc; ring).
      replace (cos phi * ((1 - r * cos phi) / (1 - 2 * r * cos phi + r * r)) -
               sin phi * (- (0 - r * sin phi) / (1 - 2 * r * cos phi + r * r)))
        with ((cos phi - r * (sin phi * sin phi + cos phi * cos phi)) / (1 - 2 * r * cos phi + r * r))
        by (field; lra).
      rewrite Hsc; field; lra. }
    rewrite Hsum_inv, <- Heinv.
    destruct e as [ex ey], (c_inv (c_sub c_one z)) as [ix iy], (c_pow z K) as [px py].
    unfold c_mul, c_sub, c_one; cbn [fst snd]; ring. }
  intros eps Heps.
  set (M := c_abs (c_mul e (c_inv (c_sub c_one z)))).
  assert (HM : 0 <= M) by (unfold M; apply c_abs_nonneg).
  assert (Hrpow : Un_cv (fun K => pow r K) 0).
  { destruct Hr0 as [Hpos | <-].
    - intros e0 He0. destruct (pow_cv_0 r Hpos Hr1 e0 He0) as [N HN].
      exists N. intros n Hn. unfold R_dist.
      rewrite Rminus_0_r, Rabs_pos_eq by (apply pow_le; lra).
      apply Rle_lt_trans with (pow r N); [| exact HN].
      induction Hn as [| m Hm IH]; [lra |].
      cbn [pow]. apply Rle_trans with (1 * pow r m); [| lra].
      apply Rmult_le_compat_r; [apply pow_le; lra | lra].
    - intros e0 He0. exists 1%nat. intros n Hn. destruct n as [| n']; [lia |].
      unfold R_dist; cbn [pow]. rewrite Rmult_0_l, Rminus_0_r, Rabs_R0; exact He0. }
  destruct (Hrpow (eps / (M + 1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
  exists N. intros K HK. unfold R_dist.
  rewrite Hsum_eq, Hclosed, Rabs_Ropp.
  apply Rle_lt_trans with (c_abs (c_mul (c_mul e (c_inv (c_sub c_one z))) (c_pow z K)));
    [apply c_abs_components |].
  rewrite c_abs_mul.
  assert (Hzk : c_abs (c_pow z K) = pow r K).
  { unfold z; rewrite c_pow_polar. unfold c_abs, c_norm2; cbn [fst snd].
    pose proof (sin2_cos2 (INR K * phi)) as Hsc; unfold Rsqr in Hsc.
    replace (pow r K * cos (INR K * phi) * (pow r K * cos (INR K * phi)) +
             pow r K * sin (INR K * phi) * (pow r K * sin (INR K * phi)))
      with (pow r K * pow r K * (sin (INR K * phi) * sin (INR K * phi) +
                                cos (INR K * phi) * cos (INR K * phi))) by ring.
    rewrite Hsc, Rmult_1_r, sqrt_square by (apply pow_le; exact Hr0). reflexivity. }
  rewrite Hzk.
  specialize (HN K HK). unfold R_dist in HN.
  rewrite Rminus_0_r, Rabs_pos_eq in HN by (apply pow_le; exact Hr0).
  assert (Hle : M * pow r K <= (M + 1) * pow r K) by (pose proof (pow_le r K Hr0); nra).
  apply Rle_lt_trans with ((M + 1) * pow r K); [exact Hle |].
  apply (Rmult_lt_reg_l (/ (M + 1))); [apply Rinv_0_lt_compat; lra |].
  rewrite <- Rmult_assoc, Rinv_l, Rmult_1_l by lra.
  replace (/ (M + 1) * eps) with (eps / (M + 1)) by (field; lra). exact HN.
Qed.

Lemma deriv_341_nonneg : forall r phi,
  0 <= r < 1 ->
  0 <= 3 / (1 - r) +
       4 * ((cos phi - r) / (1 - 2 * r * cos phi + r * r)) +
       (cos (2 * phi) - r) / (1 - 2 * r * cos (2 * phi) + r * r).
Proof.
  intros r phi Hr.
  pose proof (geom_cos_series_lim r 0 Hr) as H0.
  pose proof (geom_cos_series_lim r phi Hr) as H1.
  pose proof (geom_cos_series_lim r (2 * phi) Hr) as H2.
  assert (H0_eq : (cos 0 - r) / (1 - 2 * r * cos 0 + r * r) = 1 / (1 - r)).
  { rewrite cos_0. field; nra. }
  rewrite H0_eq in H0.
  set (L := 3 / (1 - r) +
            4 * ((cos phi - r) / (1 - 2 * r * cos phi + r * r)) +
            (cos (2 * phi) - r) / (1 - 2 * r * cos (2 * phi) + r * r)).
  assert (Hcv : Un_cv (fun K => Rsum_nat (fun k =>
      pow r k * (3 + 4 * cos (INR (S k) * phi) + cos (2 * (INR (S k) * phi)))) K) L).
  { intros eps Heps.
    destruct (H0 (eps / 9) ltac:(lra)) as [N0 HN0].
    destruct (H1 (eps / 12) ltac:(lra)) as [N1 HN1].
    destruct (H2 (eps / 3) ltac:(lra)) as [N2 HN2].
    exists (Nat.max N0 (Nat.max N1 N2)). intros K HK.
    assert (Hlin :
      Rsum_nat (fun k => pow r k * (3 + 4 * cos (INR (S k) * phi) + cos (2 * (INR (S k) * phi)))) K =
      3 * Rsum_nat (fun k => pow r k * cos (INR (S k) * 0)) K +
      4 * Rsum_nat (fun k => pow r k * cos (INR (S k) * phi)) K +
      Rsum_nat (fun k => pow r k * cos (INR (S k) * (2 * phi))) K).
    { clear HK. induction K as [| k IH]; cbn [Rsum_nat]; [ring |].
      rewrite IH, Rmult_0_r, cos_0.
      replace (INR (S k) * (2 * phi)) with (2 * (INR (S k) * phi)) by ring. ring. }
    unfold R_dist, L in *. rewrite Hlin.
    specialize (HN0 K ltac:(lia)). specialize (HN1 K ltac:(lia)). specialize (HN2 K ltac:(lia)).
    unfold R_dist in HN0, HN1, HN2.
    set (s0 := Rsum_nat (fun k => pow r k * cos (INR (S k) * 0)) K).
    set (s1 := Rsum_nat (fun k => pow r k * cos (INR (S k) * phi)) K).
    set (s2 := Rsum_nat (fun k => pow r k * cos (INR (S k) * (2 * phi))) K).
    set (l0 := 1 / (1 - r)).
    set (l1 := (cos phi - r) / (1 - 2 * r * cos phi + r * r)).
    set (l2 := (cos (2 * phi) - r) / (1 - 2 * r * cos (2 * phi) + r * r)).
    replace (3 * s0 + 4 * s1 + s2 - (3 / (1 - r) + 4 * l1 + l2))
      with (3 * (s0 - l0) + 4 * (s1 - l1) + (s2 - l2))
      by (unfold l0; field; lra).
    eapply Rle_lt_trans; [apply Rabs_triang |].
    eapply Rle_lt_trans; [apply Rplus_le_compat_r; apply Rabs_triang |].
    rewrite !Rabs_mult, (Rabs_pos_eq 3), (Rabs_pos_eq 4) by lra.
    fold s0 l0 in HN0; fold s1 l1 in HN1; fold s2 l2 in HN2; lra. }
  assert (Hnn : forall K,
    0 <= Rsum_nat (fun k => pow r k * (3 + 4 * cos (INR (S k) * phi) + cos (2 * (INR (S k) * phi)))) K).
  { induction K as [| k IH]; cbn [Rsum_nat]; [lra |].
    pose proof (pow_le r k (proj1 Hr)).
    pose proof (trig_341_nonneg (INR (S k) * phi)). nra. }
  destruct (Rle_lt_dec 0 L) as [Hle | Hlt]; [exact Hle | exfalso].
  destruct (Hcv (- L / 2) ltac:(lra)) as [N HN].
  specialize (HN N ltac:(lia)); specialize (Hnn N).
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.

(** ========================================================================= *)
(** 2. MVT ON `ln`: SINGLE-PRIME & FINITE EULER PRODUCT 3-4-1 INEQUALITIES    *)
(** ========================================================================= *)

Lemma poly_341_le_1 : forall r phi,
  0 <= r < 1 ->
  pow ((1 - r) * (1 - r)) 3 *
  pow (1 - 2 * r * cos phi + r * r) 4 *
  (1 - 2 * r * cos (2 * phi) + r * r) <= 1.
Proof.
  intros r phi [Hr0 Hr1].
  destruct Hr0 as [Hrpos | <-].
  - set (f := fun x =>
      3 * ln ((1 - x) * (1 - x)) +
      4 * ln (1 - 2 * x * cos phi + x * x) +
      ln (1 - 2 * x * cos (2 * phi) + x * x)).
    set (df := fun x =>
      - 2 * (3 / (1 - x) +
             4 * ((cos phi - x) / (1 - 2 * x * cos phi + x * x)) +
             (cos (2 * phi) - x) / (1 - 2 * x * cos (2 * phi) + x * x))).
    assert (Hderiv : forall x, 0 <= x <= r -> derivable_pt_lim f x (df x)).
    { intros x [Hx0 Hxr].
      assert (Hx1 : 0 <= x < 1) by lra.
      assert (Hd0 : 0 < (1 - x) * (1 - x)) by nra.
      assert (Hd1 : 0 < 1 - 2 * x * cos phi + x * x) by (apply quad_denom_pos; exact Hx1).
      assert (Hd2 : 0 < 1 - 2 * x * cos (2 * phi) + x * x) by (apply quad_denom_pos; exact Hx1).
      assert (Hlin0 : derivable_pt_lim (fun y => (1 - y) * (1 - y)) x (- 2 * (1 - x))).
      { replace (- 2 * (1 - x)) with ((0 - 1) * (1 - x) + (1 - x) * (0 - 1)) by ring.
        apply derivable_pt_lim_mult; apply derivable_pt_lim_minus;
          [apply derivable_pt_lim_const | apply derivable_pt_lim_id
          | apply derivable_pt_lim_const | apply derivable_pt_lim_id]. }
      assert (Hlin1 : forall a, derivable_pt_lim (fun y => 1 - 2 * y * a + y * y) x (2 * x - 2 * a)).
      { intros a.
        replace (2 * x - 2 * a) with ((0 - ((0 * x + 2 * 1) * a + 2 * x * 0)) + (1 * x + x * 1)) by ring.
        apply derivable_pt_lim_plus.
        - apply derivable_pt_lim_minus; [apply derivable_pt_lim_const |].
          apply derivable_pt_lim_mult; [| apply derivable_pt_lim_const].
          apply derivable_pt_lim_mult; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
        - apply derivable_pt_lim_mult; apply derivable_pt_lim_id. }
      assert (Hln0 : derivable_pt_lim (fun y => ln ((1 - y) * (1 - y))) x (/ ((1 - x) * (1 - x)) * (- 2 * (1 - x)))).
      { apply (derivable_pt_lim_comp (fun y => (1 - y) * (1 - y)) ln x);
          [exact Hlin0 | apply derivable_pt_lim_ln; exact Hd0]. }
      assert (Hln1 : derivable_pt_lim (fun y => ln (1 - 2 * y * cos phi + y * y)) x
                       (/ (1 - 2 * x * cos phi + x * x) * (2 * x - 2 * cos phi))).
      { apply (derivable_pt_lim_comp (fun y => 1 - 2 * y * cos phi + y * y) ln x);
          [apply Hlin1 | apply derivable_pt_lim_ln; exact Hd1]. }
      assert (Hln2 : derivable_pt_lim (fun y => ln (1 - 2 * y * cos (2 * phi) + y * y)) x
                       (/ (1 - 2 * x * cos (2 * phi) + x * x) * (2 * x - 2 * cos (2 * phi)))).
      { apply (derivable_pt_lim_comp (fun y => 1 - 2 * y * cos (2 * phi) + y * y) ln x);
          [apply Hlin1 | apply derivable_pt_lim_ln; exact Hd2]. }
      replace (df x) with
        (3 * (/ ((1 - x) * (1 - x)) * (- 2 * (1 - x))) +
         4 * (/ (1 - 2 * x * cos phi + x * x) * (2 * x - 2 * cos phi)) +
         / (1 - 2 * x * cos (2 * phi) + x * x) * (2 * x - 2 * cos (2 * phi)))
        by (unfold df; field; repeat split; lra).
      apply derivable_pt_lim_plus; [apply derivable_pt_lim_plus | exact Hln2].
      - apply derivable_pt_lim_scal; exact Hln0.
      - apply derivable_pt_lim_scal; exact Hln1. }
    assert (Hf0 : f 0 = 0).
    { unfold f.
      replace ((1 - 0) * (1 - 0)) with 1 by ring.
      replace (1 - 2 * 0 * cos phi + 0 * 0) with 1 by ring.
      replace (1 - 2 * 0 * cos (2 * phi) + 0 * 0) with 1 by ring.
      rewrite ln_1; ring. }
    assert (Hfr : f r <= 0).
    { destruct (MVT_cor2 f df 0 r Hrpos (fun c Hc => Hderiv c Hc)) as [c [Hdiff [Hc0 Hcr]]].
      pose proof (deriv_341_nonneg c phi ltac:(lra)) as Hdn.
      unfold df in Hdiff. rewrite Hf0 in Hdiff. nra. }
    assert (Hexp_le : exp (f r) <= 1).
    { rewrite <- exp_0. destruct Hfr as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
    assert (Hd0 : 0 < (1 - r) * (1 - r)) by nra.
    assert (Hd1 : 0 < 1 - 2 * r * cos phi + r * r) by (apply quad_denom_pos; lra).
    assert (Hd2 : 0 < 1 - 2 * r * cos (2 * phi) + r * r) by (apply quad_denom_pos; lra).
    assert (Hexp_eq : exp (f r) =
      pow ((1 - r) * (1 - r)) 3 *
      pow (1 - 2 * r * cos phi + r * r) 4 *
      (1 - 2 * r * cos (2 * phi) + r * r)).
    { unfold f. rewrite !exp_plus.
      replace (3 * ln ((1 - r) * (1 - r)))
        with (ln ((1 - r) * (1 - r)) + ln ((1 - r) * (1 - r)) + ln ((1 - r) * (1 - r))) by ring.
      replace (4 * ln (1 - 2 * r * cos phi + r * r))
        with (ln (1 - 2 * r * cos phi + r * r) + ln (1 - 2 * r * cos phi + r * r) +
              ln (1 - 2 * r * cos phi + r * r) + ln (1 - 2 * r * cos phi + r * r)) by ring.
      rewrite !exp_plus, !exp_ln by assumption. simpl; ring. }
    rewrite <- Hexp_eq; exact Hexp_le.
  - simpl; lra.
Qed.

Theorem euler_factor_341_ge_1 : forall p sg theta,
  (2 <= p)%nat -> 1 < sg ->
  1 <= pow (c_abs (euler_factor p (sg, 0))) 3 *
       pow (c_abs (euler_factor p (sg, theta))) 4 *
       c_abs (euler_factor p (sg, 2 * theta)).
Proof.
  intros p sg theta Hp Hsg.
  set (r := exp (- sg * ln (INR p))).
  set (phi := - theta * ln (INR p)).
  assert (HpR : 2 <= INR p) by (replace 2 with (INR 2) by (simpl; ring); apply le_INR; exact Hp).
  assert (Hln : 0 < ln (INR p)) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hr0 : 0 < r) by (unfold r; apply exp_pos).
  assert (Hr1 : r < 1) by (unfold r; rewrite <- exp_0; apply exp_increasing; nra).
  assert (Hnorm_eq : forall a,
    c_norm2 (c_sub c_one (nat_cpow_neg p (sg, a))) =
    1 - 2 * r * cos (- a * ln (INR p)) + r * r).
  { intros a. unfold c_norm2, c_sub, c_one, nat_cpow_neg, c_exp_cyl, cyl_decode; cbn [fst snd].
    destruct (ccx_0_1_eval (- sg * ln (INR p)) (- a * ln (INR p))) as [Hre Him].
    rewrite Hre, Him. fold r.
    pose proof (sin2_cos2 (- a * ln (INR p))) as Hsc; unfold Rsqr in Hsc.
    replace ((1 - r * cos (- a * ln (INR p))) * (1 - r * cos (- a * ln (INR p))) +
             (0 - r * sin (- a * ln (INR p))) * (0 - r * sin (- a * ln (INR p))))
      with (1 - 2 * r * cos (- a * ln (INR p)) +
            r * r * (sin (- a * ln (INR p)) * sin (- a * ln (INR p)) +
                     cos (- a * ln (INR p)) * cos (- a * ln (INR p)))) by ring.
    rewrite Hsc; ring. }
  assert (Hinv_abs : forall a,
    c_abs (euler_factor p (sg, a)) = / sqrt (1 - 2 * r * cos (- a * ln (INR p)) + r * r)).
  { intros a. unfold euler_factor, c_abs, c_inv, c_norm2; cbn [fst snd].
    set (d := c_norm2 (c_sub c_one (nat_cpow_neg p (sg, a)))).
    assert (Hd_eq : d = 1 - 2 * r * cos (- a * ln (INR p)) + r * r) by apply Hnorm_eq.
    assert (Hd_pos : 0 < d) by (rewrite Hd_eq; apply quad_denom_pos; lra).
    destruct (c_sub c_one (nat_cpow_neg p (sg, a))) as [u v] eqn:Ez; cbn [fst snd].
    assert (Huv : u * u + v * v = d) by (unfold d, c_norm2; cbn [fst snd]; reflexivity).
    assert (Harg : u / (u * u + v * v) * (u / (u * u + v * v)) +
                   - v / (u * u + v * v) * (- v / (u * u + v * v)) = / d).
    { rewrite Huv. replace (u / d * (u / d) + - v / d * (- v / d))
        with ((u * u + v * v) / (d * d)) by (field; lra).
      rewrite Huv; field; lra. }
    rewrite Harg, sqrt_inv by exact Hd_pos. rewrite Hd_eq. reflexivity. }
  rewrite !Hinv_abs.
  replace (- 0 * ln (INR p)) with 0 by ring.
  rewrite cos_0.
  replace (1 - 2 * r * 1 + r * r) with ((1 - r) * (1 - r)) by ring.
  replace (- (2 * theta) * ln (INR p)) with (2 * phi) by (unfold phi; ring).
  fold phi.
  pose proof (poly_341_le_1 r phi ltac:(lra)) as Hpoly.
  assert (Hs0 : 0 < sqrt ((1 - r) * (1 - r))) by (apply sqrt_lt_R0; nra).
  assert (Hs1 : 0 < sqrt (1 - 2 * r * cos phi + r * r)) by (apply sqrt_lt_R0; apply quad_denom_pos; lra).
  assert (Hs2 : 0 < sqrt (1 - 2 * r * cos (2 * phi) + r * r)) by (apply sqrt_lt_R0; apply quad_denom_pos; lra).
  set (s0 := sqrt ((1 - r) * (1 - r))).
  set (s1 := sqrt (1 - 2 * r * cos phi + r * r)).
  set (s2 := sqrt (1 - 2 * r * cos (2 * phi) + r * r)).
  fold s0 in Hs0; fold s1 in Hs1; fold s2 in Hs2.
  assert (Hsq : (pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2) <= 1).
  { replace ((pow s0 3 * pow s1 4 * s2) * (pow s0 3 * pow s1 4 * s2))
      with (pow (s0 * s0) 3 * pow (s1 * s1) 4 * (s2 * s2)) by (simpl; ring).
    unfold s0, s1, s2; rewrite !sqrt_sqrt; [exact Hpoly | | |].
    - left; apply quad_denom_pos; lra.
    - left; apply quad_denom_pos; lra.
    - nra. }
  assert (Hp_pos : 0 < pow s0 3 * pow s1 4 * s2).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; apply pow_lt; assumption | exact Hs2]. }
  assert (Hprod_le1 : pow s0 3 * pow s1 4 * s2 <= 1) by nra.
  assert (Hinv_eq :
    pow (/ s0) 3 * pow (/ s1) 4 * / s2 = / (pow s0 3 * pow s1 4 * s2)).
  { simpl. field. repeat split; lra. }
  rewrite Hinv_eq.
  apply (Rmult_le_reg_r (pow s0 3 * pow s1 4 * s2)); [exact Hp_pos |].
  rewrite Rinv_l by lra. lra.
Qed.

Theorem euler_partial_341_ge_1 : forall ps sg theta,
  Forall (fun p => (2 <= p)%nat) ps -> 1 < sg ->
  1 <= pow (c_abs (euler_partial ps (sg, 0))) 3 *
       pow (c_abs (euler_partial ps (sg, theta))) 4 *
       c_abs (euler_partial ps (sg, 2 * theta)).
Proof.
  intros ps sg theta Hall Hsg.
  induction Hall as [| p ps' Hp Hall' IH]; cbn [euler_partial fold_right].
  - unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring. rewrite sqrt_1; lra.
  - rewrite !c_abs_mul.
    pose proof (euler_factor_341_ge_1 p sg theta Hp Hsg) as Hf.
    replace (pow (c_abs (euler_factor p (sg, 0)) * c_abs (euler_partial ps' (sg, 0))) 3 *
             pow (c_abs (euler_factor p (sg, theta)) * c_abs (euler_partial ps' (sg, theta))) 4 *
             (c_abs (euler_factor p (sg, 2 * theta)) * c_abs (euler_partial ps' (sg, 2 * theta))))
      with ((pow (c_abs (euler_factor p (sg, 0))) 3 *
             pow (c_abs (euler_factor p (sg, theta))) 4 *
             c_abs (euler_factor p (sg, 2 * theta))) *
            (pow (c_abs (euler_partial ps' (sg, 0))) 3 *
             pow (c_abs (euler_partial ps' (sg, theta))) 4 *
             c_abs (euler_partial ps' (sg, 2 * theta)))) by (simpl; ring).
    fold (euler_partial ps' (sg, 0)) (euler_partial ps' (sg, theta)) (euler_partial ps' (sg, 2 * theta)) in *.
    nra.
Qed.

(** ========================================================================= *)
(** 3. LIMIT TO ZETA: `|zeta(sg)|^3 * |zeta(sg + it)|^4 * |zeta(sg + 2it)| >= 1` *)
(** ========================================================================= *)

Lemma c_lim_abs : forall u L,
  c_lim u L -> Un_cv (fun n => c_abs (u n)) (c_abs L).
Proof.
  intros u [lr li] [Hre Him] eps Heps.
  destruct (Hre (eps / 2) ltac:(lra)) as [N1 HN1].
  destruct (Him (eps / 2) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros n Hn.
  specialize (HN1 n ltac:(lia)); specialize (HN2 n ltac:(lia)).
  unfold R_dist in *.
  assert (Hdiff : Rabs (c_abs (u n) - c_abs (lr, li)) <= c_abs (c_sub (u n) (lr, li))).
  { pose proof (c_abs_triang (c_sub (u n) (lr, li)) (lr, li)) as H1.
    replace (c_add (c_sub (u n) (lr, li)) (lr, li)) with (u n) in H1
      by (destruct (u n); unfold c_add, c_sub; simpl; f_equal; ring).
    pose proof (c_abs_triang (c_sub (lr, li) (u n)) (u n)) as H2.
    replace (c_add (c_sub (lr, li) (u n)) (u n)) with (lr, li) in H2
      by (destruct (u n); unfold c_add, c_sub; simpl; f_equal; ring).
    assert (Hsym : c_abs (c_sub (lr, li) (u n)) = c_abs (c_sub (u n) (lr, li))).
    { destruct (u n) as [a b]; unfold c_abs, c_norm2, c_sub; simpl; f_equal; ring. }
    rewrite Hsym in H2. apply Rabs_le; lra. }
  apply Rle_lt_trans with (c_abs (c_sub (u n) (lr, li))); [exact Hdiff |].
  destruct (u n) as [a b]; unfold c_abs, c_norm2, c_sub; cbn [fst snd] in *.
  assert (Hsq : (a - lr) * (a - lr) + (b - li) * (b - li) <=
                (Rabs (a - lr) + Rabs (b - li)) * (Rabs (a - lr) + Rabs (b - li))).
  { pose proof (Rabs_pos (a - lr)); pose proof (Rabs_pos (b - li)).
    assert (Ha : (a - lr) * (a - lr) = Rabs (a - lr) * Rabs (a - lr))
      by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr (a - lr)); unfold Rsqr in *; lra); reflexivity).
    assert (Hb : (b - li) * (b - li) = Rabs (b - li) * Rabs (b - li))
      by (symmetry; rewrite <- Rabs_mult, Rabs_pos_eq by (pose proof (Rle_0_sqr (b - li)); unfold Rsqr in *; lra); reflexivity).
    nra. }
  apply Rle_lt_trans with (Rabs (a - lr) + Rabs (b - li)); [| lra].
  rewrite <- (sqrt_square (Rabs (a - lr) + Rabs (b - li)))
    by (pose proof (Rabs_pos (a - lr)); pose proof (Rabs_pos (b - li)); lra).
  apply sqrt_le_1_alt; exact Hsq.
Qed.

Lemma primes_up_to_ge_2 : forall P,
  Forall (fun p => (2 <= p)%nat) (primes_up_to P).
Proof.
  intros P. generalize (primes_up_to_PrimeDescList P).
  generalize (primes_up_to P). intros ps H.
  induction H as [| p ps' Hp _ _ IH]; constructor; [| exact IH].
  apply is_prime_natb_iff_Zprime in Hp. pose proof (Z.prime_ge_2 _ Hp). lia.
Qed.

(** Main Theorem (Hadamard-de la Vallee Poussin 3-4-1 Inequality on `Re(s) > 1`):
    for ALL `1 < sg` and ALL `theta : R`,
      `1 <= |zeta(sg)|^3 * |zeta(sg + i*theta)|^4 * |zeta(sg + 2*i*theta)|`. *)
Theorem zeta_341_ge_1 : forall sg theta Z0 Z1 Z2,
  1 < sg ->
  c_lim (zeta_partial (sg, 0)) Z0 ->
  c_lim (zeta_partial (sg, theta)) Z1 ->
  c_lim (zeta_partial (sg, 2 * theta)) Z2 ->
  1 <= pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2.
Proof.
  intros sg theta Z0 Z1 Z2 Hsg HZ0 HZ1 HZ2.
  pose proof (c_lim_abs _ _ (euler_product_converges_to_zeta (sg, 0) Z0 Hsg HZ0)) as Ha0.
  pose proof (c_lim_abs _ _ (euler_product_converges_to_zeta (sg, theta) Z1 Hsg HZ1)) as Ha1.
  pose proof (c_lim_abs _ _ (euler_product_converges_to_zeta (sg, 2 * theta) Z2 Hsg HZ2)) as Ha2.
  assert (Hp3 : Un_cv (fun P => pow (c_abs (euler_partial (primes_up_to P) (sg, 0))) 3)
                      (pow (c_abs Z0) 3)).
  { simpl. apply CV_mult; [exact Ha0 | apply CV_mult; [exact Ha0 | apply CV_mult; [exact Ha0 | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto]]]. }
  assert (Hp4 : Un_cv (fun P => pow (c_abs (euler_partial (primes_up_to P) (sg, theta))) 4)
                      (pow (c_abs Z1) 4)).
  { simpl. apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | apply CV_mult; [exact Ha1 | intros e He; exists 0%nat; intros; unfold R_dist; rewrite Rminus_diag_eq, Rabs_R0; auto]]]]. }
  pose proof (CV_mult _ _ _ _ (CV_mult _ _ _ _ Hp3 Hp4) Ha2) as Hcv.
  destruct (Rle_lt_dec 1 (pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2)) as [Hle | Hlt];
    [exact Hle | exfalso].
  destruct (Hcv ((1 - pow (c_abs Z0) 3 * pow (c_abs Z1) 4 * c_abs Z2) / 2) ltac:(lra)) as [N HN].
  specialize (HN N ltac:(lia)).
  pose proof (euler_partial_341_ge_1 (primes_up_to N) sg theta (primes_up_to_ge_2 N) Hsg) as Hge.
  unfold R_dist in HN; destruct (Rabs_def2 _ _ HN); lra.
Qed.
