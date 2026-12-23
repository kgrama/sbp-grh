(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d6_PeterssonSqrtWedge.v — Prime Irrational-Sqrt Gap & Siegel-Petersson
 *   Collision Wedge Applied to prime_rem_q, Moving-Base Drift & Strip Idele.
 *
 *  Applies the [P03a] Siegel + [P03b] Petersson wedge directly onto the
 *  moving-base ERH stack:
 *    1. Unconditional prime irrational-square-root & integer Petersson strict
 *       margin ([prime_not_square_Z], [prime_sqrt_rational_repulsion],
 *       [petersson_int_strict_margin]): for every prime [p] and integer [a]
 *       with [|a| <= 2 * sqrt p], [a^2 <= 4p - 1] and
 *       [2 * sqrt p - |a| >= 1 / (4 * sqrt p)].
 *    2. [petersson_siegel_wedge_bounds_prime_rem]: colliding [SiegelLowerCyl]
 *       with [PeterssonUpperCyl] at lever [X^(1 - beta)] forces
 *       [|prime_rem_q q c_q X| <= (err_lo + err_hi) * X^(beta - 1)] while
 *       preserving the Petersson spanning margin [diag / 2 <= diag + off_diag].
 *    3. [petersson_siegel_wedge_drives_moving_base] &
 *       [petersson_siegel_wedge_contracts_strip_idele]: explicitly constructs
 *       the moving-base trajectory [(rho_w, beta_w)] from the wedge and
 *       contracts [|idele_log_norm (strip_idele s)| <= beta - 1/2] (collapsing
 *       to [idele_norm = 1] and [|cayley_S1|^2 = 1] at [beta = 1/2]).
 *    4. [P87ar_PrimeCylinderSum] integration:
 *       - 4a (unconditional): [pp_petersson_margin_sum_lower_theta] sums the
 *         per-prime integer Petersson gap over [primes_up_to X] weighted by
 *         [bvcyl_inv_rho (pp_cyl lnB p)], proving rebase invariance and the
 *         lower bound [pp_theta_cyl lnB1 X / (4 * sqrt X)].
 *       - 4b-4c (conditional on [pp_wedge_hyp]):
 *         [pp_wedge_implies_pp_sum_beta_cancel] feeds [P87ar] and [P87ap4c],
 *         and [pp_petersson_wedge_closes_rh_and_idele] unifies [pp_sum_beta_cancel],
 *         [wedge_hyp], strip-idele contraction, and at [beta = 1/2]
 *         [P87ap] right-half non-vanishing, [riemann_hypothesis], and
 *         [idele_norm = 1 /\ |cayley_S1|^2 = 1].
 *    5. Unconditional base-inversion laws & non-collapse witness:
 *       [pp_cyl_base_inversion_laws] proves [lnB -> -lnB] negates [pp_rho] and
 *       [pp_theta_rho], inverts and order-reverses magnitudes [n -> 1/n], and
 *       leaves [pp_theta_cyl] and [pp_prime_rem_cyl] invariant;
 *       [base_inversion_ineq_mirror_and_non_collapse] proves inverting [M]
 *       mirrors [<=] to [>=] at [beta <-> 1 - beta], [M <= /M <-> M <= 1], and
 *       every off-line growth [M X = X^(sg - 1/2)] ([1/2 < sg < 1]) satisfies
 *       both inverted Mertens bounds while violating [C0 * X^eps] for
 *       [eps = (sg - 1/2) / 2].
 *    6. [rh_hpp_mirror_intercept]: unifies the unconditional idele-shell
 *       mirror pinch equivalence with the conditional [pp_wedge_hyp]
 *       RH-Hilbert-Polya-Petersson intercept, collapsing at [beta = 1/2] to
 *       [riemann_hypothesis], [pp_sum_beta_cancel], [P87ap] right-half
 *       non-vanishing, mirror equality [idele_norm s = idele_norm s_mir = 1],
 *       [|cayley_S1|^2 = 1] on both sides, and Hermitian [cf_kuttaka_op].
 *    7. Selmer mirror bridge ([P00V_SelmerCylinder] + [P108c_GrhGapContract]):
 *       - 7a (unconditional): [selmer_mirror_witnesses_pp_wedge_budget] links
 *         the modular negation-mirror orbit partition, complement-mirror
 *         injectivity preservation, and strict intercept disjointness to the
 *         [C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X))] budget in both
 *         [lnB] and [-lnB].
 *       - 7b (conditional on [pp_selmer_mirror_wedge_hyp]):
 *         [selmer_mirror_rh_hpp_intercept] discharges [pp_wedge_hyp] in both
 *         [lnB] and [-lnB] and drives [rh_hpp_mirror_intercept].
 *
 *  Scope note: Sections 1, 4a, 5, the first conjunct of Section 6, and 7a
 *  are unconditional; Sections 2-3, 4b-4c, the second conjunct of Section 6,
 *  and 7b remain conditional on the global cross-prime Petersson-Siegel wedge.
 *  formally apply the [P03a]/[P03b] wedge at lever [X^(1 - beta)] to drive the
 *  prime-cylinder sum, moving base, RH, and strip idele defect. Exhibiting
 *  the global cross-prime Petersson wedge at [beta < 1] remains the open
 *  analytic step of Quasi-ERH / ERH.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N06_RebaseLine N15_VonMangoldtLine
                        N19_ResidueModLine
                        N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00F_TwoReadings P00V_SelmerCylinder
                        P01_BaseVariantCylinder
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P85f1_ComplexSeriesCore P87ad1_GraySpectralPinpoint
                        P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum P02b_PrimePositionCylinder
                        P108a_RiemannStripEta
                        P108c_GrhGapContract
                        P108h_CfKuttakaSpectralOp
                        P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation
                        P108q1_RamanujanCfStepCore
                        P125d1_MovingBaseCore P125d2_MovingBaseErhClosures
                        P125d5_HilbertPolyaInStrip.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNCONDITIONAL PRIME IRRATIONAL-SQRT & INTEGER PETERSSON STRICT WEDGE   *)
(** ========================================================================= *)

Lemma prime_div_sq :
  forall (p a : Z), Z.prime p -> (p | a * a)%Z -> (p | a)%Z.
Proof.
  intros p a Hp Hdiv.
  destruct Hp as [Hp2 Hndiv].
  set (g := Z.gcd p a).
  assert (Hg_nn : (0 <= g)%Z) by apply Z.gcd_nonneg.
  assert (Hgp : (g | p)%Z) by apply Z.gcd_divide_l.
  assert (Hga : (g | a)%Z) by apply Z.gcd_divide_r.
  assert (Hg_le : (g <= p)%Z) by (apply Z.divide_pos_le; [lia | exact Hgp]).
  assert (Hg_ne0 : (g <> 0)%Z).
  { intro Hg0. apply Z.gcd_eq_0_l in Hg0. lia. }
  destruct (Z.eq_dec g p) as [Hgp_eq | Hne].
  - rewrite <- Hgp_eq. exact Hga.
  - assert (Hg1 : (g = 1)%Z).
    { destruct (Z.eq_dec g 1) as [Heq | Hne1]; [exact Heq |].
      exfalso. exact (Hndiv g ltac:(lia) Hgp). }
    exact (Z.gauss p a a Hdiv Hg1).
Qed.

Lemma prime_not_square_Z :
  forall (p m n : Z),
    Z.prime p ->
    (0 < n)%Z ->
    (m * m <> p * (n * n))%Z /\ (1 <= Z.abs (m * m - p * (n * n)))%Z.
Proof.
  intros p m n Hp Hn.
  assert (Hneq : (m * m <> p * (n * n))%Z).
  { pose proof (Z.prime_ge_2 p Hp) as Hp2.
    remember (Z.to_nat n) as k eqn:Hk.
    revert m n Hn Hk.
    induction k as [k IH] using lt_wf_ind.
    intros m n Hn Hk Heq.
    assert (Hpm2 : (p | m * m)%Z) by (exists (n * n)%Z; lia).
    assert (Hpm : (p | m)%Z) by exact (prime_div_sq p m Hp Hpm2).
    destruct Hpm as [m' Hm'].
    assert (Hpn2 : (p | n * n)%Z).
    { exists (m' * m')%Z. nia. }
    assert (Hpn : (p | n)%Z) by exact (prime_div_sq p n Hp Hpn2).
    destruct Hpn as [n' Hn'].
    assert (Hn'_pos : (0 < n')%Z) by nia.
    assert (Hn'_lt : (n' < n)%Z) by nia.
    assert (Hk'_lt : (Z.to_nat n' < k)%nat) by lia.
    apply (IH (Z.to_nat n') Hk'_lt m' n' Hn'_pos eq_refl).
    nia. }
  split; [exact Hneq | lia].
Qed.

Theorem prime_sqrt_rational_repulsion :
  forall (p m n : Z),
    Z.prime p ->
    (0 < n)%Z ->
    / (IZR n * (Rabs (IZR m) + IZR n * sqrt (IZR p))) <=
      Rabs (sqrt (IZR p) - IZR m / IZR n).
Proof.
  intros p m n Hp Hn.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  assert (HpR : 0 <= IZR p) by (apply IZR_le; lia).
  assert (HnR : 0 < IZR n) by (apply IZR_lt; exact Hn).
  assert (Hsp : 0 < sqrt (IZR p)) by (apply sqrt_lt_R0; apply IZR_lt; lia).
  assert (Hden_pos : 0 < IZR n * (Rabs (IZR m) + IZR n * sqrt (IZR p))).
  { apply Rmult_lt_0_compat; [exact HnR | pose proof (Rabs_pos (IZR m)); nra]. }
  destruct (prime_not_square_Z p m n Hp Hn) as [_ HgapZ].
  assert (HgapR : 1 <= Rabs (IZR m * IZR m - IZR p * (IZR n * IZR n))).
  { pose proof (IZR_le _ _ HgapZ) as Hle.
    cbn [IZR] in Hle.
    rewrite abs_IZR, minus_IZR, !mult_IZR in Hle.
    exact Hle. }
  assert (Hprod_ge1 :
    1 <= Rabs (IZR n * sqrt (IZR p) - IZR m) * (Rabs (IZR m) + IZR n * sqrt (IZR p))).
  { apply Rle_trans with
      (Rabs (IZR n * sqrt (IZR p) - IZR m) * Rabs (IZR n * sqrt (IZR p) + IZR m)).
    - rewrite <- Rabs_mult.
      replace ((IZR n * sqrt (IZR p) - IZR m) * (IZR n * sqrt (IZR p) + IZR m))
        with (- (IZR m * IZR m - IZR p * (IZR n * IZR n))).
      + rewrite Rabs_Ropp; exact HgapR.
      + assert (Hsq : sqrt (IZR p) * sqrt (IZR p) = IZR p) by (apply sqrt_sqrt; exact HpR).
        nra.
    - apply Rmult_le_compat_l; [apply Rabs_pos |].
      eapply Rle_trans; [apply Rabs_triang |].
      rewrite (Rabs_pos_eq (IZR n * sqrt (IZR p)) ltac:(nra)); lra. }
  apply (Rmult_le_reg_r (IZR n * (Rabs (IZR m) + IZR n * sqrt (IZR p)))); [exact Hden_pos |].
  rewrite Rinv_l by lra.
  replace (Rabs (sqrt (IZR p) - IZR m / IZR n) *
           (IZR n * (Rabs (IZR m) + IZR n * sqrt (IZR p))))
    with ((Rabs (IZR n) * Rabs (sqrt (IZR p) - IZR m / IZR n)) *
          (Rabs (IZR m) + IZR n * sqrt (IZR p))).
  - rewrite <- Rabs_mult.
    replace (IZR n * (sqrt (IZR p) - IZR m / IZR n))
      with (IZR n * sqrt (IZR p) - IZR m) by (field; lra).
    exact Hprod_ge1.
  - rewrite (Rabs_pos_eq (IZR n) ltac:(lra)); ring.
Qed.

Theorem petersson_int_strict_margin :
  forall (p a : Z),
    Z.prime p ->
    Rabs (IZR a) <= 2 * sqrt (IZR p) ->
    (a * a <= 4 * p - 1)%Z /\
    1 <= 4 * IZR p - IZR a * IZR a /\
    / (4 * sqrt (IZR p)) <= 2 * sqrt (IZR p) - Rabs (IZR a).
Proof.
  intros p a Hp Hbd.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  assert (HpR : 0 <= IZR p) by (apply IZR_le; lia).
  assert (Hsp : 0 < sqrt (IZR p)) by (apply sqrt_lt_R0; apply IZR_lt; lia).
  assert (Hsqp : sqrt (IZR p) * sqrt (IZR p) = IZR p) by (apply sqrt_sqrt; exact HpR).
  pose proof (Rabs_pos (IZR a)) as Ha_nn.
  assert (Hsq_le : IZR a * IZR a <= 4 * IZR p).
  { assert (Habs_sq : Rabs (IZR a) * Rabs (IZR a) = IZR a * IZR a)
      by (unfold Rabs; destruct (Rcase_abs (IZR a)); ring).
    nra. }
  assert (HleZ : (a * a <= 4 * p)%Z).
  { apply le_IZR; rewrite !mult_IZR; lra. }
  destruct (prime_not_square_Z p a 2%Z Hp ltac:(lia)) as [Hneq _].
  assert (HstrictZ : (a * a <= 4 * p - 1)%Z) by lia.
  assert (HgapR : 1 <= 4 * IZR p - IZR a * IZR a).
  { pose proof (IZR_le _ _ HstrictZ) as Hle.
    rewrite minus_IZR, !mult_IZR in Hle; lra. }
  repeat split; [exact HstrictZ | exact HgapR |].
  assert (Hfac_pos : 0 < 4 * sqrt (IZR p)) by lra.
  apply (Rmult_le_reg_r (4 * sqrt (IZR p))); [exact Hfac_pos |].
  rewrite Rinv_l by lra.
  assert (Habs_sq : Rabs (IZR a) * Rabs (IZR a) = IZR a * IZR a)
    by (unfold Rabs; destruct (Rcase_abs (IZR a)); ring).
  apply Rle_trans with ((2 * sqrt (IZR p) - Rabs (IZR a)) * (2 * sqrt (IZR p) + Rabs (IZR a))).
  - nra.
  - apply Rmult_le_compat_l; [lra | lra].
Qed.

(** ========================================================================= *)
(** 2. P03a SIEGEL + P03b PETERSSON COLLISION WEDGE ON prime_rem_q            *)
(** ========================================================================= *)

Theorem petersson_siegel_wedge_bounds_prime_rem :
  forall (Place : Type) (pbase : Place -> R)
         (arch_norm : R -> R) (pnorm : Place -> R -> R)
         (h_main V delta rowDim err_lo err_hi diag off_diag beta : R)
         (q : Z) (c_q : R) (X : nat),
    SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo ->
    PeterssonUpperCyl h_main V delta rowDim
      (exp ((1 - beta) * ln (INR X))) (Rabs (prime_rem_q q c_q X)) err_hi diag off_diag ->
    Rabs (prime_rem_q q c_q X) <= (err_lo + err_hi) * exp ((beta - 1) * ln (INR X)) /\
    0 < diag / 2 /\
    diag / 2 <= diag + off_diag.
Proof.
  intros Place pbase arch_norm pnorm h_main V delta rowDim err_lo err_hi diag off_diag beta
         q c_q X HS HP.
  pose proof (petersson_siegel_collision Place pbase arch_norm pnorm h_main V delta rowDim
                (exp ((1 - beta) * ln (INR X))) (Rabs (prime_rem_q q c_q X))
                err_lo err_hi diag off_diag HS HP) as Hcol.
  destruct (petersson_cyl_spanning_margin _ _ _ _ _ _ _ _ _ HP) as [Hd Hsp].
  repeat split; [| exact Hd | exact Hsp].
  eapply Rle_trans; [exact Hcol | right].
  unfold Rdiv; rewrite <- exp_Ropp; f_equal; f_equal; field.
Qed.

(** ========================================================================= *)
(** 3. WEDGE-DRIVEN MOVING BASE, QUASI-ERH & STRIP IDELE CONTRACTION          *)
(** ========================================================================= *)

Definition wedge_hyp (q : Z) (c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists (Place : Type) (pbase : Place -> R)
               (arch_norm : R -> R) (pnorm : Place -> R -> R)
               (h_main V delta rowDim err_lo err_hi diag off_diag : R),
          SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
          PeterssonUpperCyl h_main V delta rowDim
            (exp ((1 - beta) * ln (INR X))) (Rabs (prime_rem_q q c_q X))
            err_hi diag off_diag /\
          err_lo + err_hi <= C0 * exp (eps * ln (INR X)).

Theorem petersson_siegel_wedge_drives_moving_base :
  forall (Qr lnB0 Qb lnBb Mr Mb D beta : R) (q : Z) (c_q : R),
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D ->
    1 / 2 <= beta < 1 ->
    wedge_hyp q c_q beta ->
    exists (rho_w beta_w : nat -> R),
      value_dial_bounded Mr D rho_w /\
      prime_gain_on_moving_base Qr lnB0 Qb lnBb Mr Mb q c_q rho_w beta_w /\
      linear_base_drift_le Qb lnBb Mb ((beta - 1 / 2) * Qr / (Rabs lnB0 * D)) beta_w.
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D beta q c_q HQr HlnB0 HQb HlnBb HD Hbeta Hwedge.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  set (rho_w := fun _ : nat => if Rlt_le_dec 0 lnB0 then Mr + D else Mr - D).
  set (Kinv := Qr / (Rabs lnB0 * D)).
  assert (HKinv_pos : 0 < Kinv) by (unfold Kinv; apply Rdiv_lt_0_compat; nra).
  set (a_of := fun X : nat => Kinv * ln (Rmax 1 (prime_erh_gain q c_q X)) + 1).
  set (beta_w := fun X : nat => Mb + (Qb / lnBb) * ln (a_of X)).
  assert (Hln_rmax_nn : forall X : nat, 0 <= ln (Rmax 1 (prime_erh_gain q c_q X))).
  { intro X; rewrite <- ln_1.
    pose proof (Rmax_l 1 (prime_erh_gain q c_q X)) as Hge1.
    destruct Hge1 as [Hlt | Heq]; [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
  assert (Ha_ge1 : forall X : nat, 1 <= a_of X)
    by (intro X; unfold a_of; pose proof (Hln_rmax_nn X); nra).
  assert (Hcalpha_eq : forall X : nat, calpha Qb lnBb Mb (beta_w X) = a_of X).
  { intro X; unfold calpha, geo, beta_w.
    replace (lnBb * (Mb + Qb / lnBb * ln (a_of X) - Mb) / Qb) with (ln (a_of X)) by (field; nra).
    apply exp_ln; pose proof (Ha_ge1 X); lra. }
  assert (Horient : forall X : nat, lnB0 * (rho_w X - Mr) = Rabs lnB0 * D).
  { intro X; unfold rho_w; destruct (Rlt_le_dec 0 lnB0) as [Hpos | Hle];
      [rewrite (Rabs_pos_eq lnB0 ltac:(lra)) | rewrite (Rabs_left1 lnB0 Hle)]; ring. }
  exists rho_w, beta_w.
  split.
  - split; [lra |]; intros X _; unfold rho_w; destruct (Rlt_le_dec 0 lnB0).
    + replace (Mr + D - Mr) with D by ring; rewrite Rabs_pos_eq by lra; lra.
    + replace (Mr - D - Mr) with (- D) by ring; rewrite Rabs_Ropp, Rabs_pos_eq by lra; lra.
  - split.
    + intros X HX.
      change (prime_erh_gain q c_q X <= sbp_moving_base_mag Qr lnB0 Qb lnBb Mr Mb rho_w beta_w X).
      unfold sbp_moving_base_mag, geo; rewrite Hcalpha_eq.
      replace (lnB0 * a_of X * (rho_w X - Mr) / Qr)
        with (a_of X * (lnB0 * (rho_w X - Mr)) / Qr) by (unfold Rdiv; ring).
      rewrite Horient.
      replace (a_of X * (Rabs lnB0 * D) / Qr)
        with (ln (Rmax 1 (prime_erh_gain q c_q X)) + Rabs lnB0 * D / Qr)
        by (unfold a_of, Kinv; field; nra).
      apply Rle_trans with (Rmax 1 (prime_erh_gain q c_q X)); [apply Rmax_r |].
      rewrite <- (exp_ln (Rmax 1 (prime_erh_gain q c_q X))) at 1.
      * assert (0 < Rabs lnB0 * D / Qr) by (apply Rdiv_lt_0_compat; nra).
        left; apply exp_increasing; lra.
      * pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra.
    + intros delta Hdelta.
      set (eps := (Rabs lnB0 * D / Qr) * delta).
      assert (Heps : 0 < eps)
        by (unfold eps; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hdelta]).
      destruct (Hwedge eps Heps) as [C0 [HC0 Hcol]].
      set (M := Rmax 1 C0).
      assert (HM1 : 1 <= M) by (unfold M; apply Rmax_l).
      assert (HlnM_nn : 0 <= ln M).
      { rewrite <- ln_1; destruct HM1 as [Hlt | Heq];
          [left; apply ln_increasing; lra | right; f_equal; exact Heq]. }
      exists (Kinv * ln M + 1); split; [nra |].
      intros X HX; rewrite Hcalpha_eq.
      destruct (Hcol X HX) as [Place [pbase [arch_norm [pnorm [h_main [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
      pose proof (proj1 (petersson_siegel_wedge_bounds_prime_rem
                           Place pbase arch_norm pnorm h_main V dl rd el eh dg od beta q c_q X HS HP))
        as Hrem.
      pose proof (ln_INR_nonneg X HX) as HlnX.
      assert (Hgain_le : prime_erh_gain q c_q X <= C0 * exp ((beta - 1 / 2 + eps) * ln (INR X))).
      { unfold prime_erh_gain.
        eapply Rle_trans.
        - apply Rmult_le_compat_r; [left; apply exp_pos | exact Hrem].
        - eapply Rle_trans.
          + apply Rmult_le_compat_r; [left; apply exp_pos |].
            apply Rmult_le_compat_r; [left; apply exp_pos | exact Herr].
          + rewrite !Rmult_assoc, <- !exp_plus; right; f_equal; f_equal; field. }
      assert (Hexp_ge1 : 1 <= exp ((beta - 1 / 2 + eps) * ln (INR X))).
      { rewrite <- exp_0 at 1.
        assert (0 <= (beta - 1 / 2 + eps) * ln (INR X)) by nra.
        destruct H as [Hlt | Heq];
          [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
      assert (Hrmax_le : Rmax 1 (prime_erh_gain q c_q X) <= M * exp ((beta - 1 / 2 + eps) * ln (INR X))).
      { apply Rmax_lub; [nra |].
        eapply Rle_trans; [exact Hgain_le |].
        apply Rmult_le_compat_r; [left; apply exp_pos | unfold M; apply Rmax_r]. }
      assert (Hln_le : ln (Rmax 1 (prime_erh_gain q c_q X)) <=
                       ln M + (beta - 1 / 2 + eps) * ln (INR X)).
      { rewrite <- (ln_exp ((beta - 1 / 2 + eps) * ln (INR X))).
        rewrite <- ln_mult by (try lra; apply exp_pos).
        assert (Hp1 : 0 < Rmax 1 (prime_erh_gain q c_q X))
          by (pose proof (Rmax_l 1 (prime_erh_gain q c_q X)); lra).
        destruct Hrmax_le as [Hlt | Heq];
          [left; apply ln_increasing; [exact Hp1 | exact Hlt] | right; f_equal; exact Heq]. }
      unfold a_of.
      apply Rle_trans with (Kinv * (ln M + (beta - 1 / 2 + eps) * ln (INR X)) + 1); [nra |].
      right; unfold Kinv, eps; field; nra.
Qed.

Theorem petersson_siegel_wedge_contracts_strip_idele :
  forall (Qr lnB0 Qb lnBb Mr Mb D beta : R) (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    0 < Qr -> lnB0 <> 0 -> 0 < Qb -> lnBb <> 0 -> 0 < D ->
    1 / 2 <= beta < 1 ->
    wedge_hyp q c_q beta ->
    (forall s : C, in_critical_strip s -> eta_zero s ->
       Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2) /\
    (beta = 1 / 2 ->
       forall s : C, in_critical_strip s -> eta_zero s ->
         idele_norm (strip_idele s) = 1 /\
         c_norm2 (cayley_S1 (hp_strip_lam s)) = 1).
Proof.
  intros Qr lnB0 Qb lnBb Mr Mb D beta q phi c_q Hq Hprim HQr HlnB0 HQb HlnBb HD Hbeta Hwedge.
  pose proof (Rabs_pos_lt lnB0 HlnB0) as Habs.
  destruct (petersson_siegel_wedge_drives_moving_base
              Qr lnB0 Qb lnBb Mr Mb D beta q c_q HQr HlnB0 HQb HlnBb HD Hbeta Hwedge)
    as [rho_w [beta_w [Hval [Hgain Hdrift]]]].
  assert (Hrate : 0 <= (beta - 1 / 2) * Qr / (Rabs lnB0 * D)).
  { unfold Rdiv; apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; nra]. }
  assert (Hslope : (Rabs lnB0 * D / Qr) * ((beta - 1 / 2) * Qr / (Rabs lnB0 * D)) <= beta - 1 / 2)
    by (right; field; nra).
  destruct (moving_base_quasi_erh_closure Qr lnB0 Qb lnBb Mr Mb D
              ((beta - 1 / 2) * Qr / (Rabs lnB0 * D)) beta q phi c_q rho_w beta_w
              Hq Hprim HQr HlnB0 HQb Hbeta Hrate Hslope Hval Hgain Hdrift)
    as [_ [_ Hstrip]].
  assert (Hdef : forall s : C, in_critical_strip s -> eta_zero s ->
    Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2).
  { intros s Hs Hz.
    rewrite (proj1 (hp_strip_idele_bridge s Hs)).
    exact (proj1 (hp_strip_substrip_iff_gamma beta s Hbeta) (Hstrip s Hs Hz)). }
  split; [exact Hdef |].
  intros Hb_half s Hs Hz.
  pose proof (Hdef s Hs Hz) as Hd.
  rewrite Hb_half in Hd.
  assert (Hlog0 : idele_log_norm (strip_idele s) = 0).
  { unfold Rabs in Hd; destruct (Rcase_abs (idele_log_norm (strip_idele s))); lra. }
  assert (Hn1 : idele_norm (strip_idele s) = 1)
    by exact (proj2 (idele_norm_eq_1_iff (strip_idele s)) Hlog0).
  split; [exact Hn1 |].
  exact (proj1 (proj1 (proj2 (proj2 (proj2 (hp_strip_idele_bridge s Hs))))) Hn1).
Qed.

(** ========================================================================= *)
(** 4. PRIME-CYLINDER SUM (P87ar) + PETERSSON WEDGE => MARGIN SUM, RH & IDELE *)
(** ========================================================================= *)

(** 4a. Unconditional prime-cylinder Petersson margin sum *)
Definition pp_petersson_margin_sum (lnB : R) (a : nat -> Z) (X : nat) : R :=
  Rsum_l (map (fun p => bvcyl_inv_rho (pp_cyl lnB p) *
                        (2 * sqrt (INR p) - Rabs (IZR (a p))))
              (primes_up_to X)).

Theorem pp_petersson_margin_sum_lower_theta :
  forall (lnB1 lnB2 : R) (a : nat -> Z) (X : nat),
    lnB1 <> 0 ->
    lnB2 <> 0 ->
    (1 <= X)%nat ->
    (forall p : nat, In p (primes_up_to X) -> Rabs (IZR (a p)) <= 2 * sqrt (INR p)) ->
    pp_petersson_margin_sum lnB2 a X = pp_petersson_margin_sum lnB1 a X /\
    (forall p : nat, In p (primes_up_to X) ->
       (a p * a p <= 4 * Z.of_nat p - 1)%Z /\
       / (4 * sqrt (INR p)) <= 2 * sqrt (INR p) - Rabs (IZR (a p))) /\
    pp_theta_cyl lnB1 X / (4 * sqrt (INR X)) <= pp_petersson_margin_sum lnB1 a X.
Proof.
  intros lnB1 lnB2 a X H1 H2 HX Hbd.
  assert (Hreb : pp_petersson_margin_sum lnB2 a X = pp_petersson_margin_sum lnB1 a X).
  { unfold pp_petersson_margin_sum.
    apply Rsum_l_map_ext; intros p _.
    rewrite (pp_inv_rho_eq_ln lnB2 p H2), (pp_inv_rho_eq_ln lnB1 p H1); reflexivity. }
  assert (Hgap : forall p : nat, In p (primes_up_to X) ->
    (a p * a p <= 4 * Z.of_nat p - 1)%Z /\
    / (4 * sqrt (INR p)) <= 2 * sqrt (INR p) - Rabs (IZR (a p))).
  { intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [_ [Hpr _]].
    pose proof (proj1 (is_prime_b_iff_Zprime p) Hpr) as HZ.
    pose proof (Hbd p Hp) as Hbp.
    rewrite INR_IZR_INZ in Hbp |- *.
    destruct (petersson_int_strict_margin (Z.of_nat p) (a p) HZ Hbp) as [Hsq [_ Hm]].
    exact (conj Hsq Hm). }
  assert (Hsum_lo : pp_theta_cyl lnB1 X / (4 * sqrt (INR X)) <= pp_petersson_margin_sum lnB1 a X).
  { unfold pp_theta_cyl, pp_petersson_margin_sum, Rdiv.
    rewrite Rmult_comm, <- Rsum_l_map_scale.
    apply Rsum_l_map_le; intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [[Hp2 HpX] _].
    destruct (Hgap p Hp) as [_ Hmp].
    assert (Hp_pos : 0 < INR p) by (apply lt_0_INR; lia).
    assert (Hsp_pos : 0 < sqrt (INR p)) by (apply sqrt_lt_R0; exact Hp_pos).
    assert (Hsp_le : sqrt (INR p) <= sqrt (INR X))
      by (apply sqrt_le_1_alt; apply le_INR; exact HpX).
    assert (Hinv_le : / (4 * sqrt (INR X)) <= / (4 * sqrt (INR p)))
      by (apply Rinv_le_contravar; lra).
    assert (Hln_nn : 0 <= bvcyl_inv_rho (pp_cyl lnB1 p))
      by (rewrite (pp_inv_rho_eq_ln lnB1 p H1); exact (ln_INR_nonneg p ltac:(lia))).
    apply Rmult_le_compat_l with (r := bvcyl_inv_rho (pp_cyl lnB1 p)) in Hinv_le; [| exact Hln_nn].
    apply Rle_trans with (bvcyl_inv_rho (pp_cyl lnB1 p) * / (4 * sqrt (INR p))).
    - rewrite Rmult_comm; exact Hinv_le.
    - apply Rmult_le_compat_l; [exact Hln_nn | exact Hmp]. }
  exact (conj Hreb (conj Hgap Hsum_lo)).
Qed.

(** 4b. Cylinder-native Petersson-Siegel wedge => P87ar & P87ap4c cancellation *)
Definition pp_wedge_hyp (lnB : R) (q_n : nat) (phi_q c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists (Place : Type) (pbase : Place -> R)
               (arch_norm : R -> R) (pnorm : Place -> R -> R)
               (h_main V delta rowDim err_lo err_hi diag off_diag : R),
          SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
          PeterssonUpperCyl h_main V delta rowDim
            (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl lnB X)))
            (Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q))
            err_hi diag off_diag /\
          err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)).

Theorem pp_wedge_implies_pp_sum_beta_cancel :
  forall (lnB : R) (q_n : nat) (phi_q c_q beta : R),
    lnB <> 0 ->
    pp_wedge_hyp lnB q_n phi_q c_q beta ->
    pp_sum_beta_cancel lnB q_n phi_q c_q beta /\
    (0 < phi_q -> 0 < beta < 1 -> Hdec_beta_prop q_n phi_q c_q beta).
Proof.
  intros lnB q_n phi_q c_q beta HlnB Hwedge.
  assert (Hcan : pp_sum_beta_cancel lnB q_n phi_q c_q beta).
  { intros eps Heps.
    destruct (Hwedge eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as [Place [pbase [arch_norm [pnorm [h_main [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
    pose proof (petersson_siegel_collision Place pbase arch_norm pnorm h_main V dl rd
                  (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl lnB X)))
                  (Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q))
                  el eh dg od HS HP) as Hcol_le.
    eapply Rle_trans; [exact Hcol_le |].
    unfold Rdiv; rewrite <- exp_Ropp.
    eapply Rle_trans.
    - apply Rmult_le_compat_r; [left; apply exp_pos | exact Herr].
    - rewrite Rmult_assoc, <- exp_plus; right; f_equal; f_equal; field. }
  split; [exact Hcan |].
  intros Hphi Hbeta.
  exact (proj1 (proj2 (pp_sum_beta_cancel_rebase_and_Hdec lnB lnB q_n phi_q c_q beta
                         HlnB HlnB Hphi Hbeta)) Hcan).
Qed.

(** 4c. Unified P87ar + Petersson wedge => RH, P87ap non-vanishing & strip idele *)
Theorem pp_petersson_wedge_closes_rh_and_idele :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    pp_wedge_hyp lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta ->
    pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta /\
    wedge_hyp q c_q beta /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2) /\
    (beta = 1 / 2 ->
       (forall s L, 1 / 2 < fst s ->
          c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
       (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
       riemann_hypothesis /\
       (forall s : C, in_critical_strip s -> eta_zero s ->
          idele_norm (strip_idele s) = 1 /\
          c_norm2 (cayley_S1 (hp_strip_lam s)) = 1)).
Proof.
  intros lnB q phi c_q beta HlnB Hq Hprim Hbeta Hpwedge.
  pose proof (proj1 (pp_wedge_implies_pp_sum_beta_cancel
                       lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta
                       HlnB Hpwedge)) as Hcan.
  assert (Hwedge : wedge_hyp q c_q beta).
  { intros eps Heps.
    destruct (Hpwedge eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as [Place [pbase [arch_norm [pnorm [h_main [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
    pose proof (proj1 (proj2 (proj2 (pp_prog_sum_cyl_exact_and_step
                  lnB lnB 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q HlnB HlnB)))) as Hrem.
    rewrite (pp_inv_rho_eq_ln lnB X HlnB) in HP, Herr.
    rewrite Hrem in HP.
    exists Place, pbase, arch_norm, pnorm, h_main, V, dl, rd, el, eh, dg, od.
    exact (conj HS (conj HP Herr)). }
  destruct (petersson_siegel_wedge_contracts_strip_idele
              1 1 1 1 0 0 1 beta q phi c_q Hq Hprim
              ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) Hbeta Hwedge)
    as [Hdef Hhalf].
  refine (conj Hcan (conj Hwedge (conj Hdef _))).
  intro Hb_half.
  assert (Hcan_half : pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2))
    by (rewrite <- Hb_half; exact Hcan).
  destruct (pp_sum_sqrt_cancel_closes_half_plane lnB q phi c_q HlnB Hq Hprim Hcan_half)
    as [HL Heta].
  assert (Hrh : riemann_hypothesis).
  { intros s Hs Hz.
    pose proof (Hdef s Hs Hz) as Hd.
    rewrite Hb_half in Hd.
    rewrite (proj1 (hp_strip_idele_bridge s Hs)) in Hd.
    unfold u_sign_mirror, Rabs in Hd |- *.
    destruct (Rcase_abs (1 / 2 - fst s)); lra. }
  exact (conj HL (conj Heta (conj Hrh (Hhalf Hb_half)))).
Qed.

(** ========================================================================= *)
(** 5. BASE INVERSION ON THE PRIME CYLINDER & NON-COLLAPSE WITNESS            *)
(** ========================================================================= *)

Theorem pp_cyl_base_inversion_laws :
  forall (lnB : R) (d : Z) (q X n m : nat) (phi_q c_q : R),
    lnB <> 0 ->
    (1 <= n)%nat ->
    (1 <= m)%nat ->
    pp_rho (- lnB) n = - pp_rho lnB n /\
    exp (lnB * pp_rho lnB n) = INR n /\
    exp ((- lnB) * pp_rho lnB n) = / INR n /\
    exp (lnB * pp_rho lnB n) * exp ((- lnB) * pp_rho lnB n) = 1 /\
    ((n < m)%nat -> exp ((- lnB) * pp_rho lnB m) < exp ((- lnB) * pp_rho lnB n)) /\
    pp_theta_rho (- lnB) X = - pp_theta_rho lnB X /\
    pp_theta_cyl (- lnB) X = pp_theta_cyl lnB X /\
    pp_prime_rem_cyl (- lnB) d q X phi_q c_q = pp_prime_rem_cyl lnB d q X phi_q c_q.
Proof.
  intros lnB d q X n m phi_q c_q HlnB Hn Hm.
  assert (Hmag_of : forall k : nat, (1 <= k)%nat -> exp (lnB * pp_rho lnB k) = INR k).
  { intros k Hk; unfold pp_rho, pp_cyl; cbn [bv_rho].
    replace (lnB * (ln (INR k) / lnB)) with (ln (INR k)) by (field; exact HlnB).
    apply exp_ln; apply lt_0_INR; lia. }
  assert (Hinv_of : forall k : nat, (1 <= k)%nat -> exp ((- lnB) * pp_rho lnB k) = / INR k).
  { intros k Hk.
    replace ((- lnB) * pp_rho lnB k) with (- (lnB * pp_rho lnB k)) by ring.
    rewrite exp_Ropp, (Hmag_of k Hk); reflexivity. }
  assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; lia).
  repeat split.
  - unfold pp_rho, pp_cyl; cbn [bv_rho]; field; exact HlnB.
  - exact (Hmag_of n Hn).
  - exact (Hinv_of n Hn).
  - rewrite (Hmag_of n Hn), (Hinv_of n Hn); field; lra.
  - intro Hnm.
    rewrite (Hinv_of m Hm), (Hinv_of n Hn).
    apply Rinv_lt_contravar; [nra | apply lt_INR; exact Hnm].
  - unfold pp_theta_rho.
    replace (- Rsum_l (map (pp_rho lnB) (primes_up_to X)))
      with ((- 1) * Rsum_l (map (pp_rho lnB) (primes_up_to X))) by ring.
    rewrite <- Rsum_l_map_scale.
    apply Rsum_l_map_ext; intros p _.
    unfold pp_rho, pp_cyl; cbn [bv_rho]; field; exact HlnB.
  - exact (proj1 (proj2 (pp_theta_cyl_rebase_invariant lnB (- lnB) X HlnB ltac:(lra)))).
  - pose proof (proj1 (proj2 (proj2 (pp_prog_sum_cyl_exact_and_step
                  lnB (- lnB) d q X phi_q c_q HlnB ltac:(lra))))) as H1.
    pose proof (proj1 (proj2 (proj2 (pp_prog_sum_cyl_exact_and_step
                  (- lnB) lnB d q X phi_q c_q ltac:(lra) HlnB)))) as H2.
    rewrite H2, H1; reflexivity.
Qed.

Theorem base_inversion_ineq_mirror_and_non_collapse :
  (forall (M C0 beta eps : R) (X : nat),
     0 < M -> 0 < C0 ->
     (M <= C0 * exp ((beta - 1 / 2 + eps) * ln (INR X)) <->
      / C0 * exp (((1 - beta) - 1 / 2 - eps) * ln (INR X)) <= / M)) /\
  (forall M : R, 0 < M ->
     (M <= / M <-> M <= 1) /\
     (M <= / M /\ / M <= M <-> M = 1)) /\
  (forall sg : R, 1 / 2 < sg < 1 ->
     let M := fun X : nat => exp ((sg - 1 / 2) * ln (INR X)) in
     (forall X : nat, (1 <= X)%nat ->
        0 < M X /\
        M X <= exp ((1 / 2) * ln (INR X)) /\
        exp (- (1 / 2) * ln (INR X)) <= / M X /\
        M X * / M X = 1) /\
     (forall C0 : R, 0 <= C0 ->
        let eps := (sg - 1 / 2) / 2 in
        0 < eps /\
        exists X : nat, (1 <= X)%nat /\
          C0 * exp (eps * ln (INR X)) < M X)).
Proof.
  split.
  - intros M C0 beta eps X HM HC0.
    assert (Hrhs_pos : 0 < C0 * exp ((beta - 1 / 2 + eps) * ln (INR X)))
      by (apply Rmult_lt_0_compat; [exact HC0 | apply exp_pos]).
    assert (Hinv_eq :
      / (C0 * exp ((beta - 1 / 2 + eps) * ln (INR X))) =
      / C0 * exp (((1 - beta) - 1 / 2 - eps) * ln (INR X))).
    { rewrite Rinv_mult, <- exp_Ropp; f_equal; f_equal; field. }
    split; intro Hle.
    + rewrite <- Hinv_eq.
      exact (Rinv_le_contravar M (C0 * exp ((beta - 1 / 2 + eps) * ln (INR X))) HM Hle).
    + rewrite <- Hinv_eq in Hle.
      pose proof (Rinv_le_contravar _ _ (Rinv_0_lt_compat _ Hrhs_pos) Hle) as H2.
      rewrite !Rinv_inv in H2; exact H2.
  - split.
    + intros M HM.
      split.
      * split; intro H.
        -- pose proof (Rmult_le_compat_r M _ _ ltac:(lra) H) as H'.
           rewrite Rinv_l in H' by lra; nra.
        -- apply (Rmult_le_reg_r M); [exact HM |].
           rewrite Rinv_l by lra; nra.
      * split.
        -- intros [H1 H2].
           pose proof (Rmult_le_compat_r M _ _ ltac:(lra) H1) as H1'.
           pose proof (Rmult_le_compat_r M _ _ ltac:(lra) H2) as H2'.
           rewrite Rinv_l in H1', H2' by lra; nra.
        -- intro Heq; subst M; rewrite Rinv_1; lra.
    + intros sg Hsg M.
      split.
      * intros X HX.
        assert (Hle_half : M X <= exp ((1 / 2) * ln (INR X))).
        { unfold M.
          pose proof (ln_INR_nonneg X HX) as Hln.
          assert (Hexp : (sg - 1 / 2) * ln (INR X) <= (1 / 2) * ln (INR X)) by nra.
          destruct Hexp as [Hlt | Heq]; [left; apply exp_increasing; exact Hlt | right; f_equal; exact Heq]. }
        split; [unfold M; apply exp_pos |].
        split; [exact Hle_half |].
        split.
        -- replace (- (1 / 2) * ln (INR X)) with (- ((1 / 2) * ln (INR X))) by ring.
           rewrite exp_Ropp.
           apply Rinv_le_contravar; [unfold M; apply exp_pos | exact Hle_half].
        -- unfold M; field; apply Rgt_not_eq, exp_pos.
      * intros C0 HC0 eps.
        assert (Heps : 0 < eps) by (unfold eps; lra).
        split; [exact Heps |].
        set (K := Rmax 1 C0).
        assert (HK1 : 1 <= K) by (unfold K; apply Rmax_l).
        assert (HC0K : C0 <= K) by (unfold K; apply Rmax_r).
        set (R0 := exp ((ln K + 1) / eps)).
        assert (HR0_pos : 0 < R0) by apply exp_pos.
        pose proof (archimed R0) as [Hup _].
        assert (Hup_nn : (0 <= up R0)%Z).
        { assert (H0 : IZR 0 < IZR (up R0)) by (cbn [IZR]; lra).
          apply lt_IZR in H0; lia. }
        set (X := S (Z.to_nat (up R0))).
        exists X; split; [unfold X; lia |].
        assert (HX_gt : R0 < INR X).
        { unfold X; rewrite S_INR, INR_IZR_INZ, Z2Nat.id by exact Hup_nn; lra. }
        assert (Hln_gt : (ln K + 1) / eps < ln (INR X)).
        { rewrite <- (ln_exp ((ln K + 1) / eps)); apply ln_increasing; [exact HR0_pos | exact HX_gt]. }
        assert (Hmul_gt : ln K + 1 < eps * ln (INR X)).
        { apply (Rmult_lt_compat_l eps) in Hln_gt; [| exact Heps].
          replace (eps * ((ln K + 1) / eps)) with (ln K + 1) in Hln_gt by (field; lra).
          exact Hmul_gt || exact Hln_gt. }
        assert (HK_lt : K < exp (eps * ln (INR X))).
        { rewrite <- (exp_ln K) by lra; apply exp_increasing; lra. }
        assert (Hexp_pos : 0 < exp (eps * ln (INR X))) by apply exp_pos.
        unfold M.
        apply Rle_lt_trans with (K * exp (eps * ln (INR X))); [nra |].
        apply Rlt_le_trans with (exp (eps * ln (INR X)) * exp (eps * ln (INR X))); [nra |].
        rewrite <- exp_plus; right; f_equal; unfold eps; field.
Qed.

(** ========================================================================= *)
(** 6. RH-HILBERT-POLYA-PETERSSON (RH-HPP) MIRROR INTERCEPT                   *)
(** ========================================================================= *)

Theorem rh_hpp_mirror_intercept :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R)
         (W : Z) (gs : list Z) (alpha : R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (1 <= W)%Z ->
    gs <> [] ->
    (forall s : C, in_critical_strip s ->
       let s_mir := (1 - fst s, snd s) in
       (Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2 <->
        exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s) /\
        idele_norm (strip_idele s) <= exp (beta - 1 / 2)) /\
       (Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2 <->
        exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s_mir) /\
        idele_norm (strip_idele s_mir) <= exp (beta - 1 / 2))) /\
    (pp_wedge_hyp lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta ->
       (forall s : C, in_critical_strip s -> eta_zero s ->
          let s_mir := (1 - fst s, snd s) in
          1 - beta <= fst s <= beta /\
          exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s) /\
          idele_norm (strip_idele s) <= exp (beta - 1 / 2) /\
          exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s_mir) /\
          idele_norm (strip_idele s_mir) <= exp (beta - 1 / 2)) /\
       (beta = 1 / 2 ->
          riemann_hypothesis /\
          pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2) /\
          (forall s L, 1 / 2 < fst s ->
             c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
          (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
          (forall s : C, in_critical_strip s -> eta_zero s ->
             let s_mir := (1 - fst s, snd s) in
             idele_norm (strip_idele s) = 1 /\
             idele_norm (strip_idele s) = idele_norm (strip_idele s_mir) /\
             c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 /\
             c_norm2 (cayley_S1 (hp_strip_lam s_mir)) = 1 /\
             exists (V : Z -> R) (f : Z -> C) (lam : C),
               is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
               (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
               0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
               snd lam = 0 /\
               s = (u_sign_mirror, fst lam)))).
Proof.
  intros lnB q phi c_q beta W gs alpha HlnB Hq Hprim Hbeta HW Hgs.
  assert (Hshell : forall s : C, in_critical_strip s ->
    let s_mir := (1 - fst s, snd s) in
    (Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2 <->
     exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s) /\
     idele_norm (strip_idele s) <= exp (beta - 1 / 2)) /\
    (Rabs (idele_log_norm (strip_idele s)) <= beta - 1 / 2 <->
     exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s_mir) /\
     idele_norm (strip_idele s_mir) <= exp (beta - 1 / 2))).
  { intros s Hs s_mir.
    pose proof (proj1 (proj2 (proj2 (proj1 hp_strip_mirror_inversion_and_non_collapse s Hs)))) as Hmlog.
    fold s_mir in Hmlog.
    split.
    - unfold idele_norm; rewrite !exp_le_iff.
      split; unfold Rabs; destruct (Rcase_abs (idele_log_norm (strip_idele s))); lra.
    - unfold idele_norm; rewrite !exp_le_iff, Hmlog.
      split; unfold Rabs; destruct (Rcase_abs (idele_log_norm (strip_idele s))); lra. }
  split; [exact Hshell |].
  intro Hpwedge.
  destruct (pp_petersson_wedge_closes_rh_and_idele lnB q phi c_q beta HlnB Hq Hprim Hbeta Hpwedge)
    as [Hcan [_ [Hdef Hhalf]]].
  split.
  - intros s Hs Hz s_mir.
    pose proof (Hdef s Hs Hz) as Hd.
    pose proof (proj1 (hp_strip_idele_bridge s Hs)) as Hlog.
    assert (Hsub : 1 - beta <= fst s <= beta).
    { apply (proj2 (hp_strip_substrip_iff_gamma beta s Hbeta)).
      rewrite <- Hlog; exact Hd. }
    destruct (proj1 (proj1 (Hshell s Hs)) Hd) as [Hs1 Hs2].
    destruct (proj1 (proj2 (Hshell s Hs)) Hd) as [Hm1 Hm2].
    exact (conj Hsub (conj Hs1 (conj Hs2 (conj Hm1 Hm2)))).
  - intro Hb_half.
    destruct (Hhalf Hb_half) as [HL [Heta [Hrh Hic]]].
    assert (Hcan_half : pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2))
      by (rewrite <- Hb_half; exact Hcan).
    destruct (hp_strip_idele_p108k_iff_rh W gs alpha HW Hgs) as [H1 [H2 H3]].
    pose proof (proj1 H3 (proj1 H2 (proj1 H1 Hrh))) as Hop.
    refine (conj Hrh (conj Hcan_half (conj HL (conj Heta _)))).
    intros s Hs Hz s_mir.
    destruct (Hic s Hs Hz) as [Hn1 Hc1].
    destruct (proj1 hp_strip_mirror_inversion_and_non_collapse s Hs)
      as [_ [_ [_ [Hn_inv [Hc_inv _]]]]].
    fold s_mir in Hn_inv, Hc_inv.
    assert (Hn_mir : idele_norm (strip_idele s_mir) = 1)
      by (rewrite Hn_inv, Hn1, Rinv_1; reflexivity).
    assert (Hc_mir : c_norm2 (cayley_S1 (hp_strip_lam s_mir)) = 1)
      by (rewrite Hc_inv, Hc1, Rinv_1; reflexivity).
    exact (conj Hn1 (conj (eq_trans Hn1 (eq_sym Hn_mir))
            (conj Hc1 (conj Hc_mir (Hop s Hs Hz))))).
Qed.

(** ========================================================================= *)
(** 7. SELMER MIRROR BRIDGE INTO RH-HPP MIRROR INTERCEPT                      *)
(** ========================================================================= *)

(** 7a. Unconditional Selmer mirror orbit & prime-cylinder budget theorem *)
Theorem selmer_mirror_witnesses_pp_wedge_budget :
  forall {G : Type} (lnB : R) (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z))
         (X : nat) (eps C0 err_lo err_hi : R),
    lnB <> 0 ->
    (0 < m_sel)%Z ->
    (1 <= length cs)%nat ->
    NoDup (map (cocycle_vec m_sel active_gens) cs) ->
    Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
    (forall v, In v (map (cocycle_vec m_sel active_gens) cs) ->
       In (vec_neg_mirror m_sel v) (map (cocycle_vec m_sel active_gens) cs)) ->
    err_lo + err_hi <= ln (INR (length cs)) ->
    INR (length active_gens) * ln (IZR m_sel) <=
      C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)) ->
    let vs := map (cocycle_vec m_sel active_gens) cs in
    let fixed_vs := filter (fun v => vec_eqb v (vec_neg_mirror m_sel v)) vs in
    let lower_vs := filter (fun v => vec_ltb v (vec_neg_mirror m_sel v)) vs in
    length cs = (2 * length lower_vs + length fixed_vs)%nat /\
    (2 * length lower_vs + length fixed_vs <= (Z.to_nat m_sel) ^ (length active_gens))%nat /\
    NoDup (map (fun c => vec_neg_mirror m_sel (cocycle_vec m_sel active_gens c)) cs) /\
    NoDup (map (fun c => vec_comp_mirror m_sel (cocycle_vec m_sel active_gens c)) cs) /\
    ((2 <= m_sel)%Z -> (1 <= length active_gens)%nat ->
       forall c : G -> Z,
         ~ (vec_neg_mirror m_sel (cocycle_vec m_sel active_gens c) = cocycle_vec m_sel active_gens c /\
            vec_comp_mirror m_sel (cocycle_vec m_sel active_gens c) = cocycle_vec m_sel active_gens c)) /\
    err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)) /\
    err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl (- lnB) X)).
Proof.
  intros G lnB m_sel mulG chi locals active_gens cs X eps C0 err_lo err_hi
         HlnB Hm Hcs Hnd Hsel Hclosed Herr Hbd vs fixed_vs lower_vs.
  destruct (selmer_neg_mirror_orbit_partition m_sel mulG chi locals active_gens cs
              Hm Hnd Hsel Hclosed) as [Horb Hcnt].
  destruct (selmer_mirrors_preserve_same_count_bound m_sel mulG chi locals active_gens cs
              Hm Hnd Hsel) as [Hnd_neg [Hnd_comp _]].
  assert (Hdisj : (2 <= m_sel)%Z -> (1 <= length active_gens)%nat ->
    forall c : G -> Z,
      ~ (vec_neg_mirror m_sel (cocycle_vec m_sel active_gens c) = cocycle_vec m_sel active_gens c /\
         vec_comp_mirror m_sel (cocycle_vec m_sel active_gens c) = cocycle_vec m_sel active_gens c)).
  { intros Hm2 Hgen c [Hneg Hcomp].
    destruct active_gens as [| g gs]; cbn [length] in Hgen; [lia |].
    unfold vec_neg_mirror, vec_comp_mirror, cocycle_vec in Hneg, Hcomp.
    cbn [map] in Hneg, Hcomp.
    injection Hneg as Hng _. injection Hcomp as Hcg _.
    exact (res_neg_comp_intercepts_disjoint m_sel (res_red m_sel (c g)) Hm2
             (Z.mod_pos_bound (c g) m_sel Hm) (conj Hng Hcg)). }
  assert (Hbud : err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X))).
  { rewrite (pp_inv_rho_eq_ln lnB X HlnB) in Hbd |- *.
    exact (selmer_cylinder_witnesses_gap1_budget m_sel mulG chi locals active_gens cs
             (INR X) eps C0 err_lo err_hi Hm Hcs Hnd Hsel Herr Hbd). }
  assert (Hbud_inv : err_lo + err_hi <= C0 * exp (eps * bvcyl_inv_rho (pp_cyl (- lnB) X))).
  { rewrite (pp_inv_rho_eq_ln (- lnB) X ltac:(lra)).
    rewrite (pp_inv_rho_eq_ln lnB X HlnB) in Hbud.
    exact Hbud. }
  exact (conj Horb (conj Hcnt (conj Hnd_neg (conj Hnd_comp (conj Hdisj (conj Hbud Hbud_inv)))))).
Qed.

(** 7b. Selmer-mirror-backed wedge hypothesis & unified 4-mirror RH-HPP intercept *)
Definition pp_selmer_mirror_wedge_hyp (lnB : R) (q_n : nat) (phi_q c_q beta : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        exists (Place : Type) (pbase : Place -> R)
               (arch_norm : R -> R) (pnorm : Place -> R -> R)
               (h_main V delta rowDim err_lo err_hi diag off_diag : R)
               (G : Type) (m_sel : Z) (mulG : G -> G -> G) (chi : G -> Z)
               (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z)),
          SiegelLowerCyl Place pbase arch_norm pnorm h_main V delta rowDim err_lo /\
          PeterssonUpperCyl h_main V delta rowDim
            (exp ((1 - beta) * bvcyl_inv_rho (pp_cyl lnB X)))
            (Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q))
            err_hi diag off_diag /\
          (0 < m_sel)%Z /\
          (1 <= length cs)%nat /\
          NoDup (map (cocycle_vec m_sel active_gens) cs) /\
          Forall (in_selmer_cylinder m_sel mulG chi locals) cs /\
          (forall v, In v (map (cocycle_vec m_sel active_gens) cs) ->
             In (vec_neg_mirror m_sel v) (map (cocycle_vec m_sel active_gens) cs)) /\
          err_lo + err_hi <= ln (INR (length cs)) /\
          INR (length active_gens) * ln (IZR m_sel) <=
            C0 * exp (eps * bvcyl_inv_rho (pp_cyl lnB X)).

Theorem selmer_mirror_rh_hpp_intercept :
  forall (lnB : R) (q : Z) (phi : Z -> R) (c_q beta : R)
         (W : Z) (gs : list Z) (alpha : R),
    lnB <> 0 ->
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (1 <= W)%Z ->
    gs <> [] ->
    pp_selmer_mirror_wedge_hyp lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta ->
    pp_wedge_hyp lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta /\
    pp_wedge_hyp (- lnB) (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       let s_mir := (1 - fst s, snd s) in
       1 - beta <= fst s <= beta /\
       exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s) /\
       idele_norm (strip_idele s) <= exp (beta - 1 / 2) /\
       exp (- (beta - 1 / 2)) <= idele_norm (strip_idele s_mir) /\
       idele_norm (strip_idele s_mir) <= exp (beta - 1 / 2)) /\
    (beta = 1 / 2 ->
       riemann_hypothesis /\
       pp_sum_beta_cancel lnB (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q (1 / 2) /\
       (forall s L, 1 / 2 < fst s ->
          c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
       (forall sg t, 1 / 2 < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
       (forall s : C, in_critical_strip s -> eta_zero s ->
          let s_mir := (1 - fst s, snd s) in
          idele_norm (strip_idele s) = 1 /\
          idele_norm (strip_idele s) = idele_norm (strip_idele s_mir) /\
          c_norm2 (cayley_S1 (hp_strip_lam s)) = 1 /\
          c_norm2 (cayley_S1 (hp_strip_lam s_mir)) = 1 /\
          exists (V : Z -> R) (f : Z -> C) (lam : C),
            is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V) /\
            (forall g, cf_kuttaka_op W alpha V f g = c_mul lam (f g)) /\
            0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
            snd lam = 0 /\
            s = (u_sign_mirror, fst lam))).
Proof.
  intros lnB q phi c_q beta W gs alpha HlnB Hq Hprim Hbeta HW Hgs Hsw.
  set (qn := Z.to_nat q).
  set (phiq := INR (phi_totient qn)).
  assert (Hw : pp_wedge_hyp lnB qn phiq c_q beta).
  { intros eps Heps.
    destruct (Hsw eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as
      [Place [pbase [arch_norm [pnorm [h_main [V [dl [rd [el [eh [dg [od
        [G [m_sel [mulG [chi [locals [ags [cs
          [HS [HP [Hm [Hcs [Hnd [Hsel [Hcl [Herr Hbd]]]]]]]]]]]]]]]]]]]]]]]]]]].
    destruct (selmer_mirror_witnesses_pp_wedge_budget lnB m_sel mulG chi locals ags cs
                X eps C0 el eh HlnB Hm Hcs Hnd Hsel Hcl Herr Hbd)
      as [_ [_ [_ [_ [_ [Hbud _]]]]]].
    exists Place, pbase, arch_norm, pnorm, h_main, V, dl, rd, el, eh, dg, od.
    exact (conj HS (conj HP Hbud)). }
  assert (Hw_inv : pp_wedge_hyp (- lnB) qn phiq c_q beta).
  { intros eps Heps.
    destruct (Hw eps Heps) as [C0 [HC0 Hcol]].
    exists C0; split; [exact HC0 |].
    intros X HX.
    destruct (Hcol X HX) as
      [Place [pbase [arch_norm [pnorm [h_main [V [dl [rd [el [eh [dg [od [HS [HP Herr]]]]]]]]]]]]]].
    destruct (pp_cyl_base_inversion_laws lnB 1%Z qn X X X phiq c_q HlnB HX HX)
      as [_ [_ [_ [_ [_ [_ [_ Hrem_inv]]]]]]].
    rewrite (pp_inv_rho_eq_ln lnB X HlnB) in HP, Herr.
    rewrite <- (pp_inv_rho_eq_ln (- lnB) X ltac:(lra)) in HP, Herr.
    rewrite <- Hrem_inv in HP.
    exists Place, pbase, arch_norm, pnorm, h_main, V, dl, rd, el, eh, dg, od.
    exact (conj HS (conj HP Herr)). }
  destruct (proj2 (rh_hpp_mirror_intercept lnB q phi c_q beta W gs alpha
                     HlnB Hq Hprim Hbeta HW Hgs) Hw) as [Hpinch Hhalf].
  exact (conj Hw (conj Hw_inv (conj Hpinch Hhalf))).
Qed.
