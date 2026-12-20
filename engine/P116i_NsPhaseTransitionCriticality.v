(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116i_NsPhaseTransitionCriticality.v — Third States & Phase Transitions (Forced & Unforced NS)
 *  1. n-D CF parabolic transition at rho=1/4 (Delta=1-4*rho): Binet vs Jordan (k+1)(b/2)^k vs poles.
 *  2. Forced 3D saddle-node at F_crit=4/27*nu*lam1*Om*, Om_fold=4/9*Om*: bistable/double-root/blow-up.
 *  3. Unforced (F=0): Om_fold contraction-to-amplification, Om* slowing down, nu_crit transition.
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute, zero Classical. (Rocq 9.1.1) *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Rseries Ranalysis1 Lra.
From SBP Require Import P87ah2_LargeData3DLerayContraction
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure
                        P116e_NSInstabilityAndForcedBridge P116f_NDNavierStokesKuttakaCF.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. NS CONTINUED-FRACTION PARABOLIC PHASE TRANSITION AT rho = 1/4          *)
(** ========================================================================= *)

Definition ns_cf_discriminant (rho : R) : R := 1 - 4 * rho.

Lemma pow_div_compat : forall (x y : R) (n : nat), y <> 0 -> pow x n / pow y n = pow (x / y) n.
Proof.
  intros x y n Hy; induction n as [| m IH]; cbn [pow]; [field; lra |].
  assert (Hpm : pow y m <> 0) by (apply pow_nonzero; exact Hy); rewrite <- IH; field; split; assumption.
Qed.

Lemma kcf_P_shifts_Q : forall (c b : R) (k : nat),
  let a (_ : nat) := c in let bs (_ : nat) := b in kcf_P a bs (S k) = c * kcf_Q a bs k.
Proof.
  intros c b k a bs; assert (Hp : forall n, kcf_P a bs (S n) = c * kcf_Q a bs n /\ kcf_P a bs (S (S n)) = c * kcf_Q a bs (S n)).
  { induction n as [| j [IH0 IH1]].
    - destruct (kcf_step_eqs a bs O) as [HP0 [HP1 [HQ0 [HQ1 [HP2 HQ2]]]]]; split; [rewrite HP1, HQ0 | change 2%nat with (S (S O)); rewrite HP2, HP1, HP0, HQ1]; unfold a, bs; ring.
    - destruct (kcf_step_eqs a bs (S j)) as [_ [_ [_ [_ [HP _]]]]]; destruct (kcf_step_eqs a bs j) as [_ [_ [_ [_ [_ HQ]]]]]; split; [exact IH1 | rewrite HP, HQ, IH0, IH1; unfold a, bs; ring]. }
  exact (proj1 (Hp k)).
Qed.

Theorem ns_cf_parabolic_critical_jordan_growth :
  forall b : R, 0 < b ->
  let a (_ : nat) := - (1 / 4) * (b * b) in
  let bs (_ : nat) := b in
  ns_cf_discriminant (1 / 4) = 0 /\
  (forall k : nat, kcf_Q a bs k = (INR k + 1) * pow (b / 2) k /\ 0 < kcf_Q a bs k) /\
  (forall k : nat,
     kcf_P a bs (S k) / kcf_Q a bs (S k) = - (INR k + 1) / (INR k + 2) * (b / 2) /\
     Rabs (kcf_P a bs (S k) / kcf_Q a bs (S k) - (- (b / 2))) = (b / 2) / (INR k + 2)) /\
  (forall w : R, w = a 0%nat / (b + w) <-> w = - (b / 2)).
Proof.
  intros b Hb a bs.
  assert (Hpair : forall k : nat,
    kcf_Q a bs k = (INR k + 1) * pow (b / 2) k /\
    kcf_Q a bs (S k) = (INR (S k) + 1) * pow (b / 2) (S k)).
  { induction k as [| j [IH0 IH1]].
    - destruct (kcf_step_eqs a bs O) as [_ [_ [HQ0 [HQ1 _]]]].
      rewrite HQ0, HQ1; unfold bs; cbn [INR pow]; split; field.
    - destruct (kcf_step_eqs a bs j) as [_ [_ [_ [_ [_ HQ2]]]]].
      split; [exact IH1 | rewrite HQ2, IH1, IH0, (S_INR (S j)), (S_INR j); cbn [pow]; unfold a, bs; field]. }
  assert (HQ_eq : forall k : nat, kcf_Q a bs k = (INR k + 1) * pow (b / 2) k) by (intro k; exact (proj1 (Hpair k))).
  assert (HQ_pos : forall k : nat, 0 < kcf_Q a bs k)
    by (intro k; rewrite HQ_eq; apply Rmult_lt_0_compat; [pose proof (pos_INR k); lra | apply pow_lt; lra]).
  split; [unfold ns_cf_discriminant; field |]; split; [intro k; split; [exact (HQ_eq k) | exact (HQ_pos k)] |]; split.
  - intro k; replace (kcf_P a bs (S k)) with (- (1 / 4) * (b * b) * kcf_Q a bs k) by (unfold a, bs; symmetry; apply kcf_P_shifts_Q).
    rewrite !HQ_eq, S_INR; pose proof (pos_INR k); assert (Hpk : 0 < pow (b / 2) k) by (apply pow_lt; lra).
    assert (Hrat : (- (1 / 4) * (b * b) * ((INR k + 1) * pow (b / 2) k)) / ((INR k + 1 + 1) * (b / 2 * pow (b / 2) k)) = - (INR k + 1) / (INR k + 2) * (b / 2))
      by (cbn [pow]; field; split; lra).
    cbn [pow]; split; [exact Hrat |]; rewrite Hrat; replace (- (INR k + 1) / (INR k + 2) * (b / 2) - - (b / 2)) with ((b / 2) / (INR k + 2)) by (field; lra).
    apply Rabs_pos_eq; unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra].
  - intro w; split; intro Hw;
      [destruct (Req_dec (b + w) 0) as [Hz | Hnz];
        [rewrite Hz in Hw; unfold Rdiv in Hw; rewrite Rinv_0, Rmult_0_r in Hw; subst w; lra
        | assert (Hmul : w * (b + w) = a 0%nat) by (rewrite Hw at 1; field; exact Hnz); unfold a in Hmul; assert ((w + b / 2) * (w + b / 2) = 0) by lra; nra]
      | subst w; unfold a; field; lra].
Qed.

Theorem ns_cf_subcritical_exponential_dominance :
  forall (b rho : R), 0 < b -> 0 <= rho -> rho < 1 / 4 ->
  let a (_ : nat) := - rho * (b * b) in
  let bs (_ : nat) := b in
  let d := sqrt (ns_cf_discriminant rho) in
  let r_plus  := (1 + d) / 2 * b in
  let r_minus := (1 - d) / 2 * b in
  0 < ns_cf_discriminant rho /\
  0 <= r_minus /\ r_minus < b / 2 /\ b / 2 < r_plus /\ r_plus <= b /\
  (forall k : nat,
     pow r_plus k <= kcf_Q a bs k /\ 0 < kcf_Q a bs k /\
     Rabs (kcf_P a bs (S k) / kcf_Q a bs (S k) - (- r_minus)) <= r_minus * pow (r_minus / r_plus) (S k)).
Proof.
  intros b rho Hb Hrho0 Hrho1 a bs d r_plus r_minus.
  assert (Hdisc : 0 < ns_cf_discriminant rho) by (unfold ns_cf_discriminant; lra).
  assert (Hd0 : 0 < d) by (unfold d; apply sqrt_lt_R0; exact Hdisc).
  assert (Hd_sq : d * d = 1 - 4 * rho) by (unfold d, ns_cf_discriminant; apply sqrt_sqrt; lra).
  assert (Hd1 : d <= 1) by (destruct (Rle_lt_dec d 1); [assumption | assert (1 < d * d) by nra; lra]).
  assert (Hsum : r_plus + r_minus = b) by (unfold r_plus, r_minus; field).
  assert (Hprod : r_plus * r_minus = rho * (b * b))
    by (unfold r_plus, r_minus; replace (((1 + d) / 2 * b) * ((1 - d) / 2 * b)) with ((1 - d * d) / 4 * (b * b)) by field; rewrite Hd_sq; field).
  assert (Hrm_nn : 0 <= r_minus) by (unfold r_minus; nra); assert (Hrm_lt : r_minus < b / 2) by (unfold r_minus; nra).
  assert (Hrp_gt : b / 2 < r_plus) by (unfold r_plus; nra); assert (Hrp_le : r_plus <= b) by (unfold r_plus; nra).
  assert (Ha_eq : forall n, a n = - (r_plus * r_minus)) by (intro n; unfold a; lra).
  assert (Hb_eq : forall n, bs n = r_plus + r_minus) by (intro n; unfold bs; symmetry; exact Hsum).
  assert (Hdiff_p : forall k : nat, kcf_Q a bs (S k) - r_minus * kcf_Q a bs k = pow r_plus (S k)).
  { induction k as [| j IH];
      [destruct (kcf_step_eqs a bs O) as [_ [_ [HQ0 [HQ1 _]]]]; rewrite HQ0, HQ1, Hb_eq; cbn [pow]; lra
      | destruct (kcf_step_eqs a bs j) as [_ [_ [_ [_ [_ HQ2]]]]];
        change (pow r_plus (S (S j))) with (r_plus * pow r_plus (S j));
        replace (kcf_Q a bs (S (S j)) - r_minus * kcf_Q a bs (S j))
          with (r_plus * (kcf_Q a bs (S j) - r_minus * kcf_Q a bs j))
          by (rewrite HQ2, Ha_eq, Hb_eq; ring); rewrite IH; reflexivity]. }
  assert (Hdiff_m : forall k : nat, kcf_Q a bs (S k) - r_plus * kcf_Q a bs k = pow r_minus (S k)).
  { induction k as [| j IH];
      [destruct (kcf_step_eqs a bs O) as [_ [_ [HQ0 [HQ1 _]]]]; rewrite HQ0, HQ1, Hb_eq; cbn [pow]; lra
      | destruct (kcf_step_eqs a bs j) as [_ [_ [_ [_ [_ HQ2]]]]];
        change (pow r_minus (S (S j))) with (r_minus * pow r_minus (S j));
        replace (kcf_Q a bs (S (S j)) - r_plus * kcf_Q a bs (S j))
          with (r_minus * (kcf_Q a bs (S j) - r_plus * kcf_Q a bs j))
          by (rewrite HQ2, Ha_eq, Hb_eq; ring); rewrite IH; reflexivity]. }
  assert (HQ_pair : forall k : nat, pow r_plus k <= kcf_Q a bs k /\ 0 < kcf_Q a bs k).
  { induction k as [| j [IHle IHpos]];
      [destruct (kcf_step_eqs a bs O) as [_ [_ [HQ0 _]]]; rewrite HQ0; cbn [pow]; lra
      | pose proof (Hdiff_p j); assert (0 <= r_minus * kcf_Q a bs j) by nra; assert (0 < pow r_plus (S j)) by (apply pow_lt; lra); split; lra]. }
  repeat split; try assumption; [exact (proj1 (HQ_pair k)) | exact (proj2 (HQ_pair k)) |].
  assert (Hp_eq : kcf_P a bs (S k) = a 0%nat * kcf_Q a bs k) by (unfold a, bs; apply kcf_P_shifts_Q).
  rewrite Hp_eq.
  pose proof (proj1 (HQ_pair (S k))) as HQ_ge; pose proof (proj2 (HQ_pair (S k))) as HQ_pos;
  pose proof (Hdiff_m k) as Hdm.
  assert (HPQ_eq : a 0%nat * kcf_Q a bs k / kcf_Q a bs (S k) - - r_minus = r_minus * pow r_minus (S k) / kcf_Q a bs (S k))
    by (rewrite <- Hdm, Ha_eq; field; lra).
  rewrite HPQ_eq, Rabs_pos_eq; [| unfold Rdiv; apply Rmult_le_pos; [apply Rmult_le_pos; [exact Hrm_nn | apply pow_le; exact Hrm_nn] | left; apply Rinv_0_lt_compat; exact HQ_pos]].
  replace (r_minus * pow r_minus (S k) / kcf_Q a bs (S k)) with (r_minus * (pow r_minus (S k) / kcf_Q a bs (S k))) by (field; lra).
  apply Rmult_le_compat_l; [exact Hrm_nn |].
  rewrite <- (pow_div_compat r_minus r_plus (S k) ltac:(lra)); unfold Rdiv at 1 2.
  apply Rmult_le_compat_l; [apply pow_le; exact Hrm_nn |]. apply Rinv_le_contravar; [apply pow_lt; lra | exact HQ_ge].
Qed.

Theorem ns_cf_supercritical_quantized_hopf_poles :
  forall b rho : R, 0 < b -> 1 / 4 < rho ->
  let a (_ : nat) := - rho * (b * b) in
  let bs (_ : nat) := b in
  ns_cf_discriminant rho < 0 /\
  (forall w : R, w <> a 0%nat / (b + w)) /\
  kcf_Q a bs 2%nat = (1 - rho) * (b * b) /\
  kcf_Q a bs 3%nat = (1 - 2 * rho) * (b * b * b) /\
  kcf_Q a bs 5%nat = (1 - rho) * (1 - 3 * rho) * pow b 5.
Proof.
  intros b rho Hb Hrho a bs.
  assert (HQ2 : kcf_Q a bs 2%nat = (1 - rho) * (b * b))
    by (destruct (kcf_step_eqs a bs O) as [_ [_ [HQ0 [HQ1 [_ HQ2]]]]]; change 2%nat with (S (S O)); rewrite HQ2, HQ1, HQ0; unfold a, bs; ring).
  assert (HQ3 : kcf_Q a bs 3%nat = (1 - 2 * rho) * (b * b * b))
    by (destruct (kcf_step_eqs a bs 1%nat) as [_ [_ [_ [_ [_ HQ3]]]]]; destruct (kcf_step_eqs a bs O) as [_ [_ [_ [HQ1 _]]]]; change 3%nat with (S (S 1)); rewrite HQ3, HQ2, HQ1; unfold a, bs; ring).
  assert (HQ4 : kcf_Q a bs 4%nat = (1 - 3 * rho + rho * rho) * (b * b * b * b))
    by (destruct (kcf_step_eqs a bs 2%nat) as [_ [_ [_ [_ [_ HQ4]]]]]; change 4%nat with (S (S 2)); rewrite HQ4, HQ3, HQ2; unfold a, bs; ring).
  assert (HQ5 : kcf_Q a bs 5%nat = (1 - rho) * (1 - 3 * rho) * pow b 5)
    by (destruct (kcf_step_eqs a bs 3%nat) as [_ [_ [_ [_ [_ HQ5]]]]]; change 5%nat with (S (S 3)); rewrite HQ5, HQ4, HQ3; unfold a, bs; cbn [pow]; ring).
  repeat split; try assumption; [unfold ns_cf_discriminant; lra |].
  intros w Heq; destruct (Req_dec (b + w) 0) as [Hz | Hnz];
    [rewrite Hz in Heq; unfold Rdiv in Heq; rewrite Rinv_0, Rmult_0_r in Heq; lra
    | assert (Hmul : w * (b + w) = a 0%nat) by (rewrite Heq at 1; field; exact Hnz); unfold a in Hmul;
      assert (Hsq : (w + b / 2) * (w + b / 2) + (rho - 1 / 4) * (b * b) = 0)
        by (replace ((w + b / 2) * (w + b / 2) + (rho - 1 / 4) * (b * b)) with (w * (b + w) + rho * (b * b)) by field; lra);
      assert (0 <= (w + b / 2) * (w + b / 2)) by (destruct (Rle_lt_dec (w + b / 2) 0); nra);
      assert (0 < b * b) by nra; assert (0 < (rho - 1 / 4) * (b * b)) by nra; lra].
Qed.

(** ========================================================================= *)
(** 2. FORCED 3D ENSTROPHY SADDLE-NODE PHASE TRANSITION AT Om_fold = 4/9*Om*  *)
(** ========================================================================= *)

Definition ns_fold_omega (nu lam1 C_S : R) : R := (4 / 9) * ns_instability_omega nu lam1 C_S.
Definition ns_critical_forcing (nu lam1 C_S : R) : R := (4 / 27) * (nu * lam1) * ns_instability_omega nu lam1 C_S.
Definition ns_forced_enstrophy_rhs (nu lam1 C_S F Om : R) : R := ns_enstrophy_rhs nu lam1 C_S Om + F.

Theorem ns_forced_saddle_node_factorization :
  forall nu lam1 C_S F Om : R,
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 <= Om ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let F_crit  := ns_critical_forcing nu lam1 C_S in
  let s := sqrt Om_star in
  let x := sqrt Om in
  ns_forced_enstrophy_rhs nu lam1 C_S F Om =
    (F - F_crit) + C_S * ((x - (2 / 3) * s) * (x - (2 / 3) * s)) * (x + (1 / 3) * s) /\
  ((4 / 9) * Om_star < Om_star /\ (1 / 4) * Om_star < (4 / 9) * Om_star) /\
  (27 * F_crit = 4 * (nu * lam1) * Om_star).
Proof.
  intros nu lam1 C_S F Om Hnu Hlam HCS HOm Om_star F_crit s x.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs _]].
  assert (Hx2 : x * x = Om) by (unfold x; exact (sqrt_sqrt Om HOm)).
  assert (Hs2 : s * s = Om_star) by (unfold s; apply sqrt_sqrt; unfold Om_star; lra).
  assert (Hnl : nu * lam1 = C_S * s) by (unfold s, Om_star; rewrite Hsqs; field; lra).
  assert (HFc : F_crit = (4 / 27) * C_S * (s * s * s)) by (unfold F_crit, ns_critical_forcing; fold Om_star; rewrite Hnl, <- Hs2; ring).
  split; [unfold ns_forced_enstrophy_rhs, ns_enstrophy_rhs; fold Om_star x; rewrite <- Hx2 at 1 2; rewrite Hnl, HFc; field
        | split; [unfold Om_star; lra | unfold F_crit, ns_critical_forcing; fold Om_star; field]].
Qed.

Lemma ns_forced_subcrit_trap :
  forall (Omega : nat -> R) (nu lam1 C_S F dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt -> dt * nu * lam1 <= 1 ->
  0 <= F -> F <= ns_critical_forcing nu lam1 C_S ->
  let Om_fold := ns_fold_omega nu lam1 C_S in
  0 <= Omega 0%nat -> Omega 0%nat <= Om_fold ->
  (forall n : nat, 0 <= Omega n /\ Omega (S n) <= Omega n + dt * ns_forced_enstrophy_rhs nu lam1 C_S F (Omega n)) ->
  forall n : nat, Omega n <= Om_fold.
Proof.
  intros Omega nu lam1 C_S F dt Hnu Hlam HCS Hdt Hcfl HF0 HFle Om_fold H0nn H0le Hstep n.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs _]].
  set (s := sqrt (ns_instability_omega nu lam1 C_S)).
  assert (Hs_pos : 0 < s) by (unfold s; rewrite Hsqs; apply Rdiv_lt_0_compat; nra).
  assert (Hs2 : s * s = ns_instability_omega nu lam1 C_S) by (unfold s; apply sqrt_sqrt; lra).
  assert (Hnl : nu * lam1 = C_S * s) by (unfold s; rewrite Hsqs; field; lra).
  assert (HFold_eq : Om_fold = ((2 / 3) * s) * ((2 / 3) * s)) by (unfold Om_fold, ns_fold_omega; rewrite <- Hs2; field).
  assert (Hsq_fold : sqrt Om_fold = (2 / 3) * s) by (rewrite HFold_eq, sqrt_square; [reflexivity | lra]).
  induction n as [| k IH]; [exact H0le |]; destruct (Hstep k) as [Hknn Hkst].
  destruct (ns_forced_saddle_node_factorization nu lam1 C_S F (Omega k) Hnu Hlam HCS Hknn) as [Hfac _].
  fold s in Hfac; set (x := sqrt (Omega k)) in *; assert (0 <= x) by (unfold x; apply sqrt_pos).
  assert (Hx_le : x <= (2 / 3) * s) by (rewrite <- Hsq_fold; apply sqrt_le_1_alt; exact IH).
  set (y := (2 / 3) * s - x); assert (Hy_bd : 0 <= y /\ y <= (2 / 3) * s) by (unfold y; lra); destruct Hy_bd as [Hy0 Hyle].
  assert (HOmk_eq : Omega k = ((2 / 3) * s - y) * ((2 / 3) * s - y))
    by (unfold y; replace ((2 / 3) * s - ((2 / 3) * s - x)) with x by ring; unfold x; symmetry; apply sqrt_sqrt; exact Hknn).
  assert (Hrhs_le : ns_forced_enstrophy_rhs nu lam1 C_S F (Omega k) <= C_S * (y * y) * (s - y))
    by (rewrite Hfac; unfold y; replace (x - (2 / 3) * s) with (- ((2 / 3) * s - x)) by lra; replace (x + (1 / 3) * s) with (s - ((2 / 3) * s - x)) by lra; nra).
  assert (Hquad : y * (s - y) = (1 / 4) * (s * s) - (1 / 4) * ((2 * y - s) * (2 * y - s))) by field;
  pose proof (Rle_0_sqr (2 * y - s)) as Hsq2; unfold Rsqr in Hsq2;
  assert (Hy_prod : y * (s - y) <= (1 / 4) * (s * s)) by lra;
  assert (Hdt_cfl : dt * C_S * s <= 1) by (replace (dt * C_S * s) with (dt * (C_S * s)) by ring; rewrite <- Hnl; lra).
  assert (Hdt_ub : dt * (C_S * (y * y) * (s - y)) <= y * ((4 / 3) * s - y)).
  { assert (Hb1 : C_S * (y * y) * (s - y) <= y * (C_S * ((1 / 4) * (s * s))))
      by (replace (C_S * (y * y) * (s - y)) with (y * (C_S * (y * (s - y)))) by field;
          apply Rmult_le_compat_l; [exact Hy0 | apply Rmult_le_compat_l; lra]).
    assert (Hb2 : dt * (C_S * (y * y) * (s - y)) <= y * ((1 / 4) * s) * (dt * C_S * s))
      by (replace (y * ((1 / 4) * s) * (dt * C_S * s)) with (dt * (y * (C_S * ((1 / 4) * (s * s))))) by field;
          apply Rmult_le_compat_l; [lra | exact Hb1]).
    assert (Hb3 : y * ((1 / 4) * s) * (dt * C_S * s) <= y * ((1 / 4) * s))
      by (rewrite <- (Rmult_1_r (y * ((1 / 4) * s))) at 2; apply Rmult_le_compat_l; [nra | exact Hdt_cfl]).
    assert (Hb4 : y * ((1 / 4) * s) <= y * ((4 / 3) * s - y)) by (apply Rmult_le_compat_l; lra); lra. }
  assert (Hdt_rhs : dt * ns_forced_enstrophy_rhs nu lam1 C_S F (Omega k) <= dt * (C_S * (y * y) * (s - y)))
    by (apply Rmult_le_compat_l; lra).
  assert (HOmf_gap : Om_fold - Omega k = y * ((4 / 3) * s - y)) by (rewrite HFold_eq, HOmk_eq; field); lra.
Qed.

Theorem ns_forced_three_phase_transition :
  forall nu lam1 C_S F : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let Om_fold := ns_fold_omega nu lam1 C_S in
  let F_crit  := ns_critical_forcing nu lam1 C_S in
  (* 1. Subcritical/Semicritical bistable phase: strict barrier at Om_fold *)
  (0 <= F -> F < F_crit ->
     ns_forced_enstrophy_rhs nu lam1 C_S F Om_fold = F - F_crit /\
     F - F_crit < 0 /\
     forall (Omega : nat -> R) (dt : R) (step_idx : R -> nat),
       0 < dt -> dt * nu * lam1 <= 1 ->
       0 <= Omega 0%nat -> Omega 0%nat <= Om_fold ->
       (forall n : nat, 0 <= Omega n /\ Omega (S n) <= Omega n + dt * ns_forced_enstrophy_rhs nu lam1 C_S F (Omega n)) ->
       (forall n : nat, Omega n <= Om_fold) /\
       ~ ns_blowup_dual_pinpoint (fun t => Omega (step_idx t))) /\
  (* 2. Critical saddle-node state F = F_crit: double root at Om_fold *)
  ((forall Om, 0 <= Om -> 0 <= ns_forced_enstrophy_rhs nu lam1 C_S F_crit Om) /\
   (forall Om, 0 <= Om -> (ns_forced_enstrophy_rhs nu lam1 C_S F_crit Om = 0 <-> Om = Om_fold))) /\
  (* 3. Unconditional supercritical phase F > F_crit: global blow-up from rest *)
  (F_crit < F ->
     (forall Om, 0 <= Om -> F - F_crit <= ns_forced_enstrophy_rhs nu lam1 C_S F Om) /\
     forall (Omega : nat -> R) (dt : R),
       0 < dt -> Omega 0%nat = 0 -> (forall n : nat, 0 <= Omega n) ->
       (forall n : nat, Omega n + dt * ns_forced_enstrophy_rhs nu lam1 C_S F (Omega n) <= Omega (S n)) ->
       exists K : nat, Om_star < Omega K /\ INR K * (dt * (F - F_crit)) <= Omega K).
Proof.
  intros nu lam1 C_S F Hnu Hlam HCS Om_star Om_fold F_crit.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs _]].
  set (s := sqrt Om_star).
  assert (Hs_pos : 0 < s) by (unfold s, Om_star; rewrite Hsqs; apply Rdiv_lt_0_compat; nra); assert (Hs2 : s * s = Om_star) by (unfold s; apply sqrt_sqrt; unfold Om_star; lra).
  assert (HFold_eq : Om_fold = ((2 / 3) * s) * ((2 / 3) * s)) by (unfold Om_fold, ns_fold_omega; fold Om_star; rewrite <- Hs2; field).
  assert (Hsq_fold : sqrt Om_fold = (2 / 3) * s) by (rewrite HFold_eq, sqrt_square; [reflexivity | lra]).
  split; [| split].
  - intros HF0 HFlt; split; [| split; [| intros Omega dt step_idx Hdt Hcfl H0nn H0le Hstep; split]].
    + destruct (ns_forced_saddle_node_factorization nu lam1 C_S F Om_fold Hnu Hlam HCS ltac:(unfold Om_fold, ns_fold_omega, Om_star; lra)) as [Hfac _].
      fold Om_star F_crit s in Hfac; rewrite Hsq_fold in Hfac.
      replace (F - F_crit + C_S * ((2 / 3 * s - 2 / 3 * s) * (2 / 3 * s - 2 / 3 * s)) * (2 / 3 * s + 1 / 3 * s))
        with (F - F_crit) in Hfac by field; exact Hfac.
    + lra.
    + exact (ns_forced_subcrit_trap Omega nu lam1 C_S F dt Hnu Hlam HCS Hdt Hcfl HF0 ltac:(unfold F_crit in HFlt; lra) H0nn H0le Hstep).
    + intros [T [_ Hblow]].
      destruct (Hblow Om_fold) as [t [_ Ht]];
        pose proof (ns_forced_subcrit_trap Omega nu lam1 C_S F dt Hnu Hlam HCS Hdt Hcfl HF0 ltac:(unfold F_crit in HFlt; lra) H0nn H0le Hstep (step_idx t));
        unfold Om_fold in Ht; lra.
  - split.
    + intros Om HOm.
      destruct (ns_forced_saddle_node_factorization nu lam1 C_S F_crit Om Hnu Hlam HCS HOm) as [Hfac _].
      fold Om_star F_crit s in Hfac; rewrite Hfac; replace (F_crit - F_crit) with 0 by ring; rewrite Rplus_0_l.
      assert (0 <= sqrt Om) by apply sqrt_pos; pose proof (Rle_0_sqr (sqrt Om - (2 / 3) * s)) as Hsqx; unfold Rsqr in Hsqx.
      apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra].
    + intros Om HOm; destruct (ns_forced_saddle_node_factorization nu lam1 C_S F_crit Om Hnu Hlam HCS HOm) as [Hfac _].
      fold Om_star F_crit s in Hfac; rewrite Hfac; replace (F_crit - F_crit) with 0 by ring; rewrite Rplus_0_l.
      split; intro H.
      * assert (0 <= sqrt Om) by apply sqrt_pos; assert (Hpos3 : 0 < sqrt Om + (1 / 3) * s) by lra.
        destruct (Rmult_integral _ _ H) as [Hcs | H3]; [| lra].
        destruct (Rmult_integral _ _ Hcs) as [Hcz | Hsq0]; [lra |].
        destruct (Rmult_integral _ _ Hsq0) as [Hz | Hz];
          (assert (Hsq_om : sqrt Om = (2 / 3) * s) by lra; rewrite <- (sqrt_sqrt Om HOm), Hsq_om, <- HFold_eq; reflexivity).
      * subst Om; rewrite Hsq_fold; field.
  - intros HFgt; split.
    + intros Om HOm.
      destruct (ns_forced_saddle_node_factorization nu lam1 C_S F Om Hnu Hlam HCS HOm) as [Hfac _].
      fold Om_star F_crit s in Hfac; rewrite Hfac.
      assert (0 <= sqrt Om) by apply sqrt_pos; pose proof (Rle_0_sqr (sqrt Om - (2 / 3) * s)) as Hsqx; unfold Rsqr in Hsqx.
      assert (0 <= C_S * ((sqrt Om - (2 / 3) * s) * (sqrt Om - (2 / 3) * s)) * (sqrt Om + (1 / 3) * s))
        by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra]); lra.
    + intros Omega dt Hdt H0 Hnn Hstep.
      assert (Hgap : 0 < dt * (F - F_crit)) by nra.
      set (B := Om_star / (dt * (F - F_crit)) + 1).
      assert (HB : 0 < B) by (unfold B; apply Rplus_lt_le_0_compat; [apply Rdiv_lt_0_compat; [unfold Om_star; exact HOms | exact Hgap] | lra]).
      destruct (archimed B) as [Hup _]; assert (Hu : (0 < up B)%Z) by (apply lt_IZR; simpl; lra).
      set (K := Z.to_nat (up B)).
      assert (HK : Om_star < INR K * (dt * (F - F_crit))).
      { assert (HBlt : B < INR K) by (unfold K; rewrite INR_IZR_INZ, Z2Nat.id; [exact Hup | lia]).
        unfold B in HBlt; apply (Rmult_lt_reg_r (/ (dt * (F - F_crit)))); [apply Rinv_0_lt_compat; exact Hgap |].
        replace (Om_star * / (dt * (F - F_crit))) with (Om_star / (dt * (F - F_crit))) by (unfold Rdiv; ring).
        replace (INR K * (dt * (F - F_crit)) * / (dt * (F - F_crit))) with (INR K) by (field; lra); lra. }
      assert (Hlin : forall n : nat, INR n * (dt * (F - F_crit)) <= Omega n).
      { induction n as [| j IH]; [cbn [INR]; lra | rewrite S_INR].
        pose proof (Hstep j) as Hsj; pose proof (Hnn j) as Hnj.
        destruct (ns_forced_saddle_node_factorization nu lam1 C_S F (Omega j) Hnu Hlam HCS Hnj) as [Hfac _].
        fold Om_star F_crit s in Hfac; assert (0 <= sqrt (Omega j)) by apply sqrt_pos;
        pose proof (Rle_0_sqr (sqrt (Omega j) - (2 / 3) * s)) as Hsqj; unfold Rsqr in Hsqj.
        assert (Hge_rhs : F - F_crit <= ns_forced_enstrophy_rhs nu lam1 C_S F (Omega j))
          by (rewrite Hfac; assert (0 <= C_S * ((sqrt (Omega j) - (2 / 3) * s) * (sqrt (Omega j) - (2 / 3) * s)) * (sqrt (Omega j) + (1 / 3) * s))
                by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra]); lra).
        assert (dt * (F - F_crit) <= dt * ns_forced_enstrophy_rhs nu lam1 C_S F (Omega j)) by (apply Rmult_le_compat_l; lra); lra. }
      exists K; split; [pose proof (Hlin K); lra | exact (Hlin K)].
Qed.

(** ========================================================================= *)
(** 3. SAME CRITICAL FOLD & SEMICRITICAL PHASE IN THE UNFORCED SYSTEM (F = 0) *)
(** ========================================================================= *)

Theorem ns_unforced_fold_contraction_amplification_transition :
  forall nu lam1 C_S : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let Om_fold := ns_fold_omega nu lam1 C_S in
  let F_crit  := ns_critical_forcing nu lam1 C_S in
  (* 1. Maximum unforced dissipation rate = F_crit attained uniquely at Om_fold = 4/9 Om_star *)
  ns_enstrophy_rhs nu lam1 C_S Om_fold = - F_crit /\
  (forall Om, 0 <= Om -> - F_crit <= ns_enstrophy_rhs nu lam1 C_S Om) /\
  (forall Om, 0 <= Om -> (ns_enstrophy_rhs nu lam1 C_S Om = - F_crit <-> Om = Om_fold)) /\
  (* 2. Below Om_fold: pairwise trajectory contraction (higher state decays faster) *)
  (forall Om1 Om2 dt : R,
     0 <= Om1 -> Om1 <= Om2 -> Om2 <= Om_fold -> 0 < dt ->
     ns_enstrophy_rhs nu lam1 C_S Om2 <= ns_enstrophy_rhs nu lam1 C_S Om1 /\
     ns_enstrophy_rhs nu lam1 C_S Om1 <= 0 /\
     (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1) <= Om2 - Om1) /\
  (* 3. Semicritical band (Om_fold <= Om1 < Om2 < Om_star): trajectories decay YET diverge! *)
  (forall Om1 Om2 dt : R,
     Om_fold <= Om1 -> Om1 < Om2 -> Om2 < Om_star -> 0 < dt ->
     ns_enstrophy_rhs nu lam1 C_S Om1 < ns_enstrophy_rhs nu lam1 C_S Om2 /\
     ns_enstrophy_rhs nu lam1 C_S Om2 < 0 /\
     Om2 - Om1 < (Om2 + dt * ns_enstrophy_rhs nu lam1 C_S Om2) - (Om1 + dt * ns_enstrophy_rhs nu lam1 C_S Om1)).
Proof.
  intros nu lam1 C_S Hnu Hlam HCS Om_star Om_fold F_crit.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs [H0s [Hsub _]]]].
  destruct (ns_forced_three_phase_transition nu lam1 C_S 0 Hnu Hlam HCS) as [Hbar [[Hcrit_ge Hcrit_eq] _]].
  fold Om_star Om_fold F_crit in Hbar, Hcrit_ge, Hcrit_eq.
  set (s := sqrt Om_star).
  assert (Hs_pos : 0 < s) by (unfold s, Om_star; rewrite Hsqs; apply Rdiv_lt_0_compat; nra); assert (Hs2 : s * s = Om_star) by (unfold s; apply sqrt_sqrt; unfold Om_star; lra).
  assert (Hnl : nu * lam1 = C_S * s) by (unfold s, Om_star; rewrite Hsqs; field; lra).
  assert (HFold_eq : Om_fold = ((2 / 3) * s) * ((2 / 3) * s)) by (unfold Om_fold, ns_fold_omega; fold Om_star; rewrite <- Hs2; field).
  assert (Hsq_fold : sqrt Om_fold = (2 / 3) * s) by (rewrite HFold_eq, sqrt_square; [reflexivity | lra]).
  assert (HFold_pos : 0 < Om_fold) by (unfold Om_fold, ns_fold_omega, Om_star; lra).
  assert (Hdiff_id : forall O1 O2 : R, 0 <= O1 -> 0 <= O2 -> let x1 := sqrt O1 in let x2 := sqrt O2 in
    ns_enstrophy_rhs nu lam1 C_S O2 - ns_enstrophy_rhs nu lam1 C_S O1 = C_S * (x2 - x1) * ((x1 * x1 + x1 * x2 + x2 * x2) - s * (x1 + x2))).
  { intros O1 O2 HO1 HO2 x1 x2; assert (Hx1 : x1 * x1 = O1) by (unfold x1; exact (sqrt_sqrt O1 HO1));
    assert (Hx2 : x2 * x2 = O2) by (unfold x2; exact (sqrt_sqrt O2 HO2)); unfold ns_enstrophy_rhs; fold x1 x2; rewrite <- Hx1 at 1 2; rewrite <- Hx2 at 1 2; rewrite Hnl; ring. }
  assert (Hlo : forall O1 O2 : R,
    0 <= O1 -> O1 <= O2 -> O2 <= Om_fold -> ns_enstrophy_rhs nu lam1 C_S O2 <= ns_enstrophy_rhs nu lam1 C_S O1).
  { intros O1 O2 HO1 H12 H2f.
    assert (Hx1 : sqrt O1 <= (2 / 3) * s) by (rewrite <- Hsq_fold; apply sqrt_le_1_alt; lra).
    assert (Hx2 : sqrt O2 <= (2 / 3) * s) by (rewrite <- Hsq_fold; apply sqrt_le_1_alt; exact H2f).
    assert (Hx12 : sqrt O1 <= sqrt O2) by (apply sqrt_le_1_alt; exact H12).
    set (u := (2 / 3) * s - sqrt O1); set (v := (2 / 3) * s - sqrt O2).
    assert (Hu : 0 <= u /\ u <= (2 / 3) * s) by (unfold u; pose proof (sqrt_pos O1); lra).
    assert (Hv : 0 <= v /\ v <= (2 / 3) * s) by (unfold v; pose proof (sqrt_pos O2); lra).
    assert (Halg : sqrt O1 * sqrt O1 + sqrt O1 * sqrt O2 + sqrt O2 * sqrt O2 - s * (sqrt O1 + sqrt O2) =
                   - (u * (s - u - v / 2) + v * (s - v - u / 2))) by (unfold u, v; field).
    pose proof (Hdiff_id O1 O2 HO1 ltac:(lra)) as Hid; cbv zeta in Hid; rewrite Halg in Hid.
    replace (C_S * (sqrt O2 - sqrt O1) * - (u * (s - u - v / 2) + v * (s - v - u / 2)))
      with (- (C_S * (sqrt O2 - sqrt O1) * (u * (s - u - v / 2) + v * (s - v - u / 2)))) in Hid by ring.
    assert (Hpos_uv : 0 <= u * (s - u - v / 2) + v * (s - v - u / 2)) by (apply Rplus_le_le_0_compat; apply Rmult_le_pos; lra).
    assert (Hprod_le : 0 <= C_S * (sqrt O2 - sqrt O1) * (u * (s - u - v / 2) + v * (s - v - u / 2)))
      by (apply Rmult_le_pos; [apply Rmult_le_pos; lra | exact Hpos_uv]); lra. }
  assert (Hhi : forall O1 O2 : R, Om_fold <= O1 -> O1 < O2 -> ns_enstrophy_rhs nu lam1 C_S O1 < ns_enstrophy_rhs nu lam1 C_S O2).
  { intros O1 O2 Hf1 H12.
    assert (Hx1 : (2 / 3) * s <= sqrt O1) by (rewrite <- Hsq_fold; apply sqrt_le_1_alt; exact Hf1).
    assert (Hx12 : sqrt O1 < sqrt O2) by (apply sqrt_lt_1; lra).
    set (u := sqrt O1 - (2 / 3) * s); set (v := sqrt O2 - (2 / 3) * s).
    assert (Halg : sqrt O1 * sqrt O1 + sqrt O1 * sqrt O2 + sqrt O2 * sqrt O2 - s * (sqrt O1 + sqrt O2) =
                   s * (u + v) + (u * u + u * v + v * v)) by (unfold u, v; field).
    pose proof (Hdiff_id O1 O2 ltac:(lra) ltac:(lra)) as Hid; cbv zeta in Hid; rewrite Halg in Hid.
    assert (Hu0 : 0 <= u) by (unfold u; lra); assert (Hv0 : 0 < v) by (unfold v; lra).
    assert (Hpos_hi : 0 < s * (u + v) + (u * u + u * v + v * v)) by nra.
    assert (Hprod_hi : 0 < C_S * (sqrt O2 - sqrt O1) * (s * (u + v) + (u * u + u * v + v * v)))
      by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | exact Hpos_hi]); lra. }
  split; [| split; [| split; [| split]]].
  - pose proof (Hbar ltac:(lra) ltac:(unfold F_crit, ns_critical_forcing, Om_star; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; nra | exact HOms])) as [Heq _];
      unfold ns_forced_enstrophy_rhs in Heq; lra.
  - intros Om HOm; pose proof (Hcrit_ge Om HOm) as Hge; unfold ns_forced_enstrophy_rhs in Hge; lra.
  - intros Om HOm; pose proof (Hcrit_eq Om HOm) as Heq; unfold ns_forced_enstrophy_rhs in Heq;
      split; intro H; [apply Heq; lra | destruct Heq as [_ Hback]; pose proof (Hback H); lra].
  - intros Om1 Om2 dt HO1 H12 H2f Hdt; split; [exact (Hlo Om1 Om2 HO1 H12 H2f) | split].
    + destruct (Req_dec Om1 0) as [-> | Hnz];
        [unfold ns_enstrophy_rhs; rewrite sqrt_0; lra | left; apply Hsub; [lra | unfold Om_fold, ns_fold_omega, Om_star in *; lra]].
    + pose proof (Hlo Om1 Om2 HO1 H12 H2f); nra.
  - intros Om1 Om2 dt Hf1 H12 H2s Hdt; split; [exact (Hhi Om1 Om2 Hf1 H12) | split].
    + exact (Hsub Om2 ltac:(lra) ltac:(unfold Om_star in H2s; exact H2s)).
    + pose proof (Hhi Om1 Om2 Hf1 H12); nra.
Qed.

Theorem ns_unforced_critical_separatrix_and_slowing_down :
  forall nu lam1 C_S : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let r_star  := ns_instability_r nu lam1 C_S in
  (* 1. Exact third invariant unforced equilibrium Om(t) = Om_star *)
  (ns_enstrophy_rhs nu lam1 C_S Om_star = 0 /\
   ~ ns_blowup_dual_pinpoint (fun _ : R => Om_star) /\
   ~ Un_cv (fun _ : nat => Om_star) 0) /\
  (* 2. Logarithmic critical slowing down as Omega0 -> Om_star^+ *)
  (forall T_min : R, 0 < T_min ->
     exists Omega0 : R,
       Om_star < Omega0 /\
       let r0 := / sqrt Omega0 in
       let T_star := (2 / (nu * lam1)) * ln (r_star / (r_star - r0)) in
       T_star = T_min + 1 /\ T_min < T_star /\
       exists ens_ode : R -> R,
         ens_ode 0 = Omega0 /\ ns_blowup_dual_pinpoint ens_ode).
Proof.
  intros nu lam1 C_S Hnu Hlam HCS Om_star r_star.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs [Hz _]]].
  split; [split; [exact Hz | split;
    [intros [T [_ Hbl]]; destruct (Hbl Om_star) as [t [_ Ht]]; lra
    | intro Hcv; destruct (Hcv (Om_star / 2) ltac:(unfold Om_star; lra)) as [N HN];
      pose proof (HN N (le_n N)) as Hd; unfold R_dist, Om_star in *; rewrite Rabs_pos_eq in Hd by lra; lra]] |].
  intros T_min HT.
  assert (Hnl : 0 < nu * lam1) by nra; assert (Hrs_pos : 0 < r_star) by (unfold r_star, ns_instability_r; apply Rdiv_lt_0_compat; assumption).
  set (e := exp (- ((nu * lam1 / 2) * (T_min + 1)))).
  assert (He_arg : 0 < (nu * lam1 / 2) * (T_min + 1)) by (apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; lra | lra]);
  assert (He_lt1 : e < 1) by (rewrite <- exp_0; unfold e; apply exp_increasing; lra); assert (He_pos : 0 < e) by (unfold e; apply exp_pos).
  set (r0 := r_star * (1 - e)); assert (Hr0_bd : 0 < r0 /\ r0 < r_star) by (unfold r0; split; nra); set (Omega0 := / (r0 * r0)).
  assert (HOm0_gt : Om_star < Omega0) by (assert (Hr_sq : r0 * r0 < r_star * r_star) by nra;
    assert (Hrs_sq : / (r_star * r_star) = Om_star) by (unfold r_star, ns_instability_r, Om_star, ns_instability_omega; field; nra);
    rewrite <- Hrs_sq; unfold Omega0; apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; apply Rmult_lt_0_compat; lra | exact Hr_sq]).
  exists Omega0; split; [exact HOm0_gt |].
  assert (Hr0_eff : / sqrt Omega0 = r0) by (unfold Omega0; replace (/ (r0 * r0)) with ((/ r0) * (/ r0)) by (field; lra);
    rewrite sqrt_square; [rewrite Rinv_inv; reflexivity | left; apply Rinv_0_lt_compat; lra]).
  set (T_star := (2 / (nu * lam1)) * ln (r_star / (r_star - / sqrt Omega0))).
  assert (HT_eq : T_star = T_min + 1) by (unfold T_star; rewrite Hr0_eff; replace (r_star - r0) with (r_star * e) by (unfold r0; ring);
    pose proof (exp_pos ((nu * lam1 / 2) * (T_min + 1))) as Hex;
    replace (r_star / (r_star * e)) with (exp ((nu * lam1 / 2) * (T_min + 1))) by (unfold e; rewrite exp_Ropp; field; split; lra); rewrite ln_exp; field; nra).
  split; [exact HT_eq | split; [cbv zeta; fold T_star; lra |]].
  destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Omega0 Hnu Hlam HCS ltac:(unfold Om_star in HOm0_gt; exact HOm0_gt))
    as [_ [_ [_ [_ [Hens0 [_ [_ [Hblow _]]]]]]]]; eexists; split; [| exact Hblow]; exact Hens0.
Qed.

Definition ns_critical_viscosity (lam1 C_S Omega0 : R) : R := C_S * sqrt Omega0 / lam1.

Theorem ns_unforced_viscosity_phase_transition :
  forall lam1 C_S Omega0 nu : R,
  0 < lam1 -> 0 < C_S -> 0 < Omega0 -> 0 < nu ->
  let nu_crit := ns_critical_viscosity lam1 C_S Omega0 in
  (nu_crit < nu -> ns_enstrophy_rhs nu lam1 C_S Omega0 < 0 /\
     (2 * nu_crit < nu -> C_S * sqrt Omega0 < (1 / 2) * nu * lam1)) /\
  (nu = nu_crit -> ns_enstrophy_rhs nu lam1 C_S Omega0 = 0) /\
  (nu < nu_crit -> 0 < ns_enstrophy_rhs nu lam1 C_S Omega0 /\
     exists ens_ode : R -> R, ens_ode 0 = Omega0 /\ ns_blowup_dual_pinpoint ens_ode).
Proof.
  intros lam1 C_S Omega0 nu Hlam HCS HOm0 Hnu nu_crit.
  assert (Hsq0 : 0 < sqrt Omega0) by (apply sqrt_lt_R0; exact HOm0).
  assert (Hnu_eq : nu_crit * lam1 = C_S * sqrt Omega0) by (unfold nu_crit, ns_critical_viscosity; field; lra).
  assert (Hfac : ns_enstrophy_rhs nu lam1 C_S Omega0 = Omega0 * lam1 * (nu_crit - nu))
    by (unfold ns_enstrophy_rhs, nu_crit, ns_critical_viscosity; field; lra).
  split; [intro Hgt; split; [rewrite Hfac; replace (Omega0 * lam1 * (nu_crit - nu)) with (- ((Omega0 * lam1) * (nu - nu_crit))) by ring;
      assert (H0l : 0 < Omega0 * lam1) by nra; assert (Hpp : 0 < (Omega0 * lam1) * (nu - nu_crit)) by (apply Rmult_lt_0_compat; lra); lra
    | intro H2; assert (2 * (nu_crit * lam1) < nu * lam1) by nra; lra] |].
  split; [intro Heq; rewrite Hfac, Heq; ring | intro Hlt; split; [rewrite Hfac; apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; assumption | lra] |]].
  assert (HOm_sup : ns_instability_omega nu lam1 C_S < Omega0)
    by (unfold ns_instability_omega; rewrite <- (sqrt_sqrt Omega0 ltac:(lra));
        assert (Hpos_r : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra);
        assert (Hlt_r : nu * lam1 / C_S < sqrt Omega0)
          by (apply (Rmult_lt_reg_r C_S); [exact HCS | replace (nu * lam1 / C_S * C_S) with (nu * lam1) by (field; lra);
              replace (sqrt Omega0 * C_S) with (nu_crit * lam1) by (rewrite Hnu_eq; ring); nra]);
        nra).
  destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S Omega0 Hnu Hlam HCS HOm_sup)
    as [_ [_ [_ [_ [Hens0 [_ [_ [Hblow _]]]]]]]]; eexists; split; [| exact Hblow]; exact Hens0.
Qed.
