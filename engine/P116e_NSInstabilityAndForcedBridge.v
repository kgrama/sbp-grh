(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116e_NSInstabilityAndForcedBridge.v — Unforced 3D Navier-Stokes Instability
 *   Threshold, Finite-Forcing-to-Unforced Blow-Up Kick, and Stationary
 *   Axisymmetric Residual-Cancellation Bridge
 *
 *  1. Unforced 3D enstrophy instability threshold [Omega_star = (nu*lam1/C_S)^2]
 *     and reciprocal Kuttaka point [r_star = C_S/(nu*lam1)]: trichotomy,
 *     Kuttaka finite-step crossing, and finite-time ODE blow-up refuting
 *     [P116a.ns_regularity_pinpoint] via [P116d.ns_blowup_dual_pinpoint].
 *  2. Finite-duration forcing kick ([F_n > 0] for [n < K], [F_n = 0] for [n >= K])
 *     driving rest data [Omega 0 = 0] past [Omega_star] into unforced blow-up.
 *  3. Rocq port of OpenAI's local unforced stationary axisymmetric NS modules
 *     ([StationaryContraction], [FiniteRankGap], [HomogeneousDatum]): budgets,
 *     Picard contraction linked to [P87ad1.ricci_flow_iter], rank gap, and
 *     the concrete degree-(-1) swirl-free solenoidal datum.
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute, zero Classical. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rseries Ranalysis1 Lra.
From SBP Require Import P03e1_PolyhedronFejerRelax P87ad1_GraySpectralPinpoint
                        P87ah1_NDKuttakaCFContraction P87ah2_LargeData3DLerayContraction
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNFORCED 3D ENSTROPHY INSTABILITY POINT & FINITE-TIME ODE BLOW-UP      *)
(** ========================================================================= *)

Definition ns_instability_r (nu lam1 C_S : R) : R := C_S / (nu * lam1).
Definition ns_instability_omega (nu lam1 C_S : R) : R :=
  (nu * lam1 / C_S) * (nu * lam1 / C_S).
Definition ns_enstrophy_rhs (nu lam1 C_S Om : R) : R :=
  C_S * Om * sqrt Om - nu * lam1 * Om.

Lemma pow_1_add_ge_lin : forall (a : R) (n : nat),
  0 <= a -> 1 + INR n * a <= pow (1 + a) n.
Proof.
  intros a n Ha; induction n as [| k IH]; cbn [pow]; [cbn [INR]; lra |].
  rewrite S_INR.
  assert (0 <= INR k * a * a) by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply pos_INR | exact Ha] | exact Ha]).
  nra.
Qed.

Lemma pow_gt_1_unbounded : forall q M : R,
  1 < q -> exists n : nat, M < pow q n.
Proof.
  intros q M Hq; set (a := q - 1); assert (Ha : 0 < a) by (unfold a; lra).
  set (B := (Rmax M 0 + 1) / a).
  assert (HB : 0 < B) by (unfold B; apply Rdiv_lt_0_compat; [pose proof (Rmax_r M 0); lra | exact Ha]).
  destruct (archimed B) as [Hup _]; assert (Hu : (0 < up B)%Z) by (apply lt_IZR; simpl; lra).
  exists (Z.to_nat (up B)).
  assert (HBlt : B < INR (Z.to_nat (up B))) by (rewrite INR_IZR_INZ, Z2Nat.id; [exact Hup | lia]).
  pose proof (pow_1_add_ge_lin a (Z.to_nat (up B)) ltac:(lra)) as Hpow.
  replace (1 + a) with q in Hpow by (unfold a; ring).
  assert (HM : Rmax M 0 + 1 < INR (Z.to_nat (up B)) * a).
  { unfold B in HBlt; apply (Rmult_lt_reg_r (/ a)); [apply Rinv_0_lt_compat; exact Ha |].
    replace ((Rmax M 0 + 1) * / a) with ((Rmax M 0 + 1) / a) by (unfold Rdiv; ring).
    replace (INR (Z.to_nat (up B)) * a * / a) with (INR (Z.to_nat (up B))) by (field; lra); exact HBlt. }
  pose proof (Rmax_l M 0); lra.
Qed.

Theorem ns_unforced_instability_trichotomy :
  forall nu lam1 C_S : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  0 < Om_star /\ sqrt Om_star = nu * lam1 / C_S /\ ns_enstrophy_rhs nu lam1 C_S Om_star = 0 /\
  (forall Om, 0 < Om -> Om < Om_star -> ns_enstrophy_rhs nu lam1 C_S Om < 0) /\
  (forall Om, Om_star < Om -> 0 < ns_enstrophy_rhs nu lam1 C_S Om).
Proof.
  intros nu lam1 C_S Hnu Hlam HCS Om_star.
  assert (Hthr_pos : 0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra).
  assert (HOm_pos : 0 < Om_star) by (unfold Om_star, ns_instability_omega; nra).
  assert (Hsqrt_star : sqrt Om_star = nu * lam1 / C_S)
    by (unfold Om_star, ns_instability_omega; rewrite sqrt_square; [reflexivity | lra]).
  assert (Heq0 : ns_enstrophy_rhs nu lam1 C_S Om_star = 0)
    by (unfold ns_enstrophy_rhs; rewrite Hsqrt_star; field; lra).
  repeat split; try assumption.
  - intros Om HOm0 Hlt.
    assert (Hsq : sqrt Om < sqrt Om_star) by (apply sqrt_lt_1; lra); rewrite Hsqrt_star in Hsq.
    assert (Hlin : C_S * sqrt Om - nu * lam1 < 0).
    { apply (Rmult_lt_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
      replace ((C_S * sqrt Om - nu * lam1) * / C_S) with (sqrt Om - nu * lam1 / C_S) by (field; lra); lra. }
    unfold ns_enstrophy_rhs; replace (C_S * Om * sqrt Om - nu * lam1 * Om) with (Om * (C_S * sqrt Om - nu * lam1)) by ring; nra.
  - intros Om Hgt; assert (HOm0 : 0 < Om) by lra.
    assert (Hsq : sqrt Om_star < sqrt Om) by (apply sqrt_lt_1; lra); rewrite Hsqrt_star in Hsq.
    assert (Hlin : 0 < C_S * sqrt Om - nu * lam1).
    { apply (Rmult_lt_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
      replace (0 * / C_S) with 0 by ring.
      replace ((C_S * sqrt Om - nu * lam1) * / C_S) with (sqrt Om - nu * lam1 / C_S) by (field; lra); lra. }
    unfold ns_enstrophy_rhs; replace (C_S * Om * sqrt Om - nu * lam1 * Om) with (Om * (C_S * sqrt Om - nu * lam1)) by ring; nra.
Qed.

Theorem ns_unforced_supercritical_growth :
  forall (Omega : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  ns_instability_omega nu lam1 C_S < Omega 0%nat ->
  (forall n : nat, Omega n + dt * ns_enstrophy_rhs nu lam1 C_S (Omega n) <= Omega (S n)) ->
  let eta0 := C_S * sqrt (Omega 0%nat) - nu * lam1 in
  0 < eta0 /\
  (forall n : nat, Omega 0%nat <= Omega n /\ pow (1 + dt * eta0) n * Omega 0%nat <= Omega n) /\
  (forall M : R, exists n : nat, M < Omega n).
Proof.
  intros Omega nu lam1 C_S dt Hnu Hlam HCS Hdt Hsup Hstep eta0.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs _]].
  assert (Hnl : 0 < nu * lam1) by nra.
  assert (HOm0 : 0 < Omega 0%nat) by lra.
  assert (Heta0 : 0 < eta0).
  { unfold eta0; assert (Hsq : sqrt (ns_instability_omega nu lam1 C_S) < sqrt (Omega 0%nat)) by (apply sqrt_lt_1; lra).
    rewrite Hsqs in Hsq; apply (Rmult_lt_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
    replace ((C_S * sqrt (Omega 0%nat) - nu * lam1) * / C_S) with (sqrt (Omega 0%nat) - nu * lam1 / C_S) by (field; lra); lra. }
  assert (Hinv : forall n : nat, Omega 0%nat <= Omega n /\ pow (1 + dt * eta0) n * Omega 0%nat <= Omega n).
  { induction n as [| k [Hk0 Hkpow]]; cbn [pow]; [lra |].
    assert (Hsqk : sqrt (Omega 0%nat) <= sqrt (Omega k)) by (apply sqrt_le_1_alt; exact Hk0).
    assert (Hetak : eta0 <= C_S * sqrt (Omega k) - nu * lam1) by (unfold eta0; nra).
    pose proof (Hstep k) as Hst; unfold ns_enstrophy_rhs in Hst.
    replace (C_S * Omega k * sqrt (Omega k) - nu * lam1 * Omega k) with ((C_S * sqrt (Omega k) - nu * lam1) * Omega k) in Hst by ring.
    assert (Hstep_lin : (1 + dt * eta0) * Omega k <= Omega (S k)) by (assert (0 <= dt * Omega k) by nra; nra).
    assert (0 <= dt * eta0) by nra.
    assert ((1 + dt * eta0) * (pow (1 + dt * eta0) k * Omega 0%nat) <= (1 + dt * eta0) * Omega k) by nra.
    split; [nra | lra]. }
  split; [exact Heta0 |]; split; [exact Hinv |]; intro M.
  destruct (pow_gt_1_unbounded (1 + dt * eta0) (Rmax M 0 / Omega 0%nat) ltac:(nra)) as [n Hn].
  exists n; destruct (Hinv n) as [_ Hpow].
  assert (HM : Rmax M 0 < pow (1 + dt * eta0) n * Omega 0%nat).
  { apply (Rmult_lt_reg_r (/ Omega 0%nat)); [apply Rinv_0_lt_compat; exact HOm0 |].
    replace (pow (1 + dt * eta0) n * Omega 0%nat * / Omega 0%nat) with (pow (1 + dt * eta0) n) by (field; lra); exact Hn. }
  pose proof (Rmax_l M 0); lra.
Qed.

Theorem ns_kuttaka_reciprocal_supercritical_finite_hit :
  forall (r : nat -> R) (nu lam1 C_S dt : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt ->
  r 0%nat < ns_instability_r nu lam1 C_S ->
  (forall n : nat, r (S n) <= (1 + dt * nu * lam1 / 2) * r n - dt * C_S / 2) ->
  let r_star := ns_instability_r nu lam1 C_S in
  let q := 1 + dt * nu * lam1 / 2 in
  (forall n : nat, pow q n * (r_star - r 0%nat) <= r_star - r n) /\ (exists N_hit : nat, r N_hit <= 0).
Proof.
  intros r nu lam1 C_S dt Hnu Hlam HCS Hdt Hr0 Hrec r_star q.
  assert (Hnl : 0 < nu * lam1) by nra.
  assert (Hfixed : q * r_star - dt * C_S / 2 = r_star) by (unfold q, r_star, ns_instability_r; field; nra).
  assert (Hgrow : forall n : nat, pow q n * (r_star - r 0%nat) <= r_star - r n).
  { induction n as [| k IH]; cbn [pow]; [lra |].
    pose proof (Hrec k) as Hk; fold q in Hk.
    assert (Hqpos : 0 < q) by (unfold q; nra).
    assert (Hnext : q * (r_star - r k) <= r_star - r (S k)) by lra.
    assert (q * (pow q k * (r_star - r 0%nat)) <= q * (r_star - r k)) by nra; lra. }
  split; [exact Hgrow |].
  assert (Hq1 : 1 < q) by (unfold q; nra); assert (Hdiff : 0 < r_star - r 0%nat) by (unfold r_star; lra).
  destruct (pow_gt_1_unbounded q (r_star / (r_star - r 0%nat)) Hq1) as [N HN]; exists N; pose proof (Hgrow N) as HgN.
  assert (r_star < pow q N * (r_star - r 0%nat)).
  { apply (Rmult_lt_reg_r (/ (r_star - r 0%nat))); [apply Rinv_0_lt_compat; exact Hdiff |].
    replace (pow q N * (r_star - r 0%nat) * / (r_star - r 0%nat)) with (pow q N) by (field; lra); exact HN. }
  lra.
Qed.

Theorem ns_unforced_reciprocal_ode_finite_time_blowup :
  forall nu lam1 C_S Omega0 : R,
  0 < nu -> 0 < lam1 -> 0 < C_S -> ns_instability_omega nu lam1 C_S < Omega0 ->
  let r_star := ns_instability_r nu lam1 C_S in
  let r0 := / sqrt Omega0 in
  let T_star := (2 / (nu * lam1)) * ln (r_star / (r_star - r0)) in
  let r_ode (t : R) := r_star - (r_star - r0) * exp ((nu * lam1 / 2) * t) in
  let ens_ode (t : R) := if Rlt_le_dec t T_star then / (r_ode t * r_ode t) else 0 in
  0 < r0 /\ r0 < r_star /\ 0 < T_star /\
  r_ode 0 = r0 /\ ens_ode 0 = Omega0 /\ r_ode T_star = 0 /\
  (forall t, 0 <= t -> t < T_star -> 0 < r_ode t /\ r_ode t <= r0) /\
  ns_blowup_dual_pinpoint ens_ode /\
  (forall nu' E_0 E D, ~ ns_regularity_pinpoint nu' E_0 E D ens_ode).
Proof.
  intros nu lam1 C_S Omega0 Hnu Hlam HCS Hsup r_star r0 T_star r_ode ens_ode.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [Hsqs _]].
  assert (Hnl : 0 < nu * lam1) by nra.
  assert (HOm0 : 0 < Omega0) by lra; assert (Hsq0_pos : 0 < sqrt Omega0) by (apply sqrt_lt_R0; exact HOm0).
  assert (Hr0_pos : 0 < r0) by (unfold r0; apply Rinv_0_lt_compat; exact Hsq0_pos).
  assert (Hr0_lt : r0 < r_star).
  { assert (Hsq_lt : nu * lam1 / C_S < sqrt Omega0) by (rewrite <- Hsqs; apply sqrt_lt_1; lra).
    unfold r0, r_star, ns_instability_r; apply (Rmult_lt_reg_l (sqrt Omega0)); [exact Hsq0_pos |].
    apply (Rmult_lt_reg_r (nu * lam1)); [nra |].
    replace (sqrt Omega0 * / sqrt Omega0 * (nu * lam1)) with (nu * lam1) by (field; lra).
    replace (sqrt Omega0 * (C_S / (nu * lam1)) * (nu * lam1)) with (C_S * sqrt Omega0) by (field; nra).
    apply (Rmult_lt_reg_r (/ C_S)); [apply Rinv_0_lt_compat; exact HCS |].
    replace (nu * lam1 * / C_S) with (nu * lam1 / C_S) by (unfold Rdiv; ring).
    replace (C_S * sqrt Omega0 * / C_S) with (sqrt Omega0) by (field; lra); exact Hsq_lt. }
  assert (Hdiff_pos : 0 < r_star - r0) by lra.
  assert (Hratio_gt1 : 1 < r_star / (r_star - r0)).
  { apply (Rmult_lt_reg_r (r_star - r0)); [exact Hdiff_pos |].
    replace (r_star / (r_star - r0) * (r_star - r0)) with r_star by (field; lra); lra. }
  assert (Hln_pos : 0 < ln (r_star / (r_star - r0))) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (HT_pos : 0 < T_star) by (unfold T_star; apply Rmult_lt_0_compat; [apply Rdiv_lt_0_compat; nra | exact Hln_pos]).
  assert (Hr0_eq : r_ode 0 = r0) by (unfold r_ode; replace ((nu * lam1 / 2) * 0) with 0 by ring; rewrite exp_0; ring).
  assert (Hens0 : ens_ode 0 = Omega0).
  { unfold ens_ode; destruct (Rlt_le_dec 0 T_star); [| lra].
    rewrite Hr0_eq; unfold r0; replace (/ (/ sqrt Omega0 * / sqrt Omega0)) with (sqrt Omega0 * sqrt Omega0) by (field; lra).
    exact (sqrt_sqrt Omega0 ltac:(lra)). }
  assert (HexptT : exp ((nu * lam1 / 2) * T_star) = r_star / (r_star - r0)).
  { unfold T_star; replace ((nu * lam1 / 2) * ((2 / (nu * lam1)) * ln (r_star / (r_star - r0))))
      with (ln (r_star / (r_star - r0))) by (field; nra); apply exp_ln; lra. }
  assert (HrT : r_ode T_star = 0) by (unfold r_ode; rewrite HexptT; field; lra).
  assert (Hpos_on : forall t, 0 <= t -> t < T_star -> 0 < r_ode t /\ r_ode t <= r0).
  { intros t Ht0 HtT.
    assert (Hexp_ge1 : 1 <= exp ((nu * lam1 / 2) * t))
      by (rewrite <- exp_0; destruct (Req_dec t 0) as [-> | Hnz]; [rewrite Rmult_0_r; lra | left; apply exp_increasing; nra]).
    assert (Hexp_lt : exp ((nu * lam1 / 2) * t) < r_star / (r_star - r0)) by (rewrite <- HexptT; apply exp_increasing; nra).
    assert ((r_star - r0) * exp ((nu * lam1 / 2) * t) < r_star).
    { apply (Rmult_lt_reg_l (/ (r_star - r0))); [apply Rinv_0_lt_compat; exact Hdiff_pos |].
      replace (/ (r_star - r0) * ((r_star - r0) * exp ((nu * lam1 / 2) * t))) with (exp ((nu * lam1 / 2) * t)) by (field; lra).
      replace (/ (r_star - r0) * r_star) with (r_star / (r_star - r0)) by (unfold Rdiv; ring); exact Hexp_lt. }
    unfold r_ode; split; nra. }
  assert (Hblow : ns_blowup_dual_pinpoint ens_ode).
  { exists T_star; split; [lra |]; intro M.
    set (K := Rmax (Rabs M + 1) (/ (r0 * r0) + 1)).
    assert (HK_gt_r0 : / (r0 * r0) < K) by (unfold K; pose proof (Rmax_r (Rabs M + 1) (/ (r0 * r0) + 1)); lra).
    assert (HK_gt_M : M < K) by (unfold K; pose proof (Rmax_l (Rabs M + 1) (/ (r0 * r0) + 1)); pose proof (Rle_abs M); lra).
    assert (HK_pos : 0 < K) by (assert (0 < / (r0 * r0)) by (apply Rinv_0_lt_compat; nra); lra).
    set (eps := / sqrt K); assert (HsqK : 0 < sqrt K) by (apply sqrt_lt_R0; exact HK_pos).
    assert (Heps_pos : 0 < eps) by (unfold eps; apply Rinv_0_lt_compat; exact HsqK).
    assert (Heps_sq : eps * eps = / K) by (unfold eps; rewrite <- Rinv_mult, sqrt_sqrt; [reflexivity | lra]).
    assert (Heps_lt_r0 : eps < r0).
    { assert (Hr0_sq_gt : / (r0 * r0) < sqrt K * sqrt K) by (rewrite sqrt_sqrt; lra).
      assert (Hinv_lt : / r0 < sqrt K).
      { destruct (Rle_lt_dec (sqrt K) (/ r0)) as [Hle | Hgt]; [| exact Hgt].
        assert (0 < / r0) by (apply Rinv_0_lt_compat; exact Hr0_pos).
        assert (sqrt K * sqrt K <= / r0 * / r0) by nra; replace (/ r0 * / r0) with (/ (r0 * r0)) in * by (field; lra); lra. }
      unfold eps; apply (Rmult_lt_reg_l (sqrt K)); [exact HsqK |]; apply (Rmult_lt_reg_r (/ r0)); [apply Rinv_0_lt_compat; exact Hr0_pos |].
      replace (sqrt K * / sqrt K * / r0) with (/ r0) by (field; lra).
      replace (sqrt K * r0 * / r0) with (sqrt K) by (field; lra); exact Hinv_lt. }
    set (t := (2 / (nu * lam1)) * ln ((r_star - eps) / (r_star - r0))).
    assert (Ht0 : 0 <= t).
    { assert (1 < (r_star - eps) / (r_star - r0)).
      { apply (Rmult_lt_reg_r (r_star - r0)); [exact Hdiff_pos |].
        replace ((r_star - eps) / (r_star - r0) * (r_star - r0)) with (r_star - eps) by (field; lra); lra. }
      assert (0 < ln ((r_star - eps) / (r_star - r0))) by (rewrite <- ln_1; apply ln_increasing; lra).
      unfold t; apply Rmult_le_pos; [left; apply Rdiv_lt_0_compat; nra | lra]. }
    assert (HtT : t < T_star).
    { unfold t, T_star; apply Rmult_lt_compat_l; [apply Rdiv_lt_0_compat; nra |].
      apply ln_increasing; [apply Rdiv_lt_0_compat; lra |].
      apply (Rmult_lt_reg_r (r_star - r0)); [exact Hdiff_pos |].
      replace ((r_star - eps) / (r_star - r0) * (r_star - r0)) with (r_star - eps) by (field; lra).
      replace (r_star / (r_star - r0) * (r_star - r0)) with r_star by (field; lra); lra. }
    assert (Hr_t : r_ode t = eps).
    { unfold r_ode, t; replace ((nu * lam1 / 2) * ((2 / (nu * lam1)) * ln ((r_star - eps) / (r_star - r0))))
        with (ln ((r_star - eps) / (r_star - r0))) by (field; nra); rewrite exp_ln; [field; lra | apply Rdiv_lt_0_compat; lra]. }
    exists t; repeat split; [exact Ht0 | left; exact HtT |].
    unfold ens_ode; destruct (Rlt_le_dec t T_star); [| lra].
    rewrite Hr_t, Heps_sq, Rinv_inv; exact HK_gt_M. }
  split; [exact Hr0_pos |]; split; [exact Hr0_lt |]; split; [exact HT_pos |];
  split; [exact Hr0_eq |]; split; [exact Hens0 |]; split; [exact HrT |];
  split; [exact Hpos_on |]; split; [exact Hblow |].
  intros nu' E_0 E D; exact (ns_blowup_dual_refutes_regularity_pinpoint nu' E_0 E D ens_ode Hblow).
Qed.

(** ========================================================================= *)
(** 2. FINITE-TIME FORCING KICK PAST OMEGA_STAR INTO UNFORCED INSTABILITY     *)
(** ========================================================================= *)

Theorem ns_finite_forcing_kicks_into_unforced_instability :
  forall (Omega : nat -> R) (nu lam1 C_S dt delta_F : R),
  0 < nu -> 0 < lam1 -> 0 < C_S -> 0 < dt -> 0 < delta_F ->
  let Om_star := ns_instability_omega nu lam1 C_S in
  let F_kick := nu * lam1 * Om_star + delta_F in
  exists K : nat,
    Om_star < INR K * (dt * delta_F) /\
    (Omega 0%nat = 0 -> (forall n : nat, 0 <= Omega n) ->
     (forall n : nat, (n < K)%nat -> Omega n + dt * (ns_enstrophy_rhs nu lam1 C_S (Omega n) + F_kick) <= Omega (S n)) ->
     (forall n : nat, (K <= n)%nat -> Omega n + dt * ns_enstrophy_rhs nu lam1 C_S (Omega n) <= Omega (S n)) ->
     Om_star < Omega K /\
     (forall m : nat, pow (1 + dt * (C_S * sqrt (Omega K) - nu * lam1)) m * Omega K <= Omega (K + m)%nat) /\
     (forall M : R, exists m : nat, M < Omega (K + m)%nat) /\
     (exists ens_ode : R -> R, ens_ode 0 = Omega K /\ ns_blowup_dual_pinpoint ens_ode /\
        forall nu' E_0 E D, ~ ns_regularity_pinpoint nu' E_0 E D ens_ode)).
Proof.
  intros Omega nu lam1 C_S dt delta_F Hnu Hlam HCS Hdt Hdel Om_star F_kick.
  destruct (ns_unforced_instability_trichotomy nu lam1 C_S Hnu Hlam HCS) as [HOms [_ [_ [_ Hgt]]]].
  assert (Hnl : 0 < nu * lam1) by nra.
  assert (HnlOm : 0 < nu * lam1 * Om_star) by (apply Rmult_lt_0_compat; assumption).
  set (B := Om_star / (dt * delta_F) + 1).
  assert (HB : 0 < B) by (unfold B; assert (0 < Om_star / (dt * delta_F)) by (apply Rdiv_lt_0_compat; nra); lra).
  destruct (archimed B) as [Hup _]; assert (Hu : (0 < up B)%Z) by (apply lt_IZR; simpl; lra).
  set (K := Z.to_nat (up B)).
  assert (HK_gt : Om_star < INR K * (dt * delta_F)).
  { assert (HBlt : B < INR K) by (unfold K; rewrite INR_IZR_INZ, Z2Nat.id; [exact Hup | lia]).
    unfold B in HBlt; apply (Rmult_lt_reg_r (/ (dt * delta_F))); [apply Rinv_0_lt_compat; nra |].
    replace (Om_star * / (dt * delta_F)) with (Om_star / (dt * delta_F)) by (unfold Rdiv; ring).
    replace (INR K * (dt * delta_F) * / (dt * delta_F)) with (INR K) by (field; nra); lra. }
  exists K; split; [exact HK_gt |]; intros H0 Hnn Hforced Hunf.
  assert (Hind : forall n : nat, (n <= K)%nat -> Om_star < Omega n \/ INR n * (dt * delta_F) <= Omega n).
  { induction n as [| j IH]; intro Hle; [right; cbn [INR]; lra |].
    assert (HFpos : 0 < F_kick) by (unfold F_kick; nra); pose proof (Hforced j ltac:(lia)) as Hstep.
    destruct (IH ltac:(lia)) as [Hsup | Hlin]; [left; pose proof (Hgt (Omega j) Hsup); nra |].
    destruct (Rlt_le_dec Om_star (Omega j)) as [Hsup | Hsub]; [left; pose proof (Hgt (Omega j) Hsup); nra |].
    right; assert (delta_F <= ns_enstrophy_rhs nu lam1 C_S (Omega j) + F_kick).
    { unfold ns_enstrophy_rhs, F_kick.
      assert (0 <= C_S * Omega j * sqrt (Omega j)) by (apply Rmult_le_pos; [apply Rmult_le_pos; [lra | apply Hnn] | apply sqrt_pos]).
      assert (0 <= nu * lam1 * (Om_star - Omega j)) by (apply Rmult_le_pos; lra).
      replace (nu * lam1 * Om_star - nu * lam1 * Omega j) with (nu * lam1 * (Om_star - Omega j)) by ring; nra. }
    rewrite S_INR; nra. }
  assert (HOmK : Om_star < Omega K) by (destruct (Hind K (Nat.le_refl K)) as [Hsup | Hlin]; [exact Hsup | lra]).
  set (Omega_tail (m : nat) := Omega (K + m)%nat).
  assert (Htail0 : Om_star < Omega_tail 0%nat) by (unfold Omega_tail; rewrite Nat.add_0_r; exact HOmK).
  assert (Htail_step : forall m : nat, Omega_tail m + dt * ns_enstrophy_rhs nu lam1 C_S (Omega_tail m) <= Omega_tail (S m))
    by (intro m; unfold Omega_tail; rewrite Nat.add_succ_r; apply Hunf; lia).
  destruct (ns_unforced_supercritical_growth Omega_tail nu lam1 C_S dt Hnu Hlam HCS Hdt Htail0 Htail_step) as [_ [Hpow Hunb]].
  split; [exact HOmK |]; split; [intro m; unfold Omega_tail in Hpow; rewrite Nat.add_0_r in Hpow; exact (proj2 (Hpow m)) |].
  split; [exact Hunb |]; destruct (ns_unforced_reciprocal_ode_finite_time_blowup nu lam1 C_S (Omega K) Hnu Hlam HCS HOmK)
    as [_ [_ [_ [_ [Hens0 [_ [_ [Hblow Href]]]]]]]]; eexists; split; [| split; [exact Hblow | exact Href]]; exact Hens0.
Qed.

(** ========================================================================= *)
(** 3. OPENAI UNFORCED STATIONARY AXISYMMETRIC NS INSTABILITY BRIDGE          *)
(** ========================================================================= *)

Definition oai_kappa : R := 3 / 25.
Definition oai_eta : R := 29 / 100.
Definition oai_residual_bound : R := 51 / 100000000.
Definition oai_nonlinear_bound : R := 271 / 1000.
Definition oai_correction_radius : R := 2 * oai_residual_bound / oai_eta.
Definition oai_target_error : R := 277 / 1250000.

Theorem oai_stationary_ns_budgets :
  2 * oai_nonlinear_bound * (63 * 63) * oai_correction_radius / oai_eta < 27 / 1000 /\
  63 * oai_correction_radius < oai_target_error /\
  / oai_eta * (oai_residual_bound + oai_nonlinear_bound * (63 * 63) * (oai_correction_radius * oai_correction_radius))
    <= oai_correction_radius /\
  29 / 100 < 109 / 350 - (164 / 25) * (3 / 2500) /\
  2 * oai_nonlinear_bound * oai_target_error * 828 < 11 / 100 /\
  (151 / 50000 < 669 / 100000 /\ 669 / 100000 < oai_eta / (oai_eta + (164 / 25) * (164 / 25 + 3 / 2500))).
Proof.
  assert (Hr0 : oai_correction_radius = 51 / 14500000)
    by (unfold oai_correction_radius, oai_residual_bound, oai_eta; field).
  assert (Hinv_eta : / oai_eta = 100 / 29) by (unfold oai_eta; field).
  assert (Hdiv_eta : forall x, x / oai_eta = x * (100 / 29)) by (intro x; unfold oai_eta; field).
  unfold oai_nonlinear_bound, oai_residual_bound, oai_target_error.
  repeat split; try (rewrite ?Hr0, ?Hdiv_eta, ?Hinv_eta; lra).
  unfold oai_eta.
  apply (Rmult_lt_reg_r (29 / 100 + (164 / 25) * (164 / 25 + 3 / 2500))); [lra |].
  replace (29 / 100 / (29 / 100 + (164 / 25) * (164 / 25 + 3 / 2500)) *
           (29 / 100 + (164 / 25) * (164 / 25 + 3 / 2500))) with (29 / 100) by (field; lra).
  lra.
Qed.

Fixpoint fix_iter {X : Type} (f : X -> X) (x0 : X) (n : nat) : X :=
  match n with | O => x0 | S k => f (fix_iter f x0 k) end.

Theorem oai_stationary_forcing_to_unforced_contraction :
  forall (X : Type) (zero : X) (dist : X -> X -> R) (Phi : X -> X),
  (forall x y, 0 <= dist x y) ->
  dist zero zero = 0 ->
  (forall x, dist (Phi x) zero <= / oai_eta * (oai_residual_bound + oai_nonlinear_bound * (63 * 63) * (dist x zero * dist x zero))) ->
  (forall x y, dist x zero <= oai_correction_radius -> dist y zero <= oai_correction_radius ->
     dist (Phi x) (Phi y) <= (2 * oai_nonlinear_bound * (63 * 63) * oai_correction_radius / oai_eta) * dist x y) ->
  (forall x, dist x zero <= oai_correction_radius -> dist (Phi x) zero <= oai_correction_radius) /\
  (forall x y, dist x zero <= oai_correction_radius -> dist y zero <= oai_correction_radius ->
     dist (Phi x) (Phi y) <= (27 / 1000) * dist x y) /\
  (forall n : nat, dist (fix_iter Phi zero n) zero <= oai_correction_radius /\
     dist (fix_iter Phi zero (S n)) (fix_iter Phi zero n) <= ricci_flow_iter (973 / 1000) oai_correction_radius n) /\
  Un_cv (fun n => ricci_flow_iter (973 / 1000) oai_correction_radius n) 0 /\
  (forall w, Phi w = w -> dist w zero <= oai_correction_radius -> 63 * dist w zero < oai_target_error).
Proof.
  intros X zero dist Phi Hnn Hz0 Hball Hlip.
  destruct oai_stationary_ns_budgets as [Hb_lip [Hb_tgt [Hb_ball _]]].
  assert (Hr0_pos : 0 <= oai_correction_radius) by (unfold oai_correction_radius, oai_residual_bound, oai_eta; lra).
  assert (Hself : forall x, dist x zero <= oai_correction_radius -> dist (Phi x) zero <= oai_correction_radius).
  { intros x Hx; eapply Rle_trans; [apply Hball |].
    assert (0 <= dist x zero) by apply Hnn.
    assert (Hsq : dist x zero * dist x zero <= oai_correction_radius * oai_correction_radius) by nra.
    assert (Hinv : 0 < / oai_eta) by (unfold oai_eta; lra).
    assert (Hnl : 0 <= oai_nonlinear_bound * (63 * 63)) by (unfold oai_nonlinear_bound; lra).
    assert (oai_nonlinear_bound * (63 * 63) * (dist x zero * dist x zero) <=
            oai_nonlinear_bound * (63 * 63) * (oai_correction_radius * oai_correction_radius)) by nra.
    eapply Rle_trans; [| exact Hb_ball]; nra. }
  assert (Hcon : forall x y, dist x zero <= oai_correction_radius -> dist y zero <= oai_correction_radius ->
     dist (Phi x) (Phi y) <= (27 / 1000) * dist x y)
    by (intros x y Hx Hy; eapply Rle_trans; [apply Hlip; assumption |]; pose proof (Hnn x y); nra).
  assert (Hiter_ball : forall n : nat, dist (fix_iter Phi zero n) zero <= oai_correction_radius)
    by (induction n as [| k IH]; cbn [fix_iter]; [rewrite Hz0; exact Hr0_pos | apply Hself; exact IH]).
  assert (Hiter_step : forall n : nat, dist (fix_iter Phi zero (S n)) (fix_iter Phi zero n) <= ricci_flow_iter (973 / 1000) oai_correction_radius n).
  { unfold ricci_flow_iter; replace (1 - 973 / 1000) with (27 / 1000) by lra.
    induction n as [| k IH]; cbn [fix_iter pow];
      [rewrite Rmult_1_l; apply Hself; rewrite Hz0; exact Hr0_pos
      | eapply Rle_trans; [apply Hcon; [apply (Hiter_ball (S k)) | apply (Hiter_ball k)] | rewrite Rmult_assoc; apply Rmult_le_compat_l; [lra | exact IH]]]. }
  split; [exact Hself |]; split; [exact Hcon |]; split; [intro n; split; [apply Hiter_ball | apply Hiter_step] |]; split.
  - intros eps Heps; destruct (pow_1_sub_c_decay_lt (973 / 1000) oai_correction_radius eps ltac:(lra) ltac:(lra) Hr0_pos Heps) as [N HN].
    exists N; intros n Hn; unfold R_dist, ricci_flow_iter; rewrite Rminus_0_r, Rabs_pos_eq; [apply HN; exact Hn | apply Rmult_le_pos; [apply pow_le; lra | exact Hr0_pos]].
  - intros w _ Hw; eapply Rle_lt_trans; [| exact Hb_tgt]; lra.
Qed.

Theorem oai_finite_rank_gap_coercivity :
  forall eps beta delta ny nMy nCy : R,
  0 < eps -> 0 <= beta -> 0 <= delta -> 0 <= ny -> 0 <= nMy -> 0 <= nCy ->
  ny <= nMy + beta * nCy -> eps * (nCy * nCy) <= delta * nMy * nCy -> (eps / (eps + beta * delta)) * ny <= nMy.
Proof.
  intros eps beta delta ny nMy nCy Heps Hbeta Hdel Hny HnMy HnCy Htri Hgap.
  assert (eps * nCy <= delta * nMy) by (destruct (Req_dec nCy 0) as [-> | Hnz]; nra).
  assert (Hsum_pos : 0 < eps + beta * delta) by nra.
  apply (Rmult_le_reg_l (eps + beta * delta)); [exact Hsum_pos |].
  replace ((eps + beta * delta) * ((eps / (eps + beta * delta)) * ny)) with (eps * ny) by (field; lra); nra.
Qed.

Theorem oai_perturbation_injective_gap :
  forall gamma rho nx nJx nPx nDiff : R,
  0 <= nx -> 0 < gamma -> rho < gamma -> gamma * nx <= nJx -> nDiff <= rho * nx -> nJx <= nPx + nDiff ->
  (gamma - rho) * nx <= nPx /\ (nPx = 0 -> nx = 0).
Proof.
  intros gamma rho nx nJx nPx nDiff Hnx Hgam Hrho Hinj Hpert Htri; assert ((gamma - rho) * nx <= nPx) by lra; split; [assumption | intro; nra].
Qed.

Definition oai_radius_sq (x0 x1 x2 : R) : R := x0 * x0 + x1 * x1 + x2 * x2.
Definition oai_u0 (x0 x1 x2 : R) : R :=
  130 * x0 * (x0 * x0 + x1 * x1 - x2 * x2) / (oai_radius_sq x0 x1 x2 * oai_radius_sq x0 x1 x2).
Definition oai_u1 (x0 x1 x2 : R) : R :=
  130 * x1 * (x0 * x0 + x1 * x1 - x2 * x2) / (oai_radius_sq x0 x1 x2 * oai_radius_sq x0 x1 x2).
Definition oai_u2 (x0 x1 x2 : R) : R :=
  -260 * (x2 * x2 * x2) / (oai_radius_sq x0 x1 x2 * oai_radius_sq x0 x1 x2).

Ltac oai_dlim :=
  repeat (apply derivable_pt_lim_div || apply derivable_pt_lim_mult ||
          apply derivable_pt_lim_plus || apply derivable_pt_lim_minus ||
          apply derivable_pt_lim_const || apply derivable_pt_lim_id).

Theorem oai_homogeneous_datum_properties :
  forall x0 x1 x2 : R,
  (forall t : R, t <> 0 -> oai_radius_sq x0 x1 x2 <> 0 ->
     oai_u0 (t * x0) (t * x1) (t * x2) = (/ t) * oai_u0 x0 x1 x2 /\
     oai_u1 (t * x0) (t * x1) (t * x2) = (/ t) * oai_u1 x0 x1 x2 /\
     oai_u2 (t * x0) (t * x1) (t * x2) = (/ t) * oai_u2 x0 x1 x2) /\
  (oai_u0 x0 x1 (- x2) = oai_u0 x0 x1 x2 /\
   oai_u1 x0 x1 (- x2) = oai_u1 x0 x1 x2 /\
   oai_u2 x0 x1 (- x2) = - oai_u2 x0 x1 x2) /\
  x0 * oai_u1 x0 x1 x2 - x1 * oai_u0 x0 x1 x2 = 0 /\
  (oai_radius_sq x0 x1 x2 <> 0 ->
   exists du0 du1 du2 : R,
     derivable_pt_lim (fun y => oai_u0 y x1 x2) x0 du0 /\
     derivable_pt_lim (fun y => oai_u1 x0 y x2) x1 du1 /\
     derivable_pt_lim (fun y => oai_u2 x0 x1 y) x2 du2 /\
     du0 + du1 + du2 = 0).
Proof.
  intros x0 x1 x2; split; [| split; [| split]].
  - intros t Ht Hne.
    assert (Htn : (t * x0) * (t * x0) + (t * x1) * (t * x1) + (t * x2) * (t * x2) <> 0).
    { replace ((t * x0) * (t * x0) + (t * x1) * (t * x1) + (t * x2) * (t * x2))
        with ((t * t) * oai_radius_sq x0 x1 x2) by (unfold oai_radius_sq; ring).
      apply Rmult_integral_contrapositive_currified; [nra | exact Hne]. }
    split; [| split]; [unfold oai_u0 | unfold oai_u1 | unfold oai_u2]; unfold oai_radius_sq;
      field; repeat split; try exact Ht; try exact Hne; exact Htn.
  - assert (Hrad_neg : oai_radius_sq x0 x1 (- x2) = oai_radius_sq x0 x1 x2) by (unfold oai_radius_sq; ring).
    split; [| split]; [unfold oai_u0 | unfold oai_u1 | unfold oai_u2]; rewrite Hrad_neg; unfold Rdiv; ring.
  - unfold oai_u0, oai_u1; unfold Rdiv; ring.
  - intro Hne; assert (Hden : oai_radius_sq x0 x1 x2 * oai_radius_sq x0 x1 x2 <> 0) by nra.
    eexists; eexists; eexists; split; [| split; [| split]].
    + unfold oai_u0, oai_radius_sq; apply derivable_pt_lim_div; [oai_dlim | oai_dlim | exact Hden].
    + unfold oai_u1, oai_radius_sq; apply derivable_pt_lim_div; [oai_dlim | oai_dlim | exact Hden].
    + unfold oai_u2, oai_radius_sq; apply derivable_pt_lim_div; [oai_dlim | oai_dlim | exact Hden].
    + unfold oai_radius_sq in *; field; intro Hz; apply Hden; unfold Rsqr in Hz; nra.
Qed.
