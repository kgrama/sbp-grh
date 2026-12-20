(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108o_ZeroToPrimeOscillation.v — Generalized Beta Prime-to-Zero Bridge &
    Unconditional Zero-to-Prime Omega-Oscillation Converse

    Establishes both directions of the unconditional prime-zero bridge across
    any threshold [1/2 <= theta < 1]:
      1. Forward ([prime_remainder_beta_decay_closes_beta_zero_free]):
         [|prime_remainder| <= C_eps * X^(beta - 1 + eps)] closes the
         half-plane [Re(s) > beta] zero-free for all [L(s, chi)] and [eta(s)].
      2. Reverse ([dirichlet_zero_forces_prime_oscillation],
         [eta_off_strip_zero_forces_prime_oscillation],
         [not_rh_forces_universal_prime_oscillation]):
         Any zero of [L(s, chi)] with [Re(s) > theta] or strip zero of [eta]
         with [Re(s) > theta] or [Re(s) < 1 - theta] forces infinitely many [X]
         with [|prime_remainder| > C0 * X^(theta - 1)] for every [C0 >= 0].
      3. Rigid-Collision packaging ([prime_oscillation_rigid_collision],
         [zero_oscillation_yields_unbounded_rigid_collision],
         [prime_zero_bidirectional_master]) via [P03g.RigidCollisionStructure].

    Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import N05_ContinuousLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00A_WordStructure P00R_CylinderEquivalence
                        P03g_RigidCollisionStructure
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87d_EtaZeroMirror P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap1_FiniteCharDualGroup
                        P87ap2a_HolomorphicBoxCore P87ap2_HolomorphicBoxIdentity
                        P87ap4c_BetaAbelCont
                        P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta
                        P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge
                        P108i_OneSidedLandauPositivity.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERALIZED BETA PRIME-TO-ZERO BRIDGE (1/2 <= beta < 1)                *)
(** ========================================================================= *)

Lemma phi_totient_pos_of_prim : forall q phi,
  (1 < q)%Z -> is_primitive_phase_char q phi ->
  0 < INR (phi_totient (Z.to_nat q)).
Proof.
  intros q phi Hq Hprim.
  destruct (finite_char_dual_group_exists q phi Hq Hprim) as [nonprinc Hgrp].
  cbv zeta in Hgrp; destruct Hgrp as [Hlen _].
  unfold phi_totient; rewrite <- Hlen; cbn [length]; apply lt_0_INR; lia.
Qed.

Theorem prime_remainder_beta_decay_closes_beta_zero_free :
  forall (q : Z) (phi : Z -> R) (c_q beta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (forall eps, 0 < eps ->
       exists C0, 0 <= C0 /\
         forall X, (1 <= X)%nat ->
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
           C0 * exp ((beta - 1 + eps) * ln (INR X))) ->
    (forall s L, beta < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
    (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta).
Proof.
  intros q phi c_q beta Hq Hprim Hbeta Hrem.
  assert (Hdec : Hdec_beta_prop (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta).
  { split; [exact (phi_totient_pos_of_prim q phi Hq Hprim) |].
    split; [lra | split; [lra | exact Hrem]]. }
  exact (hol_logderiv_V_closes_beta_zero_free q phi c_q beta
           (V_val_beta (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta Hdec)
           (V_val_beta' (Z.to_nat q) (INR (phi_totient (Z.to_nat q))) c_q beta Hdec)
           Hq Hprim Hbeta
           (V_val_beta_hol_halfplane _ _ _ _ Hdec)
           (V_val_beta_eq_re_gt_2 _ _ _ _ Hdec)).
Qed.

(** ========================================================================= *)
(** 2. FINITE-PREFIX ABSORPTION & ZERO-TO-PRIME OMEGA-OSCILLATION CONVERSE    *)
(** ========================================================================= *)

Lemma finite_prefix_bound_absorb : forall (f : nat -> R) (theta C0 : R) (X0 : nat),
  0 <= C0 ->
  (forall X, (X0 <= X)%nat -> Rabs (f X) <= C0 * exp ((theta - 1) * ln (INR X))) ->
  exists C1, 0 <= C1 /\
    forall X, (1 <= X)%nat -> Rabs (f X) <= C1 * exp ((theta - 1) * ln (INR X)).
Proof.
  intros f theta C0 X0; revert C0; induction X0 as [| m IH]; intros C0 HC0 Hbd.
  - exists C0; split; [exact HC0 | intros X HX; apply Hbd; lia].
  - destruct m as [| m'].
    + exists C0; split; [exact HC0 | intros X HX; apply Hbd; lia].
    + set (Em := exp ((theta - 1) * ln (INR (S m')))).
      assert (HEm : 0 < Em) by apply exp_pos.
      set (r := Rabs (f (S m')) / Em).
      assert (Hr : 0 <= r)
        by (unfold r, Rdiv; apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; exact HEm]).
      apply (IH (Rmax C0 r)); [eapply Rle_trans; [exact HC0 | apply Rmax_l] |].
      intros X HX.
      destruct (Nat.eq_dec X (S m')) as [-> | Hneq].
      * apply Rle_trans with (r * Em); [right; unfold r; field; lra |].
        apply Rmult_le_compat_r; [left; exact HEm | apply Rmax_r].
      * eapply Rle_trans; [apply Hbd; lia |].
        apply Rmult_le_compat_r; [left; apply exp_pos | apply Rmax_l].
Qed.

Lemma fixed_theta_bound_implies_eps_decay : forall (f : nat -> R) (theta C1 : R),
  0 <= C1 ->
  (forall X, (1 <= X)%nat -> Rabs (f X) <= C1 * exp ((theta - 1) * ln (INR X))) ->
  forall eps, 0 < eps ->
    exists C0, 0 <= C0 /\
      forall X, (1 <= X)%nat -> Rabs (f X) <= C0 * exp ((theta - 1 + eps) * ln (INR X)).
Proof.
  intros f theta C1 HC1 Hbd eps Heps.
  exists C1; split; [exact HC1 |].
  intros X HX.
  assert (Hln : 0 <= ln (INR X)).
  { rewrite <- ln_1; apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity; apply le_INR; lia. }
  eapply Rle_trans; [exact (Hbd X HX) |].
  apply Rmult_le_compat_l; [exact HC1 |].
  apply W.exp_le_mono; nra.
Qed.

Theorem dirichlet_zero_forces_prime_oscillation :
  forall (q : Z) (phi : Z -> R) (c_q theta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= theta < 1 ->
    (exists s L, theta < fst s /\
                 c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L /\
                 c_is_zero L) ->
    forall C0, 0 <= C0 ->
      forall X0 : nat, exists X : nat,
        (X0 <= X)%nat /\
        C0 * exp ((theta - 1) * ln (INR X)) <
        Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q).
Proof.
  intros q phi c_q theta Hq Hprim Hth [s [L [Hs [HL Hz]]]] C0 HC0 X0.
  apply Classical_Prop.NNPP; intro Hneg.
  assert (Hle : forall X, (X0 <= X)%nat ->
    Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
    C0 * exp ((theta - 1) * ln (INR X))).
  { intros X HX; apply Rnot_lt_le; intro Hlt; exact (Hneg (ex_intro _ X (conj HX Hlt))). }
  destruct (finite_prefix_bound_absorb
              (fun X => prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q)
              theta C0 X0 HC0 Hle) as [C1 [HC1 Hbd1]].
  pose proof (fixed_theta_bound_implies_eps_decay _ theta C1 HC1 Hbd1) as Hdec.
  destruct (prime_remainder_beta_decay_closes_beta_zero_free
              q phi c_q theta Hq Hprim Hth Hdec) as [Hnz _].
  exact (Hnz s L Hs HL Hz).
Qed.

Theorem eta_off_strip_zero_forces_prime_oscillation :
  forall (q : Z) (phi : Z -> R) (c_q theta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= theta < 1 ->
    (exists s, in_critical_strip s /\ eta_zero s /\ (theta < fst s \/ fst s < 1 - theta)) ->
    forall C0, 0 <= C0 ->
      forall X0 : nat, exists X : nat,
        (X0 <= X)%nat /\
        C0 * exp ((theta - 1) * ln (INR X)) <
        Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q).
Proof.
  intros q phi c_q theta Hq Hprim Hth [s [Hstrip [Hzero Hoff]]] C0 HC0 X0.
  apply Classical_Prop.NNPP; intro Hneg.
  assert (Hle : forall X, (X0 <= X)%nat ->
    Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
    C0 * exp ((theta - 1) * ln (INR X))).
  { intros X HX; apply Rnot_lt_le; intro Hlt; exact (Hneg (ex_intro _ X (conj HX Hlt))). }
  destruct (finite_prefix_bound_absorb
              (fun X => prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q)
              theta C0 X0 HC0 Hle) as [C1 [HC1 Hbd1]].
  pose proof (fixed_theta_bound_implies_eps_decay _ theta C1 HC1 Hbd1) as Hdec.
  destruct (prime_remainder_beta_decay_closes_beta_zero_free
              q phi c_q theta Hq Hprim Hth Hdec) as [_ [_ Hconf]].
  pose proof (Hconf s Hstrip Hzero) as Hband. lra.
Qed.

Theorem not_rh_forces_universal_prime_oscillation :
  ~ riemann_hypothesis ->
  exists theta : R,
    1 / 2 < theta < 1 /\
    forall (q : Z) (phi : Z -> R) (c_q : R),
      (1 < q)%Z ->
      is_primitive_phase_char q phi ->
      forall C0, 0 <= C0 ->
        forall X0 : nat, exists X : nat,
          (X0 <= X)%nat /\
          C0 * exp ((theta - 1) * ln (INR X)) <
          Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q).
Proof.
  intro Hnrh. unfold riemann_hypothesis in Hnrh.
  apply Classical_Pred_Type.not_all_ex_not in Hnrh; destruct Hnrh as [s Hs].
  apply Classical_Prop.imply_to_and in Hs; destruct Hs as [Hstrip Hs].
  apply Classical_Prop.imply_to_and in Hs; destruct Hs as [Hzero Hneq].
  unfold in_critical_strip, in_unit_open in Hstrip; unfold u_sign_mirror in Hneq.
  set (beta0 := Rmax (fst s) (1 - fst s)).
  assert (Hb0 : 1 / 2 < beta0 /\ beta0 < 1).
  { unfold beta0; destruct (Rtotal_order (fst s) (1 / 2)) as [Hlt | [Heq | Hgt]].
    - rewrite Rmax_right by lra; lra.
    - exfalso; exact (Hneq Heq).
    - rewrite Rmax_left by lra; lra. }
  set (theta := (1 / 2 + beta0) / 2).
  assert (Hth : 1 / 2 < theta < 1) by (unfold theta; lra).
  assert (Hoff : theta < fst s \/ fst s < 1 - theta).
  { unfold theta, beta0; destruct (Rtotal_order (fst s) (1 / 2)) as [Hlt | [Heq | Hgt]].
    - rewrite Rmax_right by lra; right; lra.
    - exfalso; exact (Hneq Heq).
    - rewrite Rmax_left by lra; left; lra. }
  exists theta; split; [exact Hth |].
  intros q phi c_q Hq Hprim C0 HC0 X0.
  exact (eta_off_strip_zero_forces_prime_oscillation q phi c_q theta Hq Hprim ltac:(lra)
           (ex_intro _ s (conj Hstrip (conj Hzero Hoff))) C0 HC0 X0).
Qed.

(** ========================================================================= *)
(** 3. P03g RIGID-COLLISION PACKAGING & BIDIRECTIONAL MASTER                  *)
(** ========================================================================= *)

Definition prime_oscillation_rigid_collision (q : Z) (c_q theta : R)
  : RigidCollisionStructure unit nat :=
  mk_rigid_collision unit nat
    (fun _ X => Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) /
                exp ((theta - 1) * ln (INR X)))
    (fun _ X => Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) /
                exp ((theta - 1) * ln (INR X)))
    (fun _ X => Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) /
                exp ((theta - 1) * ln (INR X)))
    (fun _ X => (1 <= X)%nat)
    (fun _ _ _ => Rle_refl _)
    (fun _ _ _ => Rle_refl _).

Theorem zero_oscillation_yields_unbounded_rigid_collision :
  forall (q : Z) (phi : Z -> R) (c_q theta : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= theta < 1 ->
    ((exists s L, theta < fst s /\
                  c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L /\
                  c_is_zero L) \/
     (exists s, in_critical_strip s /\ eta_zero s /\ (theta < fst s \/ fst s < 1 - theta))) ->
    let RC := prime_oscillation_rigid_collision q c_q theta in
    (forall R_val : R, exists (s : unit) (X : nat), rc_adm RC s X /\ R_val <= rc_rigid_lower RC s X) /\
    ~ (exists B : R, forall s X, rc_adm RC s X -> rc_coupled_upper RC s X <= B).
Proof.
  intros q phi c_q theta Hq Hprim Hth Hzero RC.
  assert (Hunb : forall R_val : R,
    exists (s : unit) (X : nat), rc_adm RC s X /\ R_val <= rc_rigid_lower RC s X).
  { intro R_val.
    set (C0 := Rmax 0 R_val).
    assert (HC0 : 0 <= C0) by (unfold C0; apply Rmax_l).
    destruct Hzero as [Hzd | Hze].
    - destruct (dirichlet_zero_forces_prime_oscillation q phi c_q theta Hq Hprim Hth Hzd C0 HC0 1%nat)
        as [X [HX Hgt]].
      exists tt, X; split; [exact HX |].
      unfold RC, prime_oscillation_rigid_collision; cbn [rc_rigid_lower].
      assert (HE : 0 < exp ((theta - 1) * ln (INR X))) by apply exp_pos.
      apply Rle_trans with C0; [unfold C0; apply Rmax_r |].
      apply (Rmult_le_reg_r (exp ((theta - 1) * ln (INR X)))); [exact HE |].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; left; exact Hgt.
    - destruct (eta_off_strip_zero_forces_prime_oscillation q phi c_q theta Hq Hprim Hth Hze C0 HC0 1%nat)
        as [X [HX Hgt]].
      exists tt, X; split; [exact HX |].
      unfold RC, prime_oscillation_rigid_collision; cbn [rc_rigid_lower].
      assert (HE : 0 < exp ((theta - 1) * ln (INR X))) by apply exp_pos.
      apply Rle_trans with C0; [unfold C0; apply Rmax_r |].
      apply (Rmult_le_reg_r (exp ((theta - 1) * ln (INR X)))); [exact HE |].
      unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra; left; exact Hgt. }
  split; [exact Hunb | intro Hcap; exact (rigid_collision_contradiction RC Hunb Hcap)].
Qed.

Theorem prime_zero_bidirectional_master :
  (forall (q : Z) (phi : Z -> R) (c_q beta : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> 1 / 2 <= beta < 1 ->
     (forall eps, 0 < eps -> exists C0, 0 <= C0 /\
        forall X, (1 <= X)%nat ->
          Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
          C0 * exp ((beta - 1 + eps) * ln (INR X))) ->
     (forall s L, beta < fst s ->
        c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
     (forall sg t, beta < sg < 1 -> ~ eta_zero_cyl (sg, t)) /\
     (forall s, in_critical_strip s -> eta_zero s -> 1 - beta <= fst s <= beta)) /\
  (forall (q : Z) (phi : Z -> R) (c_q theta : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> 1 / 2 <= theta < 1 ->
     (exists s L, theta < fst s /\
                  c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L /\
                  c_is_zero L) ->
     forall C0, 0 <= C0 -> forall X0 : nat, exists X : nat,
       (X0 <= X)%nat /\
       C0 * exp ((theta - 1) * ln (INR X)) <
       Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q)) /\
  (~ riemann_hypothesis ->
     exists theta : R, 1 / 2 < theta < 1 /\
       forall (q : Z) (phi : Z -> R) (c_q : R),
         (1 < q)%Z -> is_primitive_phase_char q phi ->
         forall C0, 0 <= C0 -> forall X0 : nat, exists X : nat,
           (X0 <= X)%nat /\
           C0 * exp ((theta - 1) * ln (INR X)) <
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q)).
Proof.
  split; [exact prime_remainder_beta_decay_closes_beta_zero_free |].
  split; [exact dirichlet_zero_forces_prime_oscillation |].
  exact not_rh_forces_universal_prime_oscillation.
Qed.

(** ========================================================================= *)
(** 4. UNCONDITIONAL LOWER LEG OF ERH COMPARISON BRIDGE (P108g)               *)
(** ========================================================================= *)

Definition prime_erh_gain (q : Z) (c_q : R) (X : nat) : R :=
  Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) *
  exp ((1 / 2) * ln (INR X)).

Theorem not_critical_line_forces_erh_s_lower :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (~ critical_line_eta) ->
    forall R_bnd : R, exists X : nat,
      (1 <= X)%nat /\ True /\ R_bnd < prime_erh_gain q c_q X.
Proof.
  intros q phi c_q Hq Hprim Hncl R_bnd.
  assert (Hnrh : ~ riemann_hypothesis).
  { intro Hrh. apply Hncl. intros s Hs Hz. exact (Hrh s Hs Hz). }
  destruct (not_rh_forces_universal_prime_oscillation Hnrh) as [theta [[Hth1 Hth2] Hosc]].
  set (C0 := Rmax 0 R_bnd).
  assert (HC0 : 0 <= C0) by (unfold C0; apply Rmax_l).
  destruct (Hosc q phi c_q Hq Hprim C0 HC0 1%nat) as [X [HX Hgt]].
  exists X; split; [exact HX | split; [exact I |]].
  assert (HE_pos : 0 < exp ((1 / 2) * ln (INR X))) by apply exp_pos.
  assert (Hln : 0 <= ln (INR X)).
  { rewrite <- ln_1; apply ln_le_compat; [lra |].
    replace 1 with (INR 1) by reflexivity; apply le_INR; exact HX. }
  assert (Hprod : 1 <= exp ((theta - 1) * ln (INR X)) * exp ((1 / 2) * ln (INR X))).
  { rewrite <- exp_plus.
    replace ((theta - 1) * ln (INR X) + (1 / 2) * ln (INR X))
      with ((theta - 1 / 2) * ln (INR X)) by field.
    rewrite <- exp_0 at 1. apply W.exp_le_mono; apply Rmult_le_pos; [lra | exact Hln]. }
  unfold prime_erh_gain.
  eapply Rle_lt_trans with (C0 * 1); [assert (HRb : R_bnd <= C0) by (unfold C0; apply Rmax_r); lra |].
  eapply Rle_lt_trans with (C0 * exp ((theta - 1) * ln (INR X)) * exp ((1 / 2) * ln (INR X))).
  - rewrite Rmult_assoc. apply Rmult_le_compat_l; [exact HC0 | exact Hprod].
  - apply Rmult_lt_compat_r; [exact HE_pos | exact Hgt].
Qed.

Theorem erh_upper_on_prime_gain_constructs_comparison_and_closes_rh :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    ((~ critical_line_eta) ->
       exists B : R, forall X : nat, True -> (1 <= X)%nat -> prime_erh_gain q c_q X <= B) ->
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full).
Proof.
  intros q phi c_q Hq Hprim Hupper.
  assert (Hcomp : ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q))
    by (exact (mk_erh_comparison_simple nat (fun X => (1 <= X)%nat) (fun _ => True)
                 (prime_erh_gain q c_q) Hupper (not_critical_line_forces_erh_s_lower q phi c_q Hq Hprim))).
  pose proof (critical_line_of_comparison nat _ _ _ Hcomp) as Hcl.
  destruct (critical_line_implies_sbp_rh Hcl) as [Hrh Hml].
  split; [exact Hcomp | split; [exact Hcl | split; [exact Hrh | exact Hml]]].
Qed.
