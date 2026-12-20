(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P108p_ErhUnifiedFrontier.v — Unified ERH Upper-Bound Frontier &
    Quasi-RH 7/8 / Force-Polyhedron / Hilbert-Polya Circle Synthesis
    ([P108o] + [P108j] + [P108l] + [P108n] + [P03e])

    Unifies:
      1. [prime_erh_gain_bounded_iff_2sided_force_polyhedron]:
         Uniform bounds on [prime_erh_gain q c_q X] iff [grh_force_polyhedron_2sided]
         is feasible at scale [exp ((1/2) * ln (INR X))].
      2. [prime_remainder_7_8_decay_closes_quasi_rh_strip]:
         Instantiates [P108o] at [beta = 7/8] + [P108g.quasi_rh_7_8_implies_symmetric_strip_confinement]
         (exact [beta = 7/8] target of [A108g1]).
      3. [ErhPrimeGainUpperFrontier]: isolates the single remaining ERH upper-bound
         obligation [(~ critical_line_eta) -> exists B, forall X >= 1, prime_erh_gain q c_q X <= B],
         deduces it from sensor/activation budgets ([P108l]) or uniform 2-sided
         force polyhedra ([P03e]), and via [P108o.not_critical_line_forces_erh_s_lower]
         unconditionally discharges [ErhComparisonSimple], [OaiErhFullComparison] ([P108j]),
         [riemann_hypothesis], [riemann_hypothesis_mathlib_form], and the full
         4-way Hilbert-Polya circle ([P108n]).

    Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute]. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra Rseries SeqProp Classical.
From SBP Require Import N01_SignMirrorLine N05_ContinuousLine N15_VonMangoldtLine N26_ComplexPrimitiveLine
                        P00A_WordStructure P00R_CylinderEquivalence
                        P03e_HalfSpacePolyhedron P03e1_PolyhedronFejerRelax
                        P03g_RigidCollisionStructure
                        P85f_ComplexDirichlet P85f1_ComplexSeriesCore P85n1_PrimeAbelCancel
                        P87ad1_GraySpectralPinpoint P87an1_ComplexPrimitiveCylCore P87k_DirichletCylinderL
                        P87ap_LandauRightHalfZeroFree
                        P108a_RiemannStripEta P108e_GrhLayerContracts
                        P108g_ErhComparisonBridge P108h_CfKuttakaSpectralOp
                        P108j_OpenAiAnalyticPort P108k_HilbertPolyaLandauOpenAi
                        P108l_OpenAiErhNumberLineMap P108n_HilbertPolyaCircleClosure
                        P108o_ZeroToPrimeOscillation.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. TWO-SIDED FORCE POLYHEDRON & 7/8 QUASI-RH STRIP BRIDGE                 *)
(** ========================================================================= *)

Theorem prime_erh_gain_bounded_iff_2sided_force_polyhedron :
  forall (q : Z) (c_q B : R),
    (forall X : nat, (1 <= X)%nat -> prime_erh_gain q c_q X <= B) <->
    (forall X : nat, (1 <= X)%nat ->
       exists h_main V_norm err_lo err_hi,
         in_polyhedron
           (grh_force_polyhedron_2sided
              (B + 1)
              (exp ((1 / 2) * ln (INR X)))
              1
              (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q))
           [h_main; V_norm; err_lo; err_hi]).
Proof.
  intros q c_q B; split; intros H X HX;
    pose proof (exp_pos ((1 / 2) * ln (INR X))) as Hm.
  - apply (proj2 (grh_force_polyhedron_2sided_feasible_iff
                    (B + 1) (exp ((1 / 2) * ln (INR X))) 1
                    (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) Hm)).
    pose proof (H X HX) as Hle.
    unfold prime_erh_gain in Hle. rewrite Rmult_comm. lra.
  - destruct (H X HX) as [h_main [V_norm [err_lo [err_hi Hp]]]].
    pose proof (proj1 (grh_force_polyhedron_2sided_feasible_iff
                         (B + 1) (exp ((1 / 2) * ln (INR X))) 1
                         (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) Hm)
                      (ex_intro _ h_main (ex_intro _ V_norm (ex_intro _ err_lo (ex_intro _ err_hi Hp)))))
      as Hfeas.
    unfold prime_erh_gain. rewrite Rmult_comm. lra.
Qed.

Theorem prime_remainder_7_8_decay_closes_quasi_rh_strip :
  forall (q : Z) (phi : Z -> R) (c_q : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (forall eps, 0 < eps ->
       exists C0, 0 <= C0 /\
         forall X, (1 <= X)%nat ->
           Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
           C0 * exp ((- (1 / 8) + eps) * ln (INR X))) ->
    (forall s L, 7 / 8 < fst s ->
       c_lim (dirichlet_L_partial (phase_char_cyl q phi) s) L -> ~ c_is_zero L) /\
    (forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s) /\
    (forall s : C, in_critical_strip s -> eta_zero s -> 1 / 8 <= fst s <= 7 / 8).
Proof.
  intros q phi c_q Hq Hprim Hrem.
  assert (Hrem' : forall eps, 0 < eps ->
    exists C0, 0 <= C0 /\
      forall X, (1 <= X)%nat ->
        Rabs (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q) <=
        C0 * exp ((7 / 8 - 1 + eps) * ln (INR X))).
  { intros eps Heps; destruct (Hrem eps Heps) as [C0 [HC0 Hbd]]; exists C0; split; [exact HC0 |].
    intros X HX; replace (7 / 8 - 1 + eps) with (- (1 / 8) + eps) by field; exact (Hbd X HX). }
  destruct (prime_remainder_beta_decay_closes_beta_zero_free
              q phi c_q (7 / 8) Hq Hprim ltac:(lra) Hrem') as [Hdir [Heta Hconf]].
  assert (H78 : forall s : C, 7 / 8 < fst s < 1 -> ~ eta_zero s).
  { intros [sg t] Hgt; cbn [fst] in Hgt; exact (Heta sg t Hgt). }
  split; [exact Hdir |].
  split; [exact H78 |].
  exact (quasi_rh_7_8_implies_symmetric_strip_confinement H78).
Qed.

(** ========================================================================= *)
(** 2. UNIFIED ERH UPPER-BOUND FRONTIER -> OaiErhFullComparison -> RH + HP    *)
(** ========================================================================= *)

Definition ErhPrimeGainUpperFrontier (q : Z) (c_q : R) : Prop :=
  (~ critical_line_eta) ->
  exists B : R, forall X : nat, (1 <= X)%nat -> prime_erh_gain q c_q X <= B.

Theorem erh_sensor_budget_implies_prime_gain_frontier :
  forall (q : Z) (c_q : R),
    ((~ critical_line_eta) ->
     exists (B : R) (J_c H_c ch : nat -> R) (n : nat -> nat),
       forall X : nat, (1 <= X)%nat ->
         (1 <= n X)%nat /\
         prime_erh_gain q c_q X <= erh_gain (J_c X) (H_c X) (ch X) (n X) /\
         J_c X <= H_c X + ch X + INR (n X) * B) ->
    ErhPrimeGainUpperFrontier q c_q.
Proof.
  intros q c_q Hhyp Hncl.
  destruct (Hhyp Hncl) as [B [J_c [H_c [ch [n Hbd]]]]].
  exists B; intros X HX.
  destruct (Hbd X HX) as [Hn [Hgain Hsens]].
  eapply Rle_trans; [exact Hgain |].
  exact (erh_activation_gain_upper_from_sensors (J_c X) (H_c X) (ch X) B (n X) Hn Hsens).
Qed.

Theorem erh_2sided_force_polyhedron_implies_prime_gain_frontier :
  forall (q : Z) (c_q : R),
    ((~ critical_line_eta) ->
     exists B : R,
       forall X : nat, (1 <= X)%nat ->
         exists h_main V_norm err_lo err_hi,
           in_polyhedron
             (grh_force_polyhedron_2sided
                (B + 1)
                (exp ((1 / 2) * ln (INR X)))
                1
                (prime_remainder 1%Z (Z.to_nat q) X (INR (phi_totient (Z.to_nat q))) c_q))
             [h_main; V_norm; err_lo; err_hi]) ->
    ErhPrimeGainUpperFrontier q c_q.
Proof.
  intros q c_q Hpoly Hncl.
  destruct (Hpoly Hncl) as [B HB].
  exists B.
  exact (proj2 (prime_erh_gain_bounded_iff_2sided_force_polyhedron q c_q B) HB).
Qed.

Theorem erh_prime_gain_frontier_closes_oai_full_comparison_rh_and_hp :
  forall (q : Z) (phi : Z -> R) (c_q : R)
         (W : Z) (gs : list Z) (alpha : R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    (1 <= W)%Z ->
    gs <> [] ->
    ErhPrimeGainUpperFrontier q c_q ->
    ErhComparisonSimple nat (fun X => (1 <= X)%nat) (fun _ => True) (prime_erh_gain q c_q) /\
    inhabited (OaiErhFullComparison
                 (~ critical_line_eta) unit unit unit nat
                 (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)) /\
    critical_line_eta /\
    riemann_hypothesis /\
    (forall zeta_full : C -> C,
       (forall s, in_critical_strip s -> (c_is_zero (zeta_full s) <-> eta_zero s)) ->
       (forall s, ~ in_critical_strip s ->
          (~ exists n : nat, s = (- 2 * INR (S n), 0)) ->
          s <> (1, 0) ->
          ~ c_is_zero (zeta_full s)) ->
       riemann_hypothesis_mathlib_form zeta_full) /\
    (forall s : C, in_critical_strip s -> eta_zero s ->
       u_closed_to_S1 (fst s) = (-1, 0) /\
       c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
       exists (V_op : Z -> R) (f : Z -> C) (lam : C),
         is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V_op) /\
         (forall g, cf_kuttaka_op W alpha V_op f g = c_mul lam (f g)) /\
         0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
         snd lam = 0 /\
         s = (u_sign_mirror, fst lam)).
Proof.
  intros q phi c_q W gs alpha Hq Hprim HW Hne Hfront.
  assert (Hfull : OaiErhFullComparison
                    (~ critical_line_eta) unit unit unit nat
                    (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)).
  { refine (mk_oai_erh_full_comparison
              (~ critical_line_eta) unit unit unit nat
              (fun X => (1 <= X)%nat) (fun _ _ => True) (prime_erh_gain q c_q)
              _ _ _ _).
    - intro Hncl; exists Hncl, 1%nat, tt, tt; split; [lia | exact I].
    - intros _ _; exists tt; exact I.
    - intros Hncl _ _ _. destruct (Hfront Hncl) as [B HB].
      exists B; intros _ _ X _ HX; exact (HB X HX).
    - intros Hncl _ _. exists 0%nat.
      intro R_bnd.
      destruct (not_critical_line_forces_erh_s_lower q phi c_q Hq Hprim Hncl R_bnd)
        as [X [HX [_ Hgt]]].
      exists X; split; [exact HX | exact Hgt]. }
  destruct (erh_upper_on_prime_gain_constructs_comparison_and_closes_rh
              q phi c_q Hq Hprim
              (fun Hncl => let '(ex_intro _ B HB) := Hfront Hncl in
                           ex_intro _ B (fun X _ HX => HB X HX)))
    as [Hsimple [Hcl [Hrh Hml]]].
  split; [exact Hsimple |].
  split; [exact (inhabits Hfull) |].
  split; [exact Hcl |].
  split; [exact Hrh |].
  split; [exact Hml |].
  destruct (hilbert_polya_circle_four_way_iff_rh W gs alpha HW Hne) as [H1 [H2 H3]].
  intros s Hs Hz.
  split; [exact (proj1 H1 Hrh s Hs Hz) |].
  split; [exact (proj1 H2 (proj1 H1 Hrh) s Hs Hz) |].
  exact (proj1 H3 (proj1 H2 (proj1 H1 Hrh)) s Hs Hz).
Qed.

Theorem erh_unified_frontier_master :
  (forall (q : Z) (phi : Z -> R) (c_q : R),
     (1 < q)%Z -> is_primitive_phase_char q phi ->
     (~ critical_line_eta) ->
     forall R_bnd : R, exists X : nat,
       (1 <= X)%nat /\ True /\ R_bnd < prime_erh_gain q c_q X) /\
  (forall m c C_deg : R,
     1 <= m -> 0 <= c -> 0 <= C_deg ->
     0 <= m * c + C_deg * sqrt (ln m) /\
     m * c + C_deg * sqrt (ln m) <= (c + C_deg) * m) /\
  (forall (f : nat -> R) (m : nat) (delta R_bnd : R),
     0 < delta ->
     (forall j, (m <= j)%nat -> f j + delta <= f (S j)) ->
     exists N : nat, (m <= N)%nat /\ R_bnd < f N) /\
  (forall (q : Z) (phi : Z -> R) (c_q : R) (W : Z) (gs : list Z) (alpha : R),
     (1 < q)%Z -> is_primitive_phase_char q phi -> (1 <= W)%Z -> gs <> [] ->
     ErhPrimeGainUpperFrontier q c_q ->
     critical_line_eta /\ riemann_hypothesis /\
     (forall s : C, in_critical_strip s -> eta_zero s ->
        u_closed_to_S1 (fst s) = (-1, 0) /\
        c_norm2 (cayley_S1 (snd s, u_sign_mirror - fst s)) = 1 /\
        exists (V_op : Z -> R) (f : Z -> C) (lam : C),
          is_hermitian (gray_mirror_grid W gs) (cf_kuttaka_op W alpha V_op) /\
          (forall g, cf_kuttaka_op W alpha V_op f g = c_mul lam (f g)) /\
          0 < fst (c_inner_sum (gray_mirror_grid W gs) f f) /\
          snd lam = 0 /\
          s = (u_sign_mirror, fst lam))).
Proof.
  split; [exact not_critical_line_forces_erh_s_lower |].
  split; [exact oai_activation_height_bounds |].
  split; [exact erh_telescoping_unbounded |].
  intros q phi c_q W gs alpha Hq Hprim HW Hne Hfront.
  destruct (erh_prime_gain_frontier_closes_oai_full_comparison_rh_and_hp
              q phi c_q W gs alpha Hq Hprim HW Hne Hfront)
    as [_ [_ [Hcl [Hrh [_ Hhp]]]]].
  exact (conj Hcl (conj Hrh Hhp)).
Qed.
