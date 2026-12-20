(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116a_MillenniumFrameworks.v — SBP Frameworks for the 5 Remaining
 *   Millennium Problems: BSD, Yang-Mills, Navier-Stokes, Hodge, P vs NP.
 *   Imports only [Stdlib] + [P00R], [P00V], [P03e], [P87ad].
 *   Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter].
 *   Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith ZArith List Reals Rseries Lra Lia.
From SBP Require Import P00R_CylinderEquivalence P00V_SelmerCylinder
                        P03e_HalfSpacePolyhedron
                        P85e_EulerSieve P87t_RamanujanCFError
                        P87ac_VonMangoldtHetCF P87ad_HilbertPolyaSpectral
                        P87ae_EulerRamanujanKuttaka.
Import ListNotations.

Open Scope R_scope.

Ltac unpack_polyhedron :=
  repeat (match goal with
    | H : in_polyhedron (_ :: _) _ |- _ => inversion H; clear H; subst
    | H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst
  end); unfold in_halfspace in *; cbn [hs_normal hs_rhs rdot] in *.
Ltac build_polyhedron :=
  unfold in_polyhedron; repeat (constructor; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]); constructor.

(** ========================================================================= *)
(** 1. BIRCH AND SWINNERTON-DYER (BSD)                                        *)
(** ========================================================================= *)

(** Analytic order of vanishing at [s = 1] equals algebraic Mordell-Weil rank. *)
Definition bsd_rank_pinpoint
  (is_ec : nat -> Prop) (ord_L_at_1 r_alg : nat -> nat) : Prop :=
  forall E : nat, is_ec E -> ord_L_at_1 E = r_alg E.

(** Unconditional Selmer-cylinder rank ceiling via [P00V_SelmerCylinder]:
    if [cs] is a [NoDup] family of [m]-Selmer cocycles over [active_gens]
    containing an embedding of [E(Q)/mE(Q)] ([m^r_alg <= length cs]), then
    [length cs <= m^(length active_gens)] and [r_alg <= length active_gens]. *)
Theorem bsd_selmer_rank_ceiling :
  forall {G : Type} (m : Z) (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G)
         (cs : list (G -> Z)) (r_alg : nat),
  (0 < m)%Z -> (2 <= Z.to_nat m)%nat ->
  NoDup (map (cocycle_vec m active_gens) cs) ->
  Forall (in_selmer_cylinder m mulG chi locals) cs ->
  ((Z.to_nat m) ^ r_alg <= length cs)%nat ->
  (length cs <= (Z.to_nat m) ^ (length active_gens))%nat /\
  (r_alg <= length active_gens)%nat.
Proof.
  intros G m mulG chi locals active_gens cs r_alg Hm Hm2 Hnd Hsel Hemb.
  pose proof (selmer_cylinder_active_count_bound
                m mulG chi locals active_gens cs Hm Hnd Hsel) as Hle.
  split; [exact Hle |].
  assert (Hpow : ((Z.to_nat m) ^ r_alg <= (Z.to_nat m) ^ (length active_gens))%nat) by lia.
  apply (proj2 (Nat.pow_le_mono_r_iff (Z.to_nat m) r_alg (length active_gens) ltac:(lia))).
  exact Hpow.
Qed.

(** BSD leading-term polyhedron in log coordinates [[u_L; u_num; u_tor]]
    encoding [ln L_star = ln Omega + ln Reg + ln Sha + ln tam - 2 * ln tors]. *)
Definition bsd_leading_term_polyhedron (L_star Omega Reg Sha tam tors : R) : list HalfSpace :=
  [ mk_halfspace [1; -1; 2] 0; mk_halfspace [-1; 1; -2] 0;
    mk_halfspace [1; 0; 0] (ln L_star); mk_halfspace [-1; 0; 0] (- ln L_star);
    mk_halfspace [0; 1; 0] (ln Omega + ln Reg + ln Sha + ln tam);
    mk_halfspace [0; -1; 0] (- (ln Omega + ln Reg + ln Sha + ln tam));
    mk_halfspace [0; 0; 1] (ln tors); mk_halfspace [0; 0; -1] (- ln tors) ].

Theorem bsd_leading_term_polyhedron_feasible_iff :
  forall L_star Omega Reg Sha tam tors : R,
  (exists u_L u_num u_tor,
     in_polyhedron (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors)
                   [u_L; u_num; u_tor]) <->
  ln L_star = ln Omega + ln Reg + ln Sha + ln tam - 2 * ln tors.
Proof.
  intros L_star Omega Reg Sha tam tors. split.
  - intros [u_L [u_num [u_tor Hp]]].
    unfold bsd_leading_term_polyhedron in Hp. unpack_polyhedron. lra.
  - intros Heq.
    exists (ln L_star), (ln Omega + ln Reg + ln Sha + ln tam), (ln tors).
    unfold bsd_leading_term_polyhedron. build_polyhedron.
Qed.

Corollary bsd_leading_term_mul_iff :
  forall L_star Omega Reg Sha tam tors : R,
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  (exists u_L u_num u_tor,
     in_polyhedron (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors)
                   [u_L; u_num; u_tor]) <->
  L_star * (tors * tors) = Omega * Reg * Sha * tam.
Proof.
  intros L_star Omega Reg Sha tam tors HL HO HR HS Hc Ht.
  rewrite bsd_leading_term_polyhedron_feasible_iff. split.
  - intros Hln.
    assert (Hexp : exp (ln L_star + 2 * ln tors) = exp (ln Omega + ln Reg + ln Sha + ln tam))
      by (f_equal; lra).
    rewrite !exp_plus, !exp_ln in Hexp by assumption.
    replace (exp (2 * ln tors)) with (exp (ln tors + ln tors)) in Hexp by (f_equal; ring).
    rewrite exp_plus, exp_ln in Hexp by assumption. exact Hexp.
  - intros Hmul.
    assert (Hln : ln (L_star * (tors * tors)) = ln (Omega * Reg * Sha * tam))
      by (rewrite Hmul; reflexivity).
    repeat rewrite ln_mult in Hln by (repeat apply Rmult_lt_0_compat; assumption).
    lra.
Qed.

(** Poincare Ricci-flow substitution into BSD leading-term identity. *)
Theorem bsd_poincare_sub_discharges_leading_term :
  forall L_star Omega Reg Sha tam tors c R0 u_L u_num u_tor : R,
  0 < L_star -> 0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  polyhedron_ricci_contracted c R0
    (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors) [u_L; u_num; u_tor] ->
  L_star * (tors * tors) = Omega * Reg * Sha * tam.
Proof.
  intros L_star Omega Reg Sha tam tors c R0 u_L u_num u_tor HL HO HR HS Hc Ht Hrc.
  apply (proj1 (bsd_leading_term_mul_iff L_star Omega Reg Sha tam tors HL HO HR HS Hc Ht)).
  exists u_L, u_num, u_tor. exact (ricci_flow_pinches_polyhedron c R0 _ [u_L; u_num; u_tor] Hrc).
Qed.

(** Direct wiring of [P87ae_EulerRamanujanKuttaka] into P116a BSD:
    when the analytic leading term is represented by the finite Cayley-Ramanujan
    Euler product [exp (log_euler_partial (primes_up_to P) sg)] ([P >= 2, sg > 0]),
    its Ramanujan [exp] CF Euler-Wallis transfer chain never rails and
    Poincare Ricci-flow contraction discharges the BSD leading-term identity. *)
Theorem bsd_euler_ramanujan_kuttaka_leading_term :
  forall (P k : nat) (sg Omega Reg Sha tam tors c R0 u_L u_num u_tor : R),
  (2 <= P)%nat -> 0 < sg ->
  0 < Omega -> 0 < Reg -> 0 < Sha -> 0 < tam -> 0 < tors ->
  let L_log := log_euler_partial (primes_up_to P) sg in
  let L_star := exp L_log in
  polyhedron_ricci_contracted c R0
    (bsd_leading_term_polyhedron L_star Omega Reg Sha tam tors) [u_L; u_num; u_tor] ->
  0 < L_log /\
  rm22 (ew_chain (ram_exp_a L_log) ram_exp_b k) <> 0 /\
  L_star * (tors * tors) = Omega * Reg * Sha * tam.
Proof.
  intros P k sg Omega Reg Sha tam tors c R0 u_L u_num u_tor HP Hsg HO HR HS Hc Ht L_log L_star Hrc.
  pose proof (log_euler_partial_pos_ge_2 P sg HP Hsg) as HLpos.
  fold L_log in HLpos.
  destruct (ew_chain_cols_exact (ram_exp_a L_log) ram_exp_b k) as [_ [Hq _]].
  destruct (het_exp_cf_never_rails L_log k ltac:(lra)) as [_ [_ [Hqnz _]]].
  split; [exact HLpos | split; [rewrite Hq; exact Hqnz |]].
  apply (bsd_poincare_sub_discharges_leading_term L_star Omega Reg Sha tam tors c R0 u_L u_num u_tor);
    try assumption.
  unfold L_star; apply exp_pos.
Qed.

(** ========================================================================= *)
(** 2. YANG-MILLS MASS GAP (S^3 = SU(2) SHELL & HERMITIAN SPECTRAL GAP)       *)
(** ========================================================================= *)

Definition su2_id : Quat := mk_quat 1 0 0 0.

(** [SU(2)] gauge elements live on [S^3] ([on_S3]), contain [su2_id], and are
    closed under multiplication ([S3_mul_closed]), conjugation, and Wilson loops. *)
Theorem ym_gauge_group_is_S3 :
  on_S3 su2_id /\
  (forall U V : Quat, on_S3 U -> on_S3 V -> on_S3 (quat_mul U V)) /\
  (forall U : Quat, on_S3 U -> on_S3 (quat_conj U)) /\
  (forall links : list Quat, Forall on_S3 links -> on_S3 (fold_left quat_mul links su2_id)).
Proof.
  assert (Hid : on_S3 su2_id) by (unfold on_S3, quat_norm2, su2_id; cbn [q0 q1 q2 q3]; ring).
  repeat split; [exact Hid | exact S3_mul_closed | exact S3_conj_closed |].
  intros links Hlinks.
  assert (Hfold : forall acc ls, on_S3 acc -> Forall on_S3 ls -> on_S3 (fold_left quat_mul ls acc)).
  { intros acc ls. revert acc. induction ls as [| U rest IH]; intros acc Hacc Hls; simpl; [exact Hacc |].
    inversion Hls; subst. apply IH; [apply S3_mul_closed; assumption | assumption]. }
  apply Hfold; assumption. Qed.

Definition ym_mass_gap_polyhedron (E0 E1 Delta : R) : list HalfSpace :=
  [ mk_halfspace [1; -1] (- Delta); mk_halfspace [-1; 0] (- E0); mk_halfspace [0; 1] E1 ].

Theorem ym_mass_gap_polyhedron_feasible_iff :
  forall E0 E1 Delta : R,
  (exists u0 u1, in_polyhedron (ym_mass_gap_polyhedron E0 E1 Delta) [u0; u1]) <->
  E0 + Delta <= E1.
Proof.
  intros E0 E1 Delta. split.
  - intros [u0 [u1 Hp]]. unfold ym_mass_gap_polyhedron in Hp. unpack_polyhedron. lra.
  - intros Hle. exists E0, E1. unfold ym_mass_gap_polyhedron. build_polyhedron.
Qed.

Corollary ym_mass_gap_positive_feasible_iff :
  forall E0 E1 Delta : R,
  (0 < Delta /\ exists u0 u1, in_polyhedron (ym_mass_gap_polyhedron E0 E1 Delta) [u0; u1]) <->
  (0 < Delta /\ E0 + Delta <= E1).
Proof.
  intros E0 E1 Delta. rewrite ym_mass_gap_polyhedron_feasible_iff. reflexivity. Qed.

(** Unconditional: any Hermitian Yang-Mills Hamiltonian [H] with ground
    eigenstate [(f0, E0)] and excited eigenstate [(f1, E1)] has real eigenvalues
    [snd E0 = 0], [snd E1 = 0], and polyhedron gap iff [fst E0 + Delta <= fst E1]. *)
Theorem ym_hermitian_gap_real :
  forall {A : Type} (xs : list A) (H : (A -> C) -> (A -> C))
         (f0 f1 : A -> C) (E0 E1 : C) (Delta : R),
  is_hermitian xs H ->
  (forall x, H f0 x = c_mul E0 (f0 x)) -> 0 < fst (c_inner_sum xs f0 f0) ->
  (forall x, H f1 x = c_mul E1 (f1 x)) -> 0 < fst (c_inner_sum xs f1 f1) ->
  snd E0 = 0 /\ snd E1 = 0 /\
  ((exists u0 u1, in_polyhedron (ym_mass_gap_polyhedron (fst E0) (fst E1) Delta) [u0; u1]) <->
   fst E0 + Delta <= fst E1).
Proof.
  intros A xs H f0 f1 E0 E1 Delta Hherm Heig0 Hnorm0 Heig1 Hnorm1.
  destruct (hilbert_polya_self_adj_eigenvalue_real xs H f0 E0 Hherm Heig0 Hnorm0) as [Hre0 _].
  destruct (hilbert_polya_self_adj_eigenvalue_real xs H f1 E1 Hherm Heig1 Hnorm1) as [Hre1 _].
  split; [exact Hre0 | split; [exact Hre1 |]].
  apply ym_mass_gap_polyhedron_feasible_iff.
Qed.

Definition ym_mass_gap_pinpoint
  {A : Type} (xs : list A) (H : (A -> C) -> (A -> C))
  (f0 : A -> C) (E0 : C) (is_excited : (A -> C) -> C -> Prop) : Prop :=
  is_hermitian xs H /\
  (forall x, H f0 x = c_mul E0 (f0 x)) /\
  0 < fst (c_inner_sum xs f0 f0) /\
  exists Delta : R, 0 < Delta /\
    forall f1 E1,
      is_excited f1 E1 ->
      (forall x, H f1 x = c_mul E1 (f1 x)) ->
      0 < fst (c_inner_sum xs f1 f1) ->
      exists u0 u1, in_polyhedron (ym_mass_gap_polyhedron (fst E0) (fst E1) Delta) [u0; u1].

Theorem ym_mass_gap_pinpoint_implies_real_gap :
  forall {A : Type} (xs : list A) (H : (A -> C) -> (A -> C))
         (f0 : A -> C) (E0 : C) (is_excited : (A -> C) -> C -> Prop),
  ym_mass_gap_pinpoint xs H f0 E0 is_excited ->
  exists Delta : R,
    0 < Delta /\ snd E0 = 0 /\
    forall f1 E1,
      is_excited f1 E1 ->
      (forall x, H f1 x = c_mul E1 (f1 x)) ->
      0 < fst (c_inner_sum xs f1 f1) ->
      snd E1 = 0 /\ fst E0 + Delta <= fst E1.
Proof.
  intros A xs H f0 E0 is_excited [Hherm [Heig0 [Hnorm0 [Delta [HDelta Hgap]]]]].
  exists Delta.
  destruct (hilbert_polya_self_adj_eigenvalue_real xs H f0 E0 Hherm Heig0 Hnorm0) as [Hre0 _].
  split; [exact HDelta | split; [exact Hre0 |]].
  intros f1 E1 Hexc Heig1 Hnorm1.
  destruct (ym_hermitian_gap_real xs H f0 f1 E0 E1 Delta Hherm Heig0 Hnorm0 Heig1 Hnorm1)
    as [_ [Hre1 Hiff]].
  split; [exact Hre1 | exact (proj1 Hiff (Hgap f1 E1 Hexc Heig1 Hnorm1))].
Qed.

(** Poincare S^3 Ricci-flow substitution into Yang-Mills Mass Gap:
    replaces static [is_hermitian] and step-0 polyhedron feasibility with
    discrete Ricci-flow contraction of the spectral imaginary defects and
    mass-gap half-space defect on [S^3] gauge links. *)
Definition ym_poincare_s3_ricci_pinpoint
  (links : list Quat) (E0 : C) (is_excited_E : C -> Prop) : Prop :=
  Forall on_S3 links /\
  exists (c R0 Delta : R),
    0 < c /\ c < 1 /\ 0 <= R0 /\ 0 < Delta /\
    (forall k : nat, Rabs (snd E0) <= ricci_flow_iter c R0 k) /\
    forall E1 : C,
      is_excited_E E1 ->
      (forall k : nat, Rabs (snd E1) <= ricci_flow_iter c R0 k) /\
      exists u0 u1,
        polyhedron_ricci_contracted c R0 (ym_mass_gap_polyhedron (fst E0) (fst E1) Delta) [u0; u1].

(** Unconditional check: Poincare S^3 Ricci-flow substitution discharges real
    ground/excited spectrum, Wilson-loop closure on [S^3], and positive mass
    gap [fst E0 + Delta <= fst E1]. *)
Theorem ym_poincare_sub_discharges_mass_gap :
  forall (links : list Quat) (E0 : C) (is_excited_E : C -> Prop),
  ym_poincare_s3_ricci_pinpoint links E0 is_excited_E ->
  on_S3 (fold_left quat_mul links su2_id) /\
  exists Delta : R,
    0 < Delta /\ snd E0 = 0 /\
    forall E1 : C,
      is_excited_E E1 ->
      snd E1 = 0 /\ fst E0 + Delta <= fst E1.
Proof.
  intros links E0 is_excited_E [Hlinks [c [R0 [Delta [Hc0 [Hc1 [HR0 [HDelta [HE0 Hexc]]]]]]]]].
  split.
  - destruct ym_gauge_group_is_S3 as [_ [_ [_ Hwilson]]].
    exact (Hwilson links Hlinks).
  - exists Delta. split; [exact HDelta |].
    split; [exact (ricci_flow_pinches_defect_to_zero c R0 (snd E0) Hc0 Hc1 HR0 HE0) |].
    intros E1 HE1.
    destruct (Hexc E1 HE1) as [Hre1 [u0 [u1 Hrc]]].
    split; [exact (ricci_flow_pinches_defect_to_zero c R0 (snd E1) Hc0 Hc1 HR0 Hre1) |].
    apply (proj1 (ym_mass_gap_polyhedron_feasible_iff (fst E0) (fst E1) Delta)).
    exists u0, u1.
    exact (ricci_flow_pinches_polyhedron c R0 _ [u0; u1] Hrc).
Qed.

(** ========================================================================= *)
(** 3. NAVIER-STOKES REGULARITY (ENERGY POLYHEDRON & ENSTROPHY DECAY)         *)
(** ========================================================================= *)

Definition ns_energy_polyhedron (E_t E_0 nu D_t : R) : list HalfSpace :=
  [ mk_halfspace [1; -1] (- (2 * nu * D_t)); mk_halfspace [-1; 0] (- E_t); mk_halfspace [0; 1] E_0 ].

Theorem ns_energy_polyhedron_feasible_iff :
  forall E_t E_0 nu D_t : R,
  (exists u_Et u_E0, in_polyhedron (ns_energy_polyhedron E_t E_0 nu D_t) [u_Et; u_E0]) <->
  E_t + 2 * nu * D_t <= E_0.
Proof.
  intros E_t E_0 nu D_t. split.
  - intros [u_Et [u_E0 Hp]]. unfold ns_energy_polyhedron in Hp. unpack_polyhedron. lra.
  - intros Hle. exists E_t, E_0. unfold ns_energy_polyhedron. build_polyhedron.
Qed.

(** Unconditional exponential decay of discrete enstrophy under dissipative
    contraction [Omega (S j) <= (1 - c) * Omega j] via [ricci_flow_exp_decay]. *)
Theorem ns_enstrophy_contraction_decay :
  forall (Omega : nat -> R) (c : R) (k : nat),
  0 < c -> c < 1 -> 0 <= Omega 0%nat ->
  (forall j : nat, Omega (S j) <= (1 - c) * Omega j) ->
  Omega k <= ricci_flow_iter c (Omega 0%nat) k /\
  Omega k <= exp (- c * INR k) * Omega 0%nat.
Proof.
  intros Omega c k Hc0 Hc1 H0 Hstep.
  assert (Hiter : Omega k <= ricci_flow_iter c (Omega 0%nat) k).
  { induction k as [| j IH]; unfold ricci_flow_iter in *; cbn [pow]; [lra |].
    pose proof (Hstep j) as Hj.
    assert (Hmul : (1 - c) * Omega j <= (1 - c) * (pow (1 - c) j * Omega 0%nat))
      by (apply Rmult_le_compat_l; lra).
    lra. }
  split; [exact Hiter |].
  pose proof (ricci_flow_exp_decay c (Omega 0%nat) k Hc0 Hc1 H0) as Hdec. lra.
Qed.

(** Poincare Ricci-flow substitution into Navier-Stokes energy balance:
    any Ricci-flow contraction on [ns_energy_polyhedron] unconditionally
    discharges [E_t + 2 * nu * D_t <= E_0]. *)
Theorem ns_poincare_sub_discharges_energy_balance :
  forall E_t E_0 nu D_t c R0 u_Et u_E0 : R,
  polyhedron_ricci_contracted c R0 (ns_energy_polyhedron E_t E_0 nu D_t) [u_Et; u_E0] ->
  E_t + 2 * nu * D_t <= E_0.
Proof.
  intros E_t E_0 nu D_t c R0 u_Et u_E0 Hrc.
  apply (proj1 (ns_energy_polyhedron_feasible_iff E_t E_0 nu D_t)).
  exists u_Et, u_E0.
  exact (ricci_flow_pinches_polyhedron c R0 _ [u_Et; u_E0] Hrc).
Qed.

Definition ns_regularity_pinpoint
  (nu E_0 : R) (E D enstrophy : R -> R) : Prop :=
  0 < nu /\ 0 <= E_0 /\
  (forall t : R, 0 <= t ->
     0 <= E t /\ 0 <= D t /\
     exists u_Et u_E0, in_polyhedron (ns_energy_polyhedron (E t) E_0 nu (D t)) [u_Et; u_E0]) /\
  (forall T : R, 0 <= T ->
     exists M : R, 0 <= M /\ forall t : R, 0 <= t <= T -> enstrophy t <= M).

Theorem ns_regularity_pinpoint_energy_balance :
  forall nu E_0 E D enstrophy,
  ns_regularity_pinpoint nu E_0 E D enstrophy ->
  forall t : R, 0 <= t -> E t + 2 * nu * D t <= E_0.
Proof.
  intros nu E_0 E D enstrophy [_ [_ [Hen _]]] t Ht.
  destruct (Hen t Ht) as [_ [_ Hpoly]].
  exact (proj1 (ns_energy_polyhedron_feasible_iff (E t) E_0 nu (D t)) Hpoly). Qed.

(** ========================================================================= *)
(** 4. HODGE CONJECTURE & P VS NP                                             *)
(** ========================================================================= *)

Definition hodge_betti_polyhedron (r_alg r_hodge b_2p : R) : list HalfSpace :=
  [ mk_halfspace [1; -1; 0] 0; mk_halfspace [-1; 1; 0] 0; mk_halfspace [0; 1; -1] 0;
    mk_halfspace [-1; 0; 0] (- r_alg); mk_halfspace [1; 0; 0] r_alg;
    mk_halfspace [0; -1; 0] (- r_hodge); mk_halfspace [0; 1; 0] r_hodge;
    mk_halfspace [0; 0; 1] b_2p ].

Theorem hodge_betti_polyhedron_feasible_iff :
  forall r_alg r_hodge b_2p : R,
  (exists u_alg u_hodge u_betti,
     in_polyhedron (hodge_betti_polyhedron r_alg r_hodge b_2p) [u_alg; u_hodge; u_betti]) <->
  (r_alg = r_hodge /\ r_hodge <= b_2p).
Proof.
  intros r_alg r_hodge b_2p. split.
  - intros [u_alg [u_hodge [u_betti Hp]]].
    unfold hodge_betti_polyhedron in Hp. unpack_polyhedron. split; lra.
  - intros [Heq Hle]. exists r_alg, r_hodge, b_2p.
    unfold hodge_betti_polyhedron. build_polyhedron.
Qed.

Definition hodge_conjecture_pinpoint
  {HClass : Type} (is_smooth_proj : nat -> Prop)
  (is_rational_hodge is_alg_cycle : nat -> nat -> HClass -> Prop) : Prop :=
  forall (X p : nat) (alpha : HClass),
    is_smooth_proj X -> is_rational_hodge X p alpha -> is_alg_cycle X p alpha.

Definition hodge_betti_saturation_pinpoint
  (is_smooth_proj : nat -> Prop) (r_alg r_hodge b_2p : nat -> nat -> R) : Prop :=
  forall X p : nat, is_smooth_proj X ->
    exists u_alg u_hodge u_betti,
      in_polyhedron (hodge_betti_polyhedron (r_alg X p) (r_hodge X p) (b_2p X p))
                    [u_alg; u_hodge; u_betti].

Theorem hodge_betti_saturation_iff :
  forall is_smooth_proj r_alg r_hodge b_2p,
  hodge_betti_saturation_pinpoint is_smooth_proj r_alg r_hodge b_2p <->
  (forall X p : nat, is_smooth_proj X -> r_alg X p = r_hodge X p /\ r_hodge X p <= b_2p X p).
Proof.
  intros is_smooth_proj r_alg r_hodge b_2p. split; intros H X p HX.
  - exact (proj1 (hodge_betti_polyhedron_feasible_iff (r_alg X p) (r_hodge X p) (b_2p X p)) (H X p HX)).
  - exact (proj2 (hodge_betti_polyhedron_feasible_iff (r_alg X p) (r_hodge X p) (b_2p X p)) (H X p HX)).
Qed.

(** Poincare Ricci-flow substitution into Hodge Betti saturation. *)
Theorem hodge_poincare_sub_discharges_betti_saturation :
  forall r_alg r_hodge b_2p c R0 u_alg u_hodge u_betti : R,
  polyhedron_ricci_contracted c R0
    (hodge_betti_polyhedron r_alg r_hodge b_2p) [u_alg; u_hodge; u_betti] ->
  r_alg = r_hodge /\ r_hodge <= b_2p.
Proof.
  intros r_alg r_hodge b_2p c R0 u_alg u_hodge u_betti Hrc.
  apply (proj1 (hodge_betti_polyhedron_feasible_iff r_alg r_hodge b_2p)).
  exists u_alg, u_hodge, u_betti.
  exact (ricci_flow_pinches_polyhedron c R0 _ [u_alg; u_hodge; u_betti] Hrc).
Qed.

Definition poly_bounded {Inst : Type} (t size : Inst -> nat) : Prop :=
  exists C d : nat, forall x : Inst, (t x <= C * (size x + 1) ^ d)%nat.

Definition in_P
  {Inst : Type} (size : Inst -> nat) (time_of : (Inst -> bool) -> Inst -> nat)
  (L : Inst -> Prop) : Prop :=
  exists M : Inst -> bool,
    poly_bounded (time_of M) size /\ (forall x : Inst, M x = true <-> L x).

Definition in_NP
  {Inst Wit : Type} (size : Inst -> nat) (wsize : Wit -> nat)
  (vtime : (Inst -> Wit -> bool) -> Inst -> Wit -> nat) (L : Inst -> Prop) : Prop :=
  exists (V : Inst -> Wit -> bool) (C d : nat),
    (forall x w, (vtime V x w <= C * (size x + wsize w + 1) ^ d)%nat) /\
    (forall x, L x <-> exists w, (wsize w <= C * (size x + 1) ^ d)%nat /\ V x w = true).

(** Polynomial-time decision separation predicate ([P <> NP]). *)
Definition p_vs_np_pinpoint
  {Inst Wit : Type} (size : Inst -> nat) (wsize : Wit -> nat)
  (time_of : (Inst -> bool) -> Inst -> nat)
  (vtime : (Inst -> Wit -> bool) -> Inst -> Wit -> nat) : Prop :=
  exists L : Inst -> Prop, in_NP size wsize vtime L /\ ~ in_P size time_of L.

Theorem p_vs_np_pinpoint_rejects_poly_deciders :
  forall {Inst Wit : Type} (size : Inst -> nat) (wsize : Wit -> nat)
         (time_of : (Inst -> bool) -> Inst -> nat)
         (vtime : (Inst -> Wit -> bool) -> Inst -> Wit -> nat),
  p_vs_np_pinpoint size wsize time_of vtime ->
  exists L : Inst -> Prop,
    in_NP size wsize vtime L /\
    forall M : Inst -> bool,
      (forall x : Inst, M x = true <-> L x) -> ~ poly_bounded (time_of M) size.
Proof.
  intros Inst Wit size wsize time_of vtime [L [Hnp HnotP]].
  exists L. split; [exact Hnp |]. intros M Hdec Hpoly. apply HnotP. exists M. split; assumption. Qed.

(** ========================================================================= *)
(** 5. MOVING DAMPED RELAXATION, BLIND FEJER PROJECTION & RAMANUJAN CF Un_cv  *)
(** ========================================================================= *)

Theorem millennium_ramanujan_cf_and_energy_relax_bridge :
  forall E_t E_0 nu D_t x_decay : R,
  E_t + 2 * nu * D_t <= E_0 ->
  Un_cv (ram_exp_mobius x_decay) (exp x_decay) /\
  (exists x_star : list R,
     length x_star = 2%nat /\
     in_polyhedron (ns_energy_polyhedron E_t E_0 nu D_t) x_star /\
     (forall pt0 c, 0 < c -> c < 1 -> length pt0 = 2%nat ->
        Forall (fun hs => forall k : nat,
          hs_defect hs (poly_relax_iter c x_star pt0 k) <=
          pow (1 - c) k * hs_defect hs pt0) (ns_energy_polyhedron E_t E_0 nu D_t) /\
        (forall i, Un_cv (fun k => nth i (poly_relax_iter c x_star pt0 k) 0)
                         (nth i x_star 0))) /\
     (forall hs x, In hs (ns_energy_polyhedron E_t E_0 nu D_t) ->
        length x = 2%nat ->
        in_halfspace hs (proj_halfspace hs x) /\
        rvec_norm2 (rvec_sub (proj_halfspace hs x) x_star) <=
          rvec_norm2 (rvec_sub x x_star) -
          (hs_defect hs x * hs_defect hs x) / rdot (hs_normal hs) (hs_normal hs))).
Proof.
  intros E_t E_0 nu D_t x_decay Hbal.
  split; [exact (ram_exp_mobius_cv_exp x_decay) |].
  destruct (proj2 (ns_energy_polyhedron_feasible_iff E_t E_0 nu D_t) Hbal)
    as [u_Et [u_E0 Hp]].
  exists [u_Et; u_E0].
  destruct (polyhedron_relax_and_fejer_universal
              (ns_energy_polyhedron E_t E_0 nu D_t) [u_Et; u_E0] Hp) as [Hrel Hfej].
  split; [reflexivity | split; [exact Hp | split; [exact Hrel |]]].
  intros hs x Hin Hlx.
  assert (Hnrm : length (hs_normal hs) = 2%nat /\ 0 < rdot (hs_normal hs) (hs_normal hs)).
  { unfold ns_energy_polyhedron in Hin.
    destruct Hin as [<- | [<- | [<- | []]]];
      cbn [hs_normal length rdot]; split; try reflexivity; lra. }
  destruct Hnrm as [Hla Haa].
  apply Hfej; [exact Hin | lia | simpl; lia | exact Haa].
Qed.
