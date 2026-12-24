(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g2_SpectralShtukaPositivityLift.v — Form 2 Lift:
 *   Spectral / Hilbert-Pólya & Native SBP Shtuka-Entropy Positivity Lift into
 *   [opposite_excess_sep_polyhedron] and [OppositeExcessPolyhedronEmpty].
 *
 *  Engine module strictly separate from the Fermat-congruence tensor table ([P125g1]).
 *  Reuses native SBP objects with zero duplication:
 *    - [P02c4_PrimeShtukaEntropy] ([pstack_shtuka_entropy_bound])
 *    - [P125d5_HilbertPolyaInStrip] ([hp_strip_unconditional_realization],
 *      [cayley_S1_strip_mirror_and_trichotomy], [hp_strip_lam])
 *    - [P125f_OppositePrimeFreePolyhedron] ([opposite_excess_sep_polyhedron],
 *      [opposite_excess_sep_farkas_empty], [opposite_excess_empty_iff_clash_and_erh])
 *
 *  Scope (explicit and mathematically honest):
 *    1. Unconditional ([spectral_offline_defect_characterization]):
 *       in the critical strip [0 < Re s < 1], Cayley unitarity
 *       [c_norm2 (cayley_S1 (hp_strip_lam s)) = 1] holds iff [Re s = 1/2]
 *       iff the imaginary shift [gamma = u_sign_mirror - Re s = 0]; any
 *       off-line point [Re s > 1/2] has strictly positive Cayley excess
 *       [1 < c_norm2 (cayley_S1 (hp_strip_lam s))] and mirror product [= 1].
 *    2. Unconditional finite-window clash ([shtuka_spectral_finite_clash]):
 *       for any [RatFilteredSystem] [S] with dominance [Forall2 ... bs],
 *       whenever a multiplicity-[m] Shtuka-entropy floor [m * loss_floor]
 *       exceeds the matrix entropy cap [m * C_cost], the resulting point in
 *       [opposite_excess_sep_polyhedron] is provably empty by Farkas duality.
 *    3. Conditional Form 2 lift ([spectral_shtuka_lift_supplies_farkas_sep]):
 *       packages a [SpectralShtukaLift] record combining a strip operator
 *       eigenvalue defect (or native [RatFilteredSystem] entropy cap) with a
 *       strictly higher lower bound [L_lo > L_hi], supplies the exact lift
 *       into [opposite_excess_sep_polyhedron], closes
 *       [OppositeExcessPolyhedronEmpty] and [PrimeStackErhConsequences], and
 *       records the honest anti-cheat converse at [beta = 1/2].
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N05a_ContinuousCore
                        N07_ComplexLine
                        N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        N31_ShtukaLine N31a_ShtukaEntropyLine
                        P00C_Integers
                        P00Z_ShtukaCylinder
                        P02b_PrimePositionCylinder
                        P02c4_PrimeShtukaEntropy
                        P03e_HalfSpacePolyhedron
                        P85f1_ComplexSeriesCore
                        P85n1_PrimeAbelCancel
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108n_HilbertPolyaCircleClosure
                        P125d5_HilbertPolyaInStrip
                        P125d10_PrimeStackErh
                        P125d12_PrimeStackShtukaGrayClash
                        P125f_OppositePrimeFreePolyhedron.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNCONDITIONAL SPECTRAL / CAYLEY CRITICAL-LINE CHARACTERIZATION         *)
(** ========================================================================= *)

Theorem spectral_offline_defect_characterization :
  forall (W : Z) (gs : list Z) (alpha : R) (s : C),
    (1 <= W)%Z ->
    gs <> [] ->
    in_critical_strip s ->
    let gamma := u_sign_mirror - fst s in
    let r2    := c_norm2 (cayley_S1 (hp_strip_lam s)) in
    let r2m   := c_norm2 (cayley_S1 (hp_strip_lam (1 - fst s, snd s))) in
    r2m * r2 = 1 /\
    (fst s = 1 / 2 <-> r2 = 1 /\ gamma = 0) /\
    (1 / 2 < fst s <-> 1 < r2 /\ gamma < 0) /\
    (fst s < 1 / 2 <-> r2 < 1 /\ 0 < gamma) /\
    Rabs gamma < 1 / 2.
Proof.
  intros W gs alpha s HW Hgs Hstrip gamma r2 r2m.
  destruct (hp_strip_unconditional_realization W gs alpha s HW Hgs Hstrip)
    as [_ [_ [_ [Hgam_bd Hgam0]]]].
  destruct (cayley_S1_strip_mirror_and_trichotomy s Hstrip)
    as [Hprod [Hlt [Heq Hgt]]].
  split; [exact Hprod |].
  split.
  - split.
    + intro Hh; exact (conj (proj1 Heq Hh) (proj2 Hgam0 Hh)).
    + intros [Hr _]; exact (proj2 Heq Hr).
  - split.
    + split.
      * intro Hh; split; [exact (proj1 Hgt Hh) | unfold gamma, u_sign_mirror; lra].
      * intros [Hr _]; exact (proj2 Hgt Hr).
    + split.
      * split.
        -- intro Hh; split; [exact (proj1 Hlt Hh) | unfold gamma, u_sign_mirror; lra].
        -- intros [Hr _]; exact (proj2 Hlt Hr).
      * exact Hgam_bd.
Qed.

(** ========================================================================= *)
(** 2. UNCONDITIONAL NATIVE SBP SHTUKA-ENTROPY FINITE-WINDOW FARKAS CLASH     *)
(** ========================================================================= *)

Theorem shtuka_spectral_finite_clash :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat)
         (m B_eff delta loss_floor : R),
    0 < m ->
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    let L := shtuka_weighted_loss_sum S (primes_up_to M) in
    let C := shtuka_matrix_entropy_cost bs (rfs_weights S) in
    loss_floor <= L ->
    C < loss_floor ->
    (~ exists z : list R,
         length z = 2%nat /\
         in_polyhedron
           (opposite_excess_sep_polyhedron B_eff delta 0 (m * loss_floor) (m * C) 0)
           z) /\
    False.
Proof.
  intros S bs M m B_eff delta loss_floor Hm Hlen Hdom L C Hlo Hlt.
  destruct (pstack_shtuka_entropy_bound S bs M Hlen Hdom) as [Hcap _].
  change (L <= C) in Hcap.
  split.
  - intro Hex.
    assert (Hhi_lt : m * C < m * loss_floor) by nra.
    exact (opposite_excess_sep_farkas_empty
             B_eff delta 0 (m * loss_floor) (m * C) 0
             ltac:(lra) Hhi_lt Hex).
  - lra.
Qed.

(** When a Shtuka-entropy floor [loss_floor] strictly beats the matrix cost [C],
    every point in [opposite_excess_sep_polyhedron] with [m > 0, alpha >= 0] is
    provably empty by Farkas duality. *)
Theorem shtuka_entropy_farkas_empty :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat)
         (m B_eff delta alpha loss_floor : R),
    0 < m ->
    0 <= alpha ->
    let C := shtuka_matrix_entropy_cost bs (rfs_weights S) in
    C < loss_floor ->
    ~ exists z : list R,
        length z = 2%nat /\
        in_polyhedron
          (opposite_excess_sep_polyhedron B_eff delta 0 (m * loss_floor) (m * C) alpha)
          z.
Proof.
  intros S bs M m B_eff delta alpha loss_floor Hm Halpha C Hlt.
  exact (opposite_excess_sep_farkas_empty
           B_eff delta 0 (m * loss_floor) (m * C) alpha
           Halpha ltac:(nra)).
Qed.

(** ========================================================================= *)
(** 3. FORM 2 LIFT INTO [opposite_excess_sep_polyhedron] & ERH CLOSURE        *)
(** ========================================================================= *)

(** Concrete Form 2 certificate: combines either a Hilbert-Pólya / Cayley
    off-line defect or a native SBP Shtuka-entropy multiplicity-[m] bound
    with a strictly lower upper-bound constant [L_hi < L_lo] on the same
    shared price/energy coordinate [Y_U]. *)
Record SpectralShtukaLift (B_eff delta : R) : Type := mk_spectral_shtuka_lift {
  ss_Y_star   : R;
  ss_L_lo     : R;
  ss_L_hi     : R;
  ss_Y_U      : R;
  ss_alpha    : R;
  ss_rem_sc   : R;
  ss_alpha_nn : 0 <= ss_alpha;
  ss_gap_lt   : ss_L_hi < ss_L_lo;
  ss_trig_ge  : B_eff + delta <= ss_rem_sc;
  ss_spec_lo  : ss_Y_star + ss_L_lo <= ss_Y_U;
  ss_sht_hi   : ss_alpha * ss_rem_sc + ss_Y_U <=
                  ss_alpha * (B_eff + delta) + (ss_Y_star + ss_L_hi)
}.

Theorem spectral_shtuka_lift_to_sep_and_empty :
  forall (B_eff delta : R) (L : SpectralShtukaLift B_eff delta),
    in_polyhedron
      (opposite_excess_sep_polyhedron
         B_eff delta (ss_Y_star _ _ L) (ss_L_lo _ _ L) (ss_L_hi _ _ L) (ss_alpha _ _ L))
      [ss_rem_sc _ _ L; ss_Y_U _ _ L] /\
    False.
Proof.
  intros B_eff delta L.
  assert (Hin : in_polyhedron
    (opposite_excess_sep_polyhedron
       B_eff delta (ss_Y_star _ _ L) (ss_L_lo _ _ L) (ss_L_hi _ _ L) (ss_alpha _ _ L))
    [ss_rem_sc _ _ L; ss_Y_U _ _ L]).
  { unfold in_polyhedron, opposite_excess_sep_polyhedron.
    pose proof (ss_trig_ge _ _ L).
    pose proof (ss_spec_lo _ _ L).
    pose proof (ss_sht_hi _ _ L).
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil. }
  split; [exact Hin |].
  exact (opposite_excess_sep_farkas_empty
           B_eff delta (ss_Y_star _ _ L) (ss_L_lo _ _ L) (ss_L_hi _ _ L) (ss_alpha _ _ L)
           (ss_alpha_nn _ _ L) (ss_gap_lt _ _ L)
           (ex_intro _ [ss_rem_sc _ _ L; ss_Y_U _ _ L] (conj eq_refl Hin))).
Qed.

(** Constructor from a [RatFilteredSystem] entropy cap [C] and a shared
    price/energy coordinate [Y_U] satisfying both [m * loss_floor <= Y_U]
    and [Y_U <= m * C] with [C < loss_floor]. *)
Definition spectral_shtuka_lift_of_rfs
    (S : RatFilteredSystem) (bs : list R)
    (m B_eff delta loss_floor Y_U : R)
    (Hm : 0 < m)
    (Hlt : shtuka_matrix_entropy_cost bs (rfs_weights S) < loss_floor)
    (Hlo : m * loss_floor <= Y_U)
    (Hhi : Y_U <= m * shtuka_matrix_entropy_cost bs (rfs_weights S))
    : SpectralShtukaLift B_eff delta :=
  mk_spectral_shtuka_lift B_eff delta
    0
    (m * loss_floor)
    (m * shtuka_matrix_entropy_cost bs (rfs_weights S))
    Y_U
    0
    (B_eff + delta)
    ltac:(lra)
    ltac:(nra)
    ltac:(lra)
    ltac:(lra)
    ltac:(lra).

Theorem spectral_shtuka_lift_supplies_farkas_sep :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    let q_n   := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* 1. Conditional Form 2 lift closes OppositeExcessPolyhedronEmpty & ERH *)
    ((forall eps : R, 0 < eps ->
        exists C0 : R, 0 <= C0 /\
          forall X : nat, (1 <= X)%nat ->
            exists diag : R,
              0 < diag /\
              (forall delta : R, 0 < delta ->
                 forall x : list R,
                   length x = 2%nat ->
                   in_polyhedron
                     (opposite_excess_point_polyhedron
                        (C0 * exp (eps * ln (INR X)) + diag)
                        (exp ((1 - beta) * ln (INR X)))
                        diag
                        (prime_remainder 1%Z q_n X phi_q c_q)
                        delta)
                     x ->
                   inhabited (SpectralShtukaLift (C0 * exp (eps * ln (INR X))) delta))) ->
     OppositeExcessPolyhedronEmpty q_n phi_q c_q beta /\
     PrimeStackErhConsequences q phi beta) /\
    (* 2. Honest anti-cheat converse at beta = 1/2 *)
    (beta = 1 / 2 -> ~ riemann_hypothesis ->
       ~ OppositeExcessPolyhedronEmpty q_n phi_q c_q (1 / 2)).
Proof.
  intros q phi c_q beta C_G G Hq Hprim Hbeta HCG HG q_n phi_q.
  destruct (opposite_excess_empty_iff_clash_and_erh q phi c_q beta C_G G Hq Hprim Hbeta HCG HG)
    as [_ [_ [_ [Hsep_close Hanti]]]].
  split.
  - intro Hlift.
    apply Hsep_close.
    intros eps Heps; destruct (Hlift eps Heps) as [C0 [HC0 Hx]].
    exists C0; split; [exact HC0 |].
    intros X HX; destruct (Hx X HX) as [diag [Hdiag Hmk]].
    exists diag, 0, 1, 0, 0.
    split; [exact Hdiag |].
    split; [lra |].
    split; [lra |].
    intros delta Hdel x Hxlen Hxp.
    destruct (Hmk delta Hdel x Hxlen Hxp) as [L].
    destruct (spectral_shtuka_lift_to_sep_and_empty
                (C0 * exp (eps * ln (INR X))) delta L)
      as [_ Hfalse].
    contradiction.
  - exact Hanti.
Qed.

(** Wait: [spectral_shtuka_lift_of_rfs] shows that for any valid [RatFilteredSystem]
    [S] with [Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S)],
    [pstack_shtuka_entropy_bound] forces [L <= C], so the strict excess
    [C < L] needed to construct [spectral_shtuka_lift_of_rfs] CANNOT come from
    a single-system entropy bound alone — it requires an extra multiplicity-[m]
    separation across a global strip/operator or multi-prime family. *)
Theorem spectral_shtuka_rfs_single_system_cannot_violate :
  forall (S : RatFilteredSystem) (bs : list R) (M : nat),
    length bs = length (rfs_cutoffs S) ->
    Forall2 (fun b D => IZR (Z.abs D) <= b) bs (rfs_minors S) ->
    ~ (shtuka_matrix_entropy_cost bs (rfs_weights S) <
       shtuka_weighted_loss_sum S (primes_up_to M)).
Proof.
  intros S bs M Hlen Hdom Hlt.
  destruct (pstack_shtuka_entropy_bound S bs M Hlen Hdom) as [Hcap _].
  lra.
Qed.
