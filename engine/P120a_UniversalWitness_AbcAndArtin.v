(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P120a_UniversalWitness_AbcAndArtin.v — Universal 4-Piece SBP Solver
 *   Instantiations for Alpoge #1-#5 (+ #10 Dedekind) and OpenAI ABC / HeckeArtin:
 *     1. AbcInequalityFields          (#1)
 *     2. AbcInequalityRationals       (#2 / OpenAI ClassicalABC, EffectiveABC)
 *     3. AbcInequalityRelative        (#3 / OpenAI SharpHigherABC)
 *     4. ArtinHolomorphy & Dedekind   (#4, #10 / OpenAI HeckeArtin)
 *     5. BogomolovMiyaokaYau          (#5, + unconditional d >= 5 surface witness)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Rpower Lra Lia.
Import ListNotations.
From SBP Require Import N16_RadicalLine P00R_CylinderEquivalence P03e_HalfSpacePolyhedron
                        P109_ABC P109a_EffectiveABCCutoff P111_MordellShafarevich
                        P113_DiophantineCorollaries
                        P115_ConjecturePinpoints P115a_ArithmeticPinpoints
                        P115b_HigherAGPinpoints P115c_VariantPinpoints
                        P202j_Alpoge41StructuralCollapse P202n_FrontierCrossClosures
                        P120_UniversalSolverWitness.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. ALPOGE #1: AbcInequalityFields                                         *)
(** ========================================================================= *)

Definition abc_fields_usb
  (K : nat) (H_K R_K : nat -> nat -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun t => cyl_finite (ln (Rmax 1 (H_K K t))) 0)
    (fun t => H_K K t)
    (fun t => pos_guard (C0 * Rpower (R_K K t) (1 + eps)))
    (pos_guard_nondeg nat (fun t => H_K K t) (fun t => C0 * Rpower (R_K K t) (1 + eps))).

Theorem usb_witness_closes_abc_fields :
  forall (is_triple : nat -> nat -> Prop) (H_K R_K : nat -> nat -> R),
  (forall (K : nat) (eps : R), 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (abc_fields_usb K H_K R_K C0 eps)
         (fun t => is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t)) ->
  abc_fields_pinpoint is_triple H_K R_K /\
  (forall (K : nat) (eps : R), 0 < eps ->
     exists C0 : R, 0 < C0 /\
       forall t : nat, is_triple K t -> 0 < H_K K t -> 1 <= R_K K t ->
         H_K K t <= C0 * Rpower (R_K K t) (1 + eps)).
Proof.
  intros is_triple H_K R_K Hwit.
  assert (Hpin : abc_fields_pinpoint is_triple H_K R_K).
  { intros K eps Heps.
    destruct (Hwit K eps Heps) as [C0 [HC0 W]].
    exists C0; split; [exact HC0 |].
    intros t Ht HH HR.
    assert (Hadm : is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t) by (repeat split; assumption).
    destruct (usb_affine_witness_log_slope
                (abc_fields_usb K H_K R_K C0 eps)
                (fun u => is_triple K u /\ 0 < H_K K u /\ 1 <= R_K K u)
                (fun u => H_K K u) (fun u => R_K K u) (1 + eps) C0
                ltac:(lra) HC0
                ltac:(intros u [_ [HuH HuR]]; split; [| split; [| split]];
                      [exact eq_refl | cbn [usb_Q_den abc_fields_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos] | exact HuH | lra])
                W t Hadm) as [_ Hpoly].
    exact Hpoly. }
  split; [exact Hpin | exact (proj1 (abc_fields_pinpoint_iff is_triple H_K R_K) Hpin)].
Qed.

(** ========================================================================= *)
(** 2. ALPOGE #2 & OPENAI ABC: AbcInequalityRationals, EffectiveABC & Hits    *)
(** ========================================================================= *)

Definition abc_rationals_usb (K eps : R) : UniversalSolverBase :=
  mk_std_usb
    (nat * nat * nat)
    (fun '(_, _, c) => cyl_finite (ln (Rmax 1 (INR c))) 0)
    (fun '(_, _, c) => INR c)
    (fun t => pos_guard (let '(a, b, c) := t in K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps)))
    (pos_guard_nondeg (nat * nat * nat)
       (fun '(_, _, c) => INR c)
       (fun '(a, b, c) => K * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))).

Theorem usb_witness_closes_abc_rationals_and_cascades :
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       DomainAffineWitness (abc_rationals_usb K eps) (fun '(a, b, c) => abc_triple a b c)) ->
  abc_polyhedron_pinpoint /\
  abc_conjecture /\
  (forall eps : R, 0 < eps ->
     exists K : R, 0 < K /\
       forall n : nat, (1 <= n)%nat ->
         INR (n + 1) <= K * Rpower (INR (rad (n * (n + 1))%nat)) (1 + eps)) /\
  (forall (is_ec : nat -> Prop) (A B : nat -> nat),
     (forall E, is_ec E ->
        (1 <= A E)%nat /\ (1 <= B E)%nat /\ Nat.gcd (4 * (A E) ^ 3) (27 * (B E) ^ 2) = 1%nat) ->
     szpiro_sharp_pinpoint is_ec
       (fun E => INR (weierstrass_disc_core (A E) (B E)))
       (fun E => INR (6 * rad (A E) * rad (B E) * rad (weierstrass_disc_core (A E) (B E))))).
Proof.
  intro Hwit.
  assert (Habc : abc_conjecture).
  { intros eps Heps.
    destruct (Hwit eps Heps) as [K [HK W]].
    exists K; split; [exact HK |].
    intros a b c Htr.
    destruct Htr as [Ha [Hb [Hsum Hcop]]].
    assert (Hc_pos : 0 < INR c) by (apply lt_0_INR; lia).
    assert (Hrad_pos : 0 < INR (rad (a * b * c)%nat)) by (apply lt_0_INR, rad_pos).
    destruct (usb_affine_witness_log_slope
                (abc_rationals_usb K eps)
                (fun '(u1, u2, u3) => abc_triple u1 u2 u3)
                (fun '(_, _, u3) => INR u3)
                (fun '(u1, u2, u3) => INR (rad (u1 * u2 * u3)%nat))
                (1 + eps) K ltac:(lra) HK
                ltac:(intros [[u1 u2] u3] [Hu1 [Hu2 [Hus _]]]; split; [| split; [| split]];
                      [exact eq_refl | cbn [usb_Q_den abc_rationals_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HK | unfold Rpower; apply exp_pos] | apply lt_0_INR; lia | apply lt_0_INR, rad_pos])
                W (a, b, c) (conj Ha (conj Hb (conj Hsum Hcop)))) as [Hbd _].
    exact Hbd. }
  split; [exact (proj2 abc_pinpoint_iff_abc_conjecture Habc) |].
  split; [exact Habc |].
  split; [exact (abc_implies_poly_values_n_Sn Habc) |].
  intros is_ec A B Hec.
  exact (abc_implies_weierstrass_szpiro_sharp is_ec A B Hec Habc).
Qed.

(** OpenAI [EffectiveABC] symbolic threshold [abc_log_radical_bound] builds an
    explicit [DomainAffineWitness] on [abc_rationals_usb]. *)
Theorem usb_effective_abc_cutoff_builds_affine_witness :
  forall (H_thresh : R -> R),
  (forall eta : R, 0 < eta < 1 / 2 -> 0 <= H_thresh eta) ->
  abc_log_radical_bound H_thresh ->
  (forall eps : R, 0 < eps ->
     DomainAffineWitness
       (abc_rationals_usb (exp (H_thresh (abc_eta eps))) eps)
       (fun '(a, b, c) => abc_triple a b c)) /\
  abc_polyhedron_pinpoint /\
  abc_conjecture.
Proof.
  intros H_thresh Hnn Hlog.
  assert (Hwit : forall eps : R, 0 < eps ->
    DomainAffineWitness
      (abc_rationals_usb (exp (H_thresh (abc_eta eps))) eps)
      (fun '(a, b, c) => abc_triple a b c)).
  { intros eps Heps.
    apply daw_of_le.
    intros [[a b] c] Htr.
    pose proof (abc_log_rad_implies_explicit_bound H_thresh Hnn Hlog eps Heps a b c Htr) as Hbd.
    assert (HK : 0 < exp (H_thresh (abc_eta eps))) by apply exp_pos.
    assert (Hden_pos : 0 < exp (H_thresh (abc_eta eps)) * Rpower (INR (rad (a * b * c)%nat)) (1 + eps))
      by (apply Rmult_lt_0_compat; [exact HK | unfold Rpower; apply exp_pos]).
    cbn [usb_P usb_Q_den abc_rationals_usb mk_std_usb].
    rewrite (pos_guard_eq _ Hden_pos).
    repeat split; [apply pos_INR | exact Hden_pos | exact Hbd]. }
  split; [exact Hwit |].
  destruct (usb_witness_closes_abc_rationals_and_cascades
              (fun eps Heps => ex_intro _ (exp (H_thresh (abc_eta eps))) (conj (exp_pos _) (Hwit eps Heps))))
    as [Hpin [Habc _]].
  exact (conj Hpin Habc).
Qed.

Lemma Rpower_two_sq : forall x : R,
  0 < x -> Rpower x (1 + 1) = x * x.
Proof.
  intros x Hx; unfold Rpower.
  replace ((1 + 1) * ln x) with (ln x + ln x) by ring.
  rewrite exp_plus, exp_ln by exact Hx.
  reflexivity.
Qed.

(** Unconditional concrete [DomainAffineWitness] instances for [(2,3,5)] and
    Weierstrass [(4,27,31)] at [(K = 1, eps = 1)] vs classic ABC hit [(1,8,9)]. *)
Theorem usb_abc_concrete_affine_witnesses :
  DomainAffineWitness (abc_rationals_usb 1 1) (fun t => t = (2%nat, 3%nat, 5%nat)) /\
  DomainAffineWitness (abc_rationals_usb 1 1) (fun t => t = (4%nat, 27%nat, 31%nat)) /\
  (forall lnB : R, 0 < lnB -> 1 < abc_quality lnB 1 8 9).
Proof.
  destruct weierstrass_A1_B1_and_1_8_9_concrete_bundle as [_ [_ [Htr31 [Hrad31 Hq]]]].
  assert (Hp2 : Z.prime (Z.of_nat 2%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hp3 : Z.prime (Z.of_nat 3%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hp5 : Z.prime (Z.of_nat 5%nat)) by (apply is_prime_spf_iff_Zprime; reflexivity).
  assert (Hrad30 : rad (2 * 3 * 5)%nat = 30%nat).
  { replace (2 * 3 * 5)%nat with ((2 ^ 1 * 3 ^ 1) * 5 ^ 1)%nat by reflexivity.
    rewrite rad_coprime_mul; [| cbn; lia | cbn; lia | reflexivity].
    rewrite rad_coprime_mul; [| cbn; lia | cbn; lia | reflexivity].
    rewrite (rad_prime_pow 2 1 Hp2 ltac:(lia)), (rad_prime_pow 3 1 Hp3 ltac:(lia)),
            (rad_prime_pow 5 1 Hp5 ltac:(lia)); reflexivity. }
  split; [| split].
  - apply daw_of_le; intros [[a b] c] Heq; inversion Heq; subst.
    cbn [usb_P usb_Q_den abc_rationals_usb mk_std_usb].
    rewrite Hrad30, Rpower_two_sq by (apply lt_0_INR; lia).
    assert (H30 : 0 < INR 30) by (apply lt_0_INR; lia).
    rewrite pos_guard_eq by nra.
    repeat split; [apply pos_INR | nra | rewrite Rmult_1_l, <- mult_INR; apply le_INR; lia].
  - apply daw_of_le; intros [[a b] c] Heq; inversion Heq; subst.
    cbn [usb_P usb_Q_den abc_rationals_usb mk_std_usb].
    rewrite Hrad31, Rpower_two_sq by (apply lt_0_INR; lia).
    assert (H186 : 0 < INR 186) by (apply lt_0_INR; lia).
    rewrite pos_guard_eq by nra.
    repeat split; [apply pos_INR | nra | rewrite Rmult_1_l, <- mult_INR; apply le_INR; lia].
  - intro lnB; intro HlnB; exact (proj1 (Hq lnB HlnB)).
Qed.

(** ========================================================================= *)
(** 3. ALPOGE #3 & OPENAI SharpHigherABC: AbcInequalityRelative               *)
(** ========================================================================= *)

Definition abc_relative_usb
  (H_K R_K : nat -> nat -> R) (D_K : nat -> R) (C0 eps : R) : UniversalSolverBase :=
  mk_std_usb
    (nat * nat)
    (fun '(K, t) => cyl_finite (ln (Rmax 1 (H_K K t))) 0)
    (fun '(K, t) => H_K K t)
    (fun t => pos_guard (let '(K, t0) := t in C0 * Rpower (R_K K t0 * D_K K) (1 + eps)))
    (pos_guard_nondeg (nat * nat)
       (fun '(K, t) => H_K K t)
       (fun '(K, t) => C0 * Rpower (R_K K t * D_K K) (1 + eps))).

Theorem usb_witness_closes_abc_relative_and_fields :
  forall (deg : nat -> nat) (is_triple : nat -> nat -> Prop)
         (H_K R_K : nat -> nat -> R) (D_K : nat -> R),
  (forall (d : nat), (1 <= d)%nat -> forall eps : R, 0 < eps ->
     exists C0 : R, 0 < C0 /\
       DomainAffineWitness (abc_relative_usb H_K R_K D_K C0 eps)
         (fun '(K, t) => deg K = d /\ is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)) ->
  abc_relative_pinpoint deg is_triple H_K R_K D_K /\
  (forall K : nat, (1 <= deg K)%nat -> 1 <= D_K K ->
     forall eps : R, 0 < eps ->
       exists C0 : R, 0 < C0 /\
         forall t : nat, is_triple K t -> 0 < H_K K t -> 1 <= R_K K t ->
           exists u_h u_r, in_polyhedron (abc_fields_polyhedron (H_K K t) (R_K K t) C0 eps) [u_h; u_r]).
Proof.
  intros deg is_triple H_K R_K D_K Hwit.
  assert (Hrel : abc_relative_pinpoint deg is_triple H_K R_K D_K).
  { apply (proj2 (abc_relative_pinpoint_iff deg is_triple H_K R_K D_K)).
    intros d Hd eps Heps.
    destruct (Hwit d Hd eps Heps) as [C0 [HC0 W]].
    exists C0; split; [exact HC0 |].
    intros K t HK Ht HH HR HD.
    assert (Hadm : deg K = d /\ is_triple K t /\ 0 < H_K K t /\ 1 <= R_K K t /\ 1 <= D_K K)
      by (repeat split; assumption).
    destruct (usb_affine_witness_log_slope
                (abc_relative_usb H_K R_K D_K C0 eps)
                (fun '(uK, ut) => deg uK = d /\ is_triple uK ut /\ 0 < H_K uK ut /\ 1 <= R_K uK ut /\ 1 <= D_K uK)
                (fun '(uK, ut) => H_K uK ut)
                (fun '(uK, ut) => R_K uK ut * D_K uK)
                (1 + eps) C0 ltac:(lra) HC0
                ltac:(intros [uK ut] [_ [_ [HuH [HuR HuD]]]]; split; [| split; [| split]];
                      [exact eq_refl | cbn [usb_Q_den abc_relative_usb mk_std_usb]; apply pos_guard_eq; apply Rmult_lt_0_compat; [exact HC0 | unfold Rpower; apply exp_pos] | exact HuH | nra])
                W (K, t) Hadm) as [Hbd _].
    exact Hbd. }
  split; [exact Hrel |].
  intros K Hdeg HD eps Heps.
  exact (abc_relative_implies_abc_fields_at_field deg is_triple H_K R_K D_K K Hrel Hdeg HD eps Heps).
Qed.

(** ========================================================================= *)
(** 4. ALPOGE #4 & #10 / OPENAI HeckeArtin: ArtinHolomorphy & Dedekind        *)
(** ========================================================================= *)

Definition artin_usb (pole_ord : (R * R) -> nat) : UniversalSolverBase :=
  mk_std_usb
    (R * R)
    (fun s => cyl_finite (fst s) (snd s))
    (fun s => INR (pole_ord s))
    (fun _ => 1 / 2)
    (fun _ H => ltac:(destruct H; lra)).

Theorem usb_witness_closes_artin_and_dedekind :
  (forall pole_ord : (R * R) -> nat,
     DomainAffineWitness (artin_usb pole_ord) (fun s => s <> (1, 0)) ->
     artin_holomorphy_pinpoint pole_ord) /\
  (forall factors : list ((R * R) -> nat),
     Forall (fun f => DomainAffineWitness (artin_usb f) (fun s => s <> (1, 0))) factors ->
     dedekind_conjecture_pinpoint factors).
Proof.
  assert (Hart : forall pole_ord : (R * R) -> nat,
    DomainAffineWitness (artin_usb pole_ord) (fun s => s <> (1, 0)) ->
    artin_holomorphy_pinpoint pole_ord).
  { intros pole_ord W s Hs.
    exact (usb_affine_witness_nat_zero (artin_usb pole_ord) (fun u => u <> (1, 0)) pole_ord
             (fun _ _ => conj eq_refl eq_refl) W s Hs). }
  split; [exact Hart |].
  intros factors Hfa.
  apply artin_holomorphy_implies_dedekind.
  induction Hfa as [| f rest Hf Hrest IH]; constructor; [exact (Hart f Hf) | exact IH].
Qed.

(** ========================================================================= *)
(** 5. ALPOGE #5: BogomolovMiyaokaYau (+ Unconditional d >= 5 Surface Witness) *)
(** ========================================================================= *)

Definition bmy_usb (c1_sq c2 : nat -> R) : UniversalSolverBase :=
  mk_std_usb
    nat
    (fun S => cyl_finite (Rmax 1 (c2 S)) 0)
    c1_sq
    (fun S => pos_guard (3 * c2 S))
    (pos_guard_nondeg nat c1_sq (fun S => 3 * c2 S)).

Theorem usb_witness_closes_bmy :
  forall (is_gt : nat -> Prop) (c1_sq c2 : nat -> R),
  (forall S : nat, is_gt S -> 0 < c2 S) ->
  DomainAffineWitness (bmy_usb c1_sq c2) is_gt ->
  bmy_pinpoint is_gt c1_sq c2 /\
  (forall S : nat, is_gt S -> c1_sq S <= 3 * c2 S).
Proof.
  intros is_gt c1_sq c2 Hc2 W.
  assert (Hle : forall S : nat, is_gt S -> c1_sq S <= 3 * c2 S).
  { intros S HS.
    destruct (usb_affine_witness_le (bmy_usb c1_sq c2) is_gt W S HS) as [_ [Hbd _]].
    cbn [usb_P usb_Q_den bmy_usb mk_std_usb] in Hbd.
    rewrite pos_guard_eq in Hbd by (pose proof (Hc2 S HS); lra).
    exact Hbd. }
  split; [exact (proj2 (bmy_pinpoint_iff_inequality is_gt c1_sq c2) Hle) | exact Hle].
Qed.

(** Unconditional concrete [DomainAffineWitness] for smooth hypersurfaces of
    degree [d >= 5] in [P^3] ([c1^2 = d*(d-4)^2], [c2 = d*(d^2 - 4*d + 6)]). *)
Theorem usb_bmy_smooth_hypersurface_d_ge_5 :
  let c1_sq := fun d : nat => INR d * INR (d - 4) * INR (d - 4) in
  let c2 := fun d : nat => INR d * (INR d * INR d - 4 * INR d + 6) in
  DomainAffineWitness (bmy_usb c1_sq c2) (fun d : nat => (5 <= d)%nat) /\
  bmy_pinpoint (fun d : nat => (5 <= d)%nat) c1_sq c2.
Proof.
  intros c1_sq c2.
  destruct smooth_surface_d_ge_5_bmy_unconditional as [_ Hbmy].
  assert (Hle : forall d : nat, (5 <= d)%nat -> c1_sq d <= 3 * c2 d)
    by exact (proj1 (bmy_pinpoint_iff_inequality _ _ _) Hbmy).
  assert (W : DomainAffineWitness (bmy_usb c1_sq c2) (fun d : nat => (5 <= d)%nat)).
  { apply daw_of_le; intros d Hd.
    assert (Hd5 : 5 <= INR d) by (replace 5 with (INR 5%nat) by (cbn [INR]; ring); apply le_INR; exact Hd).
    assert (Hc1_nn : 0 <= c1_sq d) by (unfold c1_sq; pose proof (pos_INR (d - 4)); nra).
    assert (Hc2_pos : 0 < c2 d) by (unfold c2; nra).
    cbn [usb_P usb_Q_den bmy_usb mk_std_usb].
    rewrite pos_guard_eq by lra.
    repeat split; [exact Hc1_nn | lra | exact (Hle d Hd)]. }
  exact (conj W Hbmy).
Qed.
