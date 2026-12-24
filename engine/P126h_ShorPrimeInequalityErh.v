(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P126h_ShorPrimeInequalityErh.v — Shor Prime Rigidity, Lift-Defect Prime
 *   Inequality, Mod-4 GLV Character Bridge, and ERH / [P120] USB Closure.
 *
 *  Scope (explicit and mathematically honest):
 *    1. Unconditional ([shor_prime_no_nontrivial_split],
 *       [shor_prime_lift_defect_ineq], [shor_2d_kernel_lift_defect_ineq]):
 *       primes admit no nontrivial Shor order-splitting square roots of [1];
 *       every nontrivial lift defect [a <> b] with [res_eq p a b] obeys
 *       [|a - b| >= p = exp (ln (IZR p))] and supplies a concrete
 *       [SiegelLowerCyl] + [PeterssonUpperCyl] witness at lever [p] and
 *       budget [1].
 *    2. Unconditional ([shor_prime_lift_sum_mertens_and_cyl],
 *       [shor_glv_j1728_eq_pgray_chi4], [e53_shor_petersson_prime_ineq]):
 *       summing [ln p / |d p|] over [primes_up_to X] is base-free (with
 *       arbitrary-base cylinder realization), bounded above by
 *       [pp_mertens_cyl X <= ln X + 2 * ln 2], and supplies concrete
 *       [SiegelLowerCyl] + [PeterssonUpperCyl] witnesses; the prime-Gray
 *       character [pgray_chi4] selects [j = 1728] GLV order-4 splitting;
 *       [E53] ([p = 53, n = 17, t = -14]) satisfies the strict
 *       Hasse-Petersson margin and exact lift-defect equalities.
 *    3. Conditional closure & honest boundary ([shor_lift_defect_model_decay],
 *       [shor_prime_ineq_erh_closure]):
 *       models the lift-defect tail [d X -> 1 / |d X|] with unconditional
 *       [O(X^(beta - 1))] decay, proves the unconditional [beta = 1] boundary
 *       and [P120] USB witness, proves [shor_prime_ineq_erh_hyp] is strictly
 *       [<->] equivalent to [pp_wedge_hyp] / [ForcedBetaBoundary] / ERH,
 *       discharges the full ERH/RH stack and [forced_boundary_usb] witness
 *       under it, and proves the [~ riemann_hypothesis] anti-cheat converse
 *       at [beta = 1/2]. Crossing from [beta = 1] to [beta < 1] remains open.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine N07_ComplexLine N12_QuadraticLine
                        N15_VonMangoldtLine
                        N19_ResidueModLine N23_IdeleNormLine N26_ComplexPrimitiveLine
                        P00J_PolarMirrorCylinder P00R_CylinderEquivalence
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder P02c_PrimeStack
                        P03a_SiegelBoundCylinder P03b_PeterssonBoundCylinder
                        P85f1_ComplexSeriesCore P87k_DirichletCylinderL
                        P87an1_ComplexPrimitiveCylCore
                        P87ap4c_BetaAbelCont P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P108n_HilbertPolyaCircleClosure
                        P120_UniversalSolverWitness
                        P125d5_HilbertPolyaInStrip
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply
                        P125d9_GraySpiralPrimeCF
                        P125d10_PrimeStackErh
                        P125d11_DualBoundaryUsbSolver
                        P126_GlvEllipticCurve
                        P126f_PrimeStackGlvIntercept
                        P126g_ShorPeriodCorollary.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. UNCONDITIONAL SHOR PRIME RIGIDITY & LIFT-DEFECT PRIME INEQUALITY       *)
(** ========================================================================= *)

Theorem shor_prime_no_nontrivial_split :
  forall (p a m : Z),
    Z.prime p ->
    (0 < m)%Z ->
    res_eq p (a ^ (2 * m)) 1%Z ->
    res_eq p (a ^ m) 1%Z \/ res_eq p (a ^ m) (- 1)%Z.
Proof.
  intros p a m Hp Hm Hpow.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  destruct (Z.eq_dec ((a ^ m) mod p) (1 mod p)) as [H1 | Hn1].
  - left; exact H1.
  - destruct (Z.eq_dec ((a ^ m) mod p) ((- 1) mod p)) as [Hm1 | Hnm1].
    + right; exact Hm1.
    + exfalso.
      destruct (shor_order_splits_N p a m ltac:(lia) Hm Hpow Hn1 Hnm1)
        as [Hg1N [Hg1B _]].
      destruct Hp as [_ Hndiv].
      exact (Hndiv (Z.gcd (a ^ m - 1)%Z p) Hg1B Hg1N).
Qed.

Theorem shor_prime_lift_defect_ineq :
  forall (p a b : Z),
    Z.prime p ->
    res_eq p a b ->
    a <> b ->
    let L := ln (IZR p) in
    (p <= Z.abs (a - b))%Z /\
    exp L <= Rabs (IZR a - IZR b) /\
    / Rabs (IZR a - IZR b) <= exp (- L) /\
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 (exp L) (/ Rabs (IZR a - IZR b)) 1 diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros p a b Hp Hres Hne L.
  pose proof (Z.prime_ge_2 p Hp) as Hp2.
  assert (Hdiv : (p | a - b)%Z) by exact (proj1 (res_eq_iff_divide p a b ltac:(lia)) Hres).
  destruct Hdiv as [q Hq].
  assert (Hq_nz : q <> 0%Z) by (intro H0; subst q; lia).
  assert (HabsZ : (p <= Z.abs (a - b))%Z).
  { rewrite Hq, Z.abs_mul, (Z.abs_eq p ltac:(lia)). nia. }
  assert (HexpL : exp L = IZR p)
    by (unfold L; apply exp_ln, IZR_lt; lia).
  assert (HabsR : Rabs (IZR a - IZR b) = IZR (Z.abs (a - b)))
    by (rewrite <- minus_IZR, <- abs_IZR; reflexivity).
  assert (Hlow : exp L <= Rabs (IZR a - IZR b))
    by (rewrite HexpL, HabsR; exact (IZR_le _ _ HabsZ)).
  assert (HposL : 0 < exp L) by apply exp_pos.
  assert (Hinv : / Rabs (IZR a - IZR b) <= exp (- L))
    by (rewrite exp_Ropp; exact (Rinv_le_contravar (exp L) (Rabs (IZR a - IZR b)) HposL Hlow)).
  assert (Hmul : exp L * / Rabs (IZR a - IZR b) <= 1).
  { apply Rmult_le_compat_l with (r := exp L) in Hinv; [| left; exact HposL].
    rewrite exp_Ropp, Rinv_r in Hinv by lra; exact Hinv. }
  split; [exact HabsZ | split; [exact Hlow | split; [exact Hinv |]]].
  exact (petersson_siegel_supply_from_bound (exp L) (/ Rabs (IZR a - IZR b)) 1 HposL Hmul).
Qed.

Theorem shor_2d_kernel_lift_defect_ineq :
  forall (n k u v : Z),
    Z.prime n ->
    glv_in_ker n k (u, v) ->
    (u + v * k <> 0)%Z ->
    let L := ln (IZR n) in
    (n <= Z.abs (u + v * k))%Z /\
    exp L <= Rabs (IZR (u + v * k)) /\
    / Rabs (IZR (u + v * k)) <= exp (- L) /\
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 (exp L) (/ Rabs (IZR (u + v * k))) 1 diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros n k u v Hn Hker Hnz L.
  pose proof (Z.prime_ge_2 n Hn) as Hn2.
  assert (Hres : res_eq n (u + v * k)%Z 0%Z).
  { apply res_eq_iff_divide; [lia |].
    unfold glv_in_ker in Hker; cbn [fst snd] in Hker.
    rewrite Z.sub_0_r. exact Hker. }
  pose proof (shor_prime_lift_defect_ineq n (u + v * k)%Z 0%Z Hn Hres Hnz) as Hineq.
  rewrite Z.sub_0_r, Rminus_0_r in Hineq; exact Hineq.
Qed.

(** ========================================================================= *)
(** 2. PRIME-SUMMED LIFT-DEFECT, MOD-4 GLV CHARACTER & CONCRETE [E53] WITNESS *)
(** ========================================================================= *)

Definition shor_prime_lift_sum_cyl (d : nat -> Z) (X : nat) : R :=
  Rsum_l (map (fun p => ln (INR p) / Rabs (IZR (d p)))
              (primes_up_to X)).

Theorem shor_prime_lift_sum_mertens_and_cyl :
  forall (d : nat -> Z) (X : nat),
    (1 <= X)%nat ->
    (forall p : nat, In p (primes_up_to X) -> (Z.of_nat p | d p)%Z /\ d p <> 0%Z) ->
    (forall lnB : R, lnB <> 0 ->
       Rsum_l (map (fun p => bvcyl_inv_rho (pp_cyl lnB p) / Rabs (IZR (d p)))
                   (primes_up_to X)) = shor_prime_lift_sum_cyl d X) /\
    0 <= shor_prime_lift_sum_cyl d X /\
    shor_prime_lift_sum_cyl d X <= pp_mertens_cyl X /\
    shor_prime_lift_sum_cyl d X <= ln (INR X) + 2 * ln 2 /\
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 1 (shor_prime_lift_sum_cyl d X)
        (ln (INR X) + 2 * ln 2) diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros d X HX Hd.
  assert (Hreb : forall lnB : R, lnB <> 0 ->
    Rsum_l (map (fun p => bvcyl_inv_rho (pp_cyl lnB p) / Rabs (IZR (d p)))
                (primes_up_to X)) = shor_prime_lift_sum_cyl d X).
  { intros lnB H1; unfold shor_prime_lift_sum_cyl; apply Rsum_l_map_ext; intros p _.
    rewrite (pp_inv_rho_eq_ln lnB p H1); reflexivity. }
  assert (Hln_nn : forall p : nat, In p (primes_up_to X) -> 0 <= ln (INR p)).
  { intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [[Hp2 _] _].
    rewrite <- ln_1.
    left; apply ln_increasing; [lra | replace 1 with (INR 1) by reflexivity; exact (lt_INR 1 p ltac:(lia))]. }
  assert (Hnn : 0 <= shor_prime_lift_sum_cyl d X).
  { unfold shor_prime_lift_sum_cyl; apply Rsum_l_map_nonneg; intros p Hp.
    destruct (Hd p Hp) as [_ Hnz].
    unfold Rdiv; apply Rmult_le_pos; [exact (Hln_nn p Hp) |].
    left; apply Rinv_0_lt_compat, Rabs_pos_lt, not_0_IZR; exact Hnz. }
  assert (Hle_m : shor_prime_lift_sum_cyl d X <= pp_mertens_cyl X).
  { unfold shor_prime_lift_sum_cyl, pp_mertens_cyl.
    apply Rsum_l_map_le; intros p Hp.
    destruct (primes_up_to_all_prime X p Hp) as [[Hp2 _] _].
    destruct (Hd p Hp) as [[q Hq] Hnz].
    assert (Hq_nz : q <> 0%Z) by (intro H0; subst q; lia).
    assert (HabsZ : (Z.of_nat p <= Z.abs (d p))%Z).
    { rewrite Hq, Z.abs_mul, (Z.abs_eq (Z.of_nat p) ltac:(lia)). nia. }
    assert (HabsR : INR p <= Rabs (IZR (d p))).
    { rewrite INR_IZR_INZ, <- abs_IZR. exact (IZR_le _ _ HabsZ). }
    unfold Rdiv; apply Rmult_le_compat_l; [exact (Hln_nn p Hp) |].
    exact (Rinv_le_contravar (INR p) (Rabs (IZR (d p))) (lt_0_INR p ltac:(lia)) HabsR). }
  destruct (pp_mertens_cyl_rebase_and_upper X HX) as [_ [_ [_ Hm_up]]].
  assert (Hbd : shor_prime_lift_sum_cyl d X <= ln (INR X) + 2 * ln 2) by lra.
  split; [exact Hreb |].
  split; [exact Hnn |].
  split; [exact Hle_m |].
  split; [exact Hbd |].
  apply petersson_siegel_supply_from_bound; lra.
Qed.

Theorem shor_glv_j1728_eq_pgray_chi4 :
  forall (X k : nat),
    (k < length (primes_up_to X))%nat ->
    (2 < prime_at X k)%nat ->
    let p := prime_at X k in
    let pZ := Z.of_nat p in
    (pgray_chi4 p = 1 <-> (pZ mod 4 = 1)%Z) /\
    (pgray_chi4 p = - 1 <-> (pZ mod 4 = 3)%Z) /\
    (pgray_chi4 p = 1 ->
       qleg pZ (- 1)%Z = 1%Z /\ (4 * ((pZ - 1) / 4) = pZ - 1)%Z).
Proof.
  intros X k Hk Hgt2 p pZ.
  assert (HpmodZ : (pZ mod 4)%Z = Z.of_nat (p mod 4)).
  { unfold pZ; replace 4%Z with (Z.of_nat 4%nat) at 1 by reflexivity.
    rewrite <- Nat2Z.inj_mod; reflexivity. }
  assert (Hmb : (p mod 4 < 4)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hodd_nat : (p mod 2 = 1)%nat).
  { pose proof (prime_at_is_prime X k Hk) as [_ Hpr].
    destruct (proj1 (is_prime_b_iff_Zprime p) Hpr) as [_ Hndiv].
    pose proof (Nat.mod_upper_bound p 2 ltac:(lia)) as Hm2.
    destruct (Nat.eq_dec (p mod 2) 0%nat) as [H0 | Hnz]; [| lia].
    exfalso; apply (Hndiv 2%Z ltac:(lia)).
    pose proof (Nat.div_mod p 2 ltac:(lia)) as Hdm.
    rewrite H0, Nat.add_0_r in Hdm.
    exists (Z.of_nat (p / 2)); lia. }
  assert (Hcases : (p mod 4 = 1 \/ p mod 4 = 3)%nat).
  { pose proof (Nat.div_mod p 4 ltac:(lia)) as Hdm4.
    pose proof (Nat.div_mod p 2 ltac:(lia)) as Hdm2.
    lia. }
  assert (Hind : pgray_chi4 p = (if Nat.eqb (p mod 4) 1%nat then 1 else 0) -
                                (if Nat.eqb (p mod 4) 3%nat then 1 else 0))
    by exact (pgray_chi4_mod4_indicator p).
  assert (Hiff1 : pgray_chi4 p = 1 <-> (pZ mod 4 = 1)%Z).
  { rewrite Hind, HpmodZ.
    destruct Hcases as [H1 | H3]; rewrite H1 || rewrite H3; cbn [Nat.eqb]; split; lra || lia. }
  assert (Hiff3 : pgray_chi4 p = - 1 <-> (pZ mod 4 = 3)%Z).
  { rewrite Hind, HpmodZ.
    destruct Hcases as [H1 | H3]; rewrite H1 || rewrite H3; cbn [Nat.eqb]; split; lra || lia. }
  split; [exact Hiff1 |].
  split; [exact Hiff3 |].
  intro Hchi.
  pose proof (proj1 Hiff1 Hchi) as Hm4.
  destruct (pgray_lsb_selects_glv_j1728 X k Hk Hgt2) as [Hbt_iff [Hqleg Hord4]].
  pose proof (proj2 Hbt_iff Hm4) as Hbit.
  exact (conj (Hqleg Hbit) (proj1 (Hord4 Hbit))).
Qed.

Theorem e53_shor_petersson_prime_ineq :
  ((53 + 1 - (- 14)) = 4 * 17)%Z /\
  ((- 14) * (- 14) <= 4 * 53 - 1)%Z /\
  / (4 * sqrt (IZR 53)) <= 2 * sqrt (IZR 53) - Rabs (IZR (- 14)) /\
  exp (ln (INR 53%nat)) = Rabs (IZR (13 * 13) - IZR (6 * 6 * 6 + 6)) /\
  exp (ln (INR 17%nat)) = Rabs (IZR (4 + 1 * 13)) /\
  pgray_chi4 53%nat = 1.
Proof.
  assert (Hbd : Rabs (IZR (- 14)) <= 2 * sqrt (IZR 53)).
  { assert (Habs14 : Rabs (IZR (- 14)) = 14) by (rewrite <- abs_IZR; reflexivity).
    assert (Hsp : 0 <= sqrt (IZR 53)) by apply sqrt_pos.
    assert (Hsq : sqrt (IZR 53) * sqrt (IZR 53) = IZR 53) by (apply sqrt_sqrt; lra).
    rewrite Habs14; nra. }
  destruct (petersson_int_strict_margin 53%Z (- 14)%Z Zprime_53 Hbd) as [HsqZ [_ Hmarg]].
  split; [lia | split; [exact HsqZ | split; [exact Hmarg |]]].
  split.
  - rewrite exp_ln by (apply lt_0_INR; lia).
    rewrite <- minus_IZR, <- abs_IZR, INR_IZR_INZ; reflexivity.
  - split.
    + rewrite exp_ln by (apply lt_0_INR; lia).
      rewrite <- abs_IZR, INR_IZR_INZ; reflexivity.
    + rewrite (pgray_chi4_mod4_indicator 53%nat); cbn; ring.
Qed.

(** ========================================================================= *)
(** 3. SHOR PRIME-INEQUALITY ERH MODEL, [P120] USB CLOSURE & ANTI-CHEAT       *)
(** ========================================================================= *)

Definition shor_lift_defect_model (d : nat -> Z) (X : nat) : R :=
  / Rabs (IZR (d X)).

Lemma shor_lift_defect_model_decay :
  forall (beta : R) (d : nat -> Z) (X : nat),
    0 <= beta ->
    (1 <= X)%nat ->
    (Z.of_nat X | d X)%Z ->
    d X <> 0%Z ->
    Rabs (shor_lift_defect_model d X) <= 1 * exp ((beta - 1) * ln (INR X)).
Proof.
  intros beta d X Hbeta HX [q Hq] Hnz.
  assert (Hq_nz : q <> 0%Z) by (intro H0; subst q; lia).
  assert (HabsZ : (Z.of_nat X <= Z.abs (d X))%Z).
  { rewrite Hq, Z.abs_mul, (Z.abs_eq (Z.of_nat X) ltac:(lia)). nia. }
  assert (HabsR : INR X <= Rabs (IZR (d X))).
  { rewrite INR_IZR_INZ, <- abs_IZR. exact (IZR_le _ _ HabsZ). }
  pose proof (pp_ln_INR_nonneg X HX) as HL_nn.
  unfold shor_lift_defect_model.
  rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat, Rabs_pos_lt, not_0_IZR; exact Hnz).
  eapply Rle_trans; [exact (Rinv_le_contravar (INR X) (Rabs (IZR (d X))) (lt_0_INR X ltac:(lia)) HabsR) |].
  rewrite Rmult_1_l.
  replace (/ INR X) with (exp (- ln (INR X))).
  - apply exp_le_iff; nra.
  - rewrite exp_Ropp, exp_ln by (apply lt_0_INR; lia); reflexivity.
Qed.

Definition shor_prime_ineq_erh_hyp
    (q_n : nat) (phi_q c_q beta : R) (d : nat -> Z) : Prop :=
  pp_gray_discrepancy_bound q_n phi_q c_q beta (shor_lift_defect_model d).

Theorem shor_prime_ineq_erh_closure :
  forall (q : Z) (phi : Z -> R) (c_q beta : R) (d : nat -> Z),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    (forall X : nat, (1 <= X)%nat -> (Z.of_nat X | d X)%Z /\ d X <> 0%Z) ->
    let q_n := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    let H := shor_prime_ineq_erh_hyp q_n phi_q c_q beta d in
    (* 1. Honest unconditional beta = 1 boundary & USB witness *)
    pp_wedge_hyp q_n phi_q c_q 1 /\
    (forall eps : R, 0 < eps ->
       exists C1 : R, 0 < C1 /\
         DomainAffineWitness (honest_boundary_usb q_n phi_q c_q eps C1)
                             (fun X => (1 <= X)%nat)) /\
    (* 2. Exact equivalence to ERH / ForcedBetaBoundary *)
    (H <-> pp_wedge_hyp q_n phi_q c_q beta) /\
    (H <-> ForcedBetaBoundary q phi c_q beta) /\
    (* 3. Conditional ERH / RH discharge and USB witness *)
    (H ->
       (forall eps : R, 0 < eps ->
          exists C0 : R, 0 < C0 /\
            DomainAffineWitness
              (forced_boundary_usb q_n phi_q c_q beta eps C0 (shor_lift_defect_model d))
              (fun X => (1 <= X)%nat)) /\
       PrimeStackErhConsequences q phi beta) /\
    (* 4. Anti-cheat converse at beta = 1/2 *)
    (beta = 1 / 2 -> ~ riemann_hypothesis -> ~ H).
Proof.
  intros q phi c_q beta d Hq Hprim Hbeta Hd q_n phi_q H.
  assert (Hphi_pos : 0 < phi_q) by exact (phi_totient_pos_of_gt1 q Hq).
  assert (Hdecay : forall X : nat, (1 <= X)%nat ->
    Rabs (shor_lift_defect_model d X) <= 1 * exp ((beta - 1) * ln (INR X))).
  { intros X HX; destruct (Hd X HX) as [Hdiv Hnz].
    exact (shor_lift_defect_model_decay beta d X ltac:(lra) HX Hdiv Hnz). }
  destruct (prime_stack_erh_closure q phi c_q beta 1 (shor_lift_defect_model d)
              Hq Hprim Hbeta ltac:(lra) Hdecay)
    as [Hbase1 [Hiff_w Hclose]].
  pose proof (proj1 (proj2 (proj2 (honest_vs_forced_boundary_contrast
                                     q phi c_q beta Hq Hprim Hbeta)))) as Hfbb_w.
  assert (Hhon_usb : forall eps : R, 0 < eps ->
    exists C1 : R, 0 < C1 /\
      DomainAffineWitness (honest_boundary_usb q_n phi_q c_q eps C1)
                          (fun X => (1 <= X)%nat)).
  { intros eps Heps.
    exact (proj1 (both_boundaries_supply_unconditional_usb_witnesses
                    q_n phi_q c_q beta eps 1 Hphi_pos Heps ltac:(lra))). }
  assert (Hiff_fbb : H <-> ForcedBetaBoundary q phi c_q beta) by tauto.
  assert (Hcond : H ->
    (forall eps : R, 0 < eps ->
       exists C0 : R, 0 < C0 /\
         DomainAffineWitness
           (forced_boundary_usb q_n phi_q c_q beta eps C0 (shor_lift_defect_model d))
           (fun X => (1 <= X)%nat)) /\
    PrimeStackErhConsequences q phi beta).
  { intro HH; split; [| exact (Hclose HH)].
    intros eps Heps.
    destruct (HH eps Heps) as [C0 [HC0 Hbd]].
    exists (C0 + 1); split; [lra |].
    apply daw_of_le; intros X HX.
    cbn [usb_P usb_Q_den forced_boundary_usb mk_std_usb].
    set (L := ln (INR X)).
    assert (Hp : 0 < (C0 + 1) * exp ((beta - 1 + eps) * L))
      by (apply Rmult_lt_0_compat; [lra | apply exp_pos]).
    rewrite (pos_guard_eq _ Hp).
    unfold pp_forced_rem_cyl.
    pose proof (Hbd X HX) as Hx; fold L in Hx.
    pose proof (exp_pos ((beta - 1 + eps) * L)).
    repeat split; try (apply Rabs_pos); try lra; nra. }
  split; [exact Hbase1 |].
  split; [exact Hhon_usb |].
  split; [exact Hiff_w |].
  split; [exact Hiff_fbb |].
  split; [exact Hcond |].
  intro Hb_half; subst beta.
  exact (prime_stack_erh_anti_cheat q phi H (fun HH => proj2 (Hcond HH))).
Qed.
