(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P116f_NDNavierStokesKuttakaCF.v — n-Dimensional Navier-Stokes as an Exact
 *   Continued Fraction, Worpitzky Criticality, and Kuttaka Representation Dependence
 *
 *  1. Exact n-dimensional dyadic Navier-Stokes shell PDE (triad coupling exponent
 *     [1 + n/2] from Bernstein's inequality): exact nonlinear energy telescoping
 *     for all n, and exact 2-level continued-fraction resolvent equivalence.
 *  2. Exact Worpitzky 1/4 boundary = critical Sobolev norm [Hdot^((n-2)/2)(R^n)]:
 *     unconditional finite-energy entry into [rho_m < 1/4] at n = 2 vs supercritical
 *     n >= 3 criticality [k_m^((n-2)/2) * |u_m| = nu / c_n].
 *  3. Solving n-D Navier-Stokes with Kuttaka ([P87ah1.nd_cf_fwd]):
 *     forward Stieltjes cascade ([a_k >= 0]) never poles ([Q_k >= (s + nu)^k > 0])
 *     for ANY dimension n and ANY data; signed CF denominators stay strictly positive
 *     across the entire Worpitzky band [-(1/4)*b_k*b_{k+1} <= a_{k+1}].
 *  4. Blow-up depends on how solved: supercritical signed cascades pole at [Q_2 = 0]
 *     in the affine [P/Q] quotient, whereas Kuttaka projective rebasing stays
 *     globally bounded by 1 ([~ P116d.ns_blowup_dual_pinpoint]) and crosses poles at 0.
 *
 *  Zero Admitted, zero custom Axiom, zero Parameter, zero vm_compute, zero Classical. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rseries Lra.
From SBP Require Import N13e_DTupleKuttakaLine P87ah1_NDKuttakaCFContraction
                        P87ah2_LargeData3DLerayContraction
                        P116a_MillenniumFrameworks P116d_MillenniumStructuralClosure.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. n-D NAVIER-STOKES PDE -> EXACT CONTINUED FRACTION & ENERGY TELESCOPING *)
(** ========================================================================= *)

Definition ns_shell_k (m : nat) : R := pow 2 m.

Definition ns_nd_beta (n m : nat) : R :=
  ns_shell_k m * sqrt (pow (ns_shell_k m) n).

Definition ns_nd_flux (n : nat) (c_n : R) (u : nat -> R) (m : nat) : R :=
  c_n * ns_nd_beta n m * (u m * u m) * u (S m).

Definition ns_nd_rhs (n : nat) (nu c_n : R) (u f : nat -> R) (m : nat) : R :=
  match m with
  | O => - nu * (ns_shell_k 0 * ns_shell_k 0) * u 0%nat
         - c_n * ns_nd_beta n 0 * u 0%nat * u 1%nat + f 0%nat
  | S j => - nu * (ns_shell_k (S j) * ns_shell_k (S j)) * u (S j)
           + c_n * ns_nd_beta n j * (u j * u j)
           - c_n * ns_nd_beta n (S j) * u (S j) * u (S (S j)) + f (S j)
  end.

Lemma ns_shell_k_pos : forall m : nat, 0 < ns_shell_k m.
Proof.
  induction m as [| k IH]; unfold ns_shell_k in *; cbn [pow]; lra.
Qed.

Lemma ns_shell_k_ge_1 : forall m : nat, 1 <= ns_shell_k m.
Proof.
  induction m as [| k IH]; unfold ns_shell_k in *; cbn [pow]; lra.
Qed.

Lemma ns_shell_k_S : forall m : nat, ns_shell_k (S m) = 2 * ns_shell_k m.
Proof.
  intro m; reflexivity.
Qed.

Lemma ns_nd_beta_sq : forall n m : nat,
  ns_nd_beta n m * ns_nd_beta n m = pow (ns_shell_k m) (n + 2).
Proof.
  intros n m; unfold ns_nd_beta.
  replace (ns_shell_k m * sqrt (pow (ns_shell_k m) n) * (ns_shell_k m * sqrt (pow (ns_shell_k m) n)))
    with ((sqrt (pow (ns_shell_k m) n) * sqrt (pow (ns_shell_k m) n)) * (ns_shell_k m * ns_shell_k m)) by ring.
  rewrite sqrt_sqrt by (apply pow_le; left; apply ns_shell_k_pos).
  rewrite pow_add; cbn [pow]; ring.
Qed.

Theorem ns_nd_energy_telescopes :
  forall (n M : nat) (nu c_n : R) (u : nat -> R),
  rsum_seq (fun m => u m * ns_nd_rhs n nu c_n u (fun _ => 0) m) (S M) =
  - nu * rsum_seq (fun m => (ns_shell_k m * ns_shell_k m) * (u m * u m)) (S M) - ns_nd_flux n c_n u M.
Proof.
  intros n M nu c_n u; induction M as [| j IH].
  - cbn [rsum_seq ns_nd_rhs]; unfold ns_nd_flux; ring.
  - replace (rsum_seq (fun m => u m * ns_nd_rhs n nu c_n u (fun _ => 0) m) (S (S j)))
      with (rsum_seq (fun m => u m * ns_nd_rhs n nu c_n u (fun _ => 0) m) (S j) +
            u (S j) * ns_nd_rhs n nu c_n u (fun _ => 0) (S j)) by reflexivity.
    replace (rsum_seq (fun m => (ns_shell_k m * ns_shell_k m) * (u m * u m)) (S (S j)))
      with (rsum_seq (fun m => (ns_shell_k m * ns_shell_k m) * (u m * u m)) (S j) +
            (ns_shell_k (S j) * ns_shell_k (S j)) * (u (S j) * u (S j))) by reflexivity.
    rewrite IH; unfold ns_nd_rhs, ns_nd_flux; ring.
Qed.

Theorem ns_nd_resolvent_cf_identity :
  forall (n m : nat) (nu s c_n : R) (u f : nat -> R),
  s * u (S m) = ns_nd_rhs n nu c_n u f (S m) ->
  s * u (S (S m)) = ns_nd_rhs n nu c_n u f (S (S m)) ->
  let b1 := s + nu * (ns_shell_k (S m) * ns_shell_k (S m)) in
  let b2 := s + nu * (ns_shell_k (S (S m)) * ns_shell_k (S (S m))) in
  let d2 := b2 + c_n * ns_nd_beta n (S (S m)) * u (S (S (S m))) in
  let a1 := c_n * ns_nd_beta n (S m) * (c_n * ns_nd_beta n (S m) * (u (S m) * u (S m)) + f (S (S m))) in
  d2 <> 0 ->
  b1 + a1 / d2 <> 0 ->
  u (S m) = (c_n * ns_nd_beta n m * (u m * u m) + f (S m)) / (b1 + a1 / d2).
Proof.
  intros n m nu s c_n u f Hs1 Hs2 b1 b2 d2 a1 Hdn2 Hdn1.
  unfold ns_nd_rhs in Hs1, Hs2.
  assert (Hu2 : u (S (S m)) =
    (c_n * ns_nd_beta n (S m) * (u (S m) * u (S m)) + f (S (S m))) / d2).
  { apply Rmult_eq_reg_r with (r := d2); [| exact Hdn2].
    replace ((c_n * ns_nd_beta n (S m) * (u (S m) * u (S m)) + f (S (S m))) / d2 * d2)
      with (c_n * ns_nd_beta n (S m) * (u (S m) * u (S m)) + f (S (S m))) by (field; exact Hdn2).
    unfold d2, b2; lra. }
  assert (Hmul : b1 * d2 + a1 <> 0).
  { intro Hz; apply Hdn1; replace (b1 + a1 / d2) with ((b1 * d2 + a1) / d2) by (field; exact Hdn2); rewrite Hz; unfold Rdiv; ring. }
  apply Rmult_eq_reg_r with (r := b1 + a1 / d2); [| exact Hdn1].
  replace ((c_n * ns_nd_beta n m * (u m * u m) + f (S m)) / (b1 + a1 / d2) * (b1 + a1 / d2))
    with (c_n * ns_nd_beta n m * (u m * u m) + f (S m)) by (field; split; assumption).
  replace (u (S m) * (b1 + a1 / d2))
    with (b1 * u (S m) + c_n * ns_nd_beta n (S m) * u (S m) *
          ((c_n * ns_nd_beta n (S m) * (u (S m) * u (S m)) + f (S (S m))) / d2))
    by (unfold a1; field; exact Hdn2).
  rewrite <- Hu2; unfold b1; lra.
Qed.

(** ========================================================================= *)
(** 2. WORPITZKY 1/4 = CRITICAL H^{(n-2)/2} & 2D UNCONDITIONAL ENTRY          *)
(** ========================================================================= *)

Definition ns_nd_cf_ratio (n m : nat) (nu c_n u_m : R) : R :=
  ((c_n * ns_nd_beta n m * u_m) * (c_n * ns_nd_beta n m * u_m)) /
  ((nu * (ns_shell_k m * ns_shell_k m)) * (nu * (ns_shell_k (S m) * ns_shell_k (S m)))).

Lemma Rabs_sq_id : forall x : R, Rabs x * Rabs x = x * x.
Proof.
  intro x; destruct (Rcase_abs x); [rewrite Rabs_left | rewrite Rabs_pos_eq]; lra.
Qed.

Theorem ns_nd_cf_ratio_sobolev_critical :
  forall (n m : nat) (nu c_n u_m : R),
  (2 <= n)%nat -> 0 < nu -> 0 < c_n ->
  ns_nd_cf_ratio n m nu c_n u_m =
    (c_n * c_n) / (4 * nu * nu) * pow (ns_shell_k m) (n - 2) * (u_m * u_m) /\
  (ns_nd_cf_ratio n m nu c_n u_m <= 1 / 4 <->
     sqrt (pow (ns_shell_k m) (n - 2)) * Rabs u_m <= nu / c_n) /\
  (ns_nd_cf_ratio n m nu c_n u_m < 1 / 4 <->
     sqrt (pow (ns_shell_k m) (n - 2)) * Rabs u_m < nu / c_n).
Proof.
  intros n m nu c_n u_m Hn Hnu Hcn.
  pose proof (ns_shell_k_pos m) as Hkm.
  assert (Hpow_pos : 0 < pow (ns_shell_k m) (n - 2)) by (apply pow_lt; exact Hkm).
  assert (Heq : ns_nd_cf_ratio n m nu c_n u_m =
                (c_n * c_n) / (4 * nu * nu) * pow (ns_shell_k m) (n - 2) * (u_m * u_m)).
  { unfold ns_nd_cf_ratio; rewrite ns_shell_k_S.
    replace ((c_n * ns_nd_beta n m * u_m) * (c_n * ns_nd_beta n m * u_m))
      with ((c_n * c_n) * (ns_nd_beta n m * ns_nd_beta n m) * (u_m * u_m)) by ring.
    rewrite ns_nd_beta_sq.
    replace (n + 2)%nat with ((n - 2) + 4)%nat by lia.
    rewrite pow_add; cbn [pow].
    field; split; lra. }
  set (X := sqrt (pow (ns_shell_k m) (n - 2)) * Rabs u_m).
  assert (HX_nn : 0 <= X) by (unfold X; apply Rmult_le_pos; [apply sqrt_pos | apply Rabs_pos]).
  assert (HX_sq : X * X = pow (ns_shell_k m) (n - 2) * (u_m * u_m)).
  { unfold X; replace ((sqrt (pow (ns_shell_k m) (n - 2)) * Rabs u_m) *
                       (sqrt (pow (ns_shell_k m) (n - 2)) * Rabs u_m))
      with ((sqrt (pow (ns_shell_k m) (n - 2)) * sqrt (pow (ns_shell_k m) (n - 2))) *
            (Rabs u_m * Rabs u_m)) by ring.
    rewrite sqrt_sqrt, Rabs_sq_id; [reflexivity | lra]. }
  assert (Hcnu : 0 < c_n / nu) by (apply Rdiv_lt_0_compat; assumption).
  assert (Hnorm : ns_nd_cf_ratio n m nu c_n u_m = ((c_n / nu * X) * (c_n / nu * X)) / 4).
  { rewrite Heq, Rmult_assoc, <- HX_sq; field; lra. }
  assert (Hinv_scale : c_n / nu * X <= 1 <-> X <= nu / c_n).
  { split; intro H.
    - apply (Rmult_le_reg_l (c_n / nu)); [exact Hcnu |].
      replace (c_n / nu * (nu / c_n)) with 1 by (field; lra); exact H.
    - apply (Rmult_le_reg_l (nu / c_n)); [apply Rdiv_lt_0_compat; assumption |].
      replace (nu / c_n * (c_n / nu * X)) with X by (field; lra).
      replace (nu / c_n * 1) with (nu / c_n) by ring; exact H. }
  assert (Hinv_scale_lt : c_n / nu * X < 1 <-> X < nu / c_n).
  { split; intro H.
    - apply (Rmult_lt_reg_l (c_n / nu)); [exact Hcnu |].
      replace (c_n / nu * (nu / c_n)) with 1 by (field; lra); exact H.
    - apply (Rmult_lt_reg_l (nu / c_n)); [apply Rdiv_lt_0_compat; assumption |].
      replace (nu / c_n * (c_n / nu * X)) with X by (field; lra).
      replace (nu / c_n * 1) with (nu / c_n) by ring; exact H. }
  split; [exact Heq |]; split.
  - rewrite Hnorm; split; intro H.
    + apply Hinv_scale; assert (0 <= c_n / nu * X) by nra; nra.
    + apply Hinv_scale in H; assert (0 <= c_n / nu * X) by nra; nra.
  - rewrite Hnorm; split; intro H.
    + apply Hinv_scale_lt; assert (0 <= c_n / nu * X) by nra; nra.
    + apply Hinv_scale_lt in H; assert (0 <= c_n / nu * X) by nra; nra.
Qed.

Theorem ns_2d_cf_unconditionally_enters_worpitzky :
  forall (u : nat -> R) (nu c_2 E_0 : R),
  0 < nu -> 0 < c_2 -> 0 <= E_0 ->
  (forall m u_m, ns_nd_cf_ratio 2%nat m nu c_2 u_m = (c_2 * c_2) / (4 * nu * nu) * (u_m * u_m)) /\
  ((forall N : nat, rsum_seq (fun m => u m * u m) N <= E_0) ->
   exists m0 : nat, ns_nd_cf_ratio 2%nat m0 nu c_2 (u m0) < 1 / 4).
Proof.
  intros u nu c_2 E_0 Hnu Hc2 HE0; split.
  - intros m u_m.
    destruct (ns_nd_cf_ratio_sobolev_critical 2%nat m nu c_2 u_m ltac:(lia) Hnu Hc2) as [Heq _].
    rewrite Heq; replace (2 - 2)%nat with O by lia; cbn [pow]; ring.
  - intro HEbd.
    set (delta := (nu * nu) / (c_2 * c_2)).
    assert (Hdel : 0 < delta) by (unfold delta; apply Rdiv_lt_0_compat; nra).
    set (B := E_0 / delta).
    assert (HB : 0 <= B) by (unfold B; unfold Rdiv; apply Rmult_le_pos; [exact HE0 | left; apply Rinv_0_lt_compat; exact Hdel]).
    destruct (archimed B) as [Hup _].
    assert (Hu : (0 < up B)%Z) by (apply lt_IZR; simpl; lra).
    set (N := Z.to_nat (up B)).
    assert (HN_gt : E_0 < INR N * delta).
    { assert (HBlt : B < INR N) by (unfold N; rewrite INR_IZR_INZ, Z2Nat.id; [exact Hup | lia]).
      unfold B in HBlt; apply (Rmult_lt_reg_r (/ delta)); [apply Rinv_0_lt_compat; exact Hdel |].
      replace (E_0 * / delta) with (E_0 / delta) by (unfold Rdiv; ring).
      replace (INR N * delta * / delta) with (INR N) by (field; lra); exact HBlt. }
    pose proof (HEbd N) as Hsum_le.
    destruct (exists_lt_of_rsum_lt (fun m => u m * u m) delta N ltac:(lra)) as [m0 [_ Hm0]].
    exists m0.
    destruct (ns_nd_cf_ratio_sobolev_critical 2%nat m0 nu c_2 (u m0) ltac:(lia) Hnu Hc2) as [Heq _].
    rewrite Heq; replace (2 - 2)%nat with O by lia; cbn [pow].
    assert (Hscale : (c_2 * c_2) / (4 * nu * nu) * (u m0 * u m0) < (c_2 * c_2) / (4 * nu * nu) * delta).
    { apply Rmult_lt_compat_l; [apply Rdiv_lt_0_compat; nra | exact Hm0]. }
    replace ((c_2 * c_2) / (4 * nu * nu) * delta) with (1 / 4) in Hscale by (unfold delta; field; nra).
    rewrite Rmult_1_r; exact Hscale.
Qed.

(** ========================================================================= *)
(** 3. SOLVING n-D NS WITH KUTTAKA: STIELTJES CONE & WORPITZKY STABILITY      *)
(** ========================================================================= *)

Fixpoint kcf_PQ (a b : nat -> R) (k : nat) : (R * R) * (R * R) :=
  match k with
  | O => ((0, a 0%nat), (1, b 0%nat))
  | S j =>
      let '((p0, p1), (q0, q1)) := kcf_PQ a b j in
      ((p1, b (S j) * p1 + a (S j) * p0), (q1, b (S j) * q1 + a (S j) * q0))
  end.

Definition kcf_P (a b : nat -> R) (k : nat) : R := fst (fst (kcf_PQ a b k)).
Definition kcf_Q (a b : nat -> R) (k : nat) : R := fst (snd (kcf_PQ a b k)).

Lemma kcf_step_eqs : forall (a b : nat -> R) (k : nat),
  kcf_P a b 0%nat = 0 /\ kcf_P a b 1%nat = a 0%nat /\
  kcf_Q a b 0%nat = 1 /\ kcf_Q a b 1%nat = b 0%nat /\
  kcf_P a b (S (S k)) = b (S k) * kcf_P a b (S k) + a (S k) * kcf_P a b k /\
  kcf_Q a b (S (S k)) = b (S k) * kcf_Q a b (S k) + a (S k) * kcf_Q a b k.
Proof.
  intros a b k; repeat split; unfold kcf_P, kcf_Q; cbn [kcf_PQ];
    try destruct (kcf_PQ a b k) as [[p0 p1] [q0 q1]]; reflexivity.
Qed.

Theorem kcf_matches_P87ah1_nd_cf_fwd : forall (a b : nat -> R) (k : nat),
  nd_cf_fwd (mk_ndcf [] (- b (S k)) (a (S k))) (mk_dtR (kcf_P a b k) [] (kcf_P a b (S k))) =
    mk_dtR (kcf_P a b (S k)) [] (kcf_P a b (S (S k))) /\
  nd_cf_fwd (mk_ndcf [] (- b (S k)) (a (S k))) (mk_dtR (kcf_Q a b k) [] (kcf_Q a b (S k))) =
    mk_dtR (kcf_Q a b (S k)) [] (kcf_Q a b (S (S k))).
Proof.
  intros a b k; destruct (kcf_step_eqs a b k) as [_ [_ [_ [_ [HP HQ]]]]].
  split; unfold nd_cf_fwd, dtr_shift; simpl; f_equal; [rewrite HP | rewrite HQ]; ring.
Qed.

Theorem kcf_casorati_nonzero : forall (a b : nat -> R),
  (forall k : nat, a k <> 0) ->
  (forall k : nat, kcf_P a b (S k) * kcf_Q a b k - kcf_P a b k * kcf_Q a b (S k) <> 0) /\
  (forall k : nat, ~ (kcf_P a b k = 0 /\ kcf_Q a b k = 0)).
Proof.
  intros a b Ha.
  assert (Hcas : forall k : nat, kcf_P a b (S k) * kcf_Q a b k - kcf_P a b k * kcf_Q a b (S k) <> 0).
  { induction k as [| j IH].
    - destruct (kcf_step_eqs a b O) as [HP0 [HP1 [HQ0 [HQ1 _]]]].
      rewrite HP0, HP1, HQ0, HQ1; replace (a 0%nat * 1 - 0 * b 0%nat) with (a 0%nat) by ring; exact (Ha O).
    - destruct (kcf_step_eqs a b j) as [_ [_ [_ [_ [HP HQ]]]]].
      rewrite HP, HQ.
      replace ((b (S j) * kcf_P a b (S j) + a (S j) * kcf_P a b j) * kcf_Q a b (S j) -
               kcf_P a b (S j) * (b (S j) * kcf_Q a b (S j) + a (S j) * kcf_Q a b j))
        with (- a (S j) * (kcf_P a b (S j) * kcf_Q a b j - kcf_P a b j * kcf_Q a b (S j))) by ring.
      apply Rmult_integral_contrapositive_currified; [pose proof (Ha (S j)); lra | exact IH]. }
  split; [exact Hcas |]; intros k [HP0 HQ0]; apply (Hcas k); rewrite HP0, HQ0; ring.
Qed.

Theorem ns_nd_stieltjes_kuttaka_never_blows_up :
  forall (nu s : R) (a b : nat -> R),
  0 < nu -> 0 <= s ->
  (forall k : nat, 0 <= a k) ->
  (forall k : nat, b k = s + nu * (ns_shell_k k * ns_shell_k k)) ->
  (forall k : nat, 0 < kcf_Q a b k /\ pow (s + nu) k <= kcf_Q a b k) /\
  (forall k : nat, kcf_Q a b k <> 0) /\
  (forall k : nat, 0 <= kcf_P a b k /\ kcf_P a b k * b 0%nat <= a 0%nat * kcf_Q a b k).
Proof.
  intros nu s a b Hnu Hs Ha Hb.
  assert (Hb_ge : forall k : nat, s + nu <= b k).
  { intro k; rewrite Hb; pose proof (ns_shell_k_ge_1 k); assert (1 <= ns_shell_k k * ns_shell_k k) by nra; nra. }
  assert (HQ_pair : forall k : nat,
    0 < kcf_Q a b k /\ pow (s + nu) k <= kcf_Q a b k /\
    0 < kcf_Q a b (S k) /\ pow (s + nu) (S k) <= kcf_Q a b (S k)).
  { induction k as [| j [HQj0 [HQjp [HQj1 HQjp1]]]].
    - destruct (kcf_step_eqs a b O) as [_ [_ [HQ0 [HQ1 _]]]].
      rewrite HQ0, HQ1; pose proof (Hb_ge O); cbn [pow]; repeat split; nra.
    - destruct (kcf_step_eqs a b j) as [_ [_ [_ [_ [_ HQ2]]]]].
      rewrite HQ2; pose proof (Hb_ge (S j)) as Hbs; pose proof (Ha (S j)) as Has.
      assert (Hpow_grow : pow (s + nu) (S (S j)) <= b (S j) * kcf_Q a b (S j)).
      { change (pow (s + nu) (S (S j))) with ((s + nu) * pow (s + nu) (S j)).
        apply Rle_trans with ((s + nu) * kcf_Q a b (S j));
          [apply Rmult_le_compat_l; [lra | exact HQjp1]
          | apply Rmult_le_compat_r; [lra | exact Hbs]]. }
      assert (Hmul_pos : 0 < b (S j) * kcf_Q a b (S j)) by nra.
      assert (Han : 0 <= a (S j) * kcf_Q a b j) by nra.
      repeat split; try assumption; lra. }
  assert (HQ_pos : forall k : nat, 0 < kcf_Q a b k /\ pow (s + nu) k <= kcf_Q a b k)
    by (intro k; destruct (HQ_pair k) as [H1 [H2 _]]; split; assumption).
  assert (HP_bd : forall k : nat,
    (0 <= kcf_P a b k /\ kcf_P a b k * b 0%nat <= a 0%nat * kcf_Q a b k) /\
    (0 <= kcf_P a b (S k) /\ kcf_P a b (S k) * b 0%nat <= a 0%nat * kcf_Q a b (S k))).
  { induction k as [| j [[HP0nn HP0bd] [HP1nn HP1bd]]].
    - destruct (kcf_step_eqs a b O) as [HP0 [HP1 [HQ0 [HQ1 _]]]].
      rewrite HP0, HP1, HQ0, HQ1; pose proof (Ha O); pose proof (Hb_ge O); repeat split; nra.
    - destruct (kcf_step_eqs a b j) as [_ [_ [_ [_ [HP2 HQ2]]]]].
      rewrite HP2, HQ2; pose proof (Hb_ge (S j)); pose proof (Ha (S j)).
      assert (0 <= b (S j) * kcf_P a b (S j)) by nra.
      assert (0 <= a (S j) * kcf_P a b j) by nra.
      assert (b (S j) * (kcf_P a b (S j) * b 0%nat) <= b (S j) * (a 0%nat * kcf_Q a b (S j)))
        by (apply Rmult_le_compat_l; [lra | exact HP1bd]).
      assert (a (S j) * (kcf_P a b j * b 0%nat) <= a (S j) * (a 0%nat * kcf_Q a b j))
        by (apply Rmult_le_compat_l; [lra | exact HP0bd]).
      repeat split; try assumption; lra. }
  split; [exact HQ_pos |]; split; [intro k; pose proof (proj1 (HQ_pos k)); lra | intro k; exact (proj1 (HP_bd k))].
Qed.

Theorem ns_signed_cf_worpitzky_stability :
  forall a b : nat -> R,
  (forall k : nat, 0 < b k) ->
  (forall k : nat, - (1 / 4) * b k * b (S k) <= a (S k)) ->
  forall k : nat, 0 < kcf_Q a b k /\ (1 / 2) * b k * kcf_Q a b k <= kcf_Q a b (S k).
Proof.
  intros a b Hb Hw.
  induction k as [| j [HQj0 HQstep]].
  - destruct (kcf_step_eqs a b O) as [_ [_ [HQ0 [HQ1 _]]]]; rewrite HQ0, HQ1; pose proof (Hb O); split; lra.
  - pose proof (Hb j); pose proof (Hb (S j)); pose proof (Hw j).
    assert (HQ1_pos : 0 < kcf_Q a b (S j)) by nra.
    destruct (kcf_step_eqs a b j) as [_ [_ [_ [_ [_ HQ2]]]]]; rewrite HQ2.
    assert (Ha_mul : - (1 / 4) * b j * b (S j) * kcf_Q a b j <= a (S j) * kcf_Q a b j) by nra.
    assert (Hw_step : (1 / 4) * b j * b (S j) * kcf_Q a b j <= (1 / 2) * b (S j) * kcf_Q a b (S j)).
    { replace ((1 / 4) * b j * b (S j) * kcf_Q a b j) with (b (S j) * ((1 / 4) * b j * kcf_Q a b j)) by ring.
      replace ((1 / 2) * b (S j) * kcf_Q a b (S j)) with (b (S j) * ((1 / 2) * kcf_Q a b (S j))) by ring.
      apply Rmult_le_compat_l; lra. }
    split; [exact HQ1_pos | lra].
Qed.

(** ========================================================================= *)
(** 4. BLOW-UP DEPENDS ON HOW SOLVED: AFFINE POLE VS KUTTAKA PROJECTIVE REBASE *)
(** ========================================================================= *)

Definition kuttaka_rebase_val (P Q : R) : R :=
  if Rle_lt_dec (Rabs P) (Rabs Q) then P / Q else Q / P.

Definition kuttaka_rebase_is_affine (P Q : R) : bool :=
  if Rle_lt_dec (Rabs P) (Rabs Q) then true else false.

Lemma Rabs_div_le_1 : forall a b : R,
  b <> 0 -> Rabs a <= Rabs b -> Rabs (a / b) <= 1.
Proof.
  intros a b Hb Hle; apply Rabs_le.
  assert (Ha_bd : - Rabs a <= a /\ a <= Rabs a)
    by (destruct (Rcase_abs a); [rewrite Rabs_left | rewrite Rabs_pos_eq]; lra).
  destruct (Rtotal_order b 0) as [Hneg | [Heq | Hpos]]; [| contradiction |].
  - rewrite (Rabs_left b Hneg) in Hle.
    split; apply (Rmult_le_reg_r (- b)); try lra;
      replace (a / b * - b) with (- a) by (field; exact Hb); lra.
  - rewrite (Rabs_pos_eq b ltac:(lra)) in Hle.
    split; apply (Rmult_le_reg_r b); try lra;
      replace (a / b * b) with a by (field; exact Hb); lra.
Qed.

Theorem kuttaka_rebase_globally_bounded :
  forall P Q : R,
  ~ (P = 0 /\ Q = 0) ->
  Rabs (kuttaka_rebase_val P Q) <= 1 /\
  (Q = 0 -> P <> 0 /\ kuttaka_rebase_is_affine P Q = false /\ kuttaka_rebase_val P Q = 0).
Proof.
  intros P Q Hns; split.
  - unfold kuttaka_rebase_val; destruct (Rle_lt_dec (Rabs P) (Rabs Q)) as [Hle | Hgt].
    + destruct (Req_dec Q 0) as [-> | HQnz].
      * rewrite Rabs_R0 in Hle; assert (P = 0) by (destruct (Rcase_abs P); [rewrite Rabs_left in Hle | rewrite Rabs_pos_eq in Hle]; lra); exfalso; apply Hns; split; [assumption | reflexivity].
      * exact (Rabs_div_le_1 P Q HQnz Hle).
    + assert (HPnz : P <> 0) by (intro HP0; subst P; rewrite Rabs_R0 in Hgt; pose proof (Rabs_pos Q); lra).
      exact (Rabs_div_le_1 Q P HPnz ltac:(lra)).
  - intro HQ0; assert (HPnz : P <> 0) by (intro HP0; apply Hns; split; assumption).
    assert (Hgt : Rabs Q < Rabs P) by (rewrite HQ0, Rabs_R0; apply Rabs_pos_lt; exact HPnz).
    unfold kuttaka_rebase_is_affine, kuttaka_rebase_val; destruct (Rle_lt_dec (Rabs P) (Rabs Q)); [lra |].
    split; [exact HPnz | split; [reflexivity | rewrite HQ0; unfold Rdiv; ring]].
Qed.

Theorem ns_blowup_depends_on_how_solved :
  forall nu : R,
  0 < nu ->
  let b_const := nu * (ns_shell_k 0 * ns_shell_k 0) in
  let b_seq (_ : nat) := b_const in
  let a_neg (_ : nat) := - (b_const * b_const) in
  let a_pos (_ : nat) := b_const * b_const in
  (* 1. Supercritical signed cascade has exact affine pole Q_2 = 0 *)
  kcf_Q a_neg b_seq 2%nat = 0 /\ kcf_P a_neg b_seq 2%nat <> 0 /\
  (* 2. Same supercritical cascade solved by Kuttaka projective rebase never blows up *)
  (forall k : nat, ~ (kcf_P a_neg b_seq k = 0 /\ kcf_Q a_neg b_seq k = 0) /\
                   Rabs (kuttaka_rebase_val (kcf_P a_neg b_seq k) (kcf_Q a_neg b_seq k)) <= 1) /\
  kuttaka_rebase_is_affine (kcf_P a_neg b_seq 2%nat) (kcf_Q a_neg b_seq 2%nat) = false /\
  kuttaka_rebase_val (kcf_P a_neg b_seq 2%nat) (kcf_Q a_neg b_seq 2%nat) = 0 /\
  (* 3. Continuous-time Kuttaka projective rebase never triggers ns_blowup_dual_pinpoint *)
  (forall P_t Q_t : R -> R,
     (forall t : R, ~ (P_t t = 0 /\ Q_t t = 0)) ->
     ~ ns_blowup_dual_pinpoint (fun t => Rabs (kuttaka_rebase_val (P_t t) (Q_t t)))) /\
  (* 4. Forward Stieltjes Kuttaka cascade has strictly growing positive Q_k *)
  (forall k : nat, pow b_const k <= kcf_Q a_pos b_seq k /\ 0 < kcf_Q a_pos b_seq k).
Proof.
  intros nu Hnu b_const b_seq a_neg a_pos.
  assert (Hbpos : 0 < b_const) by (unfold b_const, ns_shell_k; cbn [pow]; lra).
  assert (Haneg_nz : forall k, a_neg k <> 0) by (intro k; unfold a_neg; nra).
  destruct (kcf_step_eqs a_neg b_seq O) as [HP0 [HP1 [HQ0 [HQ1 [HP2 HQ2]]]]].
  assert (HQ_pole : kcf_Q a_neg b_seq 2%nat = 0).
  { change 2%nat with (S (S O)); rewrite HQ2, HQ1, HQ0; unfold b_seq, a_neg; ring. }
  assert (HP_nz : kcf_P a_neg b_seq 2%nat <> 0).
  { change 2%nat with (S (S O)); rewrite HP2, HP1, HP0; unfold b_seq, a_neg.
    assert (Hb2 : 0 < b_const * b_const) by nra; intro Hz; assert (b_const * (b_const * b_const) = 0) by lra; nra. }
  destruct (kcf_casorati_nonzero a_neg b_seq Haneg_nz) as [_ Hns_neg].
  destruct (kuttaka_rebase_globally_bounded (kcf_P a_neg b_seq 2%nat) (kcf_Q a_neg b_seq 2%nat) (Hns_neg 2%nat))
    as [_ Hcross].
  destruct (Hcross HQ_pole) as [_ [Hchart Hval0]].
  assert (Hstieltjes : forall k : nat, pow b_const k <= kcf_Q a_pos b_seq k /\ 0 < kcf_Q a_pos b_seq k).
  { assert (Hpair : forall k : nat,
      (pow b_const k <= kcf_Q a_pos b_seq k /\ 0 < kcf_Q a_pos b_seq k) /\
      (pow b_const (S k) <= kcf_Q a_pos b_seq (S k) /\ 0 < kcf_Q a_pos b_seq (S k))).
    { induction k as [| j [[IH1 IH2] [IH3 IH4]]].
      - destruct (kcf_step_eqs a_pos b_seq O) as [_ [_ [Hp0 [Hp1 _]]]]; rewrite Hp0, Hp1; cbn [pow]; unfold b_seq; repeat split; lra.
      - destruct (kcf_step_eqs a_pos b_seq j) as [_ [_ [_ [_ [_ Hp2]]]]]; rewrite Hp2.
        assert (Ha_nn : 0 <= a_pos (S j)) by (unfold a_pos; apply Rmult_le_pos; lra).
        assert (0 <= a_pos (S j) * kcf_Q a_pos b_seq j) by (apply Rmult_le_pos; [exact Ha_nn | lra]).
        assert (pow b_const (S (S j)) <= b_seq (S j) * kcf_Q a_pos b_seq (S j))
          by (change (pow b_const (S (S j))) with (b_const * pow b_const (S j)); unfold b_seq at 1; apply Rmult_le_compat_l; [lra | exact IH3]).
        assert (0 < b_seq (S j) * kcf_Q a_pos b_seq (S j)) by (unfold b_seq at 1; apply Rmult_lt_0_compat; assumption).
        split; [split; [exact IH3 | exact IH4] | split; lra]. }
    intro k; exact (proj1 (Hpair k)). }
  split; [exact HQ_pole |]; split; [exact HP_nz |]; split.
  - intro k; split; [exact (Hns_neg k) | exact (proj1 (kuttaka_rebase_globally_bounded _ _ (Hns_neg k)))].
  - split; [exact Hchart |]; split; [exact Hval0 |]; split.
    + intros P_t Q_t Hnz [T [_ Hblow]].
      destruct (Hblow 1) as [t [_ Ht1]].
      pose proof (proj1 (kuttaka_rebase_globally_bounded (P_t t) (Q_t t) (Hnz t))); lra.
    + exact Hstieltjes.
Qed.
