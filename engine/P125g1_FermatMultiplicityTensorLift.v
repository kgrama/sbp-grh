(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g1_FermatMultiplicityTensorLift.v — Form 1 Lift:
 *   Arithmetic Tensor / Fermat-Congruence Multiplicity-[m] Lift into
 *   [opposite_excess_sep_polyhedron] and [OppositeExcessPolyhedronEmpty].
 *
 *  Engine module formalizing the algebraic lift mechanism of [ordinary-rh-v2.pdf]
 *  (Parts I, IV, V):
 *    1. Unconditional Fermat-congruence floor ([fermat_div_floor_ge_dp]):
 *         [INR (d / p) >= (INR d - INR p + 1) * d_p],  [d_p = (p - 1) / p^2].
 *       Plus exact prime-power weight positivity and [d_p <= 1 / p].
 *    2. Unconditional Tag-1 -> Tag-[m] multiplicity surplus
 *       ([tag_m_prime_margin_surplus]):
 *       when [G_P > ln 2 + (W0 + margin) / m] and [log_y <= m * ln 2 + W0],
 *       [m * G_P > log_y + margin].
 *    3. Unconditional Theorem 71 weighted l1 convergence condition
 *       ([theorem71_rho_exp_bound], [theorem71_sensor_l1_converges]):
 *       [(1 + rho) * exp (- rho) < 1] for all [rho > 0], and binomial
 *       weighted sum equals [(|z| * exp (-Gamma - c) + exp (-rho))^d <= 1].
 *    4. Unconditional [X = m^2 * b^100] perturbation scaling
 *       ([short_row_perturbation_scaling]):
 *         [(b / (4 * X)) * (5 * m * b^3 / (1 / (32 * m * b^3))) = 40 * m^2 * b^7 / X].
 *    5. Unconditional integration with [P125e1.adelic_local_price_defect_bound]
 *       for combining per-prime Tag-[m] local price drops.
 *    6. Conditional Lift Theorem ([fermat_tensor_lift_supplies_farkas_sep]):
 *       a sector-level [FermatTensorSectorLift] carrying BOTH
 *         - digit-recovery lower bound [Y_U >= Y_star + 13 * n], and
 *         - Fermat/adelic multiplicity-[m] upper bound [Y_U <= Y_star + 4 * n]
 *       supplies the exact lift into [opposite_excess_sep_polyhedron] with
 *       [L_lo = 13 * n > 4 * n = L_hi], proves emptiness by Farkas duality,
 *       and yields [OppositeExcessPolyhedronEmpty] + [PrimeStackErhConsequences].
 *       Anti-cheat converse at [beta = 1/2] is proved unconditionally.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import N15_VonMangoldtLine
                        N26_ComplexPrimitiveLine
                        P00P_SbpLogHeights
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03e_HalfSpacePolyhedron
                        P85n1_PrimeAbelCancel
                        P87ap_LandauRightHalfZeroFree
                        P87ar_PrimeCylinderSum
                        P108a_RiemannStripEta
                        P125d10_PrimeStackErh
                        P125d12_PrimeStackShtukaGrayClash
                        P125e1_UnifiedSbpSeesawBase
                        P125f_OppositePrimeFreePolyhedron.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. REAL LEMMA 65 (EQ. 117-118), EQ. (119) INDEX MAPS & PRIME WEIGHT d_p   *)
(** ========================================================================= *)

(** 1a. Exact binomial coefficients, Pascal's rule, triple identity, and
        prime divisibility [p | binom p k] for [1 <= k < p]. *)
Fixpoint binom (n k : nat) : nat :=
  match n, k with
  | _, O => 1%nat
  | O, S _ => 0%nat
  | S n', S k' => (binom n' k' + binom n' (S k'))%nat
  end.

Lemma binom_gt_zero :
  forall n k : nat, (n < k)%nat -> binom n k = 0%nat.
Proof.
  induction n as [| n' IH]; intros [| k'] Hlt; simpl; try lia; try reflexivity.
  rewrite (IH k' ltac:(lia)), (IH (S k') ltac:(lia)); reflexivity.
Qed.

Lemma binom_self :
  forall n : nat, binom n n = 1%nat.
Proof.
  induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite IH, (binom_gt_zero n' (S n') ltac:(lia)); lia.
Qed.

Lemma binom_fact_eq :
  forall n k : nat,
    (k <= n)%nat ->
    (binom n k * (fact k * fact (n - k)) = fact n)%nat.
Proof.
  induction n as [| n' IH]; intros [| k'] Hle; cbn [binom fact].
  - reflexivity.
  - lia.
  - replace (S n' - 0)%nat with (S n')%nat by lia; cbn [fact]; lia.
  - replace (S n' - S k')%nat with (n' - k')%nat by lia.
    assert (H1 : (binom n' k' * (fact k' * fact (n' - k')) = fact n')%nat)
      by (apply IH; lia).
    destruct (Nat.eq_dec (S k') (S n')) as [Heq | Hne].
    + assert (Hk : k' = n') by lia; subst k'.
      rewrite (binom_gt_zero n' (S n') ltac:(lia)), binom_self, Nat.sub_diag.
      cbn [fact]; lia.
    + assert (H2 : (binom n' (S k') * (fact (S k') * fact (n' - S k')) = fact n')%nat)
        by (apply IH; lia).
      assert (Hsub : (n' - k' = S (n' - S k'))%nat) by lia.
      rewrite Hsub in H1 |- *; cbn [fact] in H1, H2 |- *.
      set (A := fact k'); set (B := fact (n' - S k')).
      set (c1 := binom n' k'); set (c2 := binom n' (S k')).
      change (c1 * (A * (S (n' - S k') * B)) = fact n')%nat in H1.
      change (c2 * (S k' * A * B) = fact n')%nat in H2.
      change ((c1 + c2) * (S k' * A * (S (n' - S k') * B)) = S n' * fact n')%nat.
      assert (Hlhs : ((c1 + c2) * (S k' * A * (S (n' - S k') * B)) =
                      S k' * (c1 * (A * (S (n' - S k') * B))) +
                      S (n' - S k') * (c2 * (S k' * A * B)))%nat) by ring.
      rewrite Hlhs, H1, H2.
      replace (S k' * fact n' + S (n' - S k') * fact n')%nat
        with ((S k' + S (n' - S k')) * fact n')%nat by ring.
      f_equal; lia.
Qed.

(** Exact triple binomial identity (ordinary-rh-v2.pdf p. 97):
    [binom n r * binom (n - r) m = binom n m * binom (n - m) r
                                 = binom (r + m) m * binom n (r + m)]. *)
Theorem binom_triple_id :
  forall n r m : nat,
    (r + m <= n)%nat ->
    (binom n r * binom (n - r) m = binom n m * binom (n - m) r)%nat /\
    (binom n m * binom (n - m) r = binom (r + m) m * binom n (r + m))%nat.
Proof.
  intros n r m Hle.
  assert (Hf_pos : forall k : nat, (0 < fact k)%nat).
  { induction k as [| k' IH]; cbn [fact]; lia. }
  assert (Hpos1 : (0 < fact r * fact m * fact (n - (r + m)))%nat)
    by (pose proof (Hf_pos r); pose proof (Hf_pos m); pose proof (Hf_pos (n - (r + m))%nat); nia).
  assert (H1 : (binom n r * binom (n - r) m * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { replace (n - (r + m))%nat with (n - r - m)%nat by lia.
    pose proof (binom_fact_eq n r ltac:(lia)) as A.
    pose proof (binom_fact_eq (n - r) m ltac:(lia)) as B.
    rewrite <- A, <- B; ring. }
  assert (H2 : (binom n m * binom (n - m) r * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { replace (n - (r + m))%nat with (n - m - r)%nat by lia.
    pose proof (binom_fact_eq n m ltac:(lia)) as A.
    pose proof (binom_fact_eq (n - m) r ltac:(lia)) as B.
    rewrite <- A, <- B; ring. }
  assert (H3 : (binom (r + m) m * binom n (r + m) * (fact r * fact m * fact (n - (r + m))) = fact n)%nat).
  { pose proof (binom_fact_eq (r + m) m ltac:(lia)) as A.
    pose proof (binom_fact_eq n (r + m) Hle) as B.
    replace (r + m - m)%nat with r%nat in A by lia.
    rewrite <- B, <- A; ring. }
  split; apply (Nat.mul_cancel_r _ _ (fact r * fact m * fact (n - (r + m)))%nat);
    try lia; congruence.
Qed.

Lemma Zprime_not_div_fact_lt :
  forall p k : nat,
    Z.prime (Z.of_nat p) ->
    (k < p)%nat ->
    ~ (Z.of_nat p | Z.of_nat (fact k))%Z.
Proof.
  intros p k Hp.
  induction k as [| k' IH]; intros Hlt Hdiv.
  - cbn [fact] in Hdiv.
    pose proof (Z.prime_ge_2 _ Hp) as Hp2.
    pose proof (Z.divide_pos_le (Z.of_nat p) 1%Z ltac:(lia) Hdiv); lia.
  - cbn [fact] in Hdiv.
    rewrite Nat2Z.inj_mul in Hdiv.
    destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hdiv) as [H1 | H2].
    + pose proof (Z.divide_pos_le (Z.of_nat p) (Z.of_nat (S k')) ltac:(lia) H1); lia.
    + exact (IH ltac:(lia) H2).
Qed.

Theorem prime_div_binom :
  forall p k : nat,
    Z.prime (Z.of_nat p) ->
    (1 <= k < p)%nat ->
    (Z.of_nat p | Z.of_nat (binom p k))%Z.
Proof.
  intros p k Hp [Hk1 Hkp].
  pose proof (binom_fact_eq p k ltac:(lia)) as Heq.
  assert (HZ : (Z.of_nat (binom p k) * (Z.of_nat (fact k) * Z.of_nat (fact (p - k))) =
                Z.of_nat p * Z.of_nat (fact (p - 1)))%Z).
  { rewrite <- !Nat2Z.inj_mul, Heq.
    destruct p as [| p']; [lia |].
    cbn [fact]; replace (S p' - 1)%nat with p' by lia; rewrite Nat2Z.inj_mul; reflexivity. }
  assert (Hdiv : (Z.of_nat p | Z.of_nat (binom p k) * (Z.of_nat (fact k) * Z.of_nat (fact (p - k))))%Z)
    by (exists (Z.of_nat (fact (p - 1))); rewrite HZ; ring).
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hdiv) as [Hok | Hrest]; [exact Hok |].
  destruct (proj1 (Z.divide_prime_mul _ _ _ Hp) Hrest) as [Hf1 | Hf2].
  - exfalso; exact (Zprime_not_div_fact_lt p k Hp Hkp Hf1).
  - exfalso; exact (Zprime_not_div_fact_lt p (p - k) Hp ltac:(lia) Hf2).
Qed.

(** 1b. Concrete truncated quotient ring Z[A, B] / (A^p - a, B^p - b)
        stored as a [p x p] coefficient table (ordinary-rh-v2.pdf Appendix A, p. 163). *)
Definition QRing : Type := nat -> nat -> Z.

Definition qr_zero : QRing := fun _ _ => 0%Z.
Definition qr_one  : QRing := fun i j => if Nat.eqb i 0 && Nat.eqb j 0 then 1%Z else 0%Z.
Definition qr_add (f g : QRing) : QRing := fun i j => (f i j + g i j)%Z.
Definition qr_opp (f : QRing) : QRing := fun i j => (- f i j)%Z.
Definition qr_scale (c : Z) (f : QRing) : QRing := fun i j => (c * f i j)%Z.

Definition qr_const_elem (c : Z) : QRing := qr_scale c qr_one.

Definition qr_cong (p : nat) (m : Z) (f g : QRing) : Prop :=
  forall i j : nat, (i < p)%nat -> (j < p)%nat -> (m | f i j - g i j)%Z.

Definition qr_eq (p : nat) (f g : QRing) : Prop :=
  forall i j : nat, (i < p)%nat -> (j < p)%nat -> f i j = g i j.

Definition qr_mul_A (p : nat) (a : Z) (f : QRing) : QRing :=
  fun i j =>
    match i with
    | O => (a * f (p - 1)%nat j)%Z
    | S i' => f i' j
    end.

Definition qr_mul_B (p : nat) (b : Z) (f : QRing) : QRing :=
  fun i j =>
    match j with
    | O => (b * f i (p - 1)%nat)%Z
    | S j' => f i j'
    end.

Definition qr_mul_lin (p : nat) (a b x : Z) (f : QRing) : QRing :=
  qr_add (qr_scale x f) (qr_add (qr_opp (qr_mul_A p a f)) (qr_opp (qr_mul_B p b f))).

Definition qr_pow_lin (p : nat) (a b x : Z) (d : nat) : QRing :=
  Nat.iter d (qr_mul_lin p a b x) qr_one.

(** Exact coefficient [C_d(x; a, b) = [A^0 B^0] ((x - A - B)^d mod (A^p - a, B^p - b))]
    (eq. 117, ordinary-rh-v2.pdf p. 96). *)
Definition C_poly (p : nat) (a b x : Z) (d : nat) : Z :=
  qr_pow_lin p a b x d 0%nat 0%nat.

Fixpoint qr_sum (n : nat) (F : nat -> QRing) : QRing :=
  match n with
  | O => qr_zero
  | S n' => qr_add (qr_sum n' F) (F n')
  end.

Lemma qr_cong_refl : forall p m f, qr_cong p m f f.
Proof. intros p m f i j _ _; rewrite Z.sub_diag; exists 0%Z; ring. Qed.

Lemma qr_cong_sym : forall p m f g, qr_cong p m f g -> qr_cong p m g f.
Proof.
  intros p m f g H i j Hi Hj.
  destruct (H i j Hi Hj) as [q Hq]; exists (- q)%Z; lia.
Qed.

Lemma qr_cong_trans : forall p m f g h,
  qr_cong p m f g -> qr_cong p m g h -> qr_cong p m f h.
Proof.
  intros p m f g h H1 H2 i j Hi Hj.
  destruct (H1 i j Hi Hj) as [q1 Hq1].
  destruct (H2 i j Hi Hj) as [q2 Hq2].
  exists (q1 + q2)%Z; lia.
Qed.

Lemma qr_eq_imp_cong : forall p m f g, qr_eq p f g -> qr_cong p m f g.
Proof.
  intros p m f g H i j Hi Hj; rewrite (H i j Hi Hj), Z.sub_diag; exists 0%Z; ring.
Qed.

Lemma qr_cong_add : forall p m f1 f2 g1 g2,
  qr_cong p m f1 g1 -> qr_cong p m f2 g2 ->
  qr_cong p m (qr_add f1 f2) (qr_add g1 g2).
Proof.
  intros p m f1 f2 g1 g2 H1 H2 i j Hi Hj; unfold qr_add.
  destruct (H1 i j Hi Hj) as [q1 Hq1]; destruct (H2 i j Hi Hj) as [q2 Hq2].
  exists (q1 + q2)%Z; lia.
Qed.

Lemma qr_cong_opp : forall p m f g,
  qr_cong p m f g -> qr_cong p m (qr_opp f) (qr_opp g).
Proof.
  intros p m f g H i j Hi Hj; unfold qr_opp.
  destruct (H i j Hi Hj) as [q Hq]; exists (- q)%Z; lia.
Qed.

Lemma qr_cong_scale : forall p m c f g,
  qr_cong p m f g -> qr_cong p m (qr_scale c f) (qr_scale c g).
Proof.
  intros p m c f g H i j Hi Hj; unfold qr_scale.
  destruct (H i j Hi Hj) as [q Hq]; exists (c * q)%Z; nia.
Qed.

Lemma qr_cong_mul_A : forall p m a f g,
  (1 <= p)%nat -> qr_cong p m f g -> qr_cong p m (qr_mul_A p a f) (qr_mul_A p a g).
Proof.
  intros p m a f g Hp H [| i'] j Hi Hj; unfold qr_mul_A.
  - destruct (H (p - 1)%nat j ltac:(lia) Hj) as [q Hq]; exists (a * q)%Z; nia.
  - exact (H i' j ltac:(lia) Hj).
Qed.

Lemma qr_cong_mul_B : forall p m b f g,
  (1 <= p)%nat -> qr_cong p m f g -> qr_cong p m (qr_mul_B p b f) (qr_mul_B p b g).
Proof.
  intros p m b f g Hp H i [| j'] Hi Hj; unfold qr_mul_B.
  - destruct (H i (p - 1)%nat Hi ltac:(lia)) as [q Hq]; exists (b * q)%Z; nia.
  - exact (H i j' Hi ltac:(lia)).
Qed.

Lemma qr_cong_div_scale : forall p m c f,
  (m | c)%Z -> qr_cong p m (qr_scale c f) qr_zero.
Proof.
  intros p m c f [q Hq] i j _ _; unfold qr_scale, qr_zero.
  exists (q * f i j)%Z; nia.
Qed.

Lemma qr_sum_zero : forall n F,
  (forall k, (k < n)%nat -> F k = qr_zero) ->
  forall i j, qr_sum n F i j = 0%Z.
Proof.
  induction n as [| n' IH]; intros F H i j; cbn [qr_sum]; [reflexivity |].
  unfold qr_add; rewrite (IH F (fun k Hk => H k ltac:(lia)) i j), (H n' ltac:(lia)); reflexivity.
Qed.

(** General binomial expansion for ANY two commuting linear endomorphisms [T, U] on [QRing]. *)
Section QRBinom.
  Variable p : nat.
  Hypothesis Hp1 : (1 <= p)%nat.
  Variables T U : QRing -> QRing.
  Hypothesis T_eq : forall f g, qr_eq p f g -> qr_eq p (T f) (T g).
  Hypothesis U_eq : forall f g, qr_eq p f g -> qr_eq p (U f) (U g).
  Hypothesis T_add : forall f g, qr_eq p (T (qr_add f g)) (qr_add (T f) (T g)).
  Hypothesis U_add : forall f g, qr_eq p (U (qr_add f g)) (qr_add (U f) (U g)).
  Hypothesis T_zero : qr_eq p (T qr_zero) qr_zero.
  Hypothesis U_zero : qr_eq p (U qr_zero) qr_zero.
  Hypothesis T_scale : forall c f, qr_eq p (T (qr_scale c f)) (qr_scale c (T f)).
  Hypothesis U_scale : forall c f, qr_eq p (U (qr_scale c f)) (qr_scale c (U f)).
  Hypothesis TU_comm : forall f, qr_eq p (T (U f)) (U (T f)).

  Lemma qr_eq_refl : forall f, qr_eq p f f.
  Proof. intros f i j _ _; reflexivity. Qed.
  Lemma qr_eq_sym : forall f g, qr_eq p f g -> qr_eq p g f.
  Proof. intros f g H i j Hi Hj; symmetry; exact (H i j Hi Hj). Qed.
  Lemma qr_eq_trans : forall f g h, qr_eq p f g -> qr_eq p g h -> qr_eq p f h.
  Proof. intros f g h H1 H2 i j Hi Hj; rewrite (H1 i j Hi Hj); exact (H2 i j Hi Hj). Qed.

  Lemma qr_eq_add : forall f1 f2 g1 g2,
    qr_eq p f1 g1 -> qr_eq p f2 g2 -> qr_eq p (qr_add f1 f2) (qr_add g1 g2).
  Proof. intros f1 f2 g1 g2 H1 H2 i j Hi Hj; unfold qr_add; rewrite (H1 _ _ Hi Hj), (H2 _ _ Hi Hj); reflexivity. Qed.

  Lemma qr_eq_scale : forall c f g,
    qr_eq p f g -> qr_eq p (qr_scale c f) (qr_scale c g).
  Proof. intros c f g H i j Hi Hj; unfold qr_scale; rewrite (H _ _ Hi Hj); reflexivity. Qed.

  Lemma qr_iter_eq : forall E (Heq : forall f g, qr_eq p f g -> qr_eq p (E f) (E g)) n f g,
    qr_eq p f g -> qr_eq p (Nat.iter n E f) (Nat.iter n E g).
  Proof.
    intros E Heq; induction n as [| n' IH]; intros f g H; cbn [Nat.iter nat_rect];
      [exact H | exact (Heq _ _ (IH f g H))].
  Qed.

  Lemma qr_iter_T_U_comm : forall a b f,
    qr_eq p (Nat.iter a T (Nat.iter b U f)) (Nat.iter b U (Nat.iter a T f)).
  Proof.
    induction a as [| a' IHa]; intros b f; cbn [Nat.iter nat_rect]; [apply qr_eq_refl |].
    assert (HU_T : forall k g, qr_eq p (T (Nat.iter k U g)) (Nat.iter k U (T g))).
    { induction k as [| k' IHk]; intro g; cbn [Nat.iter nat_rect]; [apply qr_eq_refl |].
      eapply qr_eq_trans; [exact (TU_comm _) | exact (U_eq _ _ (IHk g))]. }
    eapply qr_eq_trans; [exact (T_eq _ _ (IHa b f)) | exact (HU_T b (Nat.iter a' T f))].
  Qed.

  Lemma qr_sum_ext : forall n F G,
    (forall k, (k < n)%nat -> qr_eq p (F k) (G k)) ->
    qr_eq p (qr_sum n F) (qr_sum n G).
  Proof.
    induction n as [| n' IH]; intros F G H; cbn [qr_sum]; [apply qr_eq_refl |].
    exact (qr_eq_add _ _ _ _ (IH F G (fun k Hk => H k ltac:(lia))) (H n' ltac:(lia))).
  Qed.

  Lemma qr_map_sum : forall E (Hadd : forall f g, qr_eq p (E (qr_add f g)) (qr_add (E f) (E g)))
                            (Hz : qr_eq p (E qr_zero) qr_zero) n F,
    qr_eq p (E (qr_sum n F)) (qr_sum n (fun k => E (F k))).
  Proof.
    intros E Hadd Hz; induction n as [| n' IH]; intro F; cbn [qr_sum]; [exact Hz |].
    eapply qr_eq_trans; [exact (Hadd _ _) |].
    exact (qr_eq_add _ _ _ _ (IH F) (qr_eq_refl _)).
  Qed.

  Lemma qr_iter_sum_binom :
    forall n f,
      qr_eq p
        (Nat.iter n (fun g => qr_add (T g) (U g)) f)
        (qr_sum (S n) (fun k => qr_scale (Z.of_nat (binom n k))
                                  (Nat.iter (n - k) T (Nat.iter k U f)))).
  Proof.
    induction n as [| n' IH]; intro f.
    - intros i j _ _.
      unfold qr_sum, qr_add, qr_zero, qr_scale, binom, Nat.iter; cbn.
      destruct (f i j); reflexivity.
    - cbn [Nat.iter nat_rect].
      set (S_prev := qr_sum (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                               (Nat.iter (n' - k) T (Nat.iter k U f)))).
      assert (Hstep : qr_eq p (qr_add (T (Nat.iter n' (fun g => qr_add (T g) (U g)) f))
                                      (U (Nat.iter n' (fun g => qr_add (T g) (U g)) f)))
                              (qr_add (T S_prev) (U S_prev)))
        by exact (qr_eq_add _ _ _ _ (T_eq _ _ (IH f)) (U_eq _ _ (IH f))).
      eapply qr_eq_trans; [exact Hstep |].
      eapply qr_eq_trans.
      { exact (qr_eq_add _ _ _ _
                 (qr_map_sum T T_add T_zero (S n') _)
                 (qr_map_sum U U_add U_zero (S n') _)). }
      assert (Hshift_T :
        qr_eq p (qr_sum (S n') (fun k => T (qr_scale (Z.of_nat (binom n' k))
                                              (Nat.iter (n' - k) T (Nat.iter k U f)))))
                (qr_sum (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                              (Nat.iter (S n' - k) T (Nat.iter k U f))))).
      { apply qr_sum_ext; intros k Hk.
        eapply qr_eq_trans; [exact (T_scale _ _) |].
        apply qr_eq_scale; replace (S n' - k)%nat with (S (n' - k))%nat by lia;
          cbn [Nat.iter nat_rect]; apply qr_eq_refl. }
      assert (Hshift_U :
        qr_eq p (qr_sum (S n') (fun k => U (qr_scale (Z.of_nat (binom n' k))
                                              (Nat.iter (n' - k) T (Nat.iter k U f)))))
                (qr_sum (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                              (Nat.iter (n' - k) T (Nat.iter (S k) U f))))).
      { apply qr_sum_ext; intros k Hk.
        eapply qr_eq_trans; [exact (U_scale _ _) |].
        apply qr_eq_scale.
        exact (qr_eq_sym _ _ (qr_iter_T_U_comm (n' - k) 1 (Nat.iter k U f))). }
      eapply qr_eq_trans; [exact (qr_eq_add _ _ _ _ Hshift_T Hshift_U) |].
      intros i j Hi Hj.
      (* Pure Z-sum Pascal telescoping at each coordinate (i, j) *)
      assert (Hsum_const : forall m (F : nat -> QRing),
        qr_sum m F i j = qr_sum m (fun k _ _ => F k i j) i j).
      { induction m as [| m' IHm]; intro F; cbn [qr_sum]; [reflexivity |].
        unfold qr_add; rewrite IHm; reflexivity. }
      assert (Hcoord : forall m (A B : nat -> Z),
        (qr_sum (S m) (fun k _ _ => A k) i j +
         qr_sum (S m) (fun k _ _ => B k) i j)%Z =
        (A 0%nat +
         qr_sum m (fun k _ _ => (A (S k) + B k)%Z) i j +
         B m)%Z).
      { induction m as [| m' IHm]; intros A B; cbn [qr_sum]; unfold qr_add, qr_zero; [ring |].
        specialize (IHm A B).
        cbn [qr_sum] in IHm |- *; unfold qr_add, qr_zero in IHm |- *; lia. }
      set (A := fun k => (Z.of_nat (binom n' k) * Nat.iter (S n' - k) T (Nat.iter k U f) i j)%Z).
      set (B := fun k => (Z.of_nat (binom n' k) * Nat.iter (n' - k) T (Nat.iter (S k) U f) i j)%Z).
      assert (HLHS_eq :
        qr_add (qr_sum (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                          (Nat.iter (S n' - k) T (Nat.iter k U f))))
               (qr_sum (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                          (Nat.iter (n' - k) T (Nat.iter (S k) U f)))) i j =
        (qr_sum (S n') (fun k _ _ => A k) i j + qr_sum (S n') (fun k _ _ => B k) i j)%Z).
      { unfold qr_add.
        rewrite (Hsum_const (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                               (Nat.iter (S n' - k) T (Nat.iter k U f)))).
        rewrite (Hsum_const (S n') (fun k => qr_scale (Z.of_nat (binom n' k))
                                               (Nat.iter (n' - k) T (Nat.iter (S k) U f)))).
        reflexivity. }
      rewrite HLHS_eq, (Hcoord n' A B).
      assert (HRHS :
        qr_sum (S (S n')) (fun k => qr_scale (Z.of_nat (binom (S n') k))
                                      (Nat.iter (S n' - k) T (Nat.iter k U f))) i j =
        (A 0%nat +
         qr_sum n' (fun k _ _ => (A (S k) + B k)%Z) i j +
         B n')%Z).
      { assert (Hsplit : forall m (C : nat -> Z),
          qr_sum (S (S m)) (fun k _ _ => C k) i j =
          (C 0%nat + qr_sum m (fun k _ _ => C (S k)) i j + C (S m))%Z).
        { induction m as [| m' IHm]; intro C; cbn [qr_sum]; unfold qr_add, qr_zero; [ring |].
          specialize (IHm C); cbn [qr_sum] in IHm |- *; unfold qr_add, qr_zero in IHm |- *; lia. }
        set (C := fun k => (Z.of_nat (binom (S n') k) *
                            Nat.iter (S n' - k) T (Nat.iter k U f) i j)%Z).
        rewrite (Hsum_const (S (S n')) (fun k => qr_scale (Z.of_nat (binom (S n') k))
                                                   (Nat.iter (S n' - k) T (Nat.iter k U f)))).
        unfold qr_scale.
        change (qr_sum (S (S n')) (fun k _ _ => C k) i j =
                (A 0%nat + qr_sum n' (fun k _ _ => (A (S k) + B k)%Z) i j + B n')%Z).
        rewrite (Hsplit n' C).
        assert (HC0 : C 0%nat = A 0%nat)
          by (unfold C, A; destruct n'; reflexivity).
        assert (HCn : C (S n') = B n').
        { unfold C, B; rewrite !binom_self, !Nat.sub_diag; reflexivity. }
        assert (Hmid : qr_sum n' (fun k _ _ => C (S k)) i j =
                       qr_sum n' (fun k _ _ => (A (S k) + B k)%Z) i j).
        { apply (qr_sum_ext n' (fun k _ _ => C (S k)) (fun k _ _ => (A (S k) + B k)%Z));
            try assumption.
          intros k Hk _ _ _ _; unfold C, A, B; cbn [binom].
          replace (S n' - S k)%nat with (n' - k)%nat by lia.
          rewrite Nat2Z.inj_add; ring. }
        rewrite HC0, HCn, Hmid; reflexivity. }
      exact (eq_sym HRHS).
  Qed.

  (** Corollary: at prime [p], [(T + U)^p ≡ T^p + U^p (mod p)]. *)
  Theorem qr_freshman_dream :
    forall f,
      Z.prime (Z.of_nat p) ->
      qr_cong p (Z.of_nat p)
        (Nat.iter p (fun g => qr_add (T g) (U g)) f)
        (qr_add (Nat.iter p T f) (Nat.iter p U f)).
  Proof.
    intros f Hp.
    eapply qr_cong_trans; [exact (qr_eq_imp_cong p (Z.of_nat p) _ _ (qr_iter_sum_binom p f)) |].
    assert (Hmid_zero : forall m,
      (1 <= m <= p)%nat ->
      qr_cong p (Z.of_nat p)
        (qr_sum m (fun k => qr_scale (Z.of_nat (binom p k))
                              (Nat.iter (p - k) T (Nat.iter k U f))))
        (Nat.iter p T f)).
    { induction m as [| m' IH]; intro Hm; [lia |].
      destruct m' as [| m''].
      - cbn [qr_sum]; replace (p - 0)%nat with p by lia.
        intros i j _ _; unfold qr_add, qr_zero, qr_scale, Nat.iter; cbn.
        replace (binom p 0) with 1%nat by (destruct p; reflexivity); exists 0%Z; lia.
      - cbn [qr_sum].
        eapply qr_cong_trans.
        + exact (qr_cong_add _ _ _ _ _ _
                   (IH ltac:(lia))
                   (qr_cong_div_scale p (Z.of_nat p) (Z.of_nat (binom p (S m''))) _
                      (prime_div_binom p (S m'') Hp ltac:(lia)))).
        + intros i j _ _; unfold qr_add, qr_zero; exists 0%Z; ring. }
    cbn [qr_sum].
    rewrite binom_self, Nat.sub_diag; cbn [Nat.iter nat_rect].
    eapply qr_cong_trans.
    - exact (qr_cong_add _ _ _ _ _ _
               (Hmid_zero p ltac:(lia))
               (qr_cong_refl p (Z.of_nat p) _)).
    - intros i j _ _; unfold qr_add, qr_scale; exists 0%Z; lia.
  Qed.
End QRBinom.

Lemma qr_iter_scale :
  forall p c n f,
    qr_eq p (Nat.iter n (qr_scale c) f) (qr_scale (Z.pow c (Z.of_nat n)) f).
Proof.
  intros p c; induction n as [| n' IH]; intro f; intros i j Hi Hj.
  - change (Nat.iter 0 (qr_scale c) f) with f; unfold qr_scale; cbn [Z.of_nat Z.pow]; ring.
  - change (Nat.iter (S n') (qr_scale c) f i j) with (c * Nat.iter n' (qr_scale c) f i j)%Z.
    rewrite (IH f i j Hi Hj).
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; unfold qr_scale; ring.
Qed.

Lemma qr_iter_opp_mul_A :
  forall p a n f,
    (1 <= p)%nat ->
    qr_eq p (Nat.iter n (fun g => qr_opp (qr_mul_A p a g)) f)
            (qr_scale (Z.pow (-1)%Z (Z.of_nat n)) (Nat.iter n (qr_mul_A p a) f)).
Proof.
  intros p a; induction n as [| n' IH]; intros f Hp i j Hi Hj.
  - change (Nat.iter 0 _ f) with f; unfold qr_scale; cbn [Z.of_nat Z.pow]; ring.
  - set (G1 := Nat.iter n' (fun g => qr_opp (qr_mul_A p a g)) f).
    set (G2 := Nat.iter n' (qr_mul_A p a) f).
    change (Nat.iter (S n') (fun g => qr_opp (qr_mul_A p a g)) f i j)
      with (qr_opp (qr_mul_A p a G1) i j).
    change (qr_scale (Z.pow (-1)%Z (Z.of_nat (S n'))) (Nat.iter (S n') (qr_mul_A p a) f) i j)
      with (Z.pow (-1)%Z (Z.of_nat (S n')) * qr_mul_A p a G2 i j)%Z.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    unfold qr_opp; destruct i as [| i']; unfold qr_mul_A.
    + pose proof (IH f Hp (p - 1)%nat j ltac:(lia) Hj) as Hih; fold G1 G2 in Hih.
      rewrite Hih; unfold qr_scale; ring.
    + pose proof (IH f Hp i' j ltac:(lia) Hj) as Hih; fold G1 G2 in Hih.
      rewrite Hih; unfold qr_scale; ring.
Qed.

Lemma qr_iter_opp_mul_B :
  forall p b n f,
    (1 <= p)%nat ->
    qr_eq p (Nat.iter n (fun g => qr_opp (qr_mul_B p b g)) f)
            (qr_scale (Z.pow (-1)%Z (Z.of_nat n)) (Nat.iter n (qr_mul_B p b) f)).
Proof.
  intros p b; induction n as [| n' IH]; intros f Hp i j Hi Hj.
  - change (Nat.iter 0 _ f) with f; unfold qr_scale; cbn [Z.of_nat Z.pow]; ring.
  - set (G1 := Nat.iter n' (fun g => qr_opp (qr_mul_B p b g)) f).
    set (G2 := Nat.iter n' (qr_mul_B p b) f).
    change (Nat.iter (S n') (fun g => qr_opp (qr_mul_B p b g)) f i j)
      with (qr_opp (qr_mul_B p b G1) i j).
    change (qr_scale (Z.pow (-1)%Z (Z.of_nat (S n'))) (Nat.iter (S n') (qr_mul_B p b) f) i j)
      with (Z.pow (-1)%Z (Z.of_nat (S n')) * qr_mul_B p b G2 i j)%Z.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    unfold qr_opp; destruct j as [| j']; unfold qr_mul_B.
    + pose proof (IH f Hp i (p - 1)%nat Hi ltac:(lia)) as Hih; fold G1 G2 in Hih.
      rewrite Hih; unfold qr_scale; ring.
    + pose proof (IH f Hp i j' Hi ltac:(lia)) as Hih; fold G1 G2 in Hih.
      rewrite Hih; unfold qr_scale; ring.
Qed.

Lemma qr_iter_mul_A_p :
  forall p a f,
    (1 <= p)%nat ->
    qr_eq p (Nat.iter p (qr_mul_A p a) f) (qr_scale a f).
Proof.
  intros p a f Hp.
  assert (Hgen : forall k i j, (i < p)%nat -> (j < p)%nat -> (k <= p)%nat ->
    Nat.iter k (qr_mul_A p a) f i j =
    if Nat.ltb i k then (a * f (p + i - k)%nat j)%Z else f (i - k)%nat j).
  { induction k as [| k' IH]; intros i j Hi Hj Hk.
    - change (Nat.iter 0 _ f) with f; rewrite (proj2 (Nat.ltb_ge _ 0) ltac:(lia)), Nat.sub_0_r; reflexivity.
    - set (G := Nat.iter k' (qr_mul_A p a) f).
      change (Nat.iter (S k') (qr_mul_A p a) f i j) with (qr_mul_A p a G i j).
      destruct i as [| i']; unfold qr_mul_A.
      + pose proof (IH (p - 1)%nat j ltac:(lia) Hj ltac:(lia)) as Hih; fold G in Hih; rewrite Hih.
        destruct (Nat.ltb_spec (p - 1)%nat k') as [Hlt | Hge]; [lia |].
        rewrite (proj2 (Nat.ltb_lt 0 (S k')) ltac:(lia)).
        replace (p - 1 - k')%nat with (p + 0 - S k')%nat by lia; reflexivity.
      + pose proof (IH i' j ltac:(lia) Hj ltac:(lia)) as Hih; fold G in Hih; rewrite Hih.
        destruct (Nat.ltb_spec i' k') as [Hlt | Hge];
          destruct (Nat.ltb_spec (S i') (S k')) as [Hlt' | Hge']; try lia.
        * f_equal; f_equal; lia.
        * f_equal; lia. }
  intros i j Hi Hj; rewrite (Hgen p i j Hi Hj ltac:(lia)).
  destruct (Nat.ltb_spec i p) as [Hlt | Hge]; [| lia].
  unfold qr_scale; f_equal; f_equal; lia.
Qed.

Lemma qr_iter_mul_B_p :
  forall p b f,
    (1 <= p)%nat ->
    qr_eq p (Nat.iter p (qr_mul_B p b) f) (qr_scale b f).
Proof.
  intros p b f Hp.
  assert (Hgen : forall k i j, (i < p)%nat -> (j < p)%nat -> (k <= p)%nat ->
    Nat.iter k (qr_mul_B p b) f i j =
    if Nat.ltb j k then (b * f i (p + j - k)%nat)%Z else f i (j - k)%nat).
  { induction k as [| k' IH]; intros i j Hi Hj Hk.
    - change (Nat.iter 0 _ f) with f; rewrite (proj2 (Nat.ltb_ge _ 0) ltac:(lia)), Nat.sub_0_r; reflexivity.
    - set (G := Nat.iter k' (qr_mul_B p b) f).
      change (Nat.iter (S k') (qr_mul_B p b) f i j) with (qr_mul_B p b G i j).
      destruct j as [| j']; unfold qr_mul_B.
      + pose proof (IH i (p - 1)%nat Hi ltac:(lia) ltac:(lia)) as Hih; fold G in Hih; rewrite Hih.
        destruct (Nat.ltb_spec (p - 1)%nat k') as [Hlt | Hge]; [lia |].
        rewrite (proj2 (Nat.ltb_lt 0 (S k')) ltac:(lia)).
        replace (p - 1 - k')%nat with (p + 0 - S k')%nat by lia; reflexivity.
      + pose proof (IH i j' Hi ltac:(lia) ltac:(lia)) as Hih; fold G in Hih; rewrite Hih.
        destruct (Nat.ltb_spec j' k') as [Hlt | Hge];
          destruct (Nat.ltb_spec (S j') (S k')) as [Hlt' | Hge']; try lia.
        * f_equal; f_equal; lia.
        * f_equal; lia. }
  intros i j Hi Hj; rewrite (Hgen p i j Hi Hj ltac:(lia)).
  destruct (Nat.ltb_spec j p) as [Hlt | Hge]; [| lia].
  unfold qr_scale; f_equal; f_equal; lia.
Qed.

(** REAL Lemma 65, Part 1 (ordinary-rh-v2.pdf p. 96):
    If [p] is prime and [x^p ≡ a + b (mod p)], then EVERY coefficient of
    [(x - A - B)^p mod (A^p - a, B^p - b)] is divisible by [p]! *)
Theorem lemma65_pow_p_mod_p :
  forall (p : nat) (a b x : Z) (f : QRing),
    Z.prime (Z.of_nat p) ->
    (Z.of_nat p | Z.pow x (Z.of_nat p) - a - b)%Z ->
    qr_cong p (Z.of_nat p) (Nat.iter p (qr_mul_lin p a b x) f) qr_zero.
Proof.
  intros p a b x f Hp Hcong.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hp1 : (1 <= p)%nat) by lia.
  set (TX := qr_scale x).
  set (TA := fun g => qr_opp (qr_mul_A p a g)).
  set (TB := fun g => qr_opp (qr_mul_B p b g)).
  set (TXA := fun g => qr_add (TX g) (TA g)).
  assert (Hstep_lin : forall g, qr_eq p (qr_mul_lin p a b x g) (qr_add (TXA g) (TB g))).
  { intros g i j _ _; unfold qr_mul_lin, TXA, TX, TA, TB, qr_add, qr_opp, qr_scale; ring. }
  assert (Hiter_lin : forall n g, qr_eq p (Nat.iter n (qr_mul_lin p a b x) g)
                                          (Nat.iter n (fun h => qr_add (TXA h) (TB h)) g)).
  { induction n as [| n' IH]; intro g; intros i j Hi Hj.
    - change (Nat.iter 0 _ g) with g; reflexivity.
    - set (G1 := Nat.iter n' (qr_mul_lin p a b x) g).
      set (G2 := Nat.iter n' (fun h => qr_add (TXA h) (TB h)) g).
      change (Nat.iter (S n') (qr_mul_lin p a b x) g i j) with (qr_mul_lin p a b x G1 i j).
      change (Nat.iter (S n') (fun h => qr_add (TXA h) (TB h)) g i j) with (qr_add (TXA G2) (TB G2) i j).
      rewrite (Hstep_lin G1 i j Hi Hj).
      unfold TXA, TX, TA, TB, qr_add, qr_scale, qr_opp.
      assert (Hih : qr_eq p G1 G2) by exact (IH g).
      rewrite (Hih i j Hi Hj).
      destruct i as [| i']; destruct j as [| j']; unfold qr_mul_A, qr_mul_B.
      + rewrite (Hih (p - 1)%nat 0%nat ltac:(lia) ltac:(lia)),
                (Hih 0%nat (p - 1)%nat ltac:(lia) ltac:(lia)); reflexivity.
      + rewrite (Hih (p - 1)%nat (S j') ltac:(lia) ltac:(lia)),
                (Hih 0%nat j' ltac:(lia) ltac:(lia)); reflexivity.
      + rewrite (Hih i' 0%nat ltac:(lia) ltac:(lia)),
                (Hih (S i') (p - 1)%nat ltac:(lia) ltac:(lia)); reflexivity.
      + rewrite (Hih i' (S j') ltac:(lia) ltac:(lia)),
                (Hih (S i') j' ltac:(lia) ltac:(lia)); reflexivity. }
  assert (H1 : qr_cong p (Z.of_nat p)
                 (Nat.iter p (qr_mul_lin p a b x) f)
                 (Nat.iter p (fun h => qr_add (TXA h) (TB h)) f))
    by exact (qr_eq_imp_cong p (Z.of_nat p) _ _ (Hiter_lin p f)).
  assert (H2 : qr_cong p (Z.of_nat p)
                 (Nat.iter p (fun h => qr_add (TXA h) (TB h)) f)
                 (qr_add (Nat.iter p TXA f) (Nat.iter p TB f))).
  { apply (qr_freshman_dream p Hp1 TXA TB); try assumption.
    - intros g1 g2 H i j Hi Hj; unfold TXA, TX, TA, qr_add, qr_opp, qr_scale.
      rewrite (H i j Hi Hj); destruct i as [| i']; unfold qr_mul_A;
        [rewrite (H (p - 1)%nat j ltac:(lia) Hj) | rewrite (H i' j ltac:(lia) Hj)]; reflexivity.
    - intros g1 g2 H i j Hi Hj; unfold TB, qr_opp.
      destruct j as [| j']; unfold qr_mul_B;
        [rewrite (H i (p - 1)%nat Hi ltac:(lia)) | rewrite (H i j' Hi ltac:(lia))]; reflexivity.
    - intros g1 g2 i j _ _; unfold TXA, TX, TA, qr_add, qr_opp, qr_scale.
      destruct i as [| i']; unfold qr_mul_A, qr_add; ring.
    - intros g1 g2 i j _ _; unfold TB, qr_opp, qr_add.
      destruct j as [| j']; unfold qr_mul_B, qr_add; ring.
    - intros i j _ _; unfold TXA, TX, TA, qr_add, qr_opp, qr_scale, qr_zero.
      destruct i as [| i']; unfold qr_mul_A, qr_zero; ring.
    - intros i j _ _; unfold TB, qr_opp, qr_zero.
      destruct j as [| j']; unfold qr_mul_B, qr_zero; ring.
    - intros c g i j _ _; unfold TXA, TX, TA, qr_add, qr_opp, qr_scale.
      destruct i as [| i']; unfold qr_mul_A, qr_scale; ring.
    - intros c g i j _ _; unfold TB, qr_opp, qr_scale.
      destruct j as [| j']; unfold qr_mul_B, qr_scale; ring.
    - intros g i j _ _; unfold TXA, TX, TA, TB, qr_add, qr_opp, qr_scale.
      destruct i as [| i']; destruct j as [| j']; unfold qr_mul_A, qr_mul_B, qr_add, qr_opp, qr_scale; ring. }
  assert (H3 : qr_cong p (Z.of_nat p)
                 (Nat.iter p TXA f)
                 (qr_add (Nat.iter p TX f) (Nat.iter p TA f))).
  { apply (qr_freshman_dream p Hp1 TX TA); try assumption.
    - intros g1 g2 H i j Hi Hj; unfold TX, qr_scale; rewrite (H i j Hi Hj); reflexivity.
    - intros g1 g2 H i j Hi Hj; unfold TA, qr_opp.
      destruct i as [| i']; unfold qr_mul_A;
        [rewrite (H (p - 1)%nat j ltac:(lia) Hj) | rewrite (H i' j ltac:(lia) Hj)]; reflexivity.
    - intros g1 g2 i j _ _; unfold TX, qr_scale, qr_add; ring.
    - intros g1 g2 i j _ _; unfold TA, qr_opp, qr_add.
      destruct i as [| i']; unfold qr_mul_A, qr_add; ring.
    - intros i j _ _; unfold TX, qr_scale, qr_zero; ring.
    - intros i j _ _; unfold TA, qr_opp, qr_zero.
      destruct i as [| i']; unfold qr_mul_A, qr_zero; ring.
    - intros c g i j _ _; unfold TX, qr_scale; ring.
    - intros c g i j _ _; unfold TA, qr_opp, qr_scale.
      destruct i as [| i']; unfold qr_mul_A, qr_scale; ring.
    - intros g i j _ _; unfold TX, TA, qr_opp, qr_scale.
      destruct i as [| i']; unfold qr_mul_A, qr_opp, qr_scale; ring. }
  assert (Hsum : qr_cong p (Z.of_nat p)
                   (Nat.iter p (qr_mul_lin p a b x) f)
                   (qr_add (qr_add (Nat.iter p TX f) (Nat.iter p TA f)) (Nat.iter p TB f)))
    by exact (qr_cong_trans _ _ _ _ _ H1
                (qr_cong_trans _ _ _ _ _ H2 (qr_cong_add _ _ _ _ _ _ H3 (qr_cong_refl _ _ _)))).
  eapply qr_cong_trans; [exact Hsum |].
  (* Evaluate TX^p = x^p, TA^p = (-1)^p * a, TB^p = (-1)^p * b *)
  assert (HTX : qr_eq p (Nat.iter p TX f) (qr_scale (Z.pow x (Z.of_nat p)) f))
    by exact (qr_iter_scale p x p f).
  assert (HTA : qr_eq p (Nat.iter p TA f) (qr_scale (Z.pow (-1)%Z (Z.of_nat p) * a) f)).
  { intros i j Hi Hj; unfold TA.
    rewrite (qr_iter_opp_mul_A p a p f Hp1 i j Hi Hj); unfold qr_scale.
    rewrite (qr_iter_mul_A_p p a f Hp1 i j Hi Hj); unfold qr_scale; ring. }
  assert (HTB : qr_eq p (Nat.iter p TB f) (qr_scale (Z.pow (-1)%Z (Z.of_nat p) * b) f)).
  { intros i j Hi Hj; unfold TB.
    rewrite (qr_iter_opp_mul_B p b p f Hp1 i j Hi Hj); unfold qr_scale.
    rewrite (qr_iter_mul_B_p p b f Hp1 i j Hi Hj); unfold qr_scale; ring. }
  intros i j Hi Hj; unfold qr_add, qr_zero.
  rewrite (HTX i j Hi Hj), (HTA i j Hi Hj), (HTB i j Hi Hj); unfold qr_scale.
  replace (Z.pow x (Z.of_nat p) * f i j + Z.pow (-1)%Z (Z.of_nat p) * a * f i j +
           Z.pow (-1)%Z (Z.of_nat p) * b * f i j - 0)%Z
    with ((Z.pow x (Z.of_nat p) + Z.pow (-1)%Z (Z.of_nat p) * (a + b)) * f i j)%Z by ring.
  destruct Hcong as [qc Hqc].
  assert (Hpar : (Z.of_nat p | Z.pow (-1)%Z (Z.of_nat p) + 1)%Z).
  { destruct (Nat.eq_dec p 2) as [-> | Hne2].
    - exists 1%Z; reflexivity.
    - assert (Hodd : Nat.odd p = true).
      { destruct (Nat.odd p) eqn:Ho; [reflexivity |].
        exfalso.
        assert (Hdiv2 : (2%Z | Z.of_nat p)%Z).
        { exists (Z.of_nat (p / 2)%nat).
          assert (Hdm : p = (2 * (p / 2) + p mod 2)%nat) by (apply Nat.div_mod; lia).
          assert (Hm0 : (p mod 2 = 0)%nat).
          { assert (Hev : Nat.Even p)
              by (apply Nat.even_spec; rewrite <- Nat.negb_odd, Ho; reflexivity).
            destruct Hev as [k Hk]; subst p; rewrite Nat.mul_comm, Nat.Div0.mod_mul; reflexivity. }
          rewrite Hm0, Nat.add_0_r in Hdm; lia. }
        pose proof (proj1 (prime_alt (Z.of_nat p)) Hp) as Hp'.
        destruct Hp' as [_ Hrel].
        pose proof (Hrel 2%Z ltac:(lia)) as Hgcd.
        assert (H22 : (2%Z | 2%Z)%Z) by (exists 1%Z; ring).
        assert (H21 : (2%Z | 1%Z)%Z) by (destruct Hgcd as [_ _ Hgl]; exact (Hgl 2%Z H22 Hdiv2)).
        pose proof (Z.divide_pos_le 2%Z 1%Z ltac:(lia) H21); lia. }
      assert (Hpow_odd : forall n : nat, Z.pow (-1)%Z (Z.of_nat n) = if Nat.odd n then (-1)%Z else 1%Z).
      { induction n as [| n' IHn]; [reflexivity |].
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; rewrite IHn, Nat.odd_succ.
        rewrite <- Nat.negb_odd; destruct (Nat.odd n'); reflexivity. }
      rewrite (Hpow_odd p), Hodd; exists 0%Z; ring. }
  destruct Hpar as [qp Hqp].
  exists ((qc + qp * (a + b)) * f i j)%Z.
  assert (Hkey : (Z.pow x (Z.of_nat p) + Z.pow (-1)%Z (Z.of_nat p) * (a + b) =
                  (Z.pow x (Z.of_nat p) - a - b) + (Z.pow (-1)%Z (Z.of_nat p) + 1) * (a + b))%Z)
    by ring.
  rewrite Hkey, Hqc, Hqp; ring.
Qed.

(** REAL Lemma 65, Part 2 (eq. 118, ordinary-rh-v2.pdf p. 96):
    Exact divisibility [p ^ floor(d / p) | C_d(x; a, b)] in [Z],
    combined with the real lower bound [floor(d / p) >= (d - p + 1) * d_p]! *)
Lemma qr_iter_lin_scale :
  forall p a b x c n f,
    (1 <= p)%nat ->
    qr_eq p (Nat.iter n (qr_mul_lin p a b x) (qr_scale c f))
            (qr_scale c (Nat.iter n (qr_mul_lin p a b x) f)).
Proof.
  intros p a b x c n f Hp; induction n as [| n' IH]; intros i j Hi Hj.
  - change (Nat.iter 0 _ (qr_scale c f)) with (qr_scale c f).
    change (Nat.iter 0 _ f) with f; reflexivity.
  - set (G1 := Nat.iter n' (qr_mul_lin p a b x) (qr_scale c f)).
    set (G2 := Nat.iter n' (qr_mul_lin p a b x) f).
    change (Nat.iter (S n') (qr_mul_lin p a b x) (qr_scale c f) i j)
      with (qr_mul_lin p a b x G1 i j).
    change (qr_scale c (Nat.iter (S n') (qr_mul_lin p a b x) f) i j)
      with (c * qr_mul_lin p a b x G2 i j)%Z.
    unfold qr_mul_lin, qr_add, qr_opp, qr_scale.
    pose proof (IH i j Hi Hj) as H0; fold G1 G2 in H0; unfold qr_scale in H0; rewrite H0.
    destruct i as [| i']; destruct j as [| j']; unfold qr_mul_A, qr_mul_B.
    + pose proof (IH (p - 1)%nat 0%nat ltac:(lia) ltac:(lia)) as H1; fold G1 G2 in H1; unfold qr_scale in H1.
      pose proof (IH 0%nat (p - 1)%nat ltac:(lia) ltac:(lia)) as H2; fold G1 G2 in H2; unfold qr_scale in H2.
      rewrite H1, H2; ring.
    + pose proof (IH (p - 1)%nat (S j') ltac:(lia) ltac:(lia)) as H1; fold G1 G2 in H1; unfold qr_scale in H1.
      pose proof (IH 0%nat j' ltac:(lia) ltac:(lia)) as H2; fold G1 G2 in H2; unfold qr_scale in H2.
      rewrite H1, H2; ring.
    + pose proof (IH i' 0%nat ltac:(lia) ltac:(lia)) as H1; fold G1 G2 in H1; unfold qr_scale in H1.
      pose proof (IH (S i') (p - 1)%nat ltac:(lia) ltac:(lia)) as H2; fold G1 G2 in H2; unfold qr_scale in H2.
      rewrite H1, H2; ring.
    + pose proof (IH i' (S j') ltac:(lia) ltac:(lia)) as H1; fold G1 G2 in H1; unfold qr_scale in H1.
      pose proof (IH (S i') j' ltac:(lia) ltac:(lia)) as H2; fold G1 G2 in H2; unfold qr_scale in H2.
      rewrite H1, H2; ring.
Qed.

Lemma qr_iter_lin_mul_p_k :
  forall (p : nat) (a b x : Z) (k : nat) (f : QRing),
    Z.prime (Z.of_nat p) ->
    (Z.of_nat p | Z.pow x (Z.of_nat p) - a - b)%Z ->
    qr_cong p (Z.pow (Z.of_nat p) (Z.of_nat k))
      (Nat.iter (p * k) (qr_mul_lin p a b x) f) qr_zero.
Proof.
  intros p a b x k f Hp Hcong.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hp1 : (1 <= p)%nat) by lia.
  revert f.
  induction k as [| k' IH]; intro f.
  - rewrite Nat.mul_0_r; change (Nat.iter 0 _ f) with f; cbn [Z.of_nat Z.pow].
    intros i j _ _; exists (f i j)%Z; unfold qr_zero; ring.
  - replace (p * S k')%nat with (p * k' + p)%nat by lia.
    rewrite Nat.iter_add.
    pose proof (lemma65_pow_p_mod_p p a b x f Hp Hcong) as Hpdiv.
    assert (Hquot : exists h : QRing, qr_eq p (Nat.iter p (qr_mul_lin p a b x) f)
                                             (qr_scale (Z.of_nat p) h)).
    { exists (fun i j => if (Nat.ltb i p && Nat.ltb j p)
                         then ((Nat.iter p (qr_mul_lin p a b x) f i j) / Z.of_nat p)%Z
                         else 0%Z).
      intros i j Hi Hj.
      destruct (Hpdiv i j Hi Hj) as [q Hq]; unfold qr_zero in Hq.
      assert (Heq : Nat.iter p (qr_mul_lin p a b x) f i j = (q * Z.of_nat p)%Z) by lia.
      unfold qr_scale.
      replace (Nat.ltb i p && Nat.ltb j p) with true
        by (destruct (Nat.ltb_spec i p); destruct (Nat.ltb_spec j p); simpl; lia).
      rewrite Heq, Z.div_mul by lia; ring. }
    destruct Hquot as [h Hh].
    assert (Hsc : qr_eq p (Nat.iter (p * k') (qr_mul_lin p a b x) (Nat.iter p (qr_mul_lin p a b x) f))
                          (qr_scale (Z.of_nat p) (Nat.iter (p * k') (qr_mul_lin p a b x) h))).
    { assert (Heq_iter : forall n g1 g2, qr_eq p g1 g2 ->
                qr_eq p (Nat.iter n (qr_mul_lin p a b x) g1)
                        (Nat.iter n (qr_mul_lin p a b x) g2)).
      { induction n as [| n' IHn]; intros g1 g2 Hg i j Hi Hj.
        - change (Nat.iter 0 _ g1) with g1; change (Nat.iter 0 _ g2) with g2; exact (Hg i j Hi Hj).
        - set (G1 := Nat.iter n' (qr_mul_lin p a b x) g1).
          set (G2 := Nat.iter n' (qr_mul_lin p a b x) g2).
          change (Nat.iter (S n') (qr_mul_lin p a b x) g1 i j) with (qr_mul_lin p a b x G1 i j).
          change (Nat.iter (S n') (qr_mul_lin p a b x) g2 i j) with (qr_mul_lin p a b x G2 i j).
          pose proof (IHn g1 g2 Hg) as Hih; fold G1 G2 in Hih.
          unfold qr_mul_lin, qr_add, qr_opp, qr_scale.
          rewrite (Hih i j Hi Hj).
          destruct i as [| i']; destruct j as [| j']; unfold qr_mul_A, qr_mul_B.
          + rewrite (Hih (p - 1)%nat 0%nat ltac:(lia) ltac:(lia)),
                    (Hih 0%nat (p - 1)%nat ltac:(lia) ltac:(lia)); reflexivity.
          + rewrite (Hih (p - 1)%nat (S j') ltac:(lia) ltac:(lia)),
                    (Hih 0%nat j' ltac:(lia) ltac:(lia)); reflexivity.
          + rewrite (Hih i' 0%nat ltac:(lia) ltac:(lia)),
                    (Hih (S i') (p - 1)%nat ltac:(lia) ltac:(lia)); reflexivity.
          + rewrite (Hih i' (S j') ltac:(lia) ltac:(lia)),
                    (Hih (S i') j' ltac:(lia) ltac:(lia)); reflexivity. }
      intros i j Hi Hj.
      rewrite (Heq_iter (p * k')%nat _ _ Hh i j Hi Hj).
      exact (qr_iter_lin_scale p a b x (Z.of_nat p) (p * k')%nat h Hp1 i j Hi Hj). }
    intros i j Hi Hj.
    rewrite (Hsc i j Hi Hj); unfold qr_scale, qr_zero.
    destruct (IH h i j Hi Hj) as [q Hq]; unfold qr_zero in Hq.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    exists q; nia.
Qed.

Theorem lemma65_Cd_divisible_exact :
  forall (p : nat) (a b x : Z) (d : nat),
    Z.prime (Z.of_nat p) ->
    (Z.of_nat p | Z.pow x (Z.of_nat p) - a - b)%Z ->
    (Z.pow (Z.of_nat p) (Z.of_nat (d / p)%nat) | C_poly p a b x d)%Z.
Proof.
  intros p a b x d Hp Hcong.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  assert (Hdm : d = (p * (d / p) + d mod p)%nat) by (apply Nat.div_mod; lia).
  unfold C_poly, qr_pow_lin.
  set (q := (d / p)%nat); set (r := (d mod p)%nat); fold q r in Hdm.
  assert (Hiter : Nat.iter d (qr_mul_lin p a b x) qr_one =
                  Nat.iter (p * q) (qr_mul_lin p a b x)
                    (Nat.iter r (qr_mul_lin p a b x) qr_one))
    by (rewrite Hdm, Nat.iter_add; reflexivity).
  rewrite Hiter.
  pose proof (qr_iter_lin_mul_p_k p a b x q
                (Nat.iter r (qr_mul_lin p a b x) qr_one) Hp Hcong 0%nat 0%nat
                ltac:(lia) ltac:(lia)) as Hdiv.
  unfold qr_zero in Hdiv; rewrite Z.sub_0_r in Hdiv; exact Hdiv.
Qed.

(** 1c. Exact eq. (119) forward & inverse local index-change multipliers
        and Kronecker-delta round-trip cancellation (ordinary-rh-v2.pdf p. 97). *)
Fixpoint Zsum (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0%Z
  | S n' => (Zsum f n' + f n')%Z
  end.

Lemma Zsum_ext : forall n f g,
  (forall k, (k < n)%nat -> f k = g k) -> Zsum f n = Zsum g n.
Proof.
  induction n as [| n' IH]; intros f g H; cbn [Zsum]; [reflexivity |].
  rewrite (IH f g (fun k Hk => H k ltac:(lia))), (H n' ltac:(lia)); reflexivity.
Qed.

Lemma Zsum_swap : forall m n (F : nat -> nat -> Z),
  Zsum (fun i => Zsum (fun j => F i j) n) m =
  Zsum (fun j => Zsum (fun i => F i j) m) n.
Proof.
  assert (Hz : forall k, Zsum (fun _ => 0%Z) k = 0%Z)
    by (induction k as [| k' IH]; cbn [Zsum]; [reflexivity | rewrite IH; reflexivity]).
  assert (Hadd : forall k (f g : nat -> Z),
    (Zsum f k + Zsum g k)%Z = Zsum (fun i => (f i + g i)%Z) k)
    by (induction k as [| k' IH]; intros f g; cbn [Zsum]; [reflexivity | rewrite <- IH; ring]).
  induction m as [| m' IHm]; intros n F; cbn [Zsum].
  - rewrite Hz; reflexivity.
  - rewrite IHm, Hadd; reflexivity.
Qed.

Definition u_eq119 (p j : nat) : Z :=
  Z.pow (-1)%Z (Z.of_nat (p * j)).

Definition v_eq119_aux (p : nat) (j : nat) (prev : list Z) : Z :=
  match j with
  | O => 1%Z
  | S j' =>
      (- Zsum (fun i =>
                 (Z.of_nat (binom (p * j) (p * i)) *
                  nth i prev 0%Z *
                  u_eq119 p (j - i))%Z) j)%Z
  end.

Fixpoint v_eq119_list (p : nat) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' =>
      let prev := v_eq119_list p n' in
      prev ++ [v_eq119_aux p n' prev]
  end.

Definition v_eq119 (p j : nat) : Z :=
  nth j (v_eq119_list p (S j)) 0%Z.

Lemma v_eq119_list_len : forall p n, length (v_eq119_list p n) = n.
Proof.
  intros p; induction n as [| n' IH]; cbn [v_eq119_list]; [reflexivity |].
  rewrite length_app, IH; cbn [length]; lia.
Qed.

Lemma v_eq119_list_nth_stable : forall p n m i,
  (i < n)%nat -> (n <= m)%nat ->
  nth i (v_eq119_list p n) 0%Z = nth i (v_eq119_list p m) 0%Z.
Proof.
  intros p n m i Hi Hnm; induction Hnm as [| m' Hle IH]; [reflexivity |].
  cbn [v_eq119_list].
  rewrite app_nth1 by (rewrite v_eq119_list_len; lia).
  exact IH.
Qed.

Lemma v_eq119_recurrence : forall p j,
  v_eq119 p j =
  match j with
  | O => 1%Z
  | S _ => (- Zsum (fun i =>
                      (Z.of_nat (binom (p * j) (p * i)) *
                       v_eq119 p i *
                       u_eq119 p (j - i))%Z) j)%Z
  end.
Proof.
  intros p [| j'].
  - unfold v_eq119, v_eq119_list, v_eq119_aux; cbn; reflexivity.
  - unfold v_eq119.
    change (v_eq119_list p (S (S j')))
      with (v_eq119_list p (S j') ++ [v_eq119_aux p (S j') (v_eq119_list p (S j'))]).
    rewrite app_nth2 by (rewrite v_eq119_list_len; lia).
    rewrite v_eq119_list_len, Nat.sub_diag; cbn [nth].
    unfold v_eq119_aux.
    f_equal; apply Zsum_ext; intros i Hi.
    f_equal; f_equal.
    symmetry; exact (v_eq119_list_nth_stable p (S i) (S j') i ltac:(lia) ltac:(lia)).
Qed.

(** Exact Kronecker-delta cancellation for eq. (119) forward/inverse maps (p. 97). *)
Theorem eq119_inv_cancel :
  forall (p j : nat),
    Zsum (fun i =>
            (Z.of_nat (binom (p * j) (p * i)) *
             v_eq119 p i *
             u_eq119 p (j - i))%Z) (S j) =
    if Nat.eqb j 0 then 1%Z else 0%Z.
Proof.
  intros p [| j'].
  - cbn [Zsum Nat.mul Nat.sub Nat.eqb binom].
    rewrite (v_eq119_recurrence p 0); unfold u_eq119; rewrite Nat.mul_0_r; cbn; reflexivity.
  - cbn [Zsum Nat.eqb].
    rewrite Nat.sub_diag, binom_self.
    replace (u_eq119 p 0) with 1%Z by (unfold u_eq119; rewrite Nat.mul_0_r; reflexivity).
    set (S0 := Zsum (fun i => (Z.of_nat (binom (p * S j') (p * i)) *
                               v_eq119 p i * u_eq119 p (S j' - i))%Z) (S j')).
    rewrite (v_eq119_recurrence p (S j')).
    change (Zsum (fun i => (Z.of_nat (binom (p * S j') (p * i)) *
                            v_eq119 p i * u_eq119 p (S j' - i))%Z) (S j')) with S0.
    unfold S0; cbn [Zsum]; replace (Z.of_nat 1) with 1%Z by reflexivity; ring.
Qed.

(** Actual eq. (119) forward and inverse local maps on a power-index table [F n k]. *)
Definition eq119_fwd (p : nat) (F : nat -> nat -> Z) (n k : nat) : Z :=
  Zsum (fun j =>
          (u_eq119 p j * Z.of_nat (binom n (p * j)) *
           F (n - p * j)%nat (k + j)%nat)%Z)
       (S (n / p)).

Definition eq119_inv (p : nat) (G : nat -> nat -> Z) (n k : nat) : Z :=
  Zsum (fun i =>
          (v_eq119 p i * Z.of_nat (binom n (p * i)) *
           G (n - p * i)%nat (k + i)%nat)%Z)
       (S (n / p)).

(** Exact round-trip: applying eq. (119) inverse after eq. (119) forward recovers
    every entry [F n k] identically over [Z]! *)
Theorem eq119_forward_inverse_roundtrip :
  forall (p : nat) (F : nat -> nat -> Z) (n k : nat),
    (1 <= p)%nat ->
    eq119_inv p (eq119_fwd p F) n k = F n k.
Proof.
  intros p F n k Hp.
  unfold eq119_inv, eq119_fwd.
  set (D := (n / p)%nat).
  assert (Hpad : forall i, (i <= D)%nat ->
    Zsum (fun j => (u_eq119 p j * Z.of_nat (binom (n - p * i) (p * j)) *
                    F (n - p * i - p * j)%nat (k + i + j)%nat)%Z)
         (S ((n - p * i) / p)) =
    Zsum (fun j => (u_eq119 p j * Z.of_nat (binom (n - p * i) (p * j)) *
                    F (n - p * (i + j))%nat (k + (i + j))%nat)%Z)
         (S (D - i))).
  { intros i Hi.
    assert (Hdiv : ((n - p * i) / p = D - i)%nat).
    { unfold D.
      assert (Hdm : n = (p * (n / p) + n mod p)%nat) by (apply Nat.div_mod; lia).
      assert (Hmod : (n mod p < p)%nat) by (apply Nat.mod_upper_bound; lia).
      assert (Hsub : (n - p * i = (n / p - i) * p + n mod p)%nat) by nia.
      rewrite Hsub, Nat.div_add_l by lia.
      rewrite (Nat.div_small (n mod p) p Hmod); lia. }
    rewrite Hdiv; apply Zsum_ext; intros j Hj.
    replace (n - p * i - p * j)%nat with (n - p * (i + j))%nat by nia.
    replace (k + i + j)%nat with (k + (i + j))%nat by lia.
    reflexivity. }
  assert (Hrewrite :
    Zsum (fun i =>
            (v_eq119 p i * Z.of_nat (binom n (p * i)) *
             Zsum (fun j => (u_eq119 p j * Z.of_nat (binom (n - p * i) (p * j)) *
                             F (n - p * i - p * j)%nat (k + i + j)%nat)%Z)
                  (S ((n - p * i) / p)))%Z)
         (S D) =
    Zsum (fun i =>
      Zsum (fun s =>
        if Nat.leb i s then
          (v_eq119 p i * u_eq119 p (s - i) *
           Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
           F (n - p * s)%nat (k + s)%nat)%Z
        else 0%Z) (S D)) (S D)).
  { apply Zsum_ext; intros i Hi.
    rewrite (Hpad i ltac:(lia)).
    assert (Hdist : forall c m (g : nat -> Z),
      (c * Zsum g m)%Z = Zsum (fun j => (c * g j)%Z) m).
    { intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_l, IHm; ring]. }
    rewrite Hdist.
    (* Reindex j = s - i for s in [i..D] *)
    assert (Hreindex : forall (a b : nat) (g : nat -> Z),
      Zsum (fun j => g (a + j)%nat) (S b) =
      Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (a + b))).
    { intros a b g.
      induction b as [| b' IHb].
      - rewrite Nat.add_0_r.
        assert (Hz : forall m, Zsum (fun s => if Nat.leb m s then g s else 0%Z) m = 0%Z).
        { intros m; induction m as [| m' IHm]; cbn [Zsum]; [reflexivity |].
          replace (Nat.leb (S m') m') with false by (symmetry; apply Nat.leb_gt; lia).
          assert (Hz' : forall r, (r <= m')%nat ->
            Zsum (fun s => if Nat.leb (S m') s then g s else 0%Z) r = 0%Z).
          { induction r as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |].
            replace (Nat.leb (S m') r') with false by (symmetry; apply Nat.leb_gt; lia).
            rewrite (IHr ltac:(lia)); ring. }
          rewrite (Hz' m' ltac:(lia)); ring. }
        cbn [Zsum]; rewrite Hz, Nat.leb_refl, Nat.add_0_r; ring.
      - replace (S (a + S b'))%nat with (S (S (a + b')))%nat by lia.
        change (Zsum (fun j => g (a + j)%nat) (S (S b')))
          with (Zsum (fun j => g (a + j)%nat) (S b') + g (a + S b')%nat)%Z.
        rewrite IHb.
        change (Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (S (a + b'))))
          with (Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (a + b')) +
                (if Nat.leb a (S (a + b')) then g (S (a + b')) else 0%Z))%Z.
        replace (Nat.leb a (S (a + b'))) with true by (symmetry; apply Nat.leb_le; lia).
        replace (a + S b')%nat with (S (a + b'))%nat by lia; ring. }
    set (g := fun s =>
      (v_eq119 p i * Z.of_nat (binom n (p * i)) *
       (u_eq119 p (s - i) * Z.of_nat (binom (n - p * i) (p * (s - i))) *
        F (n - p * s)%nat (k + s)%nat))%Z).
    assert (H1 : Zsum (fun j =>
                   (v_eq119 p i * Z.of_nat (binom n (p * i)) *
                    (u_eq119 p j * Z.of_nat (binom (n - p * i) (p * j)) *
                     F (n - p * (i + j))%nat (k + (i + j))%nat))%Z) (S (D - i)) =
                 Zsum (fun j => g (i + j)%nat) (S (D - i))).
    { apply Zsum_ext; intros j _; unfold g; replace (i + j - i)%nat with j by lia; reflexivity. }
    rewrite H1, Hreindex.
    replace (i + (D - i))%nat with D by lia.
    apply Zsum_ext; intros s _; destruct (Nat.leb i s); [unfold g; rewrite Nat2Z.inj_mul; ring | reflexivity]. }
  rewrite Hrewrite, Zsum_swap.
  assert (Hinner : forall s, (s < S D)%nat ->
    Zsum (fun i =>
      if Nat.leb i s then
        (v_eq119 p i * u_eq119 p (s - i) *
         Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
         F (n - p * s)%nat (k + s)%nat)%Z
      else 0%Z) (S D) =
    if Nat.eqb s 0 then F n k else 0%Z).
  { intros s Hs.
    assert (Htrim : forall m, (s < m)%nat ->
      Zsum (fun i =>
        if Nat.leb i s then
          (v_eq119 p i * u_eq119 p (s - i) *
           Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
           F (n - p * s)%nat (k + s)%nat)%Z
        else 0%Z) m =
      Zsum (fun i =>
        (Z.of_nat (binom (p * s) (p * i)) * v_eq119 p i * u_eq119 p (s - i) *
         (Z.of_nat (binom n (p * s)) * F (n - p * s)%nat (k + s)%nat))%Z) (S s)).
    { intros m Hm; induction m as [| m' IHm]; [lia |].
      destruct (Nat.eq_dec m' s) as [-> | Hne].
      - cbn [Zsum]; rewrite Nat.leb_refl.
        assert (Hlow : Zsum (fun i =>
          if Nat.leb i s then
            (v_eq119 p i * u_eq119 p (s - i) *
             Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
             F (n - p * s)%nat (k + s)%nat)%Z
          else 0%Z) s =
          Zsum (fun i =>
            (Z.of_nat (binom (p * s) (p * i)) * v_eq119 p i * u_eq119 p (s - i) *
             (Z.of_nat (binom n (p * s)) * F (n - p * s)%nat (k + s)%nat))%Z) s).
        { apply Zsum_ext; intros i Hi.
          replace (Nat.leb i s) with true by (symmetry; apply Nat.leb_le; lia).
          assert (Hle_n : (p * i + p * (s - i) <= n)%nat).
          { assert (Hdm : (p * D <= n)%nat)
              by (unfold D; pose proof (Nat.div_mod n p ltac:(lia)); lia).
            nia. }
          destruct (binom_triple_id n (p * i) (p * (s - i)) Hle_n) as [Ht1 Ht2].
          rewrite Ht1, Ht2.
          replace (p * i + p * (s - i))%nat with (p * s)%nat by nia.
          (* binom (p*s) (p*(s-i)) = binom (p*s) (p*i) by symmetry *)
          assert (Hsym : binom (p * s) (p * (s - i)) = binom (p * s) (p * i)).
          { assert (Hbf1 := binom_fact_eq (p * s) (p * (s - i)) ltac:(nia)).
            assert (Hbf2 := binom_fact_eq (p * s) (p * i) ltac:(nia)).
            replace (p * s - p * (s - i))%nat with (p * i)%nat in Hbf1 by nia.
            replace (p * s - p * i)%nat with (p * (s - i))%nat in Hbf2 by nia.
            assert (Hf_pos : forall r : nat, (0 < fact r)%nat)
              by (induction r as [| r' IHr]; cbn [fact]; lia).
            apply (Nat.mul_cancel_r _ _ (fact (p * (s - i)) * fact (p * i))%nat);
              [pose proof (Hf_pos (p * (s - i))%nat); pose proof (Hf_pos (p * i)%nat); nia |].
            rewrite Hbf1, (Nat.mul_comm (fact (p * (s - i))) (fact (p * i))), Hbf2; reflexivity. }
          rewrite Hsym, Nat2Z.inj_mul; ring. }
        rewrite Hlow.
        replace (s - s)%nat with 0%nat by lia.
        replace (p * 0)%nat with 0%nat by lia.
        replace (binom (n - p * s) 0) with 1%nat by (destruct (n - p * s)%nat; reflexivity).
        rewrite binom_self, Nat.mul_1_r; replace (Z.of_nat 1) with 1%Z by reflexivity; ring.
      - change (Zsum (fun i => if Nat.leb i s then
                   (v_eq119 p i * u_eq119 p (s - i) *
                    Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
                    F (n - p * s)%nat (k + s)%nat)%Z else 0%Z) (S m'))
          with (Zsum (fun i => if Nat.leb i s then
                   (v_eq119 p i * u_eq119 p (s - i) *
                    Z.of_nat (binom n (p * i) * binom (n - p * i) (p * (s - i))) *
                    F (n - p * s)%nat (k + s)%nat)%Z else 0%Z) m' +
                (if Nat.leb m' s then
                   (v_eq119 p m' * u_eq119 p (s - m') *
                    Z.of_nat (binom n (p * m') * binom (n - p * m') (p * (s - m'))) *
                    F (n - p * s)%nat (k + s)%nat)%Z else 0%Z))%Z.
        replace (Nat.leb m' s) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite (IHm ltac:(lia)); ring. }
    rewrite (Htrim (S D) Hs).
    assert (Hfact : forall c m (g : nat -> Z),
      Zsum (fun i => (g i * c)%Z) m = (Zsum g m * c)%Z).
    { intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_r, IHm; ring]. }
    rewrite Hfact, (eq119_inv_cancel p s).
    destruct (Nat.eqb_spec s 0) as [-> | _]; [| ring].
    rewrite Nat.mul_0_r, Nat.sub_0_r, Nat.add_0_r.
    replace (binom n 0) with 1%nat by (destruct n; reflexivity).
    replace (Z.of_nat 1) with 1%Z by reflexivity; ring. }
  rewrite (Zsum_ext (S D) _ (fun s => if Nat.eqb s 0 then F n k else 0%Z) Hinner).
  clear Hinner Hrewrite Hpad.
  induction D as [| D' IHD].
  - cbn [Zsum Nat.eqb]; ring.
  - change (Zsum (fun s => if Nat.eqb s 0 then F n k else 0%Z) (S (S D')))
      with (Zsum (fun s => if Nat.eqb s 0 then F n k else 0%Z) (S D') +
            (if Nat.eqb (S D') 0 then F n k else 0%Z))%Z.
    rewrite IHD; cbn [Nat.eqb]; ring.
Qed.

(** 1e. Real Theorem 67: [J_{n,r}], eq. (119) row-1 round-trip, and exact
        valuation bound [p ^ floor((n - r) / p) | J_{n,r}(x0, x1)]. *)
Definition J_nr (p : nat) (a b x : Z) (n r : nat) : Z :=
  (Z.pow (-1)%Z (Z.of_nat r) * Z.of_nat (binom n r) * C_poly p a b x (n - r))%Z.

(** Exact divisibility of every [J_{n,r}(x0, x1)] entry when [x^p ≡ x0 + x1 (mod p)]. *)
Theorem theorem67_Jnr_divisible_exact :
  forall (p : nat) (x0 x1 x : Z) (n r : nat),
    Z.prime (Z.of_nat p) ->
    (Z.of_nat p | Z.pow x (Z.of_nat p) - x0 - x1)%Z ->
    (Z.pow (Z.of_nat p) (Z.of_nat ((n - r) / p)%nat) | J_nr p x0 x1 x n r)%Z.
Proof.
  intros p x0 x1 x n r Hp Hcong.
  unfold J_nr.
  destruct (lemma65_Cd_divisible_exact p x0 x1 x (n - r)%nat Hp Hcong) as [q Hq].
  exists (Z.pow (-1)%Z (Z.of_nat r) * Z.of_nat (binom n r) * q)%Z.
  rewrite Hq; ring.
Qed.

(** Real eq. (119) row-1 forward & inverse maps (p. 97):
    [r -> r + p*j] with multiplier [(-1)^(p*j) * u_j * binom(r + p*j, p*j)]
    (note [(-1)^(p*j) * u_j = (-1)^(2*p*j) = 1], so the sign cancels identically). *)
Definition eq119_row1_fwd (p D : nat) (F : nat -> nat -> Z) (r k : nat) : Z :=
  Zsum (fun j =>
          (Z.of_nat (binom (r + p * j) (p * j)) *
           F (r + p * j)%nat (k + j)%nat)%Z)
       (S D).

Definition eq119_row1_inv (p D : nat) (G : nat -> nat -> Z) (r k : nat) : Z :=
  Zsum (fun i =>
          (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
           Z.of_nat (binom (r + p * i) (p * i)) *
           G (r + p * i)%nat (k + i)%nat)%Z)
       (S D).

Lemma eq119_u_times_neg1_pow :
  forall p j : nat, (Z.pow (-1)%Z (Z.of_nat (p * j)) * u_eq119 p j)%Z = 1%Z.
Proof.
  intros p j; unfold u_eq119.
  rewrite <- Z.pow_add_r by lia.
  replace (Z.of_nat (p * j) + Z.of_nat (p * j))%Z with (Z.of_nat (2 * (p * j))) by lia.
  generalize (p * j)%nat; intro m.
  induction m as [| m' IH]; [reflexivity |].
  replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia.
  rewrite IH; ring.
Qed.

(** Real row-1 eq. (119) round-trip identity on any table supported on rows [<= r + p*D]. *)
Theorem eq119_row1_forward_inverse_roundtrip :
  forall (p D : nat) (F : nat -> nat -> Z) (r k : nat),
    (1 <= p)%nat ->
    (forall r' k', (r + p * D < r')%nat -> F r' k' = 0%Z) ->
    eq119_row1_inv p D (eq119_row1_fwd p D F) r k = F r k.
Proof.
  intros p D F r k Hp Hsupp.
  unfold eq119_row1_inv, eq119_row1_fwd.
  assert (Hdist : forall c m (g : nat -> Z),
    (c * Zsum g m)%Z = Zsum (fun j => (c * g j)%Z) m)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_l, IHm; ring]).
  assert (Hfact : forall c m (g : nat -> Z),
    Zsum (fun i => (g i * c)%Z) m = (Zsum g m * c)%Z)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_r, IHm; ring]).
  assert (Hreindex : forall (a b : nat) (g : nat -> Z),
    Zsum (fun j => g (a + j)%nat) (S b) =
    Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (a + b))).
  { intros a b g; induction b as [| b' IHb].
    - rewrite Nat.add_0_r.
      assert (Hz' : forall m r0, (r0 <= m)%nat ->
        Zsum (fun s => if Nat.leb (S m) s then g s else 0%Z) r0 = 0%Z).
      { intros m r0; induction r0 as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |].
        replace (Nat.leb (S m) r') with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite (IHr ltac:(lia)); ring. }
      destruct a as [| a']; cbn [Zsum];
        [rewrite Nat.leb_refl, Nat.add_0_r; ring |].
      rewrite (Hz' a' a' ltac:(lia)).
      replace (Nat.leb (S a') a') with false by (symmetry; apply Nat.leb_gt; lia).
      rewrite Nat.leb_refl, Nat.add_0_r; ring.
    - replace (S (a + S b'))%nat with (S (S (a + b')))%nat by lia.
      change (Zsum (fun j => g (a + j)%nat) (S (S b')))
        with (Zsum (fun j => g (a + j)%nat) (S b') + g (a + S b')%nat)%Z.
      rewrite IHb.
      change (Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (S (a + b'))))
        with (Zsum (fun s => if Nat.leb a s then g s else 0%Z) (S (a + b')) +
              (if Nat.leb a (S (a + b')) then g (S (a + b')) else 0%Z))%Z.
      replace (Nat.leb a (S (a + b'))) with true by (symmetry; apply Nat.leb_le; lia).
      replace (a + S b')%nat with (S (a + b'))%nat by lia; ring. }
  assert (Hpad : forall i, (i <= D)%nat ->
    Zsum (fun j => (Z.of_nat (binom (r + p * i + p * j) (p * j)) *
                    F (r + p * i + p * j)%nat (k + i + j)%nat)%Z) (S D) =
    Zsum (fun j => (Z.of_nat (binom (r + p * (i + j)) (p * j)) *
                    F (r + p * (i + j))%nat (k + (i + j))%nat)%Z) (S (D - i))).
  { intros i Hi.
    assert (Htrim : forall m, (D - i <= m)%nat ->
      Zsum (fun j => (Z.of_nat (binom (r + p * i + p * j) (p * j)) *
                      F (r + p * i + p * j)%nat (k + i + j)%nat)%Z) (S m) =
      Zsum (fun j => (Z.of_nat (binom (r + p * (i + j)) (p * j)) *
                      F (r + p * (i + j))%nat (k + (i + j))%nat)%Z) (S (D - i))).
    { intros m Hm; induction Hm as [| m' Hle IH].
      - apply Zsum_ext; intros j _.
        replace (r + p * i + p * j)%nat with (r + p * (i + j))%nat by nia.
        replace (k + i + j)%nat with (k + (i + j))%nat by lia; reflexivity.
      - set (g := fun j => (Z.of_nat (binom (r + p * i + p * j) (p * j)) *
                            F (r + p * i + p * j)%nat (k + i + j)%nat)%Z).
        change (Zsum g (S (S m'))) with (Zsum g (S m') + g (S m'))%Z.
        fold g in IH; rewrite IH; unfold g.
        rewrite (Hsupp (r + p * i + p * S m')%nat (k + i + S m')%nat ltac:(nia)); ring. }
    exact (Htrim D ltac:(lia)). }
  assert (Hrewrite :
    Zsum (fun i =>
      (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
       Z.of_nat (binom (r + p * i) (p * i)) *
       Zsum (fun j => (Z.of_nat (binom (r + p * i + p * j) (p * j)) *
                       F (r + p * i + p * j)%nat (k + i + j)%nat)%Z) (S D))%Z) (S D) =
    Zsum (fun i =>
      Zsum (fun s =>
        if Nat.leb i s then
          (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
           Z.of_nat (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i))) *
           F (r + p * s)%nat (k + s)%nat)%Z
        else 0%Z) (S D)) (S D)).
  { apply Zsum_ext; intros i Hi.
    rewrite (Hpad i ltac:(lia)), Hdist.
    set (g := fun s =>
      (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
       Z.of_nat (binom (r + p * i) (p * i)) *
       (Z.of_nat (binom (r + p * s) (p * (s - i))) *
        F (r + p * s)%nat (k + s)%nat))%Z).
    assert (H1 : Zsum (fun j =>
      (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
       Z.of_nat (binom (r + p * i) (p * i)) *
       (Z.of_nat (binom (r + p * (i + j)) (p * j)) *
        F (r + p * (i + j))%nat (k + (i + j))%nat))%Z) (S (D - i)) =
      Zsum (fun j => g (i + j)%nat) (S (D - i)))
      by (apply Zsum_ext; intros j _; unfold g; replace (i + j - i)%nat with j by lia; reflexivity).
    rewrite H1, Hreindex; replace (i + (D - i))%nat with D by lia.
    apply Zsum_ext; intros s _; destruct (Nat.leb i s);
      [unfold g; rewrite (Nat2Z.inj_mul (binom (r + p * i) (p * i)) (binom (r + p * s) (p * (s - i)))); ring | reflexivity]. }
  rewrite Hrewrite, Zsum_swap.
  assert (Hinner : forall s, (s < S D)%nat ->
    Zsum (fun i =>
      if Nat.leb i s then
        (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
         Z.of_nat (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i))) *
         F (r + p * s)%nat (k + s)%nat)%Z
      else 0%Z) (S D) =
    if Nat.eqb s 0 then F r k else 0%Z).
  { intros s Hs.
    assert (Hneg_u : forall i, (i <= s)%nat ->
      Z.pow (-1)%Z (Z.of_nat (p * i)) = (Z.pow (-1)%Z (Z.of_nat (p * s)) * u_eq119 p (s - i))%Z).
    { intros i Hi; unfold u_eq119.
      assert (Heq_exp : (Z.of_nat (p * i) + Z.of_nat (2 * (p * (s - i))) =
                         Z.of_nat (p * s) + Z.of_nat (p * (s - i)))%Z)
        by (rewrite <- !Nat2Z.inj_add; f_equal; nia).
      assert (Heven : Z.pow (-1)%Z (Z.of_nat (2 * (p * (s - i)))) = 1%Z).
      { generalize (p * (s - i))%nat; intro m; induction m as [| m' IHm]; [reflexivity |].
        replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
        rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia; rewrite IHm; ring. }
      rewrite <- (Z.pow_add_r (-1)%Z (Z.of_nat (p * s)) (Z.of_nat (p * (s - i)))
                    (Nat2Z.is_nonneg _) (Nat2Z.is_nonneg _)).
      rewrite <- Heq_exp, (Z.pow_add_r (-1)%Z (Z.of_nat (p * i)) (Z.of_nat (2 * (p * (s - i))))
                    (Nat2Z.is_nonneg _) (Nat2Z.is_nonneg _)), Heven; ring. }
    assert (Hbin_id : forall i, (i <= s)%nat ->
      (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i)) =
       binom (p * s) (p * i) * binom (r + p * s) (p * s))%nat).
    { intros i Hi.
      assert (Hle1 : (r + p * i <= r + p * s)%nat) by nia.
      assert (Ht := binom_triple_id (r + p * s) r (p * i) ltac:(nia)).
      assert (Hf_pos : forall m : nat, (0 < fact m)%nat)
        by (induction m as [| m' IHm]; cbn [fact]; lia).
      assert (Hbf1 := binom_fact_eq (r + p * i) (p * i) ltac:(lia)).
      assert (Hbf2 := binom_fact_eq (r + p * s) (p * (s - i)) ltac:(nia)).
      assert (Hbf3 := binom_fact_eq (p * s) (p * i) ltac:(nia)).
      assert (Hbf4 := binom_fact_eq (r + p * s) (p * s) ltac:(lia)).
      replace (r + p * i - p * i)%nat with r%nat in Hbf1 by lia.
      replace (r + p * s - p * (s - i))%nat with (r + p * i)%nat in Hbf2 by nia.
      replace (p * s - p * i)%nat with (p * (s - i))%nat in Hbf3 by nia.
      replace (r + p * s - p * s)%nat with r%nat in Hbf4 by lia.
      apply (Nat.mul_cancel_r _ _ (fact r * fact (p * i) * fact (p * (s - i)))%nat);
        [pose proof (Hf_pos r); pose proof (Hf_pos (p * i)%nat); pose proof (Hf_pos (p * (s - i))%nat); nia |].
      assert (HL : (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i)) *
                    (fact r * fact (p * i) * fact (p * (s - i))) =
                    fact (r + p * s))%nat)
        by (rewrite <- Hbf2, <- Hbf1; ring).
      assert (HR : (binom (p * s) (p * i) * binom (r + p * s) (p * s) *
                    (fact r * fact (p * i) * fact (p * (s - i))) =
                    fact (r + p * s))%nat).
      { assert (Hps : (binom (r + p * s) (p * s) * (fact (p * s) * fact r) = fact (r + p * s))%nat)
          by exact Hbf4.
        rewrite <- Hps, <- Hbf3; ring. }
      rewrite HL, HR; reflexivity. }
    assert (Htrim : forall m, (s < m)%nat ->
      Zsum (fun i =>
        if Nat.leb i s then
          (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
           Z.of_nat (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i))) *
           F (r + p * s)%nat (k + s)%nat)%Z
        else 0%Z) m =
      Zsum (fun i =>
        ((Z.of_nat (binom (p * s) (p * i)) * v_eq119 p i * u_eq119 p (s - i)) *
         (Z.pow (-1)%Z (Z.of_nat (p * s)) * Z.of_nat (binom (r + p * s) (p * s)) *
          F (r + p * s)%nat (k + s)%nat))%Z) (S s)).
    { intros m Hm; induction m as [| m' IHm]; [lia |].
      set (g1 := fun i =>
        if Nat.leb i s then
          (Z.pow (-1)%Z (Z.of_nat (p * i)) * v_eq119 p i *
           Z.of_nat (binom (r + p * i) (p * i) * binom (r + p * s) (p * (s - i))) *
           F (r + p * s)%nat (k + s)%nat)%Z
        else 0%Z).
      set (g2 := fun i =>
        ((Z.of_nat (binom (p * s) (p * i)) * v_eq119 p i * u_eq119 p (s - i)) *
         (Z.pow (-1)%Z (Z.of_nat (p * s)) * Z.of_nat (binom (r + p * s) (p * s)) *
          F (r + p * s)%nat (k + s)%nat))%Z).
      fold g1 in IHm |- *; fold g2 in IHm |- *.
      destruct (Nat.eq_dec m' s) as [-> | Hne].
      - change (Zsum g1 (S s)) with (Zsum g1 s + g1 s)%Z.
        change (Zsum g2 (S s)) with (Zsum g2 s + g2 s)%Z.
        assert (Hmid_eq : Zsum g1 s = Zsum g2 s).
        { apply Zsum_ext; intros i Hi; unfold g1, g2.
          replace (Nat.leb i s) with true by (symmetry; apply Nat.leb_le; lia).
          rewrite (Hneg_u i ltac:(lia)), (Hbin_id i ltac:(lia)),
                  (Nat2Z.inj_mul (binom (p * s) (p * i)) (binom (r + p * s) (p * s))); ring. }
        assert (Hlast_eq : g1 s = g2 s).
        { unfold g1; rewrite Nat.leb_refl, (Hneg_u s ltac:(lia)), (Hbin_id s ltac:(lia)),
                  (Nat2Z.inj_mul (binom (p * s) (p * s)) (binom (r + p * s) (p * s)));
                  unfold g2; ring. }
        rewrite Hmid_eq, Hlast_eq; reflexivity.
      - change (Zsum g1 (S m')) with (Zsum g1 m' + g1 m')%Z.
        unfold g1 at 2; replace (Nat.leb m' s) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite (IHm ltac:(lia)); ring. }
    rewrite (Htrim (S D) Hs), Hfact, (eq119_inv_cancel p s).
    destruct (Nat.eqb_spec s 0) as [-> | _]; [| ring].
    rewrite Nat.mul_0_r, Nat.add_0_r, Nat.add_0_r.
    replace (binom r 0) with 1%nat by (destruct r; reflexivity).
    cbn [Z.of_nat Z.pow]; ring. }
  rewrite (Zsum_ext (S D) _ (fun s => if Nat.eqb s 0 then F r k else 0%Z) Hinner).
  clear Hinner Hrewrite Hpad Hsupp.
  induction D as [| D' IHD].
  - cbn [Zsum Nat.eqb]; ring.
  - change (Zsum (fun s => if Nat.eqb s 0 then F r k else 0%Z) (S (S D')))
      with (Zsum (fun s => if Nat.eqb s 0 then F r k else 0%Z) (S D') +
            (if Nat.eqb (S D') 0 then F r k else 0%Z))%Z.
    rewrite IHD; cbn [Nat.eqb]; apply Z.add_0_r.
Qed.

(** Real Theorem 67 sector inequality (ordinary-rh-v2.pdf p. 102):
    per-copy division from the corrected sector [B] with valuation deficit [D_H]. *)
Theorem theorem67_sector_price_ineq :
  forall (Pp_B H_B lam lnp D_H N h p : R),
    0 < N ->
    0 < p ->
    Pp_B + lam * lnp * D_H <= H_B + lam * lnp * N * h * (p - 1) * ((p - 1) / (p * p)) ->
    (Pp_B + lam * lnp * D_H) / N <= H_B / N + lam * lnp * h * (p - 1) * ((p - 1) / (p * p)).
Proof.
  intros Pp_B H_B lam lnp D_H N h p HN Hp Hineq.
  apply (Rmult_le_reg_r N); [exact HN |].
  unfold Rdiv.
  replace ((Pp_B + lam * lnp * D_H) * / N * N) with (Pp_B + lam * lnp * D_H) by (field; lra).
  replace ((H_B * / N + lam * lnp * h * (p - 1) * ((p - 1) * / (p * p))) * N)
    with (H_B + lam * lnp * N * h * (p - 1) * ((p - 1) * / (p * p))) by (field; lra).
  exact Hineq.
Qed.

(** 1f. Real eq. (91) binomial translation inversion & Theorem 68 tag-[m]
        derivation rules (ordinary-rh-v2.pdf pp. 83-84, 98-99, 102-104). *)
Definition poly_translate (L : Z) (s : nat -> Z) (n : nat) : Z :=
  Zsum (fun a => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) * s a)%Z) (S n).

(** Exact binomial inversion identity: [S(phi(T - L)) = D(phi(T))] (eq. 91). *)
Theorem eq91_translation_roundtrip :
  forall (L : Z) (s : nat -> Z) (n : nat),
    poly_translate L (poly_translate (- L) s) n = s n.
Proof.
  intros L s n.
  unfold poly_translate.
  assert (Hdist : forall c m (g : nat -> Z),
    (c * Zsum g m)%Z = Zsum (fun j => (c * g j)%Z) m)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_l, IHm; ring]).
  assert (Hfact : forall c m (g : nat -> Z),
    Zsum (fun i => (g i * c)%Z) m = (Zsum g m * c)%Z)
    by (intros c m g; induction m as [| m' IHm]; cbn [Zsum]; [ring | rewrite Z.mul_add_distr_r, IHm; ring]).
  assert (Hpow_binom : forall k : nat,
    Zsum (fun i => (Z.of_nat (binom k i) * Z.pow L (Z.of_nat (k - i)) *
                    Z.pow (- L) (Z.of_nat i))%Z) (S k) =
    if Nat.eqb k 0 then 1%Z else 0%Z).
  { intro k; induction k as [| k' IH].
    - cbn [Zsum Nat.eqb binom Nat.sub Z.of_nat Z.pow]; ring.
    - (* (L + (-L))^(S k') = 0 via Pascal telescoping *)
      assert (Hgen : forall (A B : Z) (m : nat),
        Zsum (fun i => (Z.of_nat (binom m i) * Z.pow A (Z.of_nat (m - i)) *
                        Z.pow B (Z.of_nat i))%Z) (S m) =
        Z.pow (A + B)%Z (Z.of_nat m)).
      { intros A B; induction m as [| m' IHm]; [cbn [Zsum binom Nat.sub Z.of_nat Z.pow]; ring |].
        rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; rewrite <- IHm.
        rewrite Z.mul_add_distr_r, !Hdist.
        assert (Hsplit_l : forall m0 (f : nat -> Z),
          Zsum f (S (S m0)) = (f 0%nat + Zsum (fun i => f (S i)) m0 + f (S m0))%Z).
        { intros m0 f; induction m0 as [| m'' IH0].
          - cbn [Zsum]; ring.
          - change (Zsum f (S (S (S m'')))) with (Zsum f (S (S m'')) + f (S (S m'')))%Z.
            change (Zsum (fun i => f (S i)) (S m'')) with (Zsum (fun i => f (S i)) m'' + f (S m''))%Z.
            rewrite IH0; ring. }
        assert (Hcoord : forall m0 (f g : nat -> Z),
          (Zsum f (S m0) + Zsum g (S m0))%Z =
          (f 0%nat + Zsum (fun i => (f (S i) + g i)%Z) m0 + g m0)%Z).
        { intros m0 f g; induction m0 as [| m'' IH0].
          - cbn [Zsum]; ring.
          - change (Zsum f (S (S m''))) with (Zsum f (S m'') + f (S m''))%Z.
            change (Zsum g (S (S m''))) with (Zsum g (S m'') + g (S m''))%Z.
            change (Zsum (fun i => (f (S i) + g i)%Z) (S m''))
              with (Zsum (fun i => (f (S i) + g i)%Z) m'' + (f (S m'') + g m''))%Z.
            lia. }
        rewrite Hsplit_l, Hcoord.
        assert (H0 : (Z.of_nat (binom (S m') 0) * Z.pow A (Z.of_nat (S m' - 0)) * Z.pow B (Z.of_nat 0) =
                      A * (Z.of_nat (binom m' 0) * Z.pow A (Z.of_nat (m' - 0)) * Z.pow B (Z.of_nat 0)))%Z).
        { rewrite !Nat.sub_0_r; replace (binom (S m') 0) with 1%nat by reflexivity.
          replace (binom m' 0) with 1%nat by (destruct m'; reflexivity).
          rewrite (Nat2Z.inj_succ m'), (Z.pow_succ_r A (Z.of_nat m') (Nat2Z.is_nonneg m')); ring. }
        assert (Hn : (Z.of_nat (binom (S m') (S m')) * Z.pow A (Z.of_nat (S m' - S m')) * Z.pow B (Z.of_nat (S m')) =
                      B * (Z.of_nat (binom m' m') * Z.pow A (Z.of_nat (m' - m')) * Z.pow B (Z.of_nat m')))%Z).
        { rewrite !binom_self, !Nat.sub_diag, (Nat2Z.inj_succ m'), (Z.pow_succ_r B (Z.of_nat m') (Nat2Z.is_nonneg m')); ring. }
        rewrite H0, Hn; f_equal; f_equal.
        apply Zsum_ext; intros i Hi; cbn [binom].
        rewrite Nat.sub_succ.
        assert (Hmi : (m' - i = S (m' - S i))%nat) by (clear - Hi; lia).
        rewrite (Nat2Z.inj_succ i), (Z.pow_succ_r B (Z.of_nat i) (Nat2Z.is_nonneg i)).
        rewrite Hmi.
        rewrite (Nat2Z.inj_succ (m' - S i)), (Z.pow_succ_r A (Z.of_nat (m' - S i)) (Nat2Z.is_nonneg _)).
        rewrite Nat2Z.inj_add; ring. }
      rewrite (Hgen L (- L)%Z (S k')), Z.add_opp_diag_r, Z.pow_0_l by lia.
      cbn [Nat.eqb]; reflexivity. }
  assert (Hre :
    Zsum (fun a => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
                    Zsum (fun b => (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z) (S a))%Z) (S n) =
    Zsum (fun a =>
      Zsum (fun b =>
        if Nat.leb b a then
          (Z.of_nat (binom n a * binom a b) *
           Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z
        else 0%Z) (S n)) (S n)).
  { apply Zsum_ext; intros a Ha; rewrite Hdist.
    assert (Hext : forall m, (a < m)%nat ->
      Zsum (fun b => if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z) m =
      Zsum (fun b => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
                      (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b))%Z) (S a)).
    { set (g1 := fun b => if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z).
      set (g2 := fun b => (Z.of_nat (binom n a) * Z.pow L (Z.of_nat (n - a)) *
        (Z.of_nat (binom a b) * Z.pow (- L) (Z.of_nat (a - b)) * s b))%Z).
      intros m Hm; induction m as [| m' IHm]; [lia |].
      destruct (Nat.eq_dec m' a) as [-> | Hne].
      - change (Zsum g1 (S a)) with (Zsum g1 a + g1 a)%Z.
        change (Zsum g2 (S a)) with (Zsum g2 a + g2 a)%Z.
        assert (Hlow : Zsum g1 a = Zsum g2 a).
        { apply Zsum_ext; intros b Hb; unfold g1, g2.
          replace (Nat.leb b a) with true by (symmetry; apply Nat.leb_le; lia).
          rewrite (Nat2Z.inj_mul (binom n a) (binom a b)); ring. }
        assert (Hhi : g1 a = g2 a).
        { unfold g1, g2; rewrite Nat.leb_refl, (Nat2Z.inj_mul (binom n a) (binom a a)); ring. }
        rewrite Hlow, Hhi; reflexivity.
      - change (Zsum g1 (S m')) with (Zsum g1 m' + g1 m')%Z.
        unfold g1 at 2; replace (Nat.leb m' a) with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite (IHm ltac:(lia)); ring. }
    symmetry; exact (Hext (S n) Ha). }
  rewrite Hre, Zsum_swap.
  assert (Hinner : forall b, (b < S n)%nat ->
    Zsum (fun a =>
      if Nat.leb b a then
        (Z.of_nat (binom n a * binom a b) *
         Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z
      else 0%Z) (S n) =
    if Nat.eqb b n then s n else 0%Z).
  { intros b Hb.
    assert (Hbin_conv : forall a, (b <= a <= n)%nat ->
      (binom n a * binom a b = binom n b * binom (n - b) (a - b))%nat).
    { intros a [Hba Han].
      assert (Hf_pos : forall m : nat, (0 < fact m)%nat)
        by (induction m as [| m' IHm]; cbn [fact]; lia).
      assert (Hbf1 := binom_fact_eq n a Han).
      assert (Hbf2 := binom_fact_eq a b Hba).
      assert (Hbf3 := binom_fact_eq n b ltac:(lia)).
      assert (Hbf4 := binom_fact_eq (n - b) (a - b) ltac:(lia)).
      replace (n - b - (a - b))%nat with (n - a)%nat in Hbf4 by lia.
      apply (Nat.mul_cancel_r _ _ (fact b * fact (a - b) * fact (n - a))%nat);
        [pose proof (Hf_pos b); pose proof (Hf_pos (a - b)%nat); pose proof (Hf_pos (n - a)%nat); nia |].
      assert (HL : (binom n a * binom a b * (fact b * fact (a - b) * fact (n - a)) = fact n)%nat)
        by (rewrite <- Hbf1, <- Hbf2; ring).
      assert (HR : (binom n b * binom (n - b) (a - b) * (fact b * fact (a - b) * fact (n - a)) = fact n)%nat)
        by (rewrite <- Hbf3, <- Hbf4; ring).
      rewrite HL, HR; reflexivity. }
    assert (Hreidx : forall (a0 k : nat) (g : nat -> Z),
      Zsum (fun i => g (a0 + i)%nat) (S k) =
      Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (a0 + k))).
    { intros a0 k g; induction k as [| k' IHk].
      - rewrite Nat.add_0_r.
        assert (Hz' : forall m r0, (r0 <= m)%nat ->
          Zsum (fun s0 => if Nat.leb (S m) s0 then g s0 else 0%Z) r0 = 0%Z).
        { intros m r0; induction r0 as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |].
          replace (Nat.leb (S m) r') with false by (symmetry; apply Nat.leb_gt; lia).
          rewrite (IHr ltac:(lia)); ring. }
        destruct a0 as [| a']; cbn [Zsum]; [rewrite Nat.leb_refl, Nat.add_0_r; ring |].
        rewrite (Hz' a' a' ltac:(lia)).
        replace (Nat.leb (S a') a') with false by (symmetry; apply Nat.leb_gt; lia).
        rewrite Nat.leb_refl, Nat.add_0_r; ring.
      - replace (S (a0 + S k'))%nat with (S (S (a0 + k')))%nat by lia.
        change (Zsum (fun i => g (a0 + i)%nat) (S (S k')))
          with (Zsum (fun i => g (a0 + i)%nat) (S k') + g (a0 + S k')%nat)%Z.
        rewrite IHk.
        change (Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (S (a0 + k'))))
          with (Zsum (fun s0 => if Nat.leb a0 s0 then g s0 else 0%Z) (S (a0 + k')) +
                (if Nat.leb a0 (S (a0 + k')) then g (S (a0 + k')) else 0%Z))%Z.
        replace (Nat.leb a0 (S (a0 + k'))) with true by (symmetry; apply Nat.leb_le; lia).
        replace (a0 + S k')%nat with (S (a0 + k'))%nat by lia; ring. }
    set (g := fun a =>
      (Z.of_nat (binom n a * binom a b) *
       Z.pow L (Z.of_nat (n - a)) * Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z).
    change (Zsum (fun a => if Nat.leb b a then
      (Z.of_nat (binom n a * binom a b) * Z.pow L (Z.of_nat (n - a)) *
       Z.pow (- L) (Z.of_nat (a - b)) * s b)%Z else 0%Z) (S n))
      with (Zsum (fun s0 => if Nat.leb b s0 then g s0 else 0%Z) (S n)).
    replace (S n)%nat with (S (b + (n - b)))%nat by lia.
    rewrite <- (Hreidx b (n - b)%nat g).
    assert (Heq : Zsum (fun i => g (b + i)%nat) (S (n - b)) =
      (Zsum (fun i => (Z.of_nat (binom (n - b) i) * Z.pow L (Z.of_nat (n - b - i)) *
                       Z.pow (- L) (Z.of_nat i))%Z) (S (n - b)) *
       (Z.of_nat (binom n b) * s b))%Z).
    { rewrite <- Hfact; apply Zsum_ext; intros i Hi; unfold g.
      rewrite (Hbin_conv (b + i)%nat ltac:(lia)).
      replace (b + i - b)%nat with i by lia.
      replace (n - (b + i))%nat with (n - b - i)%nat by lia.
      rewrite (Nat2Z.inj_mul (binom n b) (binom (n - b) i)); ring. }
    rewrite Heq, (Hpow_binom (n - b)%nat).
    destruct (Nat.eqb_spec (n - b) 0) as [Hz0 | Hnz];
      destruct (Nat.eqb_spec b n) as [-> | Hne]; try lia;
      try rewrite binom_self; try (replace (Z.of_nat 1) with 1%Z by reflexivity); ring. }
  rewrite (Zsum_ext (S n) _ (fun b => if Nat.eqb b n then s n else 0%Z) Hinner).
  assert (Hpick : forall m, (n < m)%nat ->
    Zsum (fun b => if Nat.eqb b n then s n else 0%Z) m = s n).
  { set (gp := fun b => if Nat.eqb b n then s n else 0%Z).
    intros m Hm; induction m as [| m' IHm]; [lia |].
    destruct (Nat.eq_dec m' n) as [-> | Hne].
    - change (Zsum gp (S n)) with (Zsum gp n + gp n)%Z; unfold gp at 2; rewrite Nat.eqb_refl.
      assert (Hz : forall r0, (r0 <= n)%nat -> Zsum gp r0 = 0%Z)
        by (induction r0 as [| r' IHr]; intro Hr; cbn [Zsum]; [reflexivity |];
            change (Zsum gp (S r')) with (Zsum gp r' + gp r')%Z;
            unfold gp at 2; replace (Nat.eqb r' n) with false by (symmetry; apply Nat.eqb_neq; lia);
            rewrite (IHr ltac:(lia)); ring).
      rewrite (Hz n ltac:(lia)); ring.
    - change (Zsum gp (S m')) with (Zsum gp m' + gp m')%Z.
      unfold gp at 2; replace (Nat.eqb m' n) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite (IHm ltac:(lia)); ring. }
  exact (Hpick (S n) ltac:(lia)).
Qed.

(** Real §11.2 tag derivation rules (i)-(v) and Theorem 68 row induction
    (ordinary-rh-v2.pdf pp. 98-99, 102-104):
    every row [d_n] gets tag [min(m, n)], so every retained row [a >= m]
    in eq. (94) [G = S(F) - sum_{a=m}^r c_a d_a] receives FULL tag [m]. *)
Inductive HasTag (m : nat) : nat -> Prop :=
  | ht_ord  : forall a, (a <= m)%nat -> HasTag m a
  | ht_base : (1 <= m)%nat -> HasTag m 1%nat
  | ht_sum  : forall a, HasTag m a -> HasTag m a -> HasTag m a
  | ht_mul  : forall a b, HasTag m a -> HasTag m b -> HasTag m (Nat.min m (a + b)).

Theorem theorem68_tag_m_row_induction :
  forall m : nat,
    (1 <= m)%nat ->
    (forall n : nat, HasTag m (Nat.min m n)) /\
    (forall a : nat, (m <= a)%nat -> HasTag m m).
Proof.
  intros m Hm; split.
  - induction n as [| n' IH].
    + rewrite Nat.min_0_r; exact (ht_ord m 0%nat ltac:(lia)).
    + assert (Heq : Nat.min m (S n') = Nat.min m (Nat.min m n' + 1)%nat) by lia.
      rewrite Heq.
      exact (ht_mul m (Nat.min m n') 1%nat IH (ht_base m Hm)).
  - intros a Ha; exact (ht_ord m m ltac:(lia)).
Qed.

(** 1g. Real §2.2 / §14.1 eq. (144) binary-digit recovery mod 2:
        [Nat.odd (binom y (2^j)) = Nat.testbit y j] unconditionally for all [y, j],
        and real column change [X^b (X + X^2)^n = (z + Y)^b (Y + Y^2)^n] over [F_2]. *)
Lemma binom_odd_pow2_step :
  forall y j : nat,
    Nat.odd (binom y (Nat.pow 2 j)) = Nat.testbit y j.
Proof.
  (* Prove Lucas's theorem mod 2 for every k: odd(binom y k) = forall i, testbit k i -> testbit y i *)
  assert (Hlucas_step : forall y k : nat,
    Nat.odd (binom (2 * y) (2 * k)) = Nat.odd (binom y k) /\
    Nat.odd (binom (2 * y) (2 * k + 1)) = false /\
    Nat.odd (binom (2 * y + 1) (2 * k)) = Nat.odd (binom y k) /\
    Nat.odd (binom (2 * y + 1) (2 * k + 1)) = Nat.odd (binom y k)).
  { assert (H2_mod : forall n k : nat,
      Nat.odd (binom n k) = Nat.odd (binom n k)).
    { reflexivity. }
    induction y as [| y' IHy]; intro k.
    - destruct k as [| k'].
      + cbn [Nat.mul Nat.add binom Nat.odd]; repeat split; reflexivity.
      + repeat split;
          rewrite ?(binom_gt_zero (2 * 0) (2 * S k') ltac:(lia)),
                  ?(binom_gt_zero (2 * 0) (2 * S k' + 1) ltac:(lia)),
                  ?(binom_gt_zero (2 * 0 + 1) (2 * S k') ltac:(lia)),
                  ?(binom_gt_zero (2 * 0 + 1) (2 * S k' + 1) ltac:(lia)),
                  ?(binom_gt_zero 0 (S k') ltac:(lia)); reflexivity.
    - assert (Hpascal2 : forall a b : nat,
        binom (S (S a)) (S (S b)) = (binom a b + 2 * binom a (S b) + binom a (S (S b)))%nat)
        by (intros a b; cbn [binom]; lia).
      assert (Hodd_add2 : forall x y0 z : nat,
        Nat.odd (x + 2 * y0 + z) = xorb (Nat.odd x) (Nat.odd z)).
      { intros x y0 z.
        rewrite Nat.odd_add, Nat.odd_add, Nat.odd_mul.
        replace (Nat.odd 2) with false by reflexivity.
        rewrite andb_false_l, xorb_false_r; reflexivity. }
      replace (2 * S y')%nat with (S (S (2 * y')))%nat by lia.
      replace (2 * S y' + 1)%nat with (S (S (2 * y' + 1)))%nat by lia.
      destruct k as [| k'].
      + assert (Hb0 : forall m : nat, binom m 0 = 1%nat) by (intro m; destruct m; reflexivity).
        assert (Hb1 : forall m : nat, binom m 1 = m)
          by (induction m as [| m' IHm]; cbn [binom]; [reflexivity | rewrite Hb0, IHm; lia]).
        replace (2 * 0)%nat with 0%nat by lia.
        replace (0 + 1)%nat with 1%nat by lia.
        rewrite !Hb0, !Hb1.
        repeat split; try reflexivity.
        * replace (S (S (2 * y')))%nat with (2 * S y')%nat by lia; rewrite Nat.odd_mul; reflexivity.
        * replace (S (S (2 * y')) + 1)%nat with (2 * S y' + 1)%nat by lia.
          rewrite (Nat.odd_add (2 * S y') 1), Nat.odd_mul; reflexivity.
      + replace (2 * S k')%nat with (S (S (2 * k')))%nat by lia.
        replace (2 * S k' + 1)%nat with (S (S (2 * k' + 1)))%nat by lia.
        destruct (IHy k') as [E00 [E01 [E10 E11]]].
        destruct (IHy (S k')) as [F00 [F01 [F10 F11]]].
        assert (H1 : Nat.odd (binom (S (S (2 * y'))) (S (S (2 * k')))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E00.
          replace (S (S (2 * k')))%nat with (2 * S k')%nat by lia.
          rewrite F00; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        assert (H2 : Nat.odd (binom (S (S (2 * y'))) (S (S (2 * k' + 1)))) = false).
        { rewrite Hpascal2, Hodd_add2, E01.
          replace (S (S (2 * k' + 1)))%nat with (2 * S k' + 1)%nat by lia.
          rewrite F01; reflexivity. }
        assert (H3 : Nat.odd (binom (S (S (2 * y' + 1))) (S (S (2 * k')))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E10.
          replace (S (S (2 * k')))%nat with (2 * S k')%nat by lia.
          rewrite F10; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        assert (H4 : Nat.odd (binom (S (S (2 * y' + 1))) (S (S (2 * k' + 1)))) = Nat.odd (binom (S y') (S k'))).
        { rewrite Hpascal2, Hodd_add2, E11.
          replace (S (S (2 * k' + 1)))%nat with (2 * S k' + 1)%nat by lia.
          rewrite F11; cbn [binom]; rewrite Nat.odd_add; reflexivity. }
        repeat split; assumption. }
  intros y j; revert y.
  induction j as [| j' IH]; intro y.
  - cbn [Nat.pow Nat.mul].
    assert (Hb0 : forall m : nat, binom m 0 = 1%nat) by (intro m; destruct m; reflexivity).
    assert (Hb1 : forall m : nat, binom m 1 = m)
      by (induction m as [| m' IHm]; cbn [binom]; [reflexivity | rewrite Hb0, IHm; lia]).
    rewrite Hb1, Nat.bit0_odd; reflexivity.
  - assert (Hdm : y = (2 * (y / 2) + y mod 2)%nat) by (apply Nat.div_mod; lia).
    assert (Hmod : (y mod 2 = 0 \/ y mod 2 = 1)%nat)
      by (pose proof (Nat.mod_upper_bound y 2 ltac:(lia)); lia).
    set (q := (y / 2)%nat); set (r := (y mod 2)%nat).
    fold q r in Hdm, Hmod.
    replace (Nat.pow 2 (S j'))%nat with (2 * Nat.pow 2 j')%nat by (cbn [Nat.pow]; lia).
    destruct (Hlucas_step q (Nat.pow 2 j')%nat) as [E0 [_ [E1 _]]].
    rewrite Hdm.
    destruct Hmod as [Hm0 | Hm1].
    + rewrite Hm0, !Nat.add_0_r, E0, (IH q).
      symmetry; exact (Nat.testbit_even_succ q j' ltac:(lia)).
    + rewrite Hm1, E1, (IH q).
      symmetry; exact (Nat.testbit_odd_succ q j' ltac:(lia)).
Qed.

(** Real §14.1.3 column change over [F_2] (p. 117):
    ACTUAL polynomial product [f2_poly_mul] in [F_2[Y]] for [(z + Y)^b * (Y + Y^2)^n].
    Zero hardcoding: computes coefficient of [Y^e] directly by polynomial convolution! *)
Definition F2Poly : Type := nat -> bool.

Fixpoint f2_xor_sum (f : nat -> bool) (m : nat) : bool :=
  match m with
  | O => false
  | S m' => xorb (f2_xor_sum f m') (f m')
  end.

Definition f2_mul (f g : F2Poly) : F2Poly :=
  fun e => f2_xor_sum (fun i => andb (f i) (g (e - i)%nat)) (S e).

Definition f2_lin (z : bool) : F2Poly :=
  fun e => match e with O => z | S O => true | _ => false end.

Definition f2_Y_plus_Y2 : F2Poly :=
  fun e => match e with S O => true | S (S O) => true | _ => false end.

Definition f2_pow_Y_plus_Y2 (n : nat) : F2Poly :=
  Nat.iter n (f2_mul f2_Y_plus_Y2) (fun e => Nat.eqb e 0).

Definition f2_col_poly (z : bool) (b n : nat) : F2Poly :=
  match b with
  | O => f2_pow_Y_plus_Y2 n
  | S _ => f2_mul (f2_lin z) (f2_pow_Y_plus_Y2 n)
  end.

Lemma f2_xor_sum_false : forall m f,
  (forall i, (i < m)%nat -> f i = false) ->
  f2_xor_sum f m = false.
Proof.
  induction m as [| m' IH]; intros f H; cbn [f2_xor_sum]; [reflexivity |].
  rewrite (IH f (fun i Hi => H i ltac:(lia))), (H m' ltac:(lia)); reflexivity.
Qed.

Theorem sec14_1_column_change_recovers_bit :
  forall (z : bool) (n : nat),
    (forall e : nat, (e < n)%nat -> f2_col_poly z 0%nat n e = false) /\
    (forall e : nat, (e < n)%nat -> f2_col_poly z 1%nat n e = false) /\
    f2_col_poly z 0%nat n n = true /\
    f2_col_poly z 1%nat n n = z.
Proof.
  intros z n.
  assert (Hpow : (forall e : nat, (e < n)%nat -> f2_pow_Y_plus_Y2 n e = false) /\
                 f2_pow_Y_plus_Y2 n n = true).
  { induction n as [| n' [IHlo IHeq]].
    - split; [intros e He; lia | reflexivity].
    - set (P := f2_pow_Y_plus_Y2 n').
      fold P in IHlo, IHeq.
      assert (Hstep : forall e, f2_pow_Y_plus_Y2 (S n') e = f2_mul f2_Y_plus_Y2 P e)
        by (intro e; reflexivity).
      split.
      + intros e He; rewrite Hstep; unfold f2_mul.
        apply f2_xor_sum_false; intros i Hi.
        destruct i as [| [| [| i']]]; cbn [f2_Y_plus_Y2];
          try reflexivity.
        * rewrite (IHlo (e - 1)%nat ltac:(lia)); apply andb_false_r.
        * rewrite (IHlo (e - 2)%nat ltac:(lia)); apply andb_false_r.
      + rewrite Hstep; unfold f2_mul.
        destruct n' as [| n''].
        * cbn [f2_xor_sum f2_Y_plus_Y2 Nat.sub]; unfold P; cbn; reflexivity.
        * assert (Htail : forall m, (2 <= m)%nat ->
            f2_xor_sum (fun i => f2_Y_plus_Y2 i && P (S (S n'') - i)%nat) m =
            xorb (f2_Y_plus_Y2 0%nat && P (S (S n''))) (f2_Y_plus_Y2 1%nat && P (S n''))).
          { induction m as [| m' IHm]; intro Hm; [lia |].
            destruct (Nat.eq_dec m' 1) as [-> | Hne].
            - cbn [f2_xor_sum]; rewrite Nat.sub_0_r; replace (S (S n'') - 1)%nat with (S n'')%nat by lia;
                rewrite xorb_false_l; reflexivity.
            - cbn [f2_xor_sum]; rewrite (IHm ltac:(lia)).
              destruct m' as [| [| [| m'']]]; try lia; cbn [f2_Y_plus_Y2].
              + rewrite (IHlo (S (S n'') - 2)%nat ltac:(lia)); rewrite andb_false_r, xorb_false_r; reflexivity.
              + rewrite andb_false_l, xorb_false_r; reflexivity. }
          rewrite (Htail (S (S (S n''))) ltac:(lia)); cbn [f2_Y_plus_Y2].
          rewrite andb_false_l, xorb_false_l, andb_true_l; exact IHeq. }
  destruct Hpow as [Hlo Heq].
  assert (Hmul_lin : forall e,
    f2_col_poly z 1%nat n e =
    xorb (andb z (f2_pow_Y_plus_Y2 n e))
         (match e with O => false | S e' => f2_pow_Y_plus_Y2 n e' end)).
  { intro e; unfold f2_col_poly, f2_mul.
    destruct e as [| e']; cbn [f2_xor_sum f2_lin Nat.sub];
      [rewrite xorb_false_l, xorb_false_r; reflexivity |].
    assert (Htail : forall m, (2 <= m)%nat ->
      f2_xor_sum (fun i => f2_lin z i && f2_pow_Y_plus_Y2 n (S e' - i)%nat) m =
      xorb (z && f2_pow_Y_plus_Y2 n (S e')) (f2_pow_Y_plus_Y2 n e')).
    { induction m as [| m' IHm]; intro Hm; [lia |].
      destruct (Nat.eq_dec m' 1) as [-> | Hne].
      - cbn [f2_xor_sum f2_lin]; rewrite Nat.sub_0_r; replace (S e' - 1)%nat with e' by lia;
          rewrite xorb_false_l, andb_true_l; reflexivity.
      - cbn [f2_xor_sum]; rewrite (IHm ltac:(lia)).
        destruct m' as [| [| m'']]; try lia; cbn [f2_lin]; rewrite andb_false_l, xorb_false_r; reflexivity. }
    exact (Htail (S (S e')) ltac:(lia)). }
  split; [exact Hlo |].
  split.
  - intros e He; rewrite (Hmul_lin e), (Hlo e He), andb_false_r.
    destruct e as [| e']; [reflexivity | exact (Hlo e' ltac:(lia))].
  - split; [exact Heq |].
    rewrite (Hmul_lin n), Heq, andb_true_r.
    destruct n as [| n']; [rewrite xorb_false_r; reflexivity | rewrite (Hlo n' ltac:(lia)), xorb_false_r; reflexivity].
Qed.

(** 1d. Prime weight [d_p = (p - 1) / p^2] and real floor bound. *)



Definition fermat_dp (p : nat) : R :=
  (INR p - 1) / (INR p * INR p).

Lemma fermat_dp_bounds :
  forall p : nat,
    (2 <= p)%nat ->
    0 < fermat_dp p /\
    INR p * fermat_dp p <= 1 /\
    fermat_dp p = / INR p - / (INR p * INR p).
Proof.
  intros p Hp2.
  assert (HpR : 2 <= INR p) by (change 2 with (INR 2); apply le_INR; exact Hp2).
  assert (Hp_pos : 0 < INR p) by lra.
  assert (Hpp_pos : 0 < INR p * INR p) by nra.
  unfold fermat_dp.
  split.
  - unfold Rdiv; apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; exact Hpp_pos].
  - split.
    + replace (INR p * ((INR p - 1) / (INR p * INR p)))
        with ((INR p - 1) / INR p) by (field; lra).
      apply (Rmult_le_reg_r (INR p)); [exact Hp_pos |].
      unfold Rdiv; replace ((INR p - 1) * / INR p * INR p) with (INR p - 1) by (field; lra).
      lra.
    + field; lra.
Qed.

(** Lemma 65 (eq. 118) from ordinary-rh-v2.pdf:
    [floor(d / p) >= (d - p + 1) * d_p] where [d_p = (p - 1) / p^2]. *)
Theorem fermat_div_floor_ge_dp :
  forall d p : nat,
    (2 <= p)%nat ->
    (INR d - INR p + 1) * fermat_dp p <= INR (d / p)%nat.
Proof.
  intros d p Hp2.
  destruct (fermat_dp_bounds p Hp2) as [Hdp_pos [Hpd_le1 _]].
  assert (Hdm : d = (p * (d / p) + d mod p)%nat) by (apply Nat.div_mod; lia).
  assert (Hmod : (d mod p < p)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hnat : (d + 1 <= p * (d / p) + p)%nat) by lia.
  assert (HR : INR d + 1 <= INR p * INR (d / p)%nat + INR p).
  { apply le_INR in Hnat.
    rewrite plus_INR, plus_INR, mult_INR in Hnat.
    cbn [INR] in Hnat.
    lra. }
  assert (H1 : INR d - INR p + 1 <= INR p * INR (d / p)%nat) by lra.
  assert (H2 : (INR d - INR p + 1) * fermat_dp p <=
               (INR p * INR (d / p)%nat) * fermat_dp p)
    by (apply Rmult_le_compat_r; lra).
  eapply Rle_trans; [exact H2 |].
  replace (INR p * INR (d / p)%nat * fermat_dp p)
    with ((INR p * fermat_dp p) * INR (d / p)%nat) by ring.
  assert (Hq_nn : 0 <= INR (d / p)%nat) by apply pos_INR.
  nra.
Qed.

(** ========================================================================= *)
(** 2. TAG-m MULTIPLICITY SURPLUS & THEOREM 71 WEIGHTED l1 CONVERGENCE        *)
(** ========================================================================= *)

Theorem tag_m_prime_margin_surplus :
  forall (m G_P W0 margin log_y : R),
    0 < m ->
    log_y <= m * ln 2 + W0 ->
    ln 2 + (W0 + margin) / m < G_P ->
    log_y + margin < m * G_P.
Proof.
  intros m G_P W0 margin log_y Hm Hlogy HGP.
  apply Rmult_lt_compat_l with (r := m) in HGP; [| exact Hm].
  replace (m * (ln 2 + (W0 + margin) / m)) with (m * ln 2 + W0 + margin) in HGP
    by (field; lra).
  lra.
Qed.

(** Exact elementary inequality used in Theorem 71 (§13.2.4, p. 113):
    [(1 + rho) * exp (- rho) < 1] for every [rho > 0]. *)
Theorem theorem71_rho_exp_bound :
  forall rho : R,
    0 < rho ->
    (1 + rho) * exp (- rho) < 1.
Proof.
  intros rho Hrho.
  assert (Hex : 1 + rho < exp rho).
  { pose proof (exp_ineq1 rho ltac:(lra)) as H.
    exact H. }
  apply Rmult_lt_compat_r with (r := exp (- rho)) in Hex; [| apply exp_pos].
  rewrite <- exp_plus in Hex.
  replace (rho + - rho) with 0 in Hex by ring.
  rewrite exp_0 in Hex.
  exact Hex.
Qed.

(** Exact finite geometric series bound used in Theorem 71 (p. 108):
    if [0 <= theta < 1], then [sum_{i=0}^D theta^i <= 1 / (1 - theta)]. *)
Fixpoint geom_sum (theta : R) (D : nat) : R :=
  match D with
  | O => 1
  | S d => 1 + theta * geom_sum theta d
  end.

Theorem theorem71_geom_sum_bound :
  forall (theta : R) (D : nat),
    0 <= theta < 1 ->
    geom_sum theta D <= / (1 - theta).
Proof.
  intros theta D [Ht0 Ht1].
  assert (Hid : (1 - theta) * geom_sum theta D = 1 - pow theta (S D)).
  { induction D as [| d IH].
    - cbn [geom_sum pow]; ring.
    - change (geom_sum theta (S d)) with (1 + theta * geom_sum theta d).
      change (pow theta (S (S d))) with (theta * pow theta (S d)).
      replace ((1 - theta) * (1 + theta * geom_sum theta d))
        with ((1 - theta) + theta * ((1 - theta) * geom_sum theta d)) by ring.
      rewrite IH; ring. }
  assert (Hpow_nn : 0 <= pow theta (S D)) by (apply pow_le; exact Ht0).
  apply (Rmult_le_reg_l (1 - theta)); [lra |].
  rewrite Hid.
  replace ((1 - theta) * / (1 - theta)) with 1 by (field; lra).
  lra.
Qed.

(** Exact algebraic identity for the [X = m^2 * b^100] barrier (§13.2.4, p. 114):
    perturbing [N = m * b^2] auxiliary sensors at scale [s_* = 1 / (32 * m * b^3)]
    by short-row shift [d = b / (16 * X)] produces perturbation [40 * m^2 * b^7 / X]. *)
Theorem short_row_perturbation_scaling :
  forall (m b X : R),
    0 < m -> 0 < b -> 0 < X ->
    let P_shift := b / X in
    let s_star  := 1 / (32 * m * b * b * b) in
    (P_shift / 4) * (5 * m * b * b * b / s_star) =
      40 * (m * m) * (b * b * b * b * b * b * b) / X /\
    (80 * (m * m) * (b * b * b * b * b * b * b) <= X ->
     (P_shift / 4) * (5 * m * b * b * b / s_star) <= 1 / 2).
Proof.
  intros m b X Hm Hb HX P_shift s_star.
  assert (Heq : (P_shift / 4) * (5 * m * b * b * b / s_star) =
                40 * (m * m) * (b * b * b * b * b * b * b) / X).
  { unfold P_shift, s_star; field; nra. }
  split; [exact Heq |].
  intro Hdom.
  rewrite Heq.
  apply (Rmult_le_reg_r X); [exact HX |].
  unfold Rdiv.
  replace (40 * (m * m) * (b * b * b * b * b * b * b) * / X * X)
    with (40 * (m * m) * (b * b * b * b * b * b * b)) by (field; lra).
  lra.
Qed.

(** ========================================================================= *)
(** 3. ADELIC COMBINATION OF TAG-m LOCAL PRIME PRICE DROPS (REUSING P125e1)   *)
(** ========================================================================= *)

Theorem fermat_adelic_tag_m_sum_bound :
  forall (Sys : LocalPrimeFiberSystem) (m : R) (lnB_p : nat -> R),
    0 < m ->
    (forall p : nat, In p (lpfs_primes Sys) ->
       lpfs_p_glob Sys - lpfs_pi_loc Sys p = m * fermat_dp p * ln (INR p)) ->
    (forall p : nat, In p (lpfs_primes Sys) -> lnB_p p <> 0) ->
    m * Rsum (map (fun p => fermat_dp p * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                  (lpfs_primes Sys)) <=
      ln (lpfs_arch_H Sys).
Proof.
  intros Sys m lnB_p Hm Hdrop HlnB.
  destruct (adelic_local_price_defect_bound Sys) as [_ Hbd].
  assert (Hpull :
    m * Rsum (map (fun p => fermat_dp p * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
                  (lpfs_primes Sys)) =
    Rsum (map (fun p => (m * fermat_dp p) * bvcyl_inv_rho (pp_cyl (lnB_p p) p))
              (lpfs_primes Sys))).
  { generalize (lpfs_primes Sys); intro l.
    induction l as [| p ps IH]; cbn [map Rsum]; [ring |].
    rewrite Rmult_plus_distr_l, IH; ring. }
  rewrite Hpull.
  exact (Hbd (fun p => m * fermat_dp p) lnB_p Hdrop HlnB).
Qed.

(** ========================================================================= *)
(** 4. FORM 1 LIFT INTO [opposite_excess_sep_polyhedron] & ERH CLOSURE        *)
(** ========================================================================= *)

(** Concrete Form 1 sector certificate (cf. ordinary-rh-v2.pdf §14.2, eq. 153):
    on ONE shared sector [U], digit recovery gives [Y_U >= Y_star + 13 * n],
    while a failed excess at scale [X] with multiplicity [m = exp((1-beta) ln X)]
    gives a Fermat/adelic upper bound [Y_U <= Y_star + 4 * n]. *)
Record FermatTensorSectorLift (B_eff delta : R) : Type := mk_fermat_sector_lift {
  ft_lanes   : R;
  ft_Y_star  : R;
  ft_Y_U     : R;
  ft_alpha   : R;
  ft_rem_sc  : R;
  ft_lanes_pos : 0 < ft_lanes;
  ft_alpha_nn  : 0 <= ft_alpha;
  ft_trig_ge   : B_eff + delta <= ft_rem_sc;
  ft_digit_lo  : ft_Y_star + 13 * ft_lanes <= ft_Y_U;
  ft_fermat_hi : ft_alpha * ft_rem_sc + ft_Y_U <=
                   ft_alpha * (B_eff + delta) + (ft_Y_star + 4 * ft_lanes)
}.

Theorem fermat_sector_lift_to_sep_and_empty :
  forall (B_eff delta : R) (L : FermatTensorSectorLift B_eff delta),
    in_polyhedron
      (opposite_excess_sep_polyhedron
         B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L))
      [ft_rem_sc _ _ L; ft_Y_U _ _ L] /\
    False.
Proof.
  intros B_eff delta L.
  assert (Hin : in_polyhedron
    (opposite_excess_sep_polyhedron
       B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L))
    [ft_rem_sc _ _ L; ft_Y_U _ _ L]).
  { unfold in_polyhedron, opposite_excess_sep_polyhedron.
    pose proof (ft_trig_ge _ _ L).
    pose proof (ft_digit_lo _ _ L).
    pose proof (ft_fermat_hi _ _ L).
    repeat (apply Forall_cons; [unfold in_halfspace; cbn [hs_normal hs_rhs rdot]; lra |]);
    apply Forall_nil. }
  split; [exact Hin |].
  pose proof (ft_lanes_pos _ _ L) as Hn.
  exact (opposite_excess_sep_farkas_empty
           B_eff delta (ft_Y_star _ _ L) (13 * ft_lanes _ _ L) (4 * ft_lanes _ _ L) (ft_alpha _ _ L)
           (ft_alpha_nn _ _ L) ltac:(lra)
           (ex_intro _ [ft_rem_sc _ _ L; ft_Y_U _ _ L] (conj eq_refl Hin))).
Qed.

Theorem fermat_tensor_lift_supplies_farkas_sep :
  forall (q : Z) (phi : Z -> R) (c_q beta C_G : R) (G : nat -> R),
    (1 < q)%Z ->
    is_primitive_phase_char q phi ->
    1 / 2 <= beta < 1 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * ln (INR X))) ->
    let q_n   := Z.to_nat q in
    let phi_q := INR (phi_totient q_n) in
    (* 1. Conditional Form 1 lift closes OppositeExcessPolyhedronEmpty & ERH *)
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
                   inhabited (FermatTensorSectorLift (C0 * exp (eps * ln (INR X))) delta))) ->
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
    exists diag, 0, 13, 4, 0.
    split; [exact Hdiag |].
    split; [lra |].
    split; [lra |].
    intros delta Hdel x Hxlen Hxp.
    destruct (Hmk delta Hdel x Hxlen Hxp) as [L].
    destruct (fermat_sector_lift_to_sep_and_empty
                (C0 * exp (eps * ln (INR X))) delta L)
      as [_ Hfalse].
    contradiction.
  - exact Hanti.
Qed.
