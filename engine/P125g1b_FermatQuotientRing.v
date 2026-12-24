(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g1b_FermatQuotientRing.v — Truncated Bivariate Quotient Ring
 *   Z[A, B] / (A^p - a, B^p - b), Lemma 65 (eq. 117-118), and J_{n,r}
 *   Exact p-Adic Divisibility (Theorem 67).
 *
 *  Split verbatim from [P125g1_FermatMultiplicityTensorLift.v].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import P125g1a_BinomialLucasCore.
Import ListNotations.

Open Scope R_scope.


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


(** 1e. Real Theorem 67: [J_{n,r}] exact divisibility [p ^ floor((n - r) / p) | J_{n,r}(x0, x1)]. *)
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


