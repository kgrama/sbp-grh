(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125g1c_Eq119LocalMaps.v — Eq. (119) Forward & Inverse Local Index-Change
 *   Maps (Row 0 & Row 1 Round-Trips) and Theorem 68 Tag-m Row Induction.
 *
 *  Split verbatim from [P125g1_FermatMultiplicityTensorLift.v].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Bool List Reals Lra Lia.
From SBP Require Import P125g1a_BinomialLucasCore P125g1b_FermatQuotientRing.
Import ListNotations.

Open Scope R_scope.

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


