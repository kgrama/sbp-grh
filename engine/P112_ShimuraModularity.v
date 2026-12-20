(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P112_ShimuraModularity.v — Elliptic Frobenius Trace, Deuring Supersingular
 *   Vanishing, Frey Curve Radical Collapse, and Modularity + Ribet -> FLT.
 *
 *  Composes:
 *    - N12_QuadraticLine            (`qleg`, `qleg_range`, `qleg_0`, `qleg_mod`,
 *                                    `qleg_mul`, `qleg_neg_one`)
 *    - N14_DivisorConvLine          (`Zsum_l`)
 *    - N16_RadicalLine              (`rad`, `rad_le`, `rad_mul_le`, `rad_pow_le`,
 *                                    `rad_pow_le_rad`)
 *    - P87s_KuttakaModularInversion (`kuttaka_mat_0_is_radial_mirror`)
 *    - P111_MordellShafarevich      (`fermat_solution`)
 *
 *  Section 3 is computable on [nat] / [Z] and extractable
 *  (`cnn/extract/Extract_ShimuraCuspForm.v`): `genus_X0`, `cusp_form_check`,
 *  `modular_match_check`, `ec_ap`, `cubic_ap`, `frey_ap`.
 *  [Weight2CuspForm N] carries necessary conditions only (non-zero space,
 *  Hasse-Deligne bound); it is not the analytic definition, and [genus_X0]
 *  is the genus formula, not a proved dimension count.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra Arith PeanoNat ZArith Lia List Bool.
Import ListNotations.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine N14_DivisorConvLine
                        N16_RadicalLine P00V_SelmerCylinder P03c_KisinJumpFrame
                        P87s_KuttakaModularInversion P87u_AllOddPrimePeriodZero
                        P111_MordellShafarevich.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. ELLIPTIC FROBENIUS TRACE [a_p(E)] ON THE SBP QUADRATIC LINE            *)
(** ========================================================================= *)

(** Short Weierstrass RHS [x^3 + A x + B]. *)
Definition ec_rhs (A B x : Z) : Z := x * x * x + A * x + B.

(** Exact Frobenius trace [a_p(E) = p + 1 - #E(F_p) = - sum_{x=0}^{p-1} (rhs(x)/p)]
    computed directly on [N12_QuadraticLine.qleg]. *)
Definition ec_ap (A B : Z) (p : nat) : Z :=
  - Zsum_l (map (fun x => qleg (Z.of_nat p) (ec_rhs A B (Z.of_nat x))) (seq 0 p)).

Lemma Zsum_l_rev : forall l,
  Zsum_l (rev l) = Zsum_l l.
Proof.
  induction l as [| h t IH]; cbn [rev Zsum_l fold_right]; [reflexivity |].
  rewrite Zsum_l_app, IH. cbn [Zsum_l fold_right]. lia.
Qed.

Lemma Zsum_l_abs_bound : forall l,
  (forall x, In x l -> Z.abs x <= 1) ->
  Z.abs (Zsum_l l) <= Z.of_nat (length l).
Proof.
  induction l as [| h t IH]; intros Hall; cbn [Zsum_l fold_right length]; [lia |].
  assert (Hh : Z.abs h <= 1) by (apply Hall; left; reflexivity).
  assert (Ht : Z.abs (Zsum_l t) <= Z.of_nat (length t))
    by (apply IH; intros x Hx; apply Hall; right; exact Hx).
  lia.
Qed.

(** Universal trivial trace bound: [|a_p(E)| <= p] for every [A, B, p]. *)
Theorem ec_ap_abs_le_p : forall (A B : Z) (p : nat),
  Z.abs (ec_ap A B p) <= Z.of_nat p.
Proof.
  intros A B p. unfold ec_ap. rewrite Z.abs_opp.
  set (l := map (fun x => qleg (Z.of_nat p) (ec_rhs A B (Z.of_nat x))) (seq 0 p)).
  assert (Hlen : length l = p) by (unfold l; rewrite length_map, length_seq; reflexivity).
  rewrite <- Hlen. apply Zsum_l_abs_bound. intros v Hv.
  unfold l in Hv. apply in_map_iff in Hv as [x [<- _]].
  destruct (qleg_range (Z.of_nat p) (ec_rhs A B (Z.of_nat x))) as [-> | [-> | ->]]; lia.
Qed.

Lemma rev_seq_mirror : forall k a : nat,
  rev (seq a k) = map (fun x => (2 * a + k - 1 - x)%nat) (seq a k).
Proof.
  induction k as [| k' IH]; intros a; [reflexivity |].
  rewrite seq_S with (len := k') at 2.
  cbn [seq rev].
  rewrite IH, <- seq_shift, map_map, map_app. cbn [map].
  f_equal.
  - apply map_ext_in. intros x Hx. apply in_seq in Hx. lia.
  - f_equal. lia.
Qed.

Lemma Zsum_l_map_neg : forall (A : Type) (f : A -> Z) (l : list A),
  Zsum_l (map (fun x => - f x) l) = - Zsum_l (map f l).
Proof.
  intros A f l. induction l as [| h t IH]; cbn [map Zsum_l fold_right]; lia.
Qed.

(** Deuring's supersingular trace theorem on [N12_QuadraticLine]:
    for EVERY prime [p == 3 (mod 4)] and EVERY [A : Z], the CM elliptic curve
    [y^2 = x^3 + A x] has exact Frobenius trace [a_p(E) = 0]. *)
Theorem ec_ap_supersingular_3mod4 : forall (A : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (Z.of_nat p) mod 4 = 3 ->
  ec_ap A 0 p = 0.
Proof.
  intros A p Hp Hmod4.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  pose proof (Z_div_mod_eq_full (Z.of_nat p) 4) as H4.
  assert (Hp3 : 2 < Z.of_nat p) by lia.
  assert (Hq_neg1 : qleg (Z.of_nat p) (- 1) = - 1).
  { rewrite qleg_neg_one by assumption.
    assert (Hodd : Z.even ((Z.of_nat p - 1) / 2) = false).
    { destruct (Z.even ((Z.of_nat p - 1) / 2)) eqn:E; [| reflexivity].
      apply Z.even_spec in E as [k Hk].
      assert (H2 : (Z.of_nat p - 1) / 2 = 2 * (Z.of_nat p / 4) + 1).
      { replace (Z.of_nat p - 1) with ((2 * (Z.of_nat p / 4) + 1) * 2) by lia.
        rewrite Z.div_mul by lia. reflexivity. }
      lia. }
    rewrite Hodd. reflexivity. }
  unfold ec_ap.
  destruct p as [| p']; [lia |].
  cbn [seq map Zsum_l fold_right].
  replace (ec_rhs A 0 (Z.of_nat 0)) with 0 by (unfold ec_rhs; simpl; ring).
  rewrite qleg_0 by lia.
  set (f := fun x : nat => qleg (Z.of_nat (S p')) (ec_rhs A 0 (Z.of_nat x))).
  assert (Hsum_eq : Zsum_l (map f (seq 1 p')) = - Zsum_l (map f (seq 1 p'))).
  { rewrite <- (Zsum_l_rev (map f (seq 1 p'))) at 1.
    rewrite <- map_rev, rev_seq_mirror, map_map.
    rewrite <- Zsum_l_map_neg. f_equal. apply map_ext_in.
    intros x Hx. apply in_seq in Hx. unfold f.
    replace (2 * 1 + p' - 1 - x)%nat with (S p' - x)%nat by lia.
    rewrite <- (qleg_mod (Z.of_nat (S p')) (ec_rhs A 0 (Z.of_nat (S p' - x)))) by lia.
    assert (Hmod : ec_rhs A 0 (Z.of_nat (S p' - x)) mod Z.of_nat (S p') =
                   (- ec_rhs A 0 (Z.of_nat x)) mod Z.of_nat (S p')).
    { set (P := Z.of_nat (S p')). set (X := Z.of_nat x).
      replace (Z.of_nat (S p' - x)) with (P - X) by (unfold P, X; lia).
      unfold ec_rhs.
      replace ((P - X) * (P - X) * (P - X) + A * (P - X) + 0)
        with (- (X * X * X + A * X + 0) + (P * P - 3 * P * X + 3 * X * X + A) * P) by ring.
      rewrite Z.mod_add by lia. reflexivity. }
    rewrite Hmod, qleg_mod by lia.
    replace (- ec_rhs A 0 (Z.of_nat x)) with (- 1 * ec_rhs A 0 (Z.of_nat x)) by ring.
    rewrite qleg_mul by assumption. rewrite Hq_neg1. ring. }
  lia.
Qed.

(** ========================================================================= *)
(** 2. FREY ELLIPTIC CURVE: EXACT DISCRIMINANT & RADICAL COLLAPSE             *)
(** ========================================================================= *)

(** Discriminant [16 * ((r1 - r2)(r2 - r3)(r3 - r1))^2] of [y^2 = (x-r1)(x-r2)(x-r3)]. *)
Definition cubic_disc (r1 r2 r3 : Z) : Z :=
  16 * ((r1 - r2) * (r2 - r3) * (r3 - r1)) ^ 2.

(** Frey curve [y^2 = x (x - a^n) (x + b^n)] for a Fermat triple [a^n + b^n = c^n]:
    its discriminant is identically [16 * (a * b * c)^(2n)]. *)
Theorem frey_disc_exact : forall a b c n : nat,
  (a ^ n + b ^ n = c ^ n)%nat ->
  cubic_disc 0 (Z.of_nat (a ^ n)) (- Z.of_nat (b ^ n)) =
  Z.of_nat (16 * (a * b * c) ^ (2 * n)).
Proof.
  intros a b c n Heq.
  unfold cubic_disc.
  replace (0 - Z.of_nat (a ^ n)) with (- Z.of_nat (a ^ n)) by ring.
  replace (Z.of_nat (a ^ n) - - Z.of_nat (b ^ n)) with (Z.of_nat (c ^ n)) by lia.
  replace (- Z.of_nat (b ^ n) - 0) with (- Z.of_nat (b ^ n)) by ring.
  replace ((- Z.of_nat (a ^ n) * Z.of_nat (c ^ n) * - Z.of_nat (b ^ n)) ^ 2)
    with ((Z.of_nat (a ^ n) * Z.of_nat (b ^ n) * Z.of_nat (c ^ n)) *
          (Z.of_nat (a ^ n) * Z.of_nat (b ^ n) * Z.of_nat (c ^ n))) by ring.
  replace 16 with (Z.of_nat 16) by reflexivity.
  rewrite <- !Nat2Z.inj_mul.
  f_equal.
  replace (a ^ n * b ^ n * c ^ n)%nat with ((a * b * c) ^ n)%nat
    by (rewrite !Nat.pow_mul_l; reflexivity).
  replace (2 * n)%nat with (n + n)%nat by lia.
  rewrite Nat.pow_add_r. reflexivity.
Qed.

(** Frey radical collapse: although the Frey discriminant grows as
    [16 * (a * b * c)^(2n)], its radical (conductor prime support) collapses
    to [<= 2 * rad a * rad b * rad c <= 2 * a * b * c], independent of [n]. *)
Theorem frey_rad_collapse : forall a b c n : nat,
  (1 <= n)%nat ->
  fermat_solution a b c n ->
  (rad (16 * (a * b * c) ^ (2 * n)) <= 2 * rad a * rad b * rad c)%nat /\
  (2 * rad a * rad b * rad c <= 2 * a * b * c)%nat.
Proof.
  intros a b c n Hn [Ha [Hb [Hc _]]].
  assert (Habc : (1 <= a * b * c)%nat) by nia.
  assert (Hpow : (1 <= (a * b * c) ^ (2 * n))%nat)
    by (pose proof (Nat.pow_nonzero (a * b * c) (2 * n) ltac:(lia)); lia).
  assert (H16 : (rad 16 <= 2)%nat).
  { replace 16%nat with (2 ^ 4)%nat by reflexivity. apply rad_pow_le; lia. }
  split.
  - apply Nat.le_trans with (rad 16 * rad ((a * b * c) ^ (2 * n)))%nat;
      [apply rad_mul_le; lia |].
    apply Nat.le_trans with (2 * rad (a * b * c))%nat;
      [apply Nat.mul_le_mono; [exact H16 | apply rad_pow_le_rad; lia] |].
    apply Nat.le_trans with (2 * (rad (a * b) * rad c))%nat;
      [apply Nat.mul_le_mono_l, rad_mul_le; nia |].
    apply Nat.le_trans with (2 * ((rad a * rad b) * rad c))%nat;
      [apply Nat.mul_le_mono_l, Nat.mul_le_mono_r, rad_mul_le; assumption |].
    replace (2 * (rad a * rad b * rad c))%nat with (2 * rad a * rad b * rad c)%nat by ring.
    lia.
  - pose proof (rad_le a Ha). pose proof (rad_le b Hb). pose proof (rad_le c Hc).
    replace (2 * rad a * rad b * rad c)%nat with (2 * (rad a * rad b * rad c))%nat by ring.
    replace (2 * a * b * c)%nat with (2 * (a * b * c))%nat by ring.
    apply Nat.mul_le_mono_l, Nat.mul_le_mono; [apply Nat.mul_le_mono; assumption | assumption].
Qed.

(** ========================================================================= *)
(** 3. COMPUTABLE WEIGHT-2 CUSP-FORM MODEL, MODULARITY + RIBET -> FLT         *)
(** ========================================================================= *)

(** ** 3.1 Genus of [X_0(N)] = [dim S_2(Gamma_0(N))], computed on [nat]. *)

Definition nat_totient (m : nat) : nat :=
  length (filter (fun k => Nat.eqb (Nat.gcd k m) 1) (seq 1 m)).

(** Index [[SL2(Z) : Gamma_0(N)] = N * prod_{p | N} (1 + 1/p)]. *)
Definition x0_index (N : nat) : nat :=
  (N / rad N * nat_prod (map S (prime_factors N)))%nat.

(** Elliptic points of order 2: solutions of [x^2 + 1 = 0 (mod N)]. *)
Definition x0_nu2 (N : nat) : nat :=
  length (filter (fun x => Nat.eqb ((x * x + 1) mod N) 0) (seq 0 N)).

(** Elliptic points of order 3: solutions of [x^2 + x + 1 = 0 (mod N)]. *)
Definition x0_nu3 (N : nat) : nat :=
  length (filter (fun x => Nat.eqb ((x * x + x + 1) mod N) 0) (seq 0 N)).

(** Cusps: [sum_{d | N} phi (gcd d (N / d))]. *)
Definition x0_cusps (N : nat) : nat :=
  fold_right Nat.add 0%nat
    (map (fun d => nat_totient (Nat.gcd d (N / d))) (divisors N)).

(** [g = 1 + index / 12 - nu2 / 4 - nu3 / 3 - cusps / 2]. *)
Definition genus_X0 (N : nat) : nat :=
  Z.to_nat ((12 + Z.of_nat (x0_index N) - 3 * Z.of_nat (x0_nu2 N)
             - 4 * Z.of_nat (x0_nu3 N) - 6 * Z.of_nat (x0_cusps N)) / 12).

Example genus_X0_1 : genus_X0 1 = 0%nat.  Proof. reflexivity. Qed.
Example genus_X0_2 : genus_X0 2 = 0%nat.  Proof. reflexivity. Qed.
Example genus_X0_11 : genus_X0 11 = 1%nat. Proof. reflexivity. Qed.
Example genus_X0_32 : genus_X0 32 = 1%nat. Proof. reflexivity. Qed.
Example genus_X0_37 : genus_X0 37 = 2%nat. Proof. reflexivity. Qed.

(** ** 3.2 Weight-2 cusp-form model of level [N].

    Coefficient data [mf_ap] on primes with two necessary conditions of a
    weight-2 cuspidal eigenform on [Gamma_0(N)]: the space is non-zero
    ([1 <= genus_X0 N]) and the Hasse-Deligne bound [a_p^2 <= 4 p] holds at
    every good prime. Both are decidable on any finite prime range
    ([cusp_form_check]). *)
Record Weight2CuspForm (N : nat) : Type := {
  mf_ap : nat -> Z;
  mf_genus_pos : (1 <= genus_X0 N)%nat;
  mf_hasse : forall p : nat,
    Z.prime (Z.of_nat p) -> ~ Nat.divide p N ->
    mf_ap p * mf_ap p <= 4 * Z.of_nat p
}.

(** [dim S_2(Gamma_0(2)) = 0]: the level-2 model is empty. *)
Theorem no_weight2_cusp_form_level_2 : Weight2CuspForm 2 -> False.
Proof.
  intros f. pose proof (mf_genus_pos 2 f) as Hg.
  rewrite genus_X0_2 in Hg. lia.
Qed.

Definition hasse_ok (p : nat) (a : Z) : bool := a * a <=? 4 * Z.of_nat p.

(** Finite-range checker for the two record conditions on primes [2 .. bound]. *)
Definition cusp_form_check (N : nat) (ap : nat -> Z) (bound : nat) : bool :=
  (Nat.leb 1 (genus_X0 N) &&
   forallb (fun p => negb (is_prime_spf p) || Nat.eqb (N mod p) 0 || hasse_ok p (ap p))
           (seq 2 (bound - 1)))%bool.

(** Finite-range checker that [ap] equals a trace table [tr] at good primes. *)
Definition modular_match_check (N : nat) (ap tr : nat -> Z) (bound : nat) : bool :=
  forallb (fun p => (negb (is_prime_spf p) || Nat.eqb (N mod p) 0 || Z.eqb (ap p) (tr p))%bool)
          (seq 2 (bound - 1)).

Theorem cusp_form_check_sound : forall (N : nat) (f : Weight2CuspForm N) (bound : nat),
  cusp_form_check N (mf_ap N f) bound = true.
Proof.
  intros N f bound. unfold cusp_form_check.
  apply andb_true_iff. split; [apply Nat.leb_le, (mf_genus_pos N f) |].
  apply forallb_forall. intros p Hin. apply in_seq in Hin.
  destruct (is_prime_spf p) eqn:Hpr; [| reflexivity].
  cbn [negb orb].
  destruct (Nat.eqb_spec (N mod p) 0) as [H0 | Hne]; [reflexivity |].
  cbn [orb]. unfold hasse_ok. apply Z.leb_le.
  apply (mf_hasse N f p); [apply is_prime_spf_iff_Zprime; exact Hpr |].
  intros Hdiv. apply Hne. apply nat_mod_0_iff_divide; [lia | exact Hdiv].
Qed.

(** Taniyama-Shimura-Weil modularity for a short Weierstrass curve
    [y^2 = x^3 + A x + B] at level [N]: a [Weight2CuspForm N] whose
    coefficients equal the Frobenius trace [ec_ap A B p] at every good prime. *)
Definition is_modular_ec (A B : Z) (N : nat) : Prop :=
  exists f : Weight2CuspForm N,
    forall p : nat,
      Z.prime (Z.of_nat p) -> ~ Nat.divide p N ->
      mf_ap N f p = ec_ap A B p.

(** No curve is modular of level 2 in this model. *)
Theorem not_modular_ec_level_2 : forall A B : Z, ~ is_modular_ec A B 2.
Proof.
  intros A B [f _]. exact (no_weight2_cusp_form_level_2 f).
Qed.

(** A modular curve passes both finite-range checkers at every bound. *)
Theorem modular_ec_checks_sound : forall (A B : Z) (N : nat),
  is_modular_ec A B N ->
  exists f : Weight2CuspForm N,
    forall bound : nat,
      cusp_form_check N (mf_ap N f) bound = true /\
      modular_match_check N (mf_ap N f) (ec_ap A B) bound = true.
Proof.
  intros A B N [f Hf]. exists f. intros bound.
  split; [apply cusp_form_check_sound |].
  unfold modular_match_check. apply forallb_forall. intros p Hin. apply in_seq in Hin.
  destruct (is_prime_spf p) eqn:Hpr; [| reflexivity].
  cbn [negb orb].
  destruct (Nat.eqb_spec (N mod p) 0) as [H0 | Hne]; [reflexivity |].
  cbn [orb]. apply Z.eqb_eq.
  apply Hf; [apply is_prime_spf_iff_Zprime; exact Hpr |].
  intros Hdiv. apply Hne. apply nat_mod_0_iff_divide; [lia | exact Hdiv].
Qed.

(** Any modular form matching the CM curve [y^2 = x^3 + A x] must have
    vanishing Fourier coefficients [a_p(f) = 0] at all good primes [p == 3 (mod 4)]. *)
Corollary modular_cm_curve_vanishes_3mod4 : forall (A : Z) (N : nat),
  is_modular_ec A 0 N ->
  exists f : Weight2CuspForm N,
    forall p : nat,
      Z.prime (Z.of_nat p) -> ~ Nat.divide p N ->
      (Z.of_nat p) mod 4 = 3 ->
      mf_ap N f p = 0.
Proof.
  intros A N [f Hf]. exists f.
  intros p Hp Hnd Hmod4.
  rewrite Hf by assumption.
  apply ec_ap_supersingular_3mod4; assumption.
Qed.

(** ** 3.3 Frey curve trace and the Wiles + Ribet bridge. *)

(** Frobenius trace of [y^2 = (x - r1)(x - r2)(x - r3)] on [N12.qleg]. *)
Definition cubic_ap (r1 r2 r3 : Z) (p : nat) : Z :=
  - Zsum_l (map (fun x => qleg (Z.of_nat p)
                    ((Z.of_nat x - r1) * (Z.of_nat x - r2) * (Z.of_nat x - r3)))
                (seq 0 p)).

(** Trace of the Frey curve [y^2 = x (x - a^n) (x + b^n)]. *)
Definition frey_ap (a b n p : nat) : Z :=
  cubic_ap 0 (Z.of_nat (a ^ n)) (- Z.of_nat (b ^ n)) p.

Theorem cubic_ap_abs_le_p : forall (r1 r2 r3 : Z) (p : nat),
  Z.abs (cubic_ap r1 r2 r3 p) <= Z.of_nat p.
Proof.
  intros r1 r2 r3 p. unfold cubic_ap. rewrite Z.abs_opp.
  set (l := map _ (seq 0 p)).
  assert (Hlen : length l = p) by (unfold l; rewrite length_map, length_seq; reflexivity).
  rewrite <- Hlen. apply Zsum_l_abs_bound. intros v Hv.
  unfold l in Hv. apply in_map_iff in Hv as [x [<- _]].
  match goal with |- Z.abs (qleg ?P ?X) <= 1 =>
    destruct (qleg_range P X) as [-> | [-> | ->]]; lia end.
Qed.

(** The Frey curve of [(a, b, n)] is modular of level [N]. *)
Definition is_modular_frey (a b n N : nat) : Prop :=
  exists f : Weight2CuspForm N,
    forall q : nat,
      Z.prime (Z.of_nat q) -> ~ Nat.divide q N ->
      mf_ap N f q = frey_ap a b n q.

(** Level-2 descent: a [Weight2CuspForm 2] congruent to the Frey trace
    modulo [n] at every prime not dividing [2 a b c]. *)
Definition frey_level2_descent (a b c n : nat) : Prop :=
  exists g : Weight2CuspForm 2,
    forall q : nat,
      Z.prime (Z.of_nat q) -> ~ Nat.divide q (2 * a * b * c) ->
      (mf_ap 2 g q - frey_ap a b n q) mod Z.of_nat n = 0.

(** Wiles + Ribet bridge:
    (1) Semistable modularity (Wiles 1995): the Frey curve of a Fermat
        solution is modular of some level [N].
    (2) Ribet's level lowering (1990): a modular Frey curve for prime
        [p >= 5] has a level-2 descent.
    [dim S_2(Gamma_0(2)) = 0] is [no_weight2_cusp_form_level_2], not a
    hypothesis. *)
Theorem modularity_and_ribet_implies_flt :
  (forall a b c p : nat,
     Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
     exists N : nat, is_modular_frey a b p N) ->
  (forall a b c p N : nat,
     Z.prime (Z.of_nat p) -> (5 <= p)%nat -> fermat_solution a b c p ->
     is_modular_frey a b p N -> frey_level2_descent a b c p) ->
  forall a b c p : nat,
    Z.prime (Z.of_nat p) -> (5 <= p)%nat -> ~ fermat_solution a b c p.
Proof.
  intros Hwiles Hribet a b c p Hp Hp5 Hsol.
  destruct (Hwiles a b c p Hp Hp5 Hsol) as [N Hmod].
  destruct (Hribet a b c p N Hp Hp5 Hsol Hmod) as [g _].
  exact (no_weight2_cusp_form_level_2 g).
Qed.

(** SBP modular S-involution link: [kuttaka_mat 0] in
    [P87s_KuttakaModularInversion] is the exact radial modular inversion
    [t |-> 1 / t] governing the theta/modular transformation. *)
Theorem shimura_kuttaka_S_involution : forall t : R,
  (0 < t)%R ->
  mat2_mobius (kuttaka_mat 0) t = (/ t)%R.
Proof.
  intros t Ht.
  exact (proj1 (kuttaka_mat_0_is_radial_mirror t Ht)).
Qed.

(** ========================================================================= *)
(** 5. P87u O(1) INTEGER BALANCE & P00V/P03c SELMER-KISIN BUDGET ON P112      *)
(** ========================================================================= *)

(** Direct O(1) Legendre balance on the quadratic line underlying [ec_ap]:
    for every odd prime [p] and every [X], [|sum_{n=1}^X qleg p n| < p]. *)
Theorem shimura_qleg_integer_balance : forall p (X : nat),
  Z.prime p -> 2 < p ->
  Z.abs (Zsum_nat (fun k => qleg p (Z.of_nat (S k))) X) < p.
Proof.
  exact qleg_integer_balance_O1.
Qed.

(** Couples [P00V_SelmerCylinder] cardinality with [P03c_KisinJumpFrame]
    jump-lattice determinant clearing on the modularity / deformation layer. *)
Theorem shimura_kisin_selmer_budget :
  forall {G : Type} (p m_sel : Z) (j1 j2 : nat) (A : mat2)
         (mulG : G -> G -> G) (chi : G -> Z)
         (locals : list ((G -> Z) -> Prop)) (active_gens : list G) (cs : list (G -> Z)),
  0 < p -> 0 < m_sel ->
  is_kisin_jump_frame p j1 j2 A ->
  NoDup (map (cocycle_vec m_sel active_gens) cs) ->
  Forall (in_selmer_cylinder m_sel mulG chi locals) cs ->
  (ln (IZR (Z.abs (mat2_det A))) = INR (j1 + j2) * ln (IZR p))%R /\
  (length cs <= (Z.to_nat m_sel) ^ (length active_gens))%nat.
Proof.
  intros G p m_sel j1 j2 A mulG chi locals active_gens cs Hp Hm Hfr Hnd Hsel.
  split.
  - apply kisin_jump_log_denom_eq; assumption.
  - eapply selmer_cylinder_active_count_bound; eassumption.
Qed.
