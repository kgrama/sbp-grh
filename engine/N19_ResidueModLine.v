(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N19_ResidueModLine.v — Pure 1D Modular Residue, Unit & Frobenius Line
 *   (N19 pure 1D axis layer).
 *
 *  Built strictly on `Stdlib` (zero `P*` imports, zero `vm_compute`, zero
 *  `Admitted`, zero custom `Axiom`):
 *    1. Modular residue reduction `res_red m a := a mod m` and congruence
 *       `res_eq m a b` with exact equivalence to `(m | a - b)`.
 *    2. Unit group `res_unit m a := Z.gcd a m = 1` with closure under
 *       multiplication and cancellation (`res_unit_cancel`).
 *    3. Frobenius power map `frob_pow p a := a ^ Z.of_nat p` with
 *       multiplicativity (`frob_pow_mul`) and iteration (`frob_pow_comp`).
 *    4. Finite canonical residue box `res_box m` of exact cardinality
 *       `Z.to_nat m` (`res_box_NoDup`, `res_box_length`, `res_red_in_box`),
 *       feeding directly into `N17_SiegelPigeonholeLine`.
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith List FinFun Lia.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. MODULAR RESIDUE REDUCTION & CONGRUENCE                                 *)
(** ========================================================================= *)

Definition res_red (m a : Z) : Z := a mod m.

Definition res_eq (m a b : Z) : Prop := res_red m a = res_red m b.

Lemma res_eq_refl : forall m a, res_eq m a a.
Proof. intros m a. reflexivity. Qed.

Lemma res_eq_sym : forall m a b, res_eq m a b -> res_eq m b a.
Proof. intros m a b H. symmetry. exact H. Qed.

Lemma res_eq_trans : forall m a b c,
  res_eq m a b -> res_eq m b c -> res_eq m a c.
Proof. intros m a b c H1 H2. etransitivity; eassumption. Qed.

Lemma res_red_idem : forall m a,
  0 < m -> res_eq m (res_red m a) a.
Proof.
  intros m a Hm. unfold res_eq, res_red.
  apply Z.mod_mod. lia.
Qed.

Lemma res_eq_iff_divide : forall m a b,
  0 < m -> (res_eq m a b <-> (m | a - b)).
Proof.
  intros m a b Hm. unfold res_eq, res_red. split.
  - intros Heq.
    pose proof (Z.div_mod a m ltac:(lia)) as Ha.
    pose proof (Z.div_mod b m ltac:(lia)) as Hb.
    exists (a / m - b / m). lia.
  - intros [k Hk].
    replace a with (b + k * m) by lia.
    apply Z.mod_add. lia.
Qed.

Lemma res_add_compat : forall m a1 a2 b1 b2,
  0 < m ->
  res_eq m a1 a2 -> res_eq m b1 b2 ->
  res_eq m (a1 + b1) (a2 + b2).
Proof.
  intros m a1 a2 b1 b2 Hm Ha Hb.
  unfold res_eq, res_red in *.
  rewrite Z.add_mod by lia.
  rewrite Ha, Hb.
  rewrite <- Z.add_mod by lia.
  reflexivity.
Qed.

Lemma res_sub_compat : forall m a1 a2 b1 b2,
  0 < m ->
  res_eq m a1 a2 -> res_eq m b1 b2 ->
  res_eq m (a1 - b1) (a2 - b2).
Proof.
  intros m a1 a2 b1 b2 Hm Ha Hb.
  apply res_eq_iff_divide in Ha; [| exact Hm].
  apply res_eq_iff_divide in Hb; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  replace (a1 - b1 - (a2 - b2)) with ((a1 - a2) - (b1 - b2)) by ring.
  apply Z.divide_sub_r; assumption.
Qed.

Lemma res_mul_compat : forall m a1 a2 b1 b2,
  0 < m ->
  res_eq m a1 a2 -> res_eq m b1 b2 ->
  res_eq m (a1 * b1) (a2 * b2).
Proof.
  intros m a1 a2 b1 b2 Hm Ha Hb.
  unfold res_eq, res_red in *.
  rewrite Z.mul_mod by lia.
  rewrite Ha, Hb.
  rewrite <- Z.mul_mod by lia.
  reflexivity.
Qed.

(** ========================================================================= *)
(** 2. MULTIPLICATIVE UNITS MOD m                                             *)
(** ========================================================================= *)

Definition res_unit (m a : Z) : Prop := Z.gcd a m = 1.

Lemma res_unit_one : forall m, 0 < m -> res_unit m 1.
Proof. intros m Hm. unfold res_unit. apply Z.gcd_1_l. Qed.

Lemma res_unit_mul : forall m a b,
  res_unit m a -> res_unit m b -> res_unit m (a * b).
Proof.
  intros m a b Ha Hb. unfold res_unit in *.
  set (g := Z.gcd (a * b) m).
  assert (Hg0 : 0 <= g) by apply Z.gcd_nonneg.
  assert (Hg_ab : (g | a * b)) by apply Z.gcd_divide_l.
  assert (Hg_m : (g | m)) by apply Z.gcd_divide_r.
  assert (Hg_a : Z.gcd g a = 1).
  { apply Z.divide_antisym_nonneg; [apply Z.gcd_nonneg | lia | | apply Z.divide_1_l].
    rewrite <- Ha. apply Z.gcd_greatest.
    - apply Z.gcd_divide_r.
    - eapply Z.divide_trans; [apply Z.gcd_divide_l | exact Hg_m]. }
  assert (Hg_b : (g | b)) by (eapply Z.gauss; [exact Hg_ab | exact Hg_a]).
  apply Z.divide_antisym_nonneg; [exact Hg0 | lia | | apply Z.divide_1_l].
  rewrite <- Hb. apply Z.gcd_greatest; assumption.
Qed.

Theorem res_unit_cancel : forall m a x y,
  0 < m ->
  res_unit m a ->
  res_eq m (a * x) (a * y) ->
  res_eq m x y.
Proof.
  intros m a x y Hm Hu Hxy.
  apply res_eq_iff_divide in Hxy; [| exact Hm].
  apply res_eq_iff_divide; [exact Hm |].
  replace (a * x - a * y) with (a * (x - y)) in Hxy by ring.
  eapply Z.gauss; [exact Hxy |].
  rewrite Z.gcd_comm. exact Hu.
Qed.

(** ========================================================================= *)
(** 3. FROBENIUS POWER MAP ON THE RESIDUE LINE                                *)
(** ========================================================================= *)

Definition frob_pow (p : nat) (a : Z) : Z := a ^ Z.of_nat p.

Theorem frob_pow_mul : forall p a b,
  frob_pow p (a * b) = frob_pow p a * frob_pow p b.
Proof.
  intros p a b. unfold frob_pow. apply Z.pow_mul_l.
Qed.

Theorem frob_pow_one : forall p,
  frob_pow p 1 = 1.
Proof.
  intros p. unfold frob_pow. apply Z.pow_1_l. lia.
Qed.

Theorem frob_pow_comp : forall p q a,
  frob_pow p (frob_pow q a) = frob_pow (q * p)%nat a.
Proof.
  intros p q a. unfold frob_pow.
  rewrite <- Z.pow_mul_r by lia.
  rewrite Nat2Z.inj_mul. reflexivity.
Qed.

Theorem frob_pow_compat : forall m p a b,
  0 < m ->
  res_eq m a b ->
  res_eq m (frob_pow p a) (frob_pow p b).
Proof.
  intros m p a b Hm Hab.
  induction p as [| p' IH].
  - unfold frob_pow. simpl. apply res_eq_refl.
  - unfold frob_pow in *.
    rewrite Nat2Z.inj_succ.
    rewrite !Z.pow_succ_r by lia.
    apply res_mul_compat; assumption.
Qed.

(** ========================================================================= *)
(** 4. FINITE CANONICAL RESIDUE BOX (INTERFACE TO N17)                        *)
(** ========================================================================= *)

Definition res_box (m : Z) : list Z :=
  map Z.of_nat (seq 0 (Z.to_nat m)).

Theorem res_box_length : forall m,
  0 <= m -> length (res_box m) = Z.to_nat m.
Proof.
  intros m Hm. unfold res_box.
  rewrite length_map, length_seq. reflexivity.
Qed.

Theorem res_box_NoDup : forall m,
  NoDup (res_box m).
Proof.
  intros m. unfold res_box.
  apply Injective_map_NoDup.
  - intros x y H. lia.
  - apply seq_NoDup.
Qed.

Theorem res_red_in_box : forall m a,
  0 < m -> In (res_red m a) (res_box m).
Proof.
  intros m a Hm. unfold res_box, res_red.
  pose proof (Z.mod_pos_bound a m Hm) as [Hlo Hhi].
  apply in_map_iff.
  exists (Z.to_nat (a mod m)). split.
  - apply Z2Nat.id. exact Hlo.
  - apply in_seq. lia.
Qed.

(** ========================================================================= *)
(** 5. CYCLOTOMIC GALOIS GROUP (Z/qZ)^x & FROBENIUS ELEMENTS                  *)
(** ========================================================================= *)

Definition cyc_gal_mul (q a b : Z) : Z := res_red q (a * b).

Definition cyc_frob_elem (q p : Z) : Z := res_red q p.

Lemma res_unit_mod : forall q a,
  0 < q -> res_unit q a -> res_unit q (res_red q a).
Proof.
  intros q a Hq Ha. unfold res_unit, res_red in *.
  rewrite Z.gcd_mod by lia.
  rewrite Z.gcd_comm. exact Ha.
Qed.

Theorem cyc_gal_unit_closed : forall q a b,
  0 < q -> res_unit q a -> res_unit q b ->
  res_unit q (cyc_gal_mul q a b).
Proof.
  intros q a b Hq Ha Hb. unfold cyc_gal_mul.
  apply res_unit_mod; [exact Hq | apply res_unit_mul; assumption].
Qed.

Theorem cyc_frob_is_unit : forall q p,
  0 < q -> Z.gcd p q = 1 -> res_unit q (cyc_frob_elem q p).
Proof.
  intros q p Hq Hcop. unfold cyc_frob_elem.
  apply res_unit_mod; [exact Hq | exact Hcop].
Qed.

Theorem cyc_gal_id_mul : forall q,
  0 < q -> cyc_gal_mul q 1 1 = res_red q 1.
Proof.
  intros q Hq. unfold cyc_gal_mul. rewrite Z.mul_1_l. reflexivity.
Qed.

Theorem cyc_gal_assoc : forall q a b c,
  0 < q ->
  cyc_gal_mul q (cyc_gal_mul q a b) c = cyc_gal_mul q a (cyc_gal_mul q b c).
Proof.
  intros q a b c Hq. unfold cyc_gal_mul, res_red.
  rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia.
  rewrite Z.mul_assoc. reflexivity.
Qed.

(** Reduction modulo any divisor [m | q] is a multiplicative character of
    [(Z/qZ)^x]. *)
Theorem cyc_gal_div_char : forall q m a b,
  0 < q -> 0 < m -> (m | q) ->
  res_eq m (cyc_gal_mul q a b) (a * b).
Proof.
  intros q m a b Hq Hm [k Hk]. unfold cyc_gal_mul.
  apply res_eq_iff_divide; [exact Hm |].
  unfold res_red.
  pose proof (Z.div_mod (a * b) q ltac:(lia)) as Hdm.
  exists (- ((a * b) / q * k)). nia.
Qed.

(** ========================================================================= *)
(** 6. QUADRATIC HENSEL-REBASE LIFTING (m -> m^2 -> m^(2^k))                  *)
(** ========================================================================= *)

Definition hensel_inv_step (a u : Z) : Z := u * (2 - a * u).

Fixpoint hensel_inv_iter (k : nat) (a u : Z) : Z :=
  match k with
  | 0%nat => u
  | S k' => hensel_inv_step a (hensel_inv_iter k' a u)
  end.

(** One Newton/Hensel rebase step squares the modulus [m -> m * m]. *)
Theorem hensel_inv_step_squares : forall m a u,
  0 < m ->
  res_eq m (a * u) 1 ->
  res_eq (m * m) (a * hensel_inv_step a u) 1.
Proof.
  intros m a u Hm Hu.
  apply res_eq_iff_divide in Hu; [| exact Hm].
  destruct Hu as [q Hq].
  apply res_eq_iff_divide; [nia |].
  unfold hensel_inv_step.
  exists (- (q * q)).
  assert (Halg : a * (u * (2 - a * u)) - 1 = - ((a * u - 1) * (a * u - 1))) by ring.
  rewrite Halg, Hq. ring.
Qed.

(** Iterated Hensel rebase lifts a mod-[m] inverse to [mod m^(2^k)]. *)
Theorem hensel_inv_iter_spec : forall k m a u,
  0 < m ->
  res_eq m (a * u) 1 ->
  res_eq (m ^ (2 ^ Z.of_nat k)) (a * hensel_inv_iter k a u) 1.
Proof.
  induction k as [| k' IH]; intros m a u Hm Hu.
  - cbn [hensel_inv_iter]. rewrite Z.pow_0_r, Z.pow_1_r. exact Hu.
  - cbn [hensel_inv_iter].
    assert (Hpow_pos : 0 < m ^ (2 ^ Z.of_nat k')).
    { apply Z.pow_pos_nonneg; [exact Hm | apply Z.pow_nonneg; lia]. }
    assert (Hsq : m ^ (2 ^ Z.of_nat (S k')) =
                  m ^ (2 ^ Z.of_nat k') * m ^ (2 ^ Z.of_nat k')).
    { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      replace (2 * 2 ^ Z.of_nat k') with (2 ^ Z.of_nat k' + 2 ^ Z.of_nat k') by lia.
      apply Z.pow_add_r; apply Z.pow_nonneg; lia. }
    rewrite Hsq.
    apply hensel_inv_step_squares; [exact Hpow_pos | apply IH; assumption].
Qed.

(** Quadratic Hensel-rebase square-root step: lifts [x^2 == D (mod m)] to
    [x'^2 == D (mod m * m)] given the inverse [2 * x * u == 1 (mod m)]. *)
Definition hensel_sqrt_step (D x u : Z) : Z := x - (x * x - D) * u.

Theorem hensel_sqrt_step_squares : forall m D x u,
  0 < m ->
  res_eq m (x * x) D ->
  res_eq m (2 * x * u) 1 ->
  res_eq (m * m) (hensel_sqrt_step D x u * hensel_sqrt_step D x u) D.
Proof.
  intros m D x u Hm Hx Hu.
  apply res_eq_iff_divide in Hx; [| exact Hm].
  apply res_eq_iff_divide in Hu; [| exact Hm].
  destruct Hx as [qx Hqx].
  destruct Hu as [qu Hqu].
  apply res_eq_iff_divide; [nia |].
  unfold hensel_sqrt_step.
  exists (qx * qx * u * u - qx * qu).
  assert (Halg : (x - (x * x - D) * u) * (x - (x * x - D) * u) - D =
                 (x * x - D) * (x * x - D) * u * u - (x * x - D) * (2 * x * u - 1)) by ring.
  rewrite Halg, Hqx, Hqu. ring.
Qed.


