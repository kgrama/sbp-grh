(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87z_AdelicUnitaryOp.v — Adelic Rank-1 Unitary Operator U(1)(A)
 *   extending [SBP.polar.P38_QuantumPolar] across all finite places via
 *   [P00U_KuttakaNumberField] and [N19_ResidueModLine].
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom], zero P-inversions:
 *    1. Local finite-place unitary group [local_u1 D m u := res_eq m (qi_norm D u) 1]:
 *         - Closed under multiplication ([local_u1_mul]) and conjugation
 *           ([local_u1_conj]), with [qi_conj u] as exact mod-[m] inverse
 *           ([local_u1_inv]).
 *         - Exact local norm preservation ([local_u1_preserves_norm]).
 *    2. Adelic restricted-product operator [adelic_u1]:
 *         - Archimedean place: [P38_QuantumPolar.apply_unitary_phase] (exact 0
 *           amplitude drift on log-magnitude [rho]).
 *         - Finite places: [local_u1 D (mod_of p)] on a finite ramification list
 *           [au1_ram], equal to [qi_one] outside [au1_ram].
 *         - Closure under [adelic_u1_mul] ([adelic_u1_mul_valid]) and simultaneous
 *           archimedean + finite-place norm invariance ([adelic_u1_preserves_all_norms]).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith List Lia.
From SBP Require Import N19_ResidueModLine P00U_KuttakaNumberField.
From SBP.polar Require Import P31_PolarAdd P38_QuantumPolar.
Import ListNotations.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. LOCAL FINITE-PLACE UNITARY GROUP U(1)(Z/mZ) OVER Z[sqrt D]             *)
(** ========================================================================= *)

Definition local_u1 (D m : Z) (u : QuadInt) : Prop :=
  res_eq m (qi_norm D u) 1.

Lemma local_u1_one : forall D m,
  local_u1 D m qi_one.
Proof.
  intros D m. unfold local_u1, qi_norm, qi_one; cbn [fst snd].
  replace (1 * 1 - D * 0 * 0) with 1 by ring.
  apply res_eq_refl.
Qed.

Theorem local_u1_mul : forall D m u v,
  0 < m ->
  local_u1 D m u -> local_u1 D m v ->
  local_u1 D m (qi_mul D u v).
Proof.
  intros D m u v Hm Hu Hv. unfold local_u1 in *.
  rewrite qi_norm_mul.
  eapply res_eq_trans.
  - apply res_mul_compat; [exact Hm | exact Hu | exact Hv].
  - rewrite Z.mul_1_r. apply res_eq_refl.
Qed.

Theorem local_u1_conj : forall D m u,
  local_u1 D m u -> local_u1 D m (qi_conj u).
Proof.
  intros D m u Hu. unfold local_u1 in *.
  rewrite qi_norm_conj. exact Hu.
Qed.

Theorem local_u1_inv : forall D m u,
  local_u1 D m u ->
  res_eq m (fst (qi_mul D u (qi_conj u))) 1 /\
  snd (qi_mul D u (qi_conj u)) = 0.
Proof.
  intros D m u Hu. rewrite qi_mul_conj. cbn [fst snd].
  split; [exact Hu | reflexivity].
Qed.

(** Finite-place zero amplitude drift: multiplying by [u in U(1)(Z/mZ)]
    preserves [qi_norm D x] modulo [m]. *)
Theorem local_u1_preserves_norm : forall D m u x,
  0 < m ->
  local_u1 D m u ->
  res_eq m (qi_norm D (qi_mul D u x)) (qi_norm D x).
Proof.
  intros D m u x Hm Hu.
  rewrite qi_norm_mul.
  eapply res_eq_trans.
  - apply res_mul_compat; [exact Hm | exact Hu | apply res_eq_refl].
  - rewrite Z.mul_1_l. apply res_eq_refl.
Qed.

(** ========================================================================= *)
(** 2. ADELIC RESTRICTED-PRODUCT UNITARY OPERATOR U(1)(A)                     *)
(** ========================================================================= *)

Record adelic_u1 : Type := mk_adelic_u1 {
  au1_phi : Z;             (** archimedean phase rotation (P38_QuantumPolar) *)
  au1_ram : list Z;        (** finite set of ramified places *)
  au1_loc : Z -> QuadInt   (** local component at each finite place [p] *)
}.

Definition adelic_u1_valid (D : Z) (mod_of : Z -> Z) (g : adelic_u1) : Prop :=
  (forall p, In p (au1_ram g) -> 0 < mod_of p /\ local_u1 D (mod_of p) (au1_loc g p)) /\
  (forall p, ~ In p (au1_ram g) -> au1_loc g p = qi_one).

Definition adelic_u1_mul (D : Z) (g1 g2 : adelic_u1) : adelic_u1 :=
  mk_adelic_u1
    ((au1_phi g1 + au1_phi g2) mod POLAR_MODULUS)
    (au1_ram g1 ++ au1_ram g2)
    (fun p => qi_mul D (au1_loc g1 p) (au1_loc g2 p)).

Lemma qi_mul_one_l : forall D x, qi_mul D qi_one x = x.
Proof.
  intros D [a b]. unfold qi_mul, qi_one; cbn [fst snd]. f_equal; ring.
Qed.

Lemma qi_mul_one_r : forall D x, qi_mul D x qi_one = x.
Proof.
  intros D [a b]. unfold qi_mul, qi_one; cbn [fst snd]. f_equal; ring.
Qed.

Theorem adelic_u1_mul_valid : forall D mod_of g1 g2,
  adelic_u1_valid D mod_of g1 ->
  adelic_u1_valid D mod_of g2 ->
  adelic_u1_valid D mod_of (adelic_u1_mul D g1 g2).
Proof.
  intros D mod_of g1 g2 [H1in H1out] [H2in H2out].
  split; unfold adelic_u1_mul; cbn [au1_ram au1_loc].
  - intros p Hin. apply in_app_or in Hin as [H1 | H2].
    + destruct (H1in p H1) as [Hmp Hu1].
      split; [exact Hmp |].
      destruct (in_dec Z.eq_dec p (au1_ram g2)) as [H2' | H2n].
      * destruct (H2in p H2') as [_ Hu2]. apply local_u1_mul; assumption.
      * rewrite (H2out p H2n), qi_mul_one_r. exact Hu1.
    + destruct (H2in p H2) as [Hmp Hu2].
      split; [exact Hmp |].
      destruct (in_dec Z.eq_dec p (au1_ram g1)) as [H1' | H1n].
      * destruct (H1in p H1') as [_ Hu1]. apply local_u1_mul; assumption.
      * rewrite (H1out p H1n), qi_mul_one_l. exact Hu2.
  - intros p Hnin.
    assert (H1n : ~ In p (au1_ram g1)) by (intro H; apply Hnin, in_or_app; left; exact H).
    assert (H2n : ~ In p (au1_ram g2)) by (intro H; apply Hnin, in_or_app; right; exact H).
    rewrite (H1out p H1n), (H2out p H2n), qi_mul_one_l. reflexivity.
Qed.

(** Simultaneous archimedean ([P38_QuantumPolar]) and finite-place ([P00U] + [N19])
    magnitude/norm invariance of the adelic unitary operator [g in U(1)(A)]. *)
Theorem adelic_u1_preserves_all_norms : forall D mod_of g rho theta p x,
  adelic_u1_valid D mod_of g ->
  In p (au1_ram g) ->
  fst (apply_unitary_phase rho theta (au1_phi g)) = rho /\
  res_eq (mod_of p) (qi_norm D (qi_mul D (au1_loc g p) x)) (qi_norm D x).
Proof.
  intros D mod_of g rho theta p x [Hin _] Hp.
  destruct (Hin p Hp) as [Hmp Hu].
  split.
  - apply P38_unitary_magnitude_invariance.
  - apply local_u1_preserves_norm; assumption.
Qed.
