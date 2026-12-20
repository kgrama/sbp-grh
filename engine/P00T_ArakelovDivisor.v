(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00T_ArakelovDivisor.v — Arakelov Divisors & SBP Product Formula
 *
 *  Base [P00*] Arakelov divisor layer built directly on [P00S_ProjCylinder]
 *  (zero dependency on [P02*]/[P1xx]/[P2xx], zero duplicated log lemmas):
 *    - [ArakelovDivisor] on [Spec Z union {infty}] with group ops [ad_add],
 *      [ad_neg] and exact degree homomorphism ([ad_deg_add], [ad_deg_neg]).
 *    - Exact rebase scaling ([ad_finite_deg_rebase]).
 *    - Principal Arakelov divisors [ad_principal_list] and the exact SBP
 *      Arakelov product formula ([arakelov_product_formula]) with log-base
 *      rebase invariance.
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Lra.
Import ListNotations.
From SBP Require Import P00S_ProjCylinder.

Open Scope R_scope.

(** An Arakelov divisor on [Spec Z union {infty}]: a finite formal sum of
    prime places with integer multiplicities, plus an archimedean real weight
    at the infinite place [infty]. *)
Record ArakelovDivisor : Type := mk_arakelov_div {
  ad_finite : list (nat * Z);
  ad_arch   : R
}.

(** Finite Arakelov degree measured in SBP log-base [lnB]:
    [sum_{(p, v)} v * pc_log_rho lnB p]. *)
Fixpoint ad_finite_deg (lnB : R) (l : list (nat * Z)) : R :=
  match l with
  | [] => 0
  | (p, v) :: tl => IZR v * pc_log_rho lnB p + ad_finite_deg lnB tl
  end.

(** Total Arakelov degree: finite places + archimedean place. *)
Definition ad_deg (lnB : R) (D : ArakelovDivisor) : R :=
  ad_finite_deg lnB (ad_finite D) + ad_arch D.

Definition ad_add (D1 D2 : ArakelovDivisor) : ArakelovDivisor :=
  mk_arakelov_div (ad_finite D1 ++ ad_finite D2) (ad_arch D1 + ad_arch D2).

Definition ad_neg (D : ArakelovDivisor) : ArakelovDivisor :=
  mk_arakelov_div (map (fun pv => (fst pv, Z.opp (snd pv))) (ad_finite D))
                  (- ad_arch D).

Lemma ad_finite_deg_app : forall lnB l1 l2,
  ad_finite_deg lnB (l1 ++ l2) = ad_finite_deg lnB l1 + ad_finite_deg lnB l2.
Proof.
  intros lnB l1 l2. induction l1 as [| [p v] tl IH]; simpl; lra.
Qed.

Lemma ad_finite_deg_neg : forall lnB l,
  ad_finite_deg lnB (map (fun pv => (fst pv, Z.opp (snd pv))) l) =
  - ad_finite_deg lnB l.
Proof.
  intros lnB l. induction l as [| [p v] tl IH]; simpl; [lra |].
  rewrite opp_IZR, IH. lra.
Qed.

Theorem ad_deg_add : forall lnB D1 D2,
  ad_deg lnB (ad_add D1 D2) = ad_deg lnB D1 + ad_deg lnB D2.
Proof.
  intros lnB D1 D2. unfold ad_deg, ad_add; simpl.
  rewrite ad_finite_deg_app. lra.
Qed.

Theorem ad_deg_neg : forall lnB D,
  ad_deg lnB (ad_neg D) = - ad_deg lnB D.
Proof.
  intros lnB D. unfold ad_deg, ad_neg; simpl.
  rewrite ad_finite_deg_neg. lra.
Qed.

(** Rebasing [lnB1 -> lnB2] scales every finite Arakelov degree by [lnB1 / lnB2]. *)
Theorem ad_finite_deg_rebase : forall lnB1 lnB2 l,
  lnB1 <> 0 -> lnB2 <> 0 ->
  ad_finite_deg lnB2 l = (lnB1 / lnB2) * ad_finite_deg lnB1 l.
Proof.
  intros lnB1 lnB2 l H1 H2.
  induction l as [| [p v] tl IH]; simpl; [lra |].
  rewrite IH. unfold pc_log_rho. field; split; assumption.
Qed.

(** Product of a list of prime-power factors [(p_i, e_i)]. *)
Fixpoint fac_prod (facs : list (nat * nat)) : nat :=
  match facs with
  | [] => 1%nat
  | (p, e) :: tl => (p ^ e * fac_prod tl)%nat
  end.

Lemma fac_prod_pos : forall facs,
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  (1 <= fac_prod facs)%nat.
Proof.
  intros facs H. induction H as [| [p e] tl Hp Htl IH]; simpl; [lia |].
  assert (Hpow : (p ^ e <> 0)%nat) by (apply Nat.pow_nonzero; simpl in Hp; lia).
  nia.
Qed.

(** Principal Arakelov divisor [div_hat(n)] for a factored positive integer
    [n = prod p_i^e_i]: finite part [(p_i, Z.of_nat e_i)] and archimedean
    weight [- pc_log_rho lnB n]. *)
Definition ad_principal_list (lnB : R) (facs : list (nat * nat)) : ArakelovDivisor :=
  mk_arakelov_div
    (map (fun pe => (fst pe, Z.of_nat (snd pe))) facs)
    (- pc_log_rho lnB (fac_prod facs)).

(** SBP Arakelov Product Formula: every principal Arakelov divisor has exact
    total degree [0], independent of the log-base [lnB]. *)
Theorem arakelov_product_formula : forall lnB facs,
  lnB <> 0 ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  ad_deg lnB (ad_principal_list lnB facs) = 0.
Proof.
  intros lnB facs HlnB Hpos.
  unfold ad_deg, ad_principal_list; simpl.
  assert (Heq :
    ad_finite_deg lnB (map (fun pe => (fst pe, Z.of_nat (snd pe))) facs) =
    pc_log_rho lnB (fac_prod facs)).
  { induction Hpos as [| [p e] tl Hp Htl IH]; simpl.
    - rewrite (pc_log_rho_1 lnB HlnB). reflexivity.
    - assert (Hpe : (1 <= p ^ e)%nat) by (pose proof (Nat.pow_nonzero p e ltac:(simpl in Hp; lia)); lia).
      assert (Htlp : (1 <= fac_prod tl)%nat) by (apply fac_prod_pos; exact Htl).
      rewrite pc_log_rho_mul by assumption.
      rewrite pc_log_rho_pow by assumption.
      rewrite <- INR_IZR_INZ, IH. reflexivity. }
  rewrite Heq. lra.
Qed.

(** Rebase invariance of the Arakelov product formula: for any two bases
    [lnB1, lnB2], the principal divisor degree vanishes in both. *)
Corollary arakelov_product_formula_rebase_invariant : forall lnB1 lnB2 facs,
  lnB1 <> 0 -> lnB2 <> 0 ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  ad_deg lnB1 (ad_principal_list lnB1 facs) =
  ad_deg lnB2 (ad_principal_list lnB2 facs).
Proof.
  intros lnB1 lnB2 facs H1 H2 Hpos.
  rewrite !arakelov_product_formula by assumption. reflexivity.
Qed.

(** * Mirror Involution & Closed Degree-0 Product-Formula Intercept Bounds *)

(** Exact mirror involution on Arakelov divisors: negating twice recovers [D]. *)
Theorem ad_neg_invol : forall D,
  ad_neg (ad_neg D) = D.
Proof.
  intros [l a]. unfold ad_neg; simpl.
  f_equal.
  - induction l as [| [p v] tl IH]; simpl; [reflexivity |].
    rewrite Z.opp_involutive, IH. reflexivity.
  - lra.
Qed.

(** Symmetric reflection of Arakelov degree across the degree-0 mirror intercept. *)
Theorem ad_deg_mirror_reverses : forall lnB D,
  ad_deg lnB (ad_neg D) = - ad_deg lnB D /\
  Rabs (ad_deg lnB (ad_neg D)) = Rabs (ad_deg lnB D).
Proof.
  intros lnB D.
  rewrite ad_deg_neg.
  split; [reflexivity | apply Rabs_Ropp].
Qed.

(** The degree-0 hyperplane is the exact fixed intercept of the mirror involution
    in Arakelov degree. *)
Theorem ad_deg_zero_intercept_iff : forall lnB D,
  ad_deg lnB (ad_neg D) = ad_deg lnB D <-> ad_deg lnB D = 0.
Proof.
  intros lnB D. rewrite ad_deg_neg. lra.
Qed.

(** Every principal Arakelov divisor sits identically on the degree-0 mirror
    intercept, invariant across all nonzero log bases [lnB]. *)
Theorem ad_principal_on_mirror_intercept : forall lnB xs,
  lnB <> 0 ->
  Forall (fun pe => (1 <= fst pe)%nat) xs ->
  let D := ad_principal_list lnB xs in
  ad_deg lnB D = 0 /\ ad_deg lnB (ad_neg D) = 0.
Proof.
  intros lnB xs HlnB Hpos D.
  assert (H0 : ad_deg lnB D = 0) by (apply arakelov_product_formula; assumption).
  rewrite ad_deg_neg, H0. split; lra.
Qed.

(** Finite-place L1 norm: [sum_{(p, v)} |v| * |pc_log_rho lnB p|]. *)
Fixpoint ad_finite_list_norm (lnB : R) (l : list (nat * Z)) : R :=
  match l with
  | [] => 0
  | (p, v) :: tl => Rabs (IZR v) * Rabs (pc_log_rho lnB p) + ad_finite_list_norm lnB tl
  end.

Definition ad_finite_norm (lnB : R) (D : ArakelovDivisor) : R :=
  ad_finite_list_norm lnB (ad_finite D).

(** Total finite + archimedean norm on [Spec Z union {infty}]. *)
Definition ad_total_norm (lnB : R) (D : ArakelovDivisor) : R :=
  ad_finite_norm lnB D + Rabs (ad_arch D).

Lemma ad_finite_deg_abs_le : forall lnB l,
  Rabs (ad_finite_deg lnB l) <= ad_finite_list_norm lnB l.
Proof.
  intros lnB l. induction l as [| [p v] tl IH]; simpl.
  - rewrite Rabs_R0. lra.
  - eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult. lra.
Qed.

Lemma ad_finite_list_norm_neg : forall lnB l,
  ad_finite_list_norm lnB (map (fun pv => (fst pv, Z.opp (snd pv))) l) =
  ad_finite_list_norm lnB l.
Proof.
  intros lnB l. induction l as [| [p v] tl IH]; simpl; [reflexivity |].
  rewrite opp_IZR, Rabs_Ropp, IH. reflexivity.
Qed.

(** Absolute Arakelov degree is bounded by the total finite + archimedean norm. *)
Theorem ad_deg_abs_le_total_norm : forall lnB D,
  Rabs (ad_deg lnB D) <= ad_total_norm lnB D.
Proof.
  intros lnB D. unfold ad_deg, ad_total_norm, ad_finite_norm.
  eapply Rle_trans; [apply Rabs_triang |].
  pose proof (ad_finite_deg_abs_le lnB (ad_finite D)). lra.
Qed.

(** Closed symmetric bounds on Arakelov degree in terms of the total norm. *)
Theorem ad_deg_norm_bounds : forall lnB D,
  - ad_total_norm lnB D <= ad_deg lnB D <= ad_total_norm lnB D.
Proof.
  intros lnB D.
  pose proof (ad_deg_abs_le_total_norm lnB D) as H.
  unfold Rabs in H. destruct (Rcase_abs (ad_deg lnB D)); lra.
Qed.

(** Mirror involution preserves the total finite + archimedean norm identically. *)
Theorem ad_neg_preserves_norm : forall lnB D,
  ad_total_norm lnB (ad_neg D) = ad_total_norm lnB D.
Proof.
  intros lnB D. unfold ad_total_norm, ad_finite_norm, ad_neg; simpl.
  rewrite ad_finite_list_norm_neg, Rabs_Ropp. reflexivity.
Qed.

(** Strict hemisphere separation across the principal-divisor degree-0 intercept:
    positive-degree divisors reflect strictly to negative-degree divisors and
    vice versa. *)
Theorem ad_deg_strict_hemisphere_sep : forall lnB D,
  (0 < ad_deg lnB D <-> ad_deg lnB (ad_neg D) < 0) /\
  (ad_deg lnB D < 0 <-> 0 < ad_deg lnB (ad_neg D)).
Proof.
  intros lnB D. rewrite ad_deg_neg. split; lra.
Qed.
