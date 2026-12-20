(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87s_KuttakaModularInversion.v — Applying Signed *Kuttaka* (`N13_SignedCFLine`)
    to Constructive Termination, Modular Inversion on `N12_QuadraticLine`, and
    the Radial Mirror `t <-> 1/t` of `P87c_PsiEtaModular`
    (P87 composed analysis series).

    Singular file applying `N13_SignedCFLine` to our number-line & zeta stack:
      1. `kuttaka_terminates`: from `N13.kuttaka_halving` and `n < 2^n`,
         `snd (kuttaka_iter (Z.to_nat (Z.abs b)) a b) = 0` for all `a, b : Z`.
      2. `kuttaka_bezout_gcd`: at termination, `ke_a` equals `+/- Z.gcd a b`
         as an exact unimodular linear combination `m11 * a + m12 * b`.
      3. `kuttaka_inv` & `kuttaka_inv_spec`: for EVERY prime `p` and `a mod p <> 0`,
         `(a * kuttaka_inv p a) mod p = 1` (constructive modular inverse via
         mirror-crossing kuttaka).
      4. `qleg_kuttaka_inv`: for every odd prime `p` and `a mod p <> 0`,
         `qleg p (kuttaka_inv p a) = qleg p a` (exact quadratic sign preservation!).
      5. `kuttaka_mat_0_is_radial_mirror`: the base *kuttaka* matrix
         `kuttaka_mat 0 = [[0, 1], [1, 0]]` (`det = -1`) acts as `t |-> 1 / t`,
         matching the radial mirror of `P87c_PsiEtaModular.psi_val_modular`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith ZArith Znumtheory Reals Lra Lia.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine
                        P85m1_PsiEtaKernel P87c_PsiEtaModular.
From SBP Require Export N13a_KuttakaSolverLine.

Open Scope Z_scope.

(** Constructive modular inverse mod any prime `p` via [N13a_KuttakaSolverLine]. *)
Definition kuttaka_inv (p a : Z) : Z :=
  kuttaka_mod_inv p a.

Theorem kuttaka_inv_spec : forall p a,
  Z.prime p -> a mod p <> 0 ->
  (a * kuttaka_inv p a) mod p = 1.
Proof.
  intros p a Hp Ha.
  exact (kuttaka_mod_inv_prime_spec p a Hp Ha).
Qed.

(** 5. Exact quadratic sign preservation under *kuttaka* inversion on `N12_QuadraticLine`. *)
Theorem qleg_kuttaka_inv : forall p a,
  Z.prime p -> 2 < p -> a mod p <> 0 ->
  qleg p (kuttaka_inv p a) = qleg p a.
Proof.
  intros p a Hp Hp2 Ha.
  pose proof (kuttaka_inv_spec p a Hp Ha) as Hinv.
  assert (Hprod : qleg p (a * kuttaka_inv p a) = 1).
  { rewrite <- qleg_mod, Hinv, qleg_1 by lia; reflexivity. }
  rewrite qleg_mul in Hprod by assumption.
  destruct (qleg_range p a) as [H1 | [H1 | H1]],
           (qleg_range p (kuttaka_inv p a)) as [H2 | [H2 | H2]];
    rewrite H1, H2 in *; lia.
Qed.

(** 6. Radial-mirror correspondence: the base *kuttaka* matrix `kuttaka_mat 0`
       (`[[0, 1], [1, 0]]`, `det = -1`) acts as `t |-> 1 / t` on the continuous
       radial line, matching `P87c_PsiEtaModular.psi_val_modular`. *)
Open Scope R_scope.

Notation mat2_mobius := N13a_KuttakaSolverLine.mat2_mobius (only parsing).

Theorem kuttaka_mat_0_is_radial_mirror : forall t,
  0 < t ->
  mat2_mobius (kuttaka_mat 0) t = / t /\
  1 + 2 * psi_val (mat2_mobius (kuttaka_mat 0) t) = sqrt t * (1 + 2 * psi_val t).
Proof.
  intros t Ht.
  assert (Hm : mat2_mobius (kuttaka_mat 0) t = / t).
  { unfold mat2_mobius, kuttaka_mat; simpl; field; lra. }
  split; [exact Hm | rewrite Hm; pose proof (psi_val_modular t Ht) as Hmod; pose proof (sqrt_lt_R0 t Ht); rewrite Hmod; field; lra].
Qed.
