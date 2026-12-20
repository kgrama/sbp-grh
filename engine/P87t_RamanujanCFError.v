(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87t_RamanujanCFError.v — Formal Euler-Wallis Convergent Determinant,
    Alternating Mirror-Bracket, and Error Bounds for Ramanujan's `exp` and `ln`
    Continued Fractions (`P96c_CFChain`) (P87 composed analysis series).

    Singular file closing the unproved convergence note in `P96c_CFChain.v:28-30`:
      1. `gcf_p`, `gcf_q`: generalized continued fraction convergent recurrences
           `p_{n+2} = b_{n+2} p_{n+1} + a_{n+2} p_n`,
           `q_{n+2} = b_{n+2} q_{n+1} + a_{n+2} q_n`.
      2. `gcf_det_identity`: exact Euler-Wallis determinant
           `p_{k+1} q_k - p_k q_{k+1} = (-1)^k * prod_{j=1}^{k+1} a_j`.
      3. `gcf_step_diff`: exact convergent step difference
           `p_{k+1}/q_{k+1} - p_k/q_k = ((-1)^k * prod_{j=1}^{k+1} a_j) / (q_k * q_{k+1})`.
      4. `gcf_pos_alt_bracket`: when `a_j > 0` and `b_j > 0` (Ramanujan's `exp` CF
         with `a_j = x^2`, `b_j = 4j + 2`), denominators grow super-exponentially
         (`q_k >= prod_{j=1}^k b_j > 0`), convergents strictly alternate in sign
         (crossing the target at every step), and
           `|C_{k+1} - C_k| <= (prod_{j=1}^{k+1} a_j) / ((prod_{j=1}^k b_j) * (prod_{j=1}^{k+1} b_j))`.
      5. `gcf_neg_monotone`: when `a_j <= 0` and `q_k > 0` (Ramanujan's `ln` CF
         with `a_j = - j^2 u^2`, `b_j = 2j + 1`), every step is non-positive
         (`C_{k+1} <= C_k`, monotone non-increasing inner denominator convergents;
         and `ramanujan_ln_q_pos` discharges `0 < q_k` unconditionally for `|u| <= 1`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp.
From SBP Require Import P03c_KisinJumpFrame.
From SBP Require Export N13b_RamanujanCFLine N13c_RamanujanExpPadeLine.

Open Scope R_scope.

Notation gcf_p := N13b_RamanujanCFLine.gcf_p (only parsing).
Notation gcf_q := N13b_RamanujanCFLine.gcf_q (only parsing).
Notation ramanujan_ln_cf_converges := N13b_RamanujanCFLine.ramanujan_ln_cf_converges (only parsing).
Notation ram_exp_mobius := N13c_RamanujanExpPadeLine.ram_exp_mobius (only parsing).
Notation ram_exp_mobius_cv_exp := N13c_RamanujanExpPadeLine.ram_exp_mobius_cv_exp (only parsing).

Corollary gcf_tridiag_ln_cv_reexport : forall u,
  Rabs u <= 1 ->
  let a := fun j => - (INR j * INR j) * (u * u) in
  let b := fun j => 2 * INR j + 1 in
  exists L, 0 <= L /\ Un_cv (fun k => gcf_p a b k / gcf_q a b k) L.
Proof.
  exact ramanujan_ln_cf_converges.
Qed.

(** ========================================================================= *)
(** 6. JACOBI TRIDIAGONAL NormOfChain = EULER-WALLIS [gcf_q]                  *)
(** ========================================================================= *)

Theorem jacobi_chain_det_eq_gcf_q : forall b c k,
  jacobi_chain_det b c k =
  gcf_q (fun j => - (c (j - 1)%nat * c (j - 1)%nat)) b k.
Proof.
  intros b c k.
  set (a := fun j : nat => - (c (j - 1)%nat * c (j - 1)%nat)).
  assert (Hpair : forall n,
    jacobi_chain_det b c n = gcf_q a b n /\
    jacobi_chain_det b c (S n) = gcf_q a b (S n)).
  { induction n as [| m [IH0 IH1]].
    - cbn [jacobi_chain_det gcf_q]. split; reflexivity.
    - split; [exact IH1 |].
      change (jacobi_chain_det b c (S (S m)))
        with (b (S (S m)) * jacobi_chain_det b c (S m) -
              (c (S m) * c (S m)) * jacobi_chain_det b c m).
      change (gcf_q a b (S (S m)))
        with (b (S (S m)) * gcf_q a b (S m) + a (S (S m)) * gcf_q a b m).
      assert (Ha : a (S (S m)) = - (c (S m) * c (S m))).
      { unfold a. replace (S (S m) - 1)%nat with (S m) by lia. reflexivity. }
      rewrite Ha, IH0, IH1. ring. }
  exact (proj1 (Hpair k)).
Qed.

Lemma jacobi_half_prod_eq_Rprod : forall b k,
  jacobi_half_prod b k = Rprod_from1 (fun j => b j / 2) k.
Proof.
  intros b. induction k as [| k' IH]; cbn [jacobi_half_prod Rprod_from1];
    [reflexivity | rewrite IH; reflexivity].
Qed.

Theorem gcf_q_tridiag_norm_of_chain_pos : forall b c k,
  (forall j, (1 <= j)%nat -> 0 < b j) ->
  (forall j, (1 <= j)%nat -> c j * c j <= b j * b (S j) / 4) ->
  let a := fun j : nat => - (c (j - 1)%nat * c (j - 1)%nat) in
  0 < Rprod_from1 (fun j => b j / 2) k /\
  Rprod_from1 (fun j => b j / 2) k <= gcf_q a b k /\
  0 < gcf_q a b k /\
  gcf_p a b (S k) * gcf_q a b k - gcf_p a b k * gcf_q a b (S k) =
    pow (- 1) k * Rprod_from1 a (S k).
Proof.
  intros b c k Hb Hdom a.
  destruct (jacobi_chain_det_diag_dom_pos b c Hb Hdom k) as [Hp [Hle Hq]].
  rewrite jacobi_half_prod_eq_Rprod in Hp, Hle.
  rewrite jacobi_chain_det_eq_gcf_q in Hle, Hq.
  repeat split; try assumption.
  apply gcf_det_identity.
Qed.
