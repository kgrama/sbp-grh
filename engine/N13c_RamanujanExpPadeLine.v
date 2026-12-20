(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13c_RamanujanExpPadeLine.v — Diagonal Pade Identity & Full [Un_cv]
 *   Convergence of Ramanujan's Outer Mobius `exp` CF to `exp x`.
 *
 *  Built strictly on [Stdlib] + [N13b_RamanujanCFLine] (ZERO P* imports, zero
 *  [vm_compute], zero [Admitted], zero custom [Axiom], zero [Parameter]).
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith Reals Lra Lia Rseries SeqProp.
From SBP Require Import N13b_RamanujanCFLine.

Open Scope R_scope.

(** Outer Mobius transform recovering the diagonal Pade approximant to `exp x`
    from the inner denominator CF `C_k(x) = gcf_p / gcf_q -> x * coth(x/2)`:
      `ram_exp_mobius x k = (C_k(x) + x) / (C_k(x) - x)`. *)
Definition ram_exp_mobius (x : R) (k : nat) : R :=
  let a := fun _ : nat => x * x in
  let b := fun j : nat => 4 * INR j + 2 in
  let C := gcf_p a b k / gcf_q a b k in
  (C + x) / (C - x).

(** ========================================================================= *)
(** DIAGONAL PADE IDENTITY & FULL Un_cv CONVERGENCE OF ram_exp_mobius -> exp  *)
(** ========================================================================= *)

Definition pade_exp_coeff (n j : nat) : R :=
  INR (fact (2 * n - j)) / (INR (fact (n - j)) * INR (fact j)).

Definition pade_exp_poly (n : nat) (x : R) : R :=
  sum_f_R0 (fun j => pade_exp_coeff n j * pow x j) n.

Lemma fact_INR_pos : forall n : nat, 0 < INR (fact n).
Proof.
  intro n. apply lt_0_INR, lt_O_fact.
Qed.

Lemma pade_exp_coeff_rec : forall n j,
  (2 <= j)%nat -> (j <= S n)%nat ->
  pade_exp_coeff (S (S n)) j =
    (4 * INR (S n) + 2) * pade_exp_coeff (S n) j +
    pade_exp_coeff n (j - 2)%nat.
Proof.
  intros n j Hj1 Hj2. unfold pade_exp_coeff.
  set (m := S (S n)).
  assert (Hm1 : (2 * m - j = S (S (2 * S n - j)))%nat) by (unfold m; lia).
  assert (Hm2 : (2 * n - (j - 2) = 2 * S n - j)%nat) by lia.
  assert (Hm3 : (m - j = S (S n - j))%nat) by (unfold m; lia).
  assert (Hm4 : (n - (j - 2) = S (S n - j))%nat) by lia.
  assert (Hj_eq : (j = S (S (j - 2)))%nat) by lia.
  rewrite Hm1, Hm2, Hm3, Hm4.
  assert (Hf1 : INR (fact (S (S (2 * S n - j)))) =
                INR (2 * m - j) * INR (2 * m - j - 1) * INR (fact (2 * S n - j))).
  { change (fact (S (S (2 * S n - j))))
      with (S (S (2 * S n - j)) * (S (2 * S n - j) * fact (2 * S n - j)))%nat.
    rewrite !mult_INR.
    replace (S (S (2 * S n - j)))%nat with (2 * m - j)%nat by (unfold m; lia).
    replace (S (2 * S n - j))%nat with (2 * m - j - 1)%nat by (unfold m; lia).
    ring. }
  assert (Hf2 : INR (fact (S (S n - j))) = INR (m - j) * INR (fact (S n - j))).
  { change (fact (S (S n - j))) with (S (S n - j) * fact (S n - j))%nat.
    rewrite mult_INR.
    replace (S (S n - j))%nat with (m - j)%nat by (unfold m; lia).
    ring. }
  assert (Hf3 : INR (fact j) = INR j * INR (j - 1) * INR (fact (j - 2))).
  { rewrite Hj_eq at 1.
    change (fact (S (S (j - 2)))) with (S (S (j - 2)) * (S (j - 2) * fact (j - 2)))%nat.
    rewrite !mult_INR.
    replace (S (S (j - 2)))%nat with j by lia.
    replace (S (j - 2))%nat with (j - 1)%nat by lia.
    ring. }
  pose proof (fact_INR_pos (2 * S n - j)) as Hfa.
  pose proof (fact_INR_pos (S n - j)) as Hfb.
  pose proof (fact_INR_pos (j - 2)) as Hfc.
  assert (Hmj_pos : 0 < INR (m - j)) by (apply lt_0_INR; unfold m; lia).
  assert (Hj_pos : 0 < INR j) by (apply lt_0_INR; lia).
  assert (Hj1_pos : 0 < INR (j - 1)) by (apply lt_0_INR; lia).
  rewrite Hf1, Hf2, Hf3.
  assert (Halg : INR (2 * m - j) * INR (2 * m - j - 1) =
                 (4 * INR (S n) + 2) * INR (m - j) + INR j * INR (j - 1)).
  { rewrite !minus_INR by (unfold m; lia).
    rewrite mult_INR. unfold m. rewrite !S_INR. cbn [INR]. ring. }
  rewrite Halg. field; repeat split; lra.
Qed.

Lemma sum_f_R0_ext : forall f g n,
  (forall j, (j <= n)%nat -> f j = g j) ->
  sum_f_R0 f n = sum_f_R0 g n.
Proof.
  intros f g n. induction n as [| m IH]; intros Hfg; simpl; [apply Hfg; lia |].
  rewrite IH, Hfg; [reflexivity | lia | intros j Hj; apply Hfg; lia].
Qed.

Lemma sum_f_R0_scale : forall c f n,
  c * sum_f_R0 f n = sum_f_R0 (fun j => c * f j) n.
Proof.
  intros c f n. induction n as [| m IH]; simpl; [ring | rewrite Rmult_plus_distr_l, IH; ring].
Qed.

Lemma sum_f_R0_plus : forall f g n,
  sum_f_R0 f n + sum_f_R0 g n = sum_f_R0 (fun j => f j + g j) n.
Proof.
  intros f g n. induction n as [| m IH]; simpl; [ring | rewrite <- IH; ring].
Qed.

Lemma sum_f_R0_shift2 : forall f n,
  sum_f_R0 (fun j => f j) (S (S n)) =
    f 0%nat + f 1%nat + sum_f_R0 (fun k => f (S (S k))) n.
Proof.
  intros f n. induction n as [| m IH]; [simpl; ring |].
  change (sum_f_R0 (fun j => f j) (S (S (S m))))
    with (sum_f_R0 (fun j => f j) (S (S m)) + f (S (S (S m)))).
  rewrite IH. cbn [sum_f_R0]. ring.
Qed.

Theorem pade_exp_poly_rec : forall n x,
  pade_exp_poly (S (S n)) x =
    (4 * INR (S n) + 2) * pade_exp_poly (S n) x + x * x * pade_exp_poly n x.
Proof.
  intros n x. unfold pade_exp_poly.
  rewrite sum_f_R0_scale, sum_f_R0_scale.
  change (sum_f_R0 (fun j => pade_exp_coeff (S (S n)) j * pow x j) (S (S n)))
    with (sum_f_R0 (fun j => pade_exp_coeff (S (S n)) j * pow x j) (S n) +
          pade_exp_coeff (S (S n)) (S (S n)) * pow x (S (S n))).
  destruct n as [| m].
  - unfold pade_exp_coeff; simpl; field.
  - rewrite (sum_f_R0_shift2 (fun j => pade_exp_coeff (S (S (S m))) j * pow x j) m).
    rewrite (sum_f_R0_shift2 (fun j => (4 * INR (S (S m)) + 2) * (pade_exp_coeff (S (S m)) j * pow x j)) m).
    change (sum_f_R0 (fun j => x * x * (pade_exp_coeff (S m) j * pow x j)) (S m))
      with (sum_f_R0 (fun j => x * x * (pade_exp_coeff (S m) j * pow x j)) m +
            x * x * (pade_exp_coeff (S m) (S m) * pow x (S m))).
    assert (Hj0 : pade_exp_coeff (S (S (S m))) 0%nat * pow x 0%nat =
                  (4 * INR (S (S m)) + 2) * (pade_exp_coeff (S (S m)) 0%nat * pow x 0%nat)).
    { unfold pade_exp_coeff; cbn [pow fact].
      replace (2 * S (S (S m)) - 0)%nat with (S (S (2 * S (S m) - 0)))%nat by lia.
      replace (S (S (S m)) - 0)%nat with (S (S (S m) - 0))%nat by lia.
      change (fact (S (S (2 * S (S m) - 0))))
        with (S (S (2 * S (S m) - 0)) * (S (2 * S (S m) - 0) * fact (2 * S (S m) - 0)))%nat.
      change (fact (S (S (S m) - 0)))
        with (S (S (S m) - 0) * fact (S (S m) - 0))%nat.
      rewrite !mult_INR.
      pose proof (fact_INR_pos (S (S m) - 0)).
      assert (Hnz : 0 < INR (S (S (S m) - 0))) by (apply lt_0_INR; lia).
      assert (Halg : INR (S (S (2 * S (S m) - 0))) * INR (S (2 * S (S m) - 0)) =
                     (4 * INR (S (S m)) + 2) * INR (S (S (S m) - 0))).
      { replace (S (S (2 * S (S m) - 0)))%nat with (2 * S (S (S m)))%nat by lia.
        replace (S (2 * S (S m) - 0))%nat with (2 * S (S m) + 1)%nat by lia.
        replace (S (S (S m) - 0))%nat with (S (S (S m)))%nat by lia.
        rewrite !plus_INR, !mult_INR, !S_INR; cbn [INR]; ring. }
      rewrite <- Rmult_assoc, Halg. simpl (INR 1). field; repeat split; lra. }
    assert (Hj1 : pade_exp_coeff (S (S (S m))) 1%nat * pow x 1%nat =
                  (4 * INR (S (S m)) + 2) * (pade_exp_coeff (S (S m)) 1%nat * pow x 1%nat)).
    { unfold pade_exp_coeff; cbn [pow fact].
      replace (2 * S (S (S m)) - 1)%nat with (S (S (2 * S (S m) - 1)))%nat by lia.
      replace (S (S (S m)) - 1)%nat with (S (S (S m) - 1))%nat by lia.
      change (fact (S (S (2 * S (S m) - 1))))
        with (S (S (2 * S (S m) - 1)) * (S (2 * S (S m) - 1) * fact (2 * S (S m) - 1)))%nat.
      change (fact (S (S (S m) - 1)))
        with (S (S (S m) - 1) * fact (S (S m) - 1))%nat.
      rewrite !mult_INR.
      pose proof (fact_INR_pos (S (S m) - 1)).
      assert (Hnz : 0 < INR (S (S (S m) - 1))) by (apply lt_0_INR; lia).
      assert (Halg : INR (S (S (2 * S (S m) - 1))) * INR (S (2 * S (S m) - 1)) =
                     (4 * INR (S (S m)) + 2) * INR (S (S (S m) - 1))).
      { replace (S (S (2 * S (S m) - 1)))%nat with (2 * S (S m) + 1)%nat by lia.
        replace (S (2 * S (S m) - 1))%nat with (2 * S (S m))%nat by lia.
        replace (S (S (S m) - 1))%nat with (S (S m))%nat by lia.
        rewrite !plus_INR, !mult_INR, !S_INR; cbn [INR]; ring. }
      replace (INR (S (S (2 * S (S m) - 1))) * (INR (S (2 * S (S m) - 1)) * INR (fact (2 * S (S m) - 1))))
        with (INR (S (S (2 * S (S m) - 1))) * INR (S (2 * S (S m) - 1)) * INR (fact (2 * S (S m) - 1))) by ring.
      rewrite Halg. simpl (INR 1). field; repeat split; lra. }
    assert (Hjtop : pade_exp_coeff (S (S (S m))) (S (S (S m))) * pow x (S (S (S m))) =
                    x * x * (pade_exp_coeff (S m) (S m) * pow x (S m))).
    { unfold pade_exp_coeff.
      replace (2 * S (S (S m)) - S (S (S m)))%nat with (S (S (S m)))%nat by lia.
      replace (S (S (S m)) - S (S (S m)))%nat with 0%nat by lia.
      replace (2 * S m - S m)%nat with (S m)%nat by lia.
      replace (S m - S m)%nat with 0%nat by lia.
      pose proof (fact_INR_pos (S (S (S m)))).
      pose proof (fact_INR_pos (S m)).
      cbn [pow]. simpl (fact 0). simpl (INR 1). field; repeat split; lra. }
    assert (Hmid : sum_f_R0 (fun k => pade_exp_coeff (S (S (S m))) (S (S k)) * pow x (S (S k))) m =
                   sum_f_R0 (fun k => (4 * INR (S (S m)) + 2) * (pade_exp_coeff (S (S m)) (S (S k)) * pow x (S (S k)))) m +
                   sum_f_R0 (fun k => x * x * (pade_exp_coeff (S m) k * pow x k)) m).
    { rewrite sum_f_R0_plus. apply sum_f_R0_ext. intros k Hk.
      rewrite (pade_exp_coeff_rec (S m) (S (S k)) ltac:(lia) ltac:(lia)).
      replace (S (S k) - 2)%nat with k by lia.
      cbn [pow]. ring. }
    rewrite Hj0, Hj1, Hjtop, Hmid. ring.
Qed.

Theorem gcf_ram_exp_eq_pade : forall x k,
  let a := fun _ : nat => x * x in
  let b := fun j : nat => 4 * INR j + 2 in
  gcf_p a b k + x * gcf_q a b k = pade_exp_poly (S k) x /\
  gcf_p a b k - x * gcf_q a b k = pade_exp_poly (S k) (- x).
Proof.
  intros x k a b.
  assert (Hpair : forall n,
    (gcf_p a b n + x * gcf_q a b n = pade_exp_poly (S n) x /\
     gcf_p a b n - x * gcf_q a b n = pade_exp_poly (S n) (- x)) /\
    (gcf_p a b (S n) + x * gcf_q a b (S n) = pade_exp_poly (S (S n)) x /\
     gcf_p a b (S n) - x * gcf_q a b (S n) = pade_exp_poly (S (S n)) (- x))).
  { induction n as [| m IH].
    - split.
      + unfold a, b, pade_exp_poly, pade_exp_coeff; simpl; split; field.
      + unfold a, b, pade_exp_poly, pade_exp_coeff; simpl; split; field.
    - destruct IH as [[H0p H0m] [H1p H1m]]. split; [split; assumption |].
      change (gcf_p a b (S (S m))) with (b (S (S m)) * gcf_p a b (S m) + a (S (S m)) * gcf_p a b m).
      change (gcf_q a b (S (S m))) with (b (S (S m)) * gcf_q a b (S m) + a (S (S m)) * gcf_q a b m).
      change (b (S (S m))) with (4 * INR (S (S m)) + 2).
      change (a (S (S m))) with (x * x).
      rewrite (pade_exp_poly_rec (S m) x), (pade_exp_poly_rec (S m) (- x)).
      rewrite <- H0p, <- H1p, <- H0m, <- H1m.
      split; ring. }
  exact (proj1 (Hpair k)).
Qed.

Definition pade_weight (n j : nat) : R :=
  (INR (fact (2 * n - j)) * INR (fact n)) /
  (INR (fact (2 * n)) * INR (fact (n - j))).

Lemma pade_exp_poly_zero : forall n,
  pade_exp_poly n 0 = INR (fact (2 * n)) / INR (fact n).
Proof.
  intro n. unfold pade_exp_poly.
  destruct n as [| m].
  - unfold pade_exp_coeff; simpl; field.
  - assert (Hz : forall k, sum_f_R0 (fun j => pade_exp_coeff (S m) j * pow 0 j) k =
                           pade_exp_coeff (S m) 0%nat).
    { induction k as [| j IH]; simpl; [ring | rewrite IH; ring]. }
    rewrite Hz. unfold pade_exp_coeff.
    replace (2 * S m - 0)%nat with (2 * S m)%nat by lia.
    replace (S m - 0)%nat with (S m)%nat by lia.
    simpl (fact 0). simpl (INR 1). pose proof (fact_INR_pos (S m)). field; lra.
Qed.

Lemma pade_exp_coeff_ratio : forall n j,
  (j <= n)%nat ->
  pade_exp_coeff n j / pade_exp_poly n 0 = pade_weight n j / INR (fact j).
Proof.
  intros n j Hjn. rewrite pade_exp_poly_zero.
  unfold pade_exp_coeff, pade_weight.
  pose proof (fact_INR_pos (2 * n)).
  pose proof (fact_INR_pos n).
  pose proof (fact_INR_pos (n - j)).
  pose proof (fact_INR_pos j).
  field; repeat split; lra.
Qed.

Lemma pade_weight_bounds : forall n j,
  (1 <= n)%nat -> (j <= n)%nat ->
  0 <= pade_weight n j /\
  0 <= / pow 2 j - pade_weight n j /\
  / pow 2 j - pade_weight n j <= (INR j * INR j) / (pow 2 j * INR n).
Proof.
  intros n j Hn Hjn.
  induction j as [| j' IH].
  - unfold pade_weight.
    replace (2 * n - 0)%nat with (2 * n)%nat by lia.
    replace (n - 0)%nat with n by lia.
    cbn [pow INR].
    pose proof (fact_INR_pos (2 * n)). pose proof (fact_INR_pos n).
    assert (H1 : INR (fact (2 * n)) * INR (fact n) / (INR (fact (2 * n)) * INR (fact n)) = 1)
      by (field; split; lra).
    rewrite H1. repeat split; [lra | lra |].
    assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    replace (0 * 0 / (1 * INR n)) with 0 by (field; lra). lra.
  - destruct (IH ltac:(lia)) as [Hw0 [Hlo Hhi]].
    assert (Hstep : pade_weight n (S j') = pade_weight n j' * (INR (n - j') / INR (2 * n - j'))).
    { unfold pade_weight.
      replace (2 * n - j')%nat with (S (2 * n - S j'))%nat by lia.
      replace (n - j')%nat with (S (n - S j'))%nat by lia.
      change (fact (S (2 * n - S j'))) with (S (2 * n - S j') * fact (2 * n - S j'))%nat.
      change (fact (S (n - S j'))) with (S (n - S j') * fact (n - S j'))%nat.
      rewrite !mult_INR.
      pose proof (fact_INR_pos (2 * n)).
      pose proof (fact_INR_pos (n - S j')).
      assert (H1 : 0 < INR (S (2 * n - S j'))) by (apply lt_0_INR; lia).
      assert (H2 : 0 < INR (S (n - S j'))) by (apply lt_0_INR; lia).
      field; repeat split; lra. }
    assert (Hp2 : 0 < pow 2 j') by (apply pow_lt; lra).
    assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    assert (HjR : 0 <= INR j') by apply pos_INR.
    assert (Hden : 0 < INR (2 * n - j')) by (apply lt_0_INR; lia).
    assert (Hnum : 0 < INR (n - j')) by (apply lt_0_INR; lia).
    assert (Hfac_pos : 0 < INR (n - j') / INR (2 * n - j')) by (apply Rdiv_lt_0_compat; assumption).
    assert (Hfac_diff : / 2 - INR (n - j') / INR (2 * n - j') = INR j' / (2 * INR (2 * n - j'))).
    { assert (Hden' : 2 * INR n - INR j' <> 0).
      { assert (Hle : INR j' <= INR n) by (apply le_INR; lia). lra. }
      rewrite !minus_INR, mult_INR by lia. simpl (INR 2). field; lra. }
    assert (Hfac_le : INR (n - j') / INR (2 * n - j') <= / 2).
    { assert (Hge : 0 <= INR j' / (2 * INR (2 * n - j')))
        by (unfold Rdiv; apply Rmult_le_pos; [exact HjR | left; apply Rinv_0_lt_compat; lra]). lra. }
    assert (Hfac_err : / 2 - INR (n - j') / INR (2 * n - j') <= INR j' / (2 * INR n)).
    { rewrite Hfac_diff.
      assert (H2n : INR n <= INR (2 * n - j')) by (apply le_INR; lia).
      unfold Rdiv. apply Rmult_le_compat_l; [exact HjR |].
      apply Rinv_le_contravar; lra. }
    rewrite Hstep.
    split; [nra |].
    assert (Hsplit : / pow 2 (S j') - pade_weight n j' * (INR (n - j') / INR (2 * n - j')) =
                     / 2 * (/ pow 2 j' - pade_weight n j') +
                     pade_weight n j' * (/ 2 - INR (n - j') / INR (2 * n - j'))).
    { cbn [pow]. field; lra. }
    rewrite Hsplit.
    split; [nra |].
    assert (Hw_le : pade_weight n j' <= / pow 2 j') by lra.
    assert (Ht1 : / 2 * (/ pow 2 j' - pade_weight n j') <= / 2 * ((INR j' * INR j') / (pow 2 j' * INR n)))
      by (apply Rmult_le_compat_l; [lra | exact Hhi]).
    assert (Ht2 : pade_weight n j' * (/ 2 - INR (n - j') / INR (2 * n - j')) <=
                  / pow 2 j' * (INR j' / (2 * INR n))).
    { apply Rmult_le_compat; [exact Hw0 | lra | exact Hw_le | exact Hfac_err]. }
    eapply Rle_trans; [apply Rplus_le_compat; [exact Ht1 | exact Ht2] |].
    cbn [pow]. rewrite S_INR.
    replace (/ 2 * (INR j' * INR j' / (pow 2 j' * INR n)) + / pow 2 j' * (INR j' / (2 * INR n)))
      with ((INR j' * INR j' + INR j') / (2 * pow 2 j' * INR n)) by (field; repeat split; lra).
    unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; nra | nra].
Qed.

Lemma sum_f_R0_Rabs : forall f n,
  Rabs (sum_f_R0 f n) <= sum_f_R0 (fun j => Rabs (f j)) n.
Proof.
  intros f n. induction n as [| m IH]; simpl; [lra |].
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma sum_f_R0_le : forall f g n,
  (forall j, (j <= n)%nat -> f j <= g j) ->
  sum_f_R0 f n <= sum_f_R0 g n.
Proof.
  intros f g n Hfg. induction n as [| m IH]; simpl; [apply Hfg; lia |].
  apply Rplus_le_compat; [apply IH; intros j Hj; apply Hfg; lia | apply Hfg; lia].
Qed.

Lemma sum_f_R0_split : forall f M n,
  (M < n)%nat ->
  sum_f_R0 f n = sum_f_R0 f M + sum_f_R0 (fun k => f (S M + k)%nat) (n - S M)%nat.
Proof.
  intros f M n Hlt.
  induction n as [| n' IH]; [lia |].
  destruct (Nat.eq_dec M n') as [<- | Hne].
  - replace (S M - S M)%nat with 0%nat by lia. cbn [sum_f_R0].
    replace (S M + 0)%nat with (S M) by lia. ring.
  - assert (Hlt' : (M < n')%nat) by lia.
    replace (S n' - S M)%nat with (S (n' - S M))%nat by lia.
    cbn [sum_f_R0]. rewrite (IH Hlt').
    replace (S M + S (n' - S M))%nat with (S n') by lia. ring.
Qed.

Lemma exp_series_cv : forall y : R,
  Un_cv (fun N => sum_f_R0 (fun j => pow y j / INR (fact j)) N) (exp y).
Proof.
  intro y.
  unfold exp. destruct (exist_exp y) as [L HL]; simpl.
  intros eps Heps.
  destruct (HL eps Heps) as [N HN].
  exists N. intros n Hn.
  specialize (HN n Hn).
  replace (sum_f_R0 (fun j => pow y j / INR (fact j)) n)
    with (sum_f_R0 (fun i => / INR (fact i) * pow y i) n).
  - exact HN.
  - apply sum_f_R0_ext. intros j _. unfold Rdiv; ring.
Qed.

Theorem pade_exp_ratio_cv : forall x : R,
  Un_cv (fun k => pade_exp_poly (S k) x / pade_exp_poly (S k) 0) (exp (x / 2)).
Proof.
  intros x eps Heps.
  set (y := x / 2).
  set (ay := Rabs y).
  destruct (exp_series_cv y (eps / 3) ltac:(lra)) as [N1 HN1].
  destruct (exp_series_cv ay (eps / 6) ltac:(lra)) as [N2 HN2].
  set (M := Nat.max N1 N2).
  set (C_M := sum_f_R0 (fun j => (INR j * INR j * pow ay j) / INR (fact j)) M).
  assert (HCM0 : 0 <= C_M).
  { unfold C_M. clear. induction M as [| m IH]; cbn [sum_f_R0].
    - cbn [INR pow fact]. lra.
    - pose proof (fact_INR_pos (S m)).
      assert (Hp : 0 <= pow ay (S m)) by (apply pow_le; unfold ay; apply Rabs_pos).
      pose proof (pos_INR (S m)).
      assert (Ht : 0 <= INR (S m) * INR (S m) * pow ay (S m) / INR (fact (S m))).
      { unfold Rdiv; apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; assumption]. }
      lra. }
  destruct (archimed (3 * C_M / eps)) as [Hup _].
  set (N3 := Nat.max (S M) (S (Z.to_nat (up (3 * C_M / eps))))).
  exists N3. intros k Hk.
  set (n := S k).
  assert (HnM : (M < n)%nat) by (unfold n, N3 in *; lia).
  assert (Hn1 : (1 <= n)%nat) by (unfold n; lia).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Hpoly0 : 0 < pade_exp_poly n 0).
  { rewrite pade_exp_poly_zero. apply Rdiv_lt_0_compat; apply fact_INR_pos. }
  assert (Hratio_eq :
    pade_exp_poly n x / pade_exp_poly n 0 =
    sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) n).
  { unfold pade_exp_poly at 1. unfold Rdiv. rewrite Rmult_comm, sum_f_R0_scale.
    apply sum_f_R0_ext. intros j Hj.
    pose proof (pade_exp_coeff_ratio n j Hj) as Hcr.
    unfold Rdiv in Hcr.
    replace (/ pade_exp_poly n 0 * (pade_exp_coeff n j * pow x j))
      with ((pade_exp_coeff n j * / pade_exp_poly n 0) * pow x j) by ring.
    rewrite Hcr. ring. }
  unfold R_dist. rewrite Hratio_eq.
  set (S_M := sum_f_R0 (fun j => pow y j / INR (fact j)) M).
  replace (sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) n - exp y)
    with ((sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) n - S_M) +
          (S_M - exp y)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  assert (Hpart1 : Rabs (S_M - exp y) < eps / 3) by (apply HN1; unfold M; lia).
  rewrite (sum_f_R0_split (fun j => pade_weight n j * pow x j / INR (fact j)) M n HnM).
  replace (sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) M +
           sum_f_R0 (fun j => pade_weight n (S M + j) * pow x (S M + j) / INR (fact (S M + j))) (n - S M) - S_M)
    with ((sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) M - S_M) +
          sum_f_R0 (fun j => pade_weight n (S M + j) * pow x (S M + j) / INR (fact (S M + j))) (n - S M)) by ring.
  eapply Rle_lt_trans; [apply Rplus_le_compat_r; apply Rabs_triang |].
  assert (Hinv2_all : forall m, pow (/ 2) m = / pow 2 m).
  { induction m as [| m' IH]; cbn [pow]; [field | rewrite IH; field; pose proof (pow_lt 2 m' ltac:(lra)); lra]. }
  assert (Hpow_xy : forall j, pow y j = / pow 2 j * pow x j).
  { intro j. unfold y, Rdiv. rewrite Rpow_mult_distr, Hinv2_all. ring. }
  assert (Hpref : Rabs (sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) M - S_M) <= C_M / INR n).
  { unfold S_M.
    replace (sum_f_R0 (fun j => pade_weight n j * pow x j / INR (fact j)) M -
             sum_f_R0 (fun j => pow y j / INR (fact j)) M)
      with (sum_f_R0 (fun j => (pade_weight n j - / pow 2 j) * pow x j / INR (fact j)) M).
    - eapply Rle_trans; [apply sum_f_R0_Rabs |].
      unfold C_M, Rdiv. rewrite Rmult_comm, sum_f_R0_scale.
      apply sum_f_R0_le. intros j Hj.
      destruct (pade_weight_bounds n j Hn1 ltac:(lia)) as [_ [Hlo Hhi]].
      pose proof (fact_INR_pos j) as Hfj.
      assert (Hp2 : 0 < pow 2 j) by (apply pow_lt; lra).
      unfold Rdiv. rewrite !Rabs_mult.
      rewrite Rabs_pos_eq with (x := / INR (fact j)) by (left; apply Rinv_0_lt_compat; exact Hfj).
      rewrite <- Rabs_Ropp.
      replace (- (pade_weight n j - / pow 2 j)) with (/ pow 2 j - pade_weight n j) by ring.
      rewrite Rabs_pos_eq by exact Hlo.
      assert (Hrx : Rabs (pow x j) = pow 2 j * pow ay j).
      { unfold ay. rewrite <- !RPow_abs.
        replace (Rabs y) with (/ 2 * Rabs x).
        - rewrite Rpow_mult_distr, Hinv2_all. field; lra.
        - unfold y, Rdiv. rewrite Rabs_mult, Rabs_pos_eq with (x := / 2) by lra. ring. }
      rewrite Hrx.
      assert (Hmul : (/ pow 2 j - pade_weight n j) * (pow 2 j * pow ay j) <=
                     ((INR j * INR j) / (pow 2 j * INR n)) * (pow 2 j * pow ay j)).
      { apply Rmult_le_compat_r; [apply Rmult_le_pos; [lra | apply pow_le; unfold ay; apply Rabs_pos] | exact Hhi]. }
      eapply Rle_trans; [apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hfj | exact Hmul] |].
      replace (INR j * INR j / (pow 2 j * INR n) * (pow 2 j * pow ay j) * / INR (fact j))
        with (/ INR n * (INR j * INR j * pow ay j * / INR (fact j))) by (field; repeat split; lra).
      lra.
    - assert (Hsub : forall f g m, sum_f_R0 f m - sum_f_R0 g m = sum_f_R0 (fun j => f j - g j) m).
      { intros f g m. induction m as [| m' IH]; simpl; [ring | rewrite <- IH; ring]. }
      rewrite Hsub. apply sum_f_R0_ext. intros j _. rewrite Hpow_xy. unfold Rdiv; ring. }
  assert (Hpref_lt : C_M / INR n < eps / 3).
  { destruct HCM0 as [HCMp | <-].
    - assert (Hup_pos : (0 < up (3 * C_M / eps))%Z).
      { apply lt_IZR; simpl. assert (Hpos : 0 < 3 * C_M / eps) by (apply Rdiv_lt_0_compat; lra). lra. }
      assert (Hn_gt : 3 * C_M / eps < INR n).
      { assert (Hle : IZR (up (3 * C_M / eps)) <= INR n).
        { rewrite INR_IZR_INZ. apply IZR_le. unfold n, N3 in *; lia. }
        lra. }
      apply (Rmult_lt_reg_r (INR n)); [exact HnR |].
      replace (C_M / INR n * INR n) with C_M by (field; lra).
      apply (Rmult_lt_reg_l (3 / eps)); [apply Rdiv_lt_0_compat; lra |].
      replace (3 / eps * C_M) with (3 * C_M / eps) by (field; lra).
      replace (3 / eps * (eps / 3 * INR n)) with (INR n) by (field; lra).
      exact Hn_gt.
    - replace (0 / INR n) with 0 by (field; lra). lra. }
  assert (Htail : Rabs (sum_f_R0 (fun j => pade_weight n (S M + j) * pow x (S M + j) / INR (fact (S M + j))) (n - S M)) < eps / 3).
  { eapply Rle_lt_trans; [apply sum_f_R0_Rabs |].
    eapply Rle_lt_trans with (sum_f_R0 (fun j => pow ay (S M + j) / INR (fact (S M + j))) (n - S M)).
    - apply sum_f_R0_le. intros j Hj.
      destruct (pade_weight_bounds n (S M + j) Hn1 ltac:(lia)) as [Hw0 [Hlo _]].
      pose proof (fact_INR_pos (S M + j)) as Hfj.
      assert (Hp2 : 0 < pow 2 (S M + j)) by (apply pow_lt; lra).
      unfold Rdiv. rewrite !Rabs_mult.
      rewrite Rabs_pos_eq with (x := pade_weight n (S M + j)) by exact Hw0.
      rewrite Rabs_pos_eq with (x := / INR (fact (S M + j))) by (left; apply Rinv_0_lt_compat; exact Hfj).
      assert (Hrx : Rabs (pow x (S M + j)) = pow 2 (S M + j) * pow ay (S M + j)).
      { unfold ay. rewrite <- !RPow_abs.
        replace (Rabs y) with (/ 2 * Rabs x).
        - rewrite Rpow_mult_distr, Hinv2_all. field; lra.
        - unfold y, Rdiv. rewrite Rabs_mult, Rabs_pos_eq with (x := / 2) by lra. ring. }
      rewrite Hrx.
      assert (Hle1 : pade_weight n (S M + j) * (pow 2 (S M + j) * pow ay (S M + j)) <=
                     / pow 2 (S M + j) * (pow 2 (S M + j) * pow ay (S M + j))).
      { apply Rmult_le_compat_r; [apply Rmult_le_pos; [lra | apply pow_le; unfold ay; apply Rabs_pos] | lra]. }
      replace (/ pow 2 (S M + j) * (pow 2 (S M + j) * pow ay (S M + j))) with (pow ay (S M + j)) in Hle1 by (field; lra).
      apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hfj | exact Hle1].
    - assert (Htail_eq :
        sum_f_R0 (fun j => pow ay (S M + j) / INR (fact (S M + j))) (n - S M) =
        sum_f_R0 (fun j => pow ay j / INR (fact j)) n -
        sum_f_R0 (fun j => pow ay j / INR (fact j)) M).
      { rewrite (sum_f_R0_split (fun j => pow ay j / INR (fact j)) M n HnM). ring. }
      rewrite Htail_eq.
      pose proof (HN2 n ltac:(unfold M in *; lia)) as Hn_ay.
      pose proof (HN2 M ltac:(unfold M; lia)) as Hm_ay.
      unfold R_dist in Hn_ay, Hm_ay.
      apply Rabs_def2 in Hn_ay; apply Rabs_def2 in Hm_ay. lra. }
  lra.
Qed.

Theorem ram_exp_mobius_cv_exp : forall x : R,
  Un_cv (ram_exp_mobius x) (exp x).
Proof.
  intro x.
  pose proof (pade_exp_ratio_cv x) as Hnum.
  pose proof (pade_exp_ratio_cv (- x)) as Hden.
  assert (Hden_pos : 0 < exp (- x / 2)) by apply exp_pos.
  assert (Hinv_cv :
    Un_cv (fun k => / (pade_exp_poly (S k) (- x) / pade_exp_poly (S k) 0))
          (/ exp (- x / 2))).
  { intros eps Heps.
    set (L := exp (- x / 2)).
    assert (HL2 : 0 < L * L / 2) by (unfold L; nra).
    destruct (Hden (L / 2) ltac:(unfold L; lra)) as [N1 HN1].
    destruct (Hden (eps * (L * L / 2)) ltac:(nra)) as [N2 HN2].
    exists (Nat.max N1 N2). intros k Hk.
    pose proof (HN1 k ltac:(lia)) as H1.
    pose proof (HN2 k ltac:(lia)) as H2.
    unfold R_dist in *.
    set (uk := pade_exp_poly (S k) (- x) / pade_exp_poly (S k) 0).
    fold uk L in H1, H2.
    apply Rabs_def2 in H1.
    assert (Huk_pos : L / 2 < uk) by lra.
    replace (/ uk - / L) with ((L - uk) / (uk * L)) by (field; unfold L in *; split; lra).
    unfold Rdiv; rewrite Rabs_mult, Rabs_pos_eq with (x := / (uk * L))
      by (left; apply Rinv_0_lt_compat; unfold L in *; nra).
    rewrite <- Rabs_Ropp. replace (- (L - uk)) with (uk - L) by ring.
    assert (Hinv_le : / (uk * L) <= / (L * L / 2)) by (apply Rinv_le_contravar; unfold L in *; nra).
    eapply Rle_lt_trans; [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hinv_le] |].
    apply (Rmult_lt_reg_r (L * L / 2)); [unfold L; nra |].
    replace (Rabs (uk - L) * / (L * L / 2) * (L * L / 2)) with (Rabs (uk - L)) by (field; unfold L; lra).
    exact H2. }
  pose proof (CV_mult _ _ _ _ Hnum Hinv_cv) as Hprod.
  assert (Hexp_eq : exp (x / 2) * / exp (- x / 2) = exp x).
  { rewrite <- exp_Ropp, <- exp_plus. f_equal; field. }
  rewrite Hexp_eq in Hprod.
  intros eps Heps.
  destruct (Hprod eps Heps) as [N1 HN1].
  destruct (Hden (exp (- x / 2) / 2) ltac:(lra)) as [N2 HN2].
  exists (Nat.max N1 N2). intros k Hk.
  assert (Hpoly0 : 0 < pade_exp_poly (S k) 0).
  { rewrite pade_exp_poly_zero. apply Rdiv_lt_0_compat; apply fact_INR_pos. }
  assert (Hden_nz : pade_exp_poly (S k) (- x) <> 0).
  { pose proof (HN2 k ltac:(lia)) as Hd. unfold R_dist in Hd. apply Rabs_def2 in Hd.
    intro Hz. rewrite Hz in Hd.
    replace (0 / pade_exp_poly (S k) 0) with 0 in Hd by (field; lra). lra. }
  assert (Hq_pos : 0 < gcf_q (fun _ : nat => x * x) (fun j : nat => 4 * INR j + 2) k).
  { apply gcf_q_pos_lower; [intros j _; nra | intros j _; pose proof (pos_INR j); lra]. }
  assert (Heq : ram_exp_mobius x k =
                (pade_exp_poly (S k) x / pade_exp_poly (S k) 0) *
                / (pade_exp_poly (S k) (- x) / pade_exp_poly (S k) 0)).
  { unfold ram_exp_mobius.
    destruct (gcf_ram_exp_eq_pade x k) as [Hp Hm].
    set (pk := gcf_p (fun _ : nat => x * x) (fun j : nat => 4 * INR j + 2) k) in *.
    set (qk := gcf_q (fun _ : nat => x * x) (fun j : nat => 4 * INR j + 2) k) in *.
    assert (Hpm : pk / qk + x = (pk + x * qk) / qk) by (field; lra).
    assert (Hmn : pk / qk - x = (pk - x * qk) / qk) by (field; lra).
    rewrite Hpm, Hmn, Hp, Hm. field; repeat split; lra. }
  rewrite Heq. apply HN1; lia.
Qed.
