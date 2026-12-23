(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N15_VonMangoldtLineChebyshev.v — Chebyshev Linear Bounds & Mertens' First Theorem.

    Builds on [N15_VonMangoldtLineCore] to prove:
      4. Chebyshev's sharp linear upper bound:
         - `chebyshev_psi_upper : chebyshev_psi X <= (2 * ln 2) * INR X`.
      5. Chebyshev's linear lower bound & Mertens' first theorem:
         - `chebyshev_psi_lower : (2 <= X)%nat -> (ln 2 / 3) * INR X <= chebyshev_psi X`
         - `mertens_first_theorem : (1 <= X)%nat -> ln (INR X) - 1 <= mertens_sum X <= ln (INR X) + 2 * ln 2`
         - `mertens_first_abs_bound : (1 <= X)%nat -> Rabs (mertens_sum X - ln (INR X)) <= 2 * ln 2`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia Reals Lra List.
Import ListNotations.
From SBP Require Import N14_DivisorConvLine N15_VonMangoldtLineCore.

Open Scope R_scope.

(** ========================================================================= *)
(** 4. CHEBYSHEV'S SHARP LINEAR UPPER BOUND: psi(X) <= (2 * ln 2) * X         *)
(** ========================================================================= *)

Definition chebyshev_psi (X : nat) : R :=
  Rsum_l (map von_mangoldt (seq 1 X)).

Definition chebyshev_T (X : nat) : R :=
  Rsum_l (map (fun n => ln (INR n)) (seq 1 X)).

Lemma seq_S_end : forall start len : nat,
  seq start (S len) = seq start len ++ [start + len]%nat.
Proof.
  intros start len. replace (S len) with (len + 1)%nat by lia.
  rewrite seq_app. reflexivity.
Qed.

Lemma chebyshev_T_eq_ln_fact : forall X : nat,
  chebyshev_T X = ln (INR (fact X)).
Proof.
  induction X as [| X' IH].
  - unfold chebyshev_T; simpl; rewrite ln_1; reflexivity.
  - unfold chebyshev_T in *.
    rewrite seq_S_end, !map_app, !Rsum_l_app; cbn [map Rsum_l].
    replace (1 + X')%nat with (S X') by lia.
    rewrite IH. change (fact (S X')) with (S X' * fact X')%nat.
    rewrite mult_INR, ln_mult; [ring | apply lt_0_INR; lia | apply lt_0_INR, lt_O_fact].
Qed.

Lemma div_S_indicator : forall X d : nat,
  (1 <= d)%nat ->
  ((S X) / d = X / d + if Nat.eqb ((S X) mod d) 0 then 1 else 0)%nat.
Proof.
  intros X d Hd.
  pose proof (Nat.div_mod X d ltac:(lia)) as HmX.
  pose proof (Nat.mod_upper_bound X d ltac:(lia)) as HrX.
  pose proof (Nat.div_mod (S X) d ltac:(lia)) as HmSX.
  pose proof (Nat.mod_upper_bound (S X) d ltac:(lia)) as HrSX.
  destruct (Nat.eqb_spec (S X mod d) 0) as [H0 | Hnz]; nia.
Qed.

Lemma Rsum_l_map_ext : forall (A : Type) (f g : A -> R) (l : list A),
  (forall x, In x l -> f x = g x) ->
  Rsum_l (map f l) = Rsum_l (map g l).
Proof.
  intros A f g l Hfg. induction l as [| a rest IH]; simpl; [reflexivity |].
  rewrite Hfg by (left; reflexivity).
  rewrite IH by (intros x Hx; apply Hfg; right; exact Hx).
  reflexivity.
Qed.

Lemma Rsum_l_map_add : forall (A : Type) (f g : A -> R) (l : list A),
  Rsum_l (map (fun x => f x + g x) l) = Rsum_l (map f l) + Rsum_l (map g l).
Proof.
  intros A f g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_sub : forall (A : Type) (f g : A -> R) (l : list A),
  Rsum_l (map (fun x => f x - g x) l) = Rsum_l (map f l) - Rsum_l (map g l).
Proof.
  intros A f g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_scale : forall {A : Type} (c : R) (g : A -> R) (l : list A),
  Rsum_l (map (fun x => c * g x) l) = c * Rsum_l (map g l).
Proof.
  intros A c g l. induction l as [| a rest IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_l_map_filter_indicator : forall (f : nat -> R) (p : nat -> bool) (l : list nat),
  Rsum_l (map (fun d => (if p d then 1 else 0) * f d) l) =
  Rsum_l (map f (filter p l)).
Proof.
  intros f p l. induction l as [| a rest IH]; simpl; [reflexivity |].
  destruct (p a); simpl; rewrite IH; ring.
Qed.

Lemma chebyshev_T_eq_div_sum : forall X : nat,
  chebyshev_T X = Rsum_l (map (fun d => INR (X / d) * von_mangoldt d) (seq 1 X)).
Proof.
  induction X as [| X' IH].
  - unfold chebyshev_T; simpl; reflexivity.
  - unfold chebyshev_T in *.
    rewrite seq_S_end, !map_app, !Rsum_l_app; cbn [map Rsum_l].
    replace (1 + X')%nat with (S X') by lia.
    rewrite IH, <- (sum_div_von_mangoldt (S X') ltac:(lia)).
    rewrite Nat.div_same by lia; simpl (INR 1).
    assert (Hsplit :
      Rsum_l (map (fun d => INR (S X' / d) * von_mangoldt d) (seq 1 X')) =
      Rsum_l (map (fun d => INR (X' / d) * von_mangoldt d) (seq 1 X')) +
      Rsum_l (map (fun d => (if Nat.eqb (S X' mod d) 0 then 1 else 0) * von_mangoldt d) (seq 1 X'))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_ext.
      intros d Hd. apply in_seq in Hd.
      rewrite (div_S_indicator X' d ltac:(lia)), plus_INR.
      destruct (Nat.eqb (S X' mod d) 0); simpl; ring. }
    rewrite Hsplit.
    assert (Hfilt :
      Rsum_l (map (fun d => (if Nat.eqb (S X' mod d) 0 then 1 else 0) * von_mangoldt d) (seq 1 X')) +
      1 * von_mangoldt (S X') =
      Rsum_l (map von_mangoldt (divisors (S X')))).
    { rewrite Rsum_l_map_filter_indicator.
      unfold divisors.
      rewrite (seq_S_end 1 X'), filter_app; cbn [filter].
      replace (1 + X')%nat with (S X') by lia.
      rewrite Nat.Div0.mod_same, Nat.eqb_refl, map_app, Rsum_l_app; cbn [map Rsum_l].
      ring. }
    lra.
Qed.

Lemma central_fact_le_pow4 : forall m : nat,
  (fact (2 * m) <= Nat.pow 4 m * (fact m * fact m))%nat /\
  (fact (2 * m + 1) <= Nat.pow 4 m * (fact m * fact (S m)))%nat.
Proof.
  induction m as [| m' [IH1 IH2]].
  - simpl; lia.
  - split.
    + replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
      change (fact (S (S (2 * m')))) with (S (S (2 * m')) * (S (2 * m') * fact (2 * m')))%nat.
      change (Nat.pow 4 (S m')) with (4 * Nat.pow 4 m')%nat.
      change (fact (S m')) with (S m' * fact m')%nat.
      assert (Hmul : (S (S (2 * m')) * S (2 * m') <= 4 * (S m' * S m'))%nat) by nia.
      nia.
    + replace (2 * S m' + 1)%nat with (S (S (2 * m' + 1)))%nat by lia.
      change (fact (S (S (2 * m' + 1)))) with (S (S (2 * m' + 1)) * (S (2 * m' + 1) * fact (2 * m' + 1)))%nat.
      change (Nat.pow 4 (S m')) with (4 * Nat.pow 4 m')%nat.
      change (fact (S (S m'))) with (S (S m') * fact (S m'))%nat.
      change (fact (S m')) with (S m' * fact m')%nat at 1.
      assert (Hmul : (S (S (2 * m' + 1)) * S (2 * m' + 1) <= 4 * (S m' * S (S m')))%nat) by nia.
      nia.
Qed.

Lemma ln_INR_pow4 : forall m : nat,
  ln (INR (Nat.pow 4 m)) = (2 * ln 2) * INR m.
Proof.
  induction m as [| m' IH].
  - cbn [Nat.pow INR]; rewrite ln_1; ring.
  - cbn [Nat.pow]. rewrite mult_INR, ln_mult.
    + rewrite IH.
      assert (H4 : ln (INR 4) = 2 * ln 2).
      { replace (INR 4) with (2 * 2) by (simpl; ring).
        rewrite ln_mult by lra; ring. }
      rewrite H4, S_INR; ring.
    + replace (INR 4) with 4 by (simpl; ring); lra.
    + apply lt_0_INR; clear; induction m'; simpl; lia.
Qed.

Lemma chebyshev_T_even_diff : forall m : nat,
  chebyshev_T (2 * m) - 2 * chebyshev_T m <= (2 * ln 2) * INR m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (proj1 (central_fact_le_pow4 m)) as Hle.
  assert (Hpos1 : 0 < INR (fact (2 * m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos4 : 0 < INR (Nat.pow 4 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (fact (2 * m))) <= ln (INR (Nat.pow 4 m * (fact m * fact m)))).
  { apply ln_le_compat; [exact Hpos1 | apply le_INR; exact Hle]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow4 in Hln. lra.
Qed.

Lemma chebyshev_T_odd_diff : forall m : nat,
  chebyshev_T (2 * m + 1) - chebyshev_T m - chebyshev_T (S m) <= (2 * ln 2) * INR m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (proj2 (central_fact_le_pow4 m)) as Hle.
  assert (Hpos1 : 0 < INR (fact (2 * m + 1))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpossm : 0 < INR (fact (S m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos4 : 0 < INR (Nat.pow 4 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (fact (2 * m + 1))) <= ln (INR (Nat.pow 4 m * (fact m * fact (S m))))).
  { apply ln_le_compat; [exact Hpos1 | apply le_INR; exact Hle]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow4 in Hln. lra.
Qed.

Lemma Rsum_l_map_le : forall (A : Type) (f g : A -> R) (l : list A),
  (forall x, In x l -> f x <= g x) ->
  Rsum_l (map f l) <= Rsum_l (map g l).
Proof.
  intros A f g l Hfg. induction l as [| a rest IH]; simpl; [lra |].
  pose proof (Hfg a (or_introl eq_refl)).
  pose proof (IH (fun x Hx => Hfg x (or_intror Hx))). lra.
Qed.

Lemma chebyshev_psi_even_step : forall m : nat,
  chebyshev_psi (2 * m) - chebyshev_psi m <= chebyshev_T (2 * m) - 2 * chebyshev_T m.
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m)%nat with (m + m)%nat by lia.
  rewrite (seq_app m m 1), !map_app, !Rsum_l_app.
  replace (1 + m)%nat with (S m) by lia.
  assert (Hlo :
    0 <= Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) -
         2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m))).
  { assert (H2 : 2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
                 Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m))).
    { clear. induction (seq 1 m) as [| a rest IH]; simpl; [ring | rewrite <- IH; ring]. }
    rewrite H2.
    assert (Hle : Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m)) <=
                  Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m))).
    { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (Hdiv : (2 * (m / d) <= (m + m) / d)%nat).
      { pose proof (Nat.div_mod m d ltac:(lia)) as Hm.
        pose proof (Nat.div_mod (m + m) d ltac:(lia)) as H2m.
        pose proof (Nat.mod_upper_bound (m + m) d ltac:(lia)) as Hr. nia. }
      replace (2 * INR (m / d)) with (INR (2 * (m / d))) by (rewrite mult_INR; simpl; ring).
      apply le_INR; exact Hdiv. }
    lra. }
  assert (Hhi :
    Rsum_l (map von_mangoldt (seq (S m) m)) <=
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq (S m) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : (1 <= (m + m) / d)%nat).
    { pose proof (Nat.div_mod (m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : 1 <= INR ((m + m) / d))
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

Lemma chebyshev_psi_odd_step : forall m : nat,
  chebyshev_psi (2 * m + 1) - chebyshev_psi (S m) <=
  chebyshev_T (2 * m + 1) - chebyshev_T m - chebyshev_T (S m).
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m + 1)%nat with (S m + m)%nat by lia.
  rewrite (seq_app (S m) m 1), !map_app, !Rsum_l_app.
  replace (1 + S m)%nat with (S (S m)) by lia.
  assert (Hsm_extend :
    Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
    Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m)))).
  { rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + m)%nat with (S m) by lia.
    rewrite Nat.div_small by lia; simpl (INR 0); ring. }
  rewrite Hsm_extend.
  assert (Hlo :
    0 <= Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq 1 (S m))) -
         Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m))) -
         Rsum_l (map (fun d => INR (S m / d) * von_mangoldt d) (seq 1 (S m)))).
  { assert (Hsum :
      Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 (S m))) +
      Rsum_l (map (fun d => INR (S m / d) * von_mangoldt d) (seq 1 (S m))) =
      Rsum_l (map (fun d => (INR (m / d) + INR (S m / d)) * von_mangoldt d) (seq 1 (S m)))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_ext. intros d _; ring. }
    assert (Hle :
      Rsum_l (map (fun d => (INR (m / d) + INR (S m / d)) * von_mangoldt d) (seq 1 (S m))) <=
      Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq 1 (S m)))).
    { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      rewrite <- plus_INR. apply le_INR.
      pose proof (Nat.div_mod m d ltac:(lia)).
      pose proof (Nat.div_mod (S m) d ltac:(lia)).
      pose proof (Nat.div_mod (S m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (S m + m) d ltac:(lia)). nia. }
    lra. }
  assert (Hhi :
    Rsum_l (map von_mangoldt (seq (S (S m)) m)) <=
    Rsum_l (map (fun d => INR ((S m + m) / d) * von_mangoldt d) (seq (S (S m)) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : (1 <= (S m + m) / d)%nat).
    { pose proof (Nat.div_mod (S m + m) d ltac:(lia)).
      pose proof (Nat.mod_upper_bound (S m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : 1 <= INR ((S m + m) / d))
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

(** CHEBYSHEV'S SHARP LINEAR UPPER BOUND (1852):
      [chebyshev_psi X <= (2 * ln 2) * INR X] for ALL [X : nat]! *)
Theorem chebyshev_psi_upper : forall X : nat,
  chebyshev_psi X <= (2 * ln 2) * INR X.
Proof.
  intro X. induction X as [X IH] using lt_wf_ind.
  destruct X as [| X1].
  - unfold chebyshev_psi; simpl; lra.
  - destruct X1 as [| X2].
    + unfold chebyshev_psi; cbn [seq map Rsum_l INR]; rewrite von_mangoldt_1.
      assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra). lra.
    + set (N := S (S X2)).
      destruct (Nat.even N) eqn:Hev.
      * assert (Hm : (N = 2 * (N / 2))%nat).
        { apply Nat.even_spec in Hev. destruct Hev as [k Hk].
          rewrite Hk, Nat.mul_comm, Nat.div_mul by lia. ring. }
        set (m := (N / 2)%nat) in *.
        assert (Hmlt : (m < N)%nat) by lia.
        pose proof (IH m Hmlt) as IHm.
        pose proof (chebyshev_psi_even_step m) as Hstep.
        pose proof (chebyshev_T_even_diff m) as HT.
        rewrite Hm, mult_INR; simpl (INR 2). lra.
      * assert (Hm : (N = 2 * (N / 2) + 1)%nat).
        { pose proof (Nat.div_mod N 2 ltac:(lia)).
          destruct (Nat.odd N) eqn:Hod.
          - apply Nat.odd_spec in Hod. destruct Hod as [k Hk].
            assert (Hdiv : (N / 2 = k)%nat).
            { rewrite Hk. replace (2 * k + 1)%nat with (1 + k * 2)%nat by lia.
              rewrite Nat.div_add by lia. simpl; lia. }
            lia.
          - rewrite <- Nat.negb_even, Hev in Hod; discriminate. }
        set (m := (N / 2)%nat) in *.
        assert (Hmlt : (S m < N)%nat) by lia.
        pose proof (IH (S m) Hmlt) as IHsm.
        pose proof (chebyshev_psi_odd_step m) as Hstep.
        pose proof (chebyshev_T_odd_diff m) as HT.
        rewrite Hm, plus_INR, mult_INR, S_INR in *; simpl (INR 2) in *; simpl (INR 1) in *.
        lra.
Qed.

(** ========================================================================= *)
(** 5. CHEBYSHEV'S LINEAR LOWER BOUND: psi(X) >= (ln 2 / 3) * X (X >= 2)      *)
(**    AND MERTENS' FIRST THEOREM: |sum_{d<=X} Lambda(d)/d - ln X| <= 2 ln 2  *)
(** ========================================================================= *)

Lemma central_fact_ge_pow2 : forall m : nat,
  (Nat.pow 2 m * (fact m * fact m) <= fact (2 * m))%nat.
Proof.
  induction m as [| m' IH].
  - simpl; lia.
  - replace (2 * S m')%nat with (S (S (2 * m')))%nat by lia.
    change (fact (S (S (2 * m')))) with (S (S (2 * m')) * (S (2 * m') * fact (2 * m')))%nat.
    change (Nat.pow 2 (S m')) with (2 * Nat.pow 2 m')%nat.
    change (fact (S m')) with (S m' * fact m')%nat.
    assert (Hmul : (2 * (S m' * S m') <= S (S (2 * m')) * S (2 * m'))%nat) by nia.
    nia.
Qed.

Lemma ln_INR_pow2 : forall m : nat,
  ln (INR (Nat.pow 2 m)) = ln 2 * INR m.
Proof.
  induction m as [| m' IH].
  - cbn [Nat.pow INR]; rewrite ln_1; ring.
  - cbn [Nat.pow]. rewrite mult_INR, ln_mult.
    + replace (INR 2) with 2 by (simpl; lra); rewrite IH, S_INR; ring.
    + replace (INR 2) with 2 by (simpl; lra); lra.
    + apply lt_0_INR; clear; induction m'; simpl; lia.
Qed.

Lemma chebyshev_T_even_diff_lower : forall m : nat,
  ln 2 * INR m <= chebyshev_T (2 * m) - 2 * chebyshev_T m.
Proof.
  intro m. rewrite !chebyshev_T_eq_ln_fact.
  pose proof (central_fact_ge_pow2 m) as Hge.
  assert (Hpos1 : 0 < INR (fact (2 * m))) by (apply lt_0_INR, lt_O_fact).
  assert (Hposm : 0 < INR (fact m)) by (apply lt_0_INR, lt_O_fact).
  assert (Hpos2 : 0 < INR (Nat.pow 2 m)) by (apply lt_0_INR; clear; induction m; simpl; lia).
  assert (Hln : ln (INR (Nat.pow 2 m * (fact m * fact m))) <= ln (INR (fact (2 * m)))).
  { apply ln_le_compat; [rewrite !mult_INR; apply Rmult_lt_0_compat; [exact Hpos2 | nra] | apply le_INR; exact Hge]. }
  rewrite !mult_INR, !ln_mult in Hln by nra.
  rewrite ln_INR_pow2 in Hln. lra.
Qed.

Lemma chebyshev_T_even_diff_le_psi : forall m : nat,
  chebyshev_T (2 * m) - 2 * chebyshev_T m <= chebyshev_psi (2 * m).
Proof.
  intro m. rewrite !chebyshev_T_eq_div_sum. unfold chebyshev_psi.
  replace (2 * m)%nat with (m + m)%nat by lia.
  rewrite (seq_app m m 1), !map_app, !Rsum_l_app.
  replace (1 + m)%nat with (S m) by lia.
  assert (Hlo :
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) -
    2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) <=
    Rsum_l (map von_mangoldt (seq 1 m))).
  { assert (H2 : 2 * Rsum_l (map (fun d => INR (m / d) * von_mangoldt d) (seq 1 m)) =
                 Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m))).
    { clear. induction (seq 1 m) as [| a rest IH]; simpl; [ring | rewrite <- IH; ring]. }
    rewrite H2.
    assert (Hle :
      Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq 1 m)) <=
      Rsum_l (map (fun d => (2 * INR (m / d)) * von_mangoldt d) (seq 1 m)) +
      Rsum_l (map von_mangoldt (seq 1 m))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      replace ((2 * INR (m / d)) * von_mangoldt d + von_mangoldt d)
        with ((2 * INR (m / d) + 1) * von_mangoldt d) by ring.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (Hdiv : ((m + m) / d <= 2 * (m / d) + 1)%nat).
      { pose proof (Nat.div_mod m d ltac:(lia)) as Hm.
        pose proof (Nat.mod_upper_bound m d ltac:(lia)) as Hrm.
        pose proof (Nat.div_mod (m + m) d ltac:(lia)) as H2m. nia. }
      replace (2 * INR (m / d) + 1) with (INR (2 * (m / d) + 1))
        by (rewrite plus_INR, mult_INR; simpl; ring).
      apply le_INR; exact Hdiv. }
    lra. }
  assert (Hhi :
    Rsum_l (map (fun d => INR ((m + m) / d) * von_mangoldt d) (seq (S m) m)) <=
    Rsum_l (map von_mangoldt (seq (S m) m))).
  { apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    assert (Hdiv1 : ((m + m) / d <= 1)%nat).
    { pose proof (Nat.div_mod (m + m) d ltac:(lia)). nia. }
    pose proof (von_mangoldt_nonneg d).
    assert (H1 : INR ((m + m) / d) <= 1)
      by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hdiv1).
    nra. }
  lra.
Qed.

Lemma chebyshev_psi_mono : forall a b : nat,
  (a <= b)%nat -> chebyshev_psi a <= chebyshev_psi b.
Proof.
  intros a b Hab. unfold chebyshev_psi.
  replace b with (a + (b - a))%nat by lia.
  rewrite seq_app, map_app, Rsum_l_app.
  assert (Hnn : 0 <= Rsum_l (map von_mangoldt (seq (1 + a) (b - a)))).
  { clear. induction (seq (1 + a) (b - a)) as [| x rest IH]; simpl; [lra |].
    pose proof (von_mangoldt_nonneg x); lra. }
  lra.
Qed.

(** CHEBYSHEV'S LINEAR LOWER BOUND (1852):
    For all even [2 * m], [psi(2 * m) >= ln 2 * m = (ln 2 / 2) * (2 * m)];
    and for ALL [X >= 2], [psi(X) >= (ln 2 / 3) * X]! *)
Theorem chebyshev_psi_lower_even : forall m : nat,
  ln 2 * INR m <= chebyshev_psi (2 * m).
Proof.
  intro m.
  eapply Rle_trans; [apply chebyshev_T_even_diff_lower | apply chebyshev_T_even_diff_le_psi].
Qed.

Theorem chebyshev_psi_lower : forall X : nat,
  (2 <= X)%nat ->
  (ln 2 / 3) * INR X <= chebyshev_psi X.
Proof.
  intros X HX.
  set (m := (X / 2)%nat).
  assert (Hm1 : (1 <= m)%nat)
    by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); pose proof (Nat.mod_upper_bound X 2 ltac:(lia)); lia).
  assert (H2m_le : (2 * m <= X)%nat) by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); lia).
  assert (HX_le : (X <= 3 * m)%nat)
    by (unfold m; pose proof (Nat.div_mod X 2 ltac:(lia)); pose proof (Nat.mod_upper_bound X 2 ltac:(lia)); lia).
  assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
  assert (Hm_real : INR X <= 3 * INR m)
    by (replace (3 * INR m) with (INR (3 * m)) by (rewrite mult_INR; simpl; ring); apply le_INR; exact HX_le).
  eapply Rle_trans; [| apply chebyshev_psi_mono; exact H2m_le].
  eapply Rle_trans; [| apply chebyshev_psi_lower_even].
  nra.
Qed.

(** Two-sided Chebyshev Theta(X) sandwich for all [X >= 2]. *)
Theorem chebyshev_psi_theta_sandwich : forall X : nat,
  (2 <= X)%nat ->
  (ln 2 / 3) * INR X <= chebyshev_psi X /\ chebyshev_psi X <= (2 * ln 2) * INR X.
Proof.
  intros X HX; split; [apply chebyshev_psi_lower; exact HX | apply chebyshev_psi_upper].
Qed.

(** MERTENS' FIRST THEOREM (1874):
      [mertens_sum X := sum_{d=1}^{X} Lambda(d) / d]
    satisfies [ln X - 1 <= mertens_sum X <= ln X + 2 * ln 2] for ALL [X >= 1]. *)
Definition mertens_sum (X : nat) : R :=
  Rsum_l (map (fun d => von_mangoldt d / INR d) (seq 1 X)).

Lemma ln_1_plus_le : forall u : R,
  0 <= u -> ln (1 + u) <= u.
Proof.
  intros u Hu.
  rewrite <- (ln_exp u) at 2.
  apply ln_le_compat; [lra |].
  apply exp_ineq1_le.
Qed.

Lemma chebyshev_T_upper_XlnX : forall X : nat,
  (1 <= X)%nat -> chebyshev_T X <= INR X * ln (INR X).
Proof.
  intros X HX. unfold chebyshev_T.
  assert (Hconst : INR X * ln (INR X) = Rsum_l (map (fun _ => ln (INR X)) (seq 1 X))).
  { clear. induction X as [| k IH]; [simpl; ring |].
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    assert (Hlen : forall l c, Rsum_l (map (fun _ : nat => c) l) = INR (length l) * c).
    { intros l c; induction l as [| a r IHr]; simpl; [ring | rewrite IHr; destruct (length r); simpl; ring]. }
    rewrite Hlen, length_seq, S_INR; ring. }
  rewrite Hconst. apply Rsum_l_map_le. intros k Hk. apply in_seq in Hk.
  apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR; lia].
Qed.

Lemma chebyshev_T_lower_XlnX : forall X : nat,
  (1 <= X)%nat -> INR X * ln (INR X) - INR X <= chebyshev_T X.
Proof.
  intros X HX. induction X as [| k IH]; [lia |].
  destruct k as [| k'].
  - unfold chebyshev_T; cbn [seq map Rsum_l INR]; rewrite ln_1; lra.
  - set (n := S k') in *.
    assert (Hn : (1 <= n)%nat) by (unfold n; lia).
    pose proof (IH Hn) as IHn.
    unfold chebyshev_T in *.
    rewrite seq_S_end, map_app, Rsum_l_app; cbn [map Rsum_l].
    replace (1 + n)%nat with (S n) by lia.
    assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
    assert (HsnR : 0 < INR (S n)) by (apply lt_0_INR; lia).
    assert (Hstep : INR n * (ln (INR (S n)) - ln (INR n)) <= 1).
    { assert (Hdiff : ln (INR (S n)) - ln (INR n) = ln (1 + / INR n)).
      { replace (1 + / INR n) with (INR (S n) * / INR n) by (rewrite S_INR; field; lra).
        rewrite ln_mult, ln_Rinv by (try assumption; apply Rinv_0_lt_compat; exact HnR). ring. }
      rewrite Hdiff.
      assert (Hinv : 0 <= / INR n) by (left; apply Rinv_0_lt_compat; exact HnR).
      pose proof (ln_1_plus_le (/ INR n) Hinv) as Hle.
      assert (Hmul : INR n * ln (1 + / INR n) <= INR n * / INR n) by nra.
      replace (INR n * / INR n) with 1 in Hmul by (field; lra).
      exact Hmul. }
    replace (INR (S n) * ln (INR (S n)) - INR (S n))
      with ((INR n * ln (INR n) - INR n) + INR n * (ln (INR (S n)) - ln (INR n)) - 1 + ln (INR (S n)))
      by (set (Lsn := ln (INR (S n))); rewrite S_INR; ring).
    lra.
Qed.

Lemma chebyshev_T_mertens_sandwich : forall X : nat,
  (1 <= X)%nat ->
  INR X * mertens_sum X - chebyshev_psi X <= chebyshev_T X /\
  chebyshev_T X <= INR X * mertens_sum X.
Proof.
  intros X HX. rewrite chebyshev_T_eq_div_sum. unfold mertens_sum, chebyshev_psi.
  assert (Hsc : INR X * Rsum_l (map (fun d => von_mangoldt d / INR d) (seq 1 X)) =
                Rsum_l (map (fun d => (INR X / INR d) * von_mangoldt d) (seq 1 X))).
  { clear. induction (seq 1 X) as [| a rest IH]; simpl; [ring | rewrite Rmult_plus_distr_l, IH; unfold Rdiv; ring]. }
  rewrite Hsc. split.
  - assert (Hle :
      Rsum_l (map (fun d => (INR X / INR d) * von_mangoldt d) (seq 1 X)) <=
      Rsum_l (map (fun d => INR (X / d) * von_mangoldt d) (seq 1 X)) +
      Rsum_l (map von_mangoldt (seq 1 X))).
    { rewrite <- Rsum_l_map_add. apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
      replace (INR (X / d) * von_mangoldt d + von_mangoldt d)
        with ((INR (X / d) + 1) * von_mangoldt d) by ring.
      apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
      assert (HdR : 0 < INR d) by (apply lt_0_INR; lia).
      assert (Hdm : (X < d * (X / d + 1))%nat).
      { pose proof (Nat.div_mod X d ltac:(lia)).
        pose proof (Nat.mod_upper_bound X d ltac:(lia)). nia. }
      assert (Hreal : INR X <= INR d * (INR (X / d) + 1)).
      { replace (INR d * (INR (X / d) + 1)) with (INR (d * (X / d + 1)))
          by (rewrite mult_INR, plus_INR; simpl; ring).
        left; apply lt_INR; exact Hdm. }
      apply (Rmult_le_reg_r (INR d)); [exact HdR |].
      replace (INR X / INR d * INR d) with (INR X) by (field; lra). lra. }
    lra.
  - apply Rsum_l_map_le. intros d Hd. apply in_seq in Hd.
    apply Rmult_le_compat_r; [apply von_mangoldt_nonneg |].
    assert (HdR : 0 < INR d) by (apply lt_0_INR; lia).
    assert (Hdm : (d * (X / d) <= X)%nat) by (pose proof (Nat.div_mod X d ltac:(lia)); nia).
    assert (Hreal : INR d * INR (X / d) <= INR X)
      by (rewrite <- mult_INR; apply le_INR; exact Hdm).
    apply (Rmult_le_reg_r (INR d)); [exact HdR |].
    replace (INR X / INR d * INR d) with (INR X) by (field; lra). lra.
Qed.

Theorem mertens_first_theorem : forall X : nat,
  (1 <= X)%nat ->
  ln (INR X) - 1 <= mertens_sum X /\
  mertens_sum X <= ln (INR X) + 2 * ln 2.
Proof.
  intros X HX.
  assert (HXR : 0 < INR X) by (apply lt_0_INR; lia).
  destruct (chebyshev_T_mertens_sandwich X HX) as [Hlo Hhi].
  pose proof (chebyshev_T_lower_XlnX X HX) as HTlo.
  pose proof (chebyshev_T_upper_XlnX X HX) as HThi.
  pose proof (chebyshev_psi_upper X) as Hpsi.
  split.
  - apply (Rmult_le_reg_l (INR X)); [exact HXR |].
    replace (INR X * (ln (INR X) - 1)) with (INR X * ln (INR X) - INR X) by ring. lra.
  - apply (Rmult_le_reg_l (INR X)); [exact HXR |].
    replace (INR X * (ln (INR X) + 2 * ln 2)) with (INR X * ln (INR X) + (2 * ln 2) * INR X) by ring. lra.
Qed.

Theorem mertens_first_abs_bound : forall X : nat,
  (1 <= X)%nat ->
  Rabs (mertens_sum X - ln (INR X)) <= 2 * ln 2.
Proof.
  intros X HX.
  destruct (mertens_first_theorem X HX) as [Hlo Hhi].
  assert (H1_lt : 1 <= 2 * ln 2).
  { assert (He_le_4 : exp 1 <= 4).
    { (* exp 1 < 3 <= 4, or simply ln 4 = 2 * ln 2 >= 1 since exp 1 <= 4 *)
      assert (Hhalf : 1 + (- / 2) <= exp (- / 2)).
      { apply exp_ineq1_le. }
      assert (He12 : exp (/ 2) <= 2).
      { rewrite exp_Ropp in Hhalf.
        assert (Hep : 0 < exp (/ 2)) by apply exp_pos.
        apply (Rmult_le_reg_r (/ exp (/ 2))); [apply Rinv_0_lt_compat; exact Hep |].
        replace (exp (/ 2) * / exp (/ 2)) with 1 by (field; lra). lra. }
      replace 1 with (/ 2 + / 2) by lra. rewrite exp_plus. pose proof (exp_pos (/ 2)); nra. }
    assert (Hln : ln (exp 1) <= ln 4) by (apply ln_le_compat; [apply exp_pos | exact He_le_4]).
    rewrite ln_exp in Hln.
    replace 4 with (2 * 2) in Hln by ring. rewrite ln_mult in Hln by lra. lra. }
  unfold Rabs; destruct Rcase_abs; lra.
Qed.
