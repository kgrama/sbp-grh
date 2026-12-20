(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P113_DiophantineCorollaries.v — Unified Corollaries Across P109-P112,
 *   Powered by SBP's Signed *Kuttaka* ([P87s_KuttakaModularInversion] &
 *   [P110a_ABCRothBridge]):
 *
 *   Effective from [P109_ABC.abc_conjecture]:
 *     1. Effective Thue's Theorem for [|p^n - m q^n| <= k] ([n >= 3]).
 *     2. Hall's Conjecture / Effective Siegel on Mordell's Equation [|y^2 - x^3| = k].
 *     3. Effective Fermat-Catalan for [x^p + y^q = z^r] ([1/p + 1/q + 1/r < 1]).
 *
 *   Unconditional (zero conjectures):
 *     4. Congruent-Number Curve Point Count [#E_n(F_p) = p + 1] ([p == 3 mod 4]).
 *     5. Quadratic Twist Sign Law [a_p(E^(d)) = (d/p) * a_p(E)] via *kuttaka*
 *        modular inversion ([P87s_KuttakaModularInversion.kuttaka_inv]).
 *     6. Full-Exponent Fermat Reduction ([n = 3, 4] & primes [p >= 5] -> all [n >= 3]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra Arith PeanoNat ZArith Lia List Permutation.
Import ListNotations.
From SBP Require Import N12_QuadraticLine N14_DivisorConvLine N16_RadicalLine
                        N17_SiegelPigeonholeLine N18_LiouvilleLine P87s_KuttakaModularInversion
                        P109_ABC P110a_ABCRothBridge P111_MordellShafarevich
                        P112_ShimuraModularity.

Open Scope R_scope.

(** *Kuttaka* Bezout lift for arbitrary exponents [(p, q)]: if [gcd a b = 1]
    then [gcd (a^p) (b^q) = 1], using [P110a_ABCRothBridge.kuttaka_bezout_pow]. *)
Lemma kuttaka_gcd_pow_pq : forall a b p q : nat,
  Nat.gcd a b = 1%nat -> Nat.gcd (a ^ p) (b ^ q) = 1%nat.
Proof.
  intros a b p q Hcop.
  destruct (kuttaka_bezout_pow a b (Nat.max p q) Hcop) as [s [t Hst]].
  apply kuttaka_bezout_coprime.
  exists (s * Z.of_nat (a ^ (Nat.max p q - p)))%Z,
         (t * Z.of_nat (b ^ (Nat.max p q - q)))%Z.
  assert (Ha : (a ^ (Nat.max p q - p) * a ^ p = a ^ Nat.max p q)%nat)
    by (rewrite <- Nat.pow_add_r; f_equal; lia).
  assert (Hb : (b ^ (Nat.max p q - q) * b ^ q = b ^ Nat.max p q)%nat)
    by (rewrite <- Nat.pow_add_r; f_equal; lia).
  assert (HaZ : (Z.of_nat (a ^ (Nat.max p q - p)) * Z.of_nat (a ^ p) = Z.of_nat (a ^ Nat.max p q))%Z)
    by (rewrite <- Nat2Z.inj_mul, Ha; reflexivity).
  assert (HbZ : (Z.of_nat (b ^ (Nat.max p q - q)) * Z.of_nat (b ^ q) = Z.of_nat (b ^ Nat.max p q))%Z)
    by (rewrite <- Nat2Z.inj_mul, Hb; reflexivity).
  nia.
Qed.

(** ========================================================================= *)
(** 1. EFFECTIVE THUE'S THEOREM FOR [|p^n - m q^n| <= k] ([n >= 3])           *)
(** ========================================================================= *)

Lemma geom_sum_ge_right_pow : forall (n : nat) (x y : R),
  0 <= x -> 0 <= y ->
  (1 <= n)%nat ->
  y ^ (n - 1) <= geom_sum n x y.
Proof.
  intros n x y Hx Hy Hn.
  destruct n as [| k]; [lia |].
  replace (S k - 1)%nat with k by lia.
  induction k as [| k' IH].
  - cbn [geom_sum pow]. lra.
  - change (geom_sum (S (S k')) x y) with (x ^ S k' + y * geom_sum (S k') x y).
    change (y ^ S k') with (y * y ^ k').
    assert (Hpow : 0 <= x ^ S k') by (apply pow_le; exact Hx).
    assert (Hih : y ^ k' <= geom_sum (S k') x y) by (apply IH; lia).
    nra.
Qed.

(** Effective Thue's theorem from [P109_ABC] via [P110a_ABCRothBridge]:
    for any irrational [m^(1/n)] with [n >= 3] and any ceiling [k > 0],
    every positive integer solution to [|p^n - m q^n| <= k] has bounded [q]. *)
Theorem abc_implies_effective_thue : forall (m n : nat) (k : R),
  abc_conjecture ->
  (2 <= m)%nat -> (3 <= n)%nat -> 0 < k ->
  let alpha := Rpower (INR m) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  exists Qmax : R, 0 < Qmax /\
    forall (p q : nat), (1 <= q)%nat ->
      Rabs (INR p ^ n - INR m * INR q ^ n) <= k ->
      INR q <= Qmax.
Proof.
  intros m n k Habc Hm Hn Hk alpha Hirr.
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; lia).
  assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Halpha_pos : 0 < alpha) by (unfold alpha, Rpower; apply exp_pos).
  assert (Halpha_pow : alpha ^ n = INR m).
  { rewrite <- Rpower_pow_INR by exact Halpha_pos.
    unfold alpha. rewrite Rpower_mult.
    replace (/ INR n * INR n) with 1 by (field; lra).
    apply Rpower_1; exact Hm_pos. }
  destruct (abc_implies_nth_root_lower m n Habc Hm ltac:(lia) Hirr (1 / 2) ltac:(lra))
    as [C [HC Hroth]].
  set (A := alpha ^ (n - 1) * C).
  assert (HA_pos : 0 < A) by (unfold A; apply Rmult_lt_0_compat; [apply pow_lt; exact Halpha_pos | exact HC]).
  set (Qmax := (k / A) * (k / A)).
  assert (HQmax_pos : 0 < Qmax) by (unfold Qmax; apply Rmult_lt_0_compat; apply Rdiv_lt_0_compat; lra).
  exists Qmax. split; [exact HQmax_pos |].
  intros p q Hq Hthue.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hp_nn : 0 <= INR p) by apply pos_INR.
  assert (Hroth_pq : C / Rpower (INR q) (2 + 1 / 2) <= Rabs (alpha - INR p / INR q)).
  { pose proof (Hroth (Z.of_nat p) q Hq) as H1.
    rewrite <- INR_IZR_INZ in H1. exact H1. }
  assert (Hfact : Rabs (INR p ^ n - INR m * INR q ^ n) =
                  INR q ^ n * Rabs (alpha - INR p / INR q) * geom_sum n (INR p / INR q) alpha).
  { replace (INR p ^ n - INR m * INR q ^ n)
      with (INR q ^ n * ((INR p / INR q) ^ n - alpha ^ n)).
    - rewrite Rabs_mult, (Rabs_pos_eq (INR q ^ n)) by (apply pow_le; lra).
      rewrite pow_diff_factor, Rabs_mult.
      replace (Rabs (INR p / INR q - alpha)) with (Rabs (alpha - INR p / INR q))
        by (rewrite <- Rabs_Ropp; f_equal; ring).
      assert (Hgs_nn : 0 <= geom_sum n (INR p / INR q) alpha).
      { apply Rle_trans with (alpha ^ (n - 1)); [apply pow_le; lra |].
        apply geom_sum_ge_right_pow; [unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra] | lra | lia]. }
      rewrite (Rabs_pos_eq (geom_sum n (INR p / INR q) alpha)) by exact Hgs_nn. ring.
    - rewrite Halpha_pow. unfold Rdiv. rewrite Rpow_mult_distr, pow_inv.
      field. apply pow_nonzero; lra. }
  assert (Hgs_lb : alpha ^ (n - 1) <= geom_sum n (INR p / INR q) alpha).
  { apply geom_sum_ge_right_pow; [unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra] | lra | lia]. }
  assert (Hprod_lb : A * Rpower (INR q) (INR n - 5 / 2) <= k).
  { apply Rle_trans with (Rabs (INR p ^ n - INR m * INR q ^ n)); [| exact Hthue].
    rewrite Hfact.
    assert (Hpow_id : INR q ^ n * (C / Rpower (INR q) (2 + 1 / 2)) * alpha ^ (n - 1) =
                      A * Rpower (INR q) (INR n - 5 / 2)).
    { rewrite <- Rpower_pow_INR by exact Hq_pos.
      unfold A.
      replace (Rpower (INR q) (INR n) * (C / Rpower (INR q) (2 + 1 / 2)) * alpha ^ (n - 1))
        with ((alpha ^ (n - 1) * C) * (Rpower (INR q) (INR n) / Rpower (INR q) (5 / 2))).
      - f_equal. apply Rmult_eq_reg_r with (Rpower (INR q) (5 / 2));
          [| apply Rgt_not_eq; unfold Rpower; apply exp_pos].
        rewrite <- Rpower_plus. replace (INR n - 5 / 2 + 5 / 2) with (INR n) by ring.
        field; apply Rgt_not_eq; unfold Rpower; apply exp_pos.
      - replace (2 + 1 / 2) with (5 / 2) by lra. unfold Rdiv; ring. }
    rewrite <- Hpow_id.
    apply Rmult_le_compat.
    - apply Rmult_le_pos; [apply pow_le; lra | unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; unfold Rpower; apply exp_pos]].
    - apply pow_le; lra.
    - apply Rmult_le_compat_l; [apply pow_le; lra | exact Hroth_pq].
    - exact Hgs_lb. }
  assert (Hq_ge1 : 1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hn3 : 3 <= INR n) by (replace 3 with (INR 3) by (cbn [INR]; lra); apply le_INR; exact Hn).
  assert (Hhalf : Rpower (INR q) (1 / 2) <= Rpower (INR q) (INR n - 5 / 2)).
  { unfold Rpower.
    assert (Hln : 0 <= ln (INR q)) by (rewrite <- ln_1; destruct (Req_dec (INR q) 1) as [-> | Hne]; [lra | left; apply ln_increasing; lra]).
    assert (Hm1 : 1 / 2 * ln (INR q) <= (INR n - 5 / 2) * ln (INR q)) by nra.
    destruct (Rle_lt_or_eq_dec _ _ Hm1) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hsqrt : Rpower (INR q) (1 / 2) <= k / A).
  { apply Rmult_le_reg_l with A; [exact HA_pos |].
    replace (A * (k / A)) with k by (field; lra). nra. }
  replace (INR q) with (Rpower (INR q) (1 / 2) * Rpower (INR q) (1 / 2)).
  - unfold Qmax. assert (Hp0 : 0 <= Rpower (INR q) (1 / 2)) by (left; unfold Rpower; apply exp_pos). nra.
  - rewrite <- Rpower_plus. replace (1 / 2 + 1 / 2) with 1 by lra. apply Rpower_1; exact Hq_pos.
Qed.

(** ========================================================================= *)
(** 2. HALL'S CONJECTURE / EFFECTIVE SIEGEL FOR MORDELL'S EQUATION            *)
(** ========================================================================= *)

(** Effective Hall / Siegel bound on Mordell's equation [|y^2 - x^3| = k]:
    from [P109_ABC] + *kuttaka* ([kuttaka_gcd_pow_pq], [kuttaka_gcd_sub_coprime]),
    for coprime [x, y >= 1] with [x^3 <> y^2],
      [max(x^3, y^2)^(7/72) <= K * |y^2 - x^3|^(13/12)]. *)
Theorem abc_implies_mordell_hall_bound :
  abc_conjecture ->
  exists K : R, 0 < K /\
    forall x y : nat,
      (1 <= x)%nat -> (1 <= y)%nat ->
      Nat.gcd x y = 1%nat ->
      (x ^ 3 <> y ^ 2)%nat ->
      let M := Nat.max (x ^ 3) (y ^ 2) in
      let k := if Nat.ltb (x ^ 3) (y ^ 2) then (y ^ 2 - x ^ 3)%nat else (x ^ 3 - y ^ 2)%nat in
      Rpower (INR M) (7 / 72) <= K * Rpower (INR k) (13 / 12).
Proof.
  intros Habc.
  destruct (Habc (1 / 12) ltac:(lra)) as [K [HK Hbound]].
  exists K. split; [exact HK |].
  intros x y Hx Hy Hcop Hne M k.
  assert (Hx3 : (1 <= x ^ 3)%nat) by (pose proof (Nat.pow_nonzero x 3 ltac:(lia)); lia).
  assert (Hy2 : (1 <= y ^ 2)%nat) by (pose proof (Nat.pow_nonzero y 2 ltac:(lia)); lia).
  assert (Hcop32 : Nat.gcd (x ^ 3) (y ^ 2) = 1%nat) by (apply kuttaka_gcd_pow_pq; exact Hcop).
  assert (Hk1 : (1 <= k)%nat) by (unfold k; destruct (Nat.ltb_spec (x ^ 3) (y ^ 2)); lia).
  assert (HM1 : (1 <= M)%nat) by (unfold M; lia).
  assert (HM_pos : 0 < INR M) by (apply lt_0_INR; lia).
  assert (Hk_pos : 0 < INR k) by (apply lt_0_INR; lia).
  assert (HM_bound : INR M <= K * Rpower (INR (x * y * k)) (13 / 12)).
  { assert (Hrad_le : (rad (x ^ 3 * k * y ^ 2) <= x * y * k)%nat).
    { apply Nat.le_trans with (rad (x ^ 3 * k) * rad (y ^ 2))%nat; [apply rad_mul_le; [nia | exact Hy2] |].
      apply Nat.le_trans with ((rad (x ^ 3) * rad k) * rad (y ^ 2))%nat;
        [apply Nat.mul_le_mono_r, rad_mul_le; lia |].
      apply Nat.le_trans with ((x * k) * y)%nat.
      - apply Nat.mul_le_mono; [apply Nat.mul_le_mono; [apply rad_pow_le; lia | apply rad_le; lia] | apply rad_pow_le; lia].
      - replace ((x * k) * y)%nat with (x * y * k)%nat by ring. lia. }
    assert (Hrad_R : Rpower (INR (rad (x ^ 3 * k * y ^ 2))) (1 + 1 / 12) <= Rpower (INR (x * y * k)) (13 / 12)).
    { replace (1 + 1 / 12) with (13 / 12) by lra.
      apply Rpower_le_mono_base; [apply lt_0_INR; pose proof (rad_pos (x ^ 3 * k * y ^ 2)); lia | apply le_INR; exact Hrad_le | lra]. }
    unfold M, k in *. destruct (Nat.ltb_spec (x ^ 3) (y ^ 2)) as [Hlt | Hge].
    - assert (Htr : abc_triple (x ^ 3) (y ^ 2 - x ^ 3) (y ^ 2)).
      { unfold abc_triple. repeat split; try lia. apply kuttaka_gcd_sub_coprime; [lia | exact Hcop32]. }
      pose proof (Hbound _ _ _ Htr) as Hbnd.
      rewrite Nat.max_r by lia.
      apply Rle_trans with (K * Rpower (INR (rad (x ^ 3 * (y ^ 2 - x ^ 3) * y ^ 2))) (1 + 1 / 12));
        [exact Hbnd | apply Rmult_le_compat_l; [lra | exact Hrad_R]].
    - assert (Htr : abc_triple (y ^ 2) (x ^ 3 - y ^ 2) (x ^ 3)).
      { unfold abc_triple. repeat split; try lia. apply kuttaka_gcd_sub_coprime; [lia | rewrite Nat.gcd_comm; exact Hcop32]. }
      pose proof (Hbound _ _ _ Htr) as Hbnd.
      replace (y ^ 2 * (x ^ 3 - y ^ 2) * x ^ 3)%nat with (x ^ 3 * (x ^ 3 - y ^ 2) * y ^ 2)%nat in Hbnd by ring.
      rewrite Nat.max_l by lia.
      apply Rle_trans with (K * Rpower (INR (rad (x ^ 3 * (x ^ 3 - y ^ 2) * y ^ 2))) (1 + 1 / 12));
        [exact Hbnd | apply Rmult_le_compat_l; [lra | exact Hrad_R]]. }
  assert (Hx_pos : 0 < INR x) by (apply lt_0_INR; lia).
  assert (Hy_pos : 0 < INR y) by (apply lt_0_INR; lia).
  assert (Hx_le : INR x <= Rpower (INR M) (1 / 3)).
  { rewrite <- (Rpower_1 (INR x) Hx_pos).
    replace (Rpower (INR x) 1) with (Rpower (INR x) (INR 3 * (1 / 3))) by (f_equal; cbn [INR]; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact Hx_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact Hx_pos | rewrite <- pow_INR; apply le_INR; unfold M; lia | lra]. }
  assert (Hy_le : INR y <= Rpower (INR M) (1 / 2)).
  { rewrite <- (Rpower_1 (INR y) Hy_pos).
    replace (Rpower (INR y) 1) with (Rpower (INR y) (INR 2 * (1 / 2))) by (f_equal; cbn [INR]; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact Hy_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact Hy_pos | rewrite <- pow_INR; apply le_INR; unfold M; lia | lra]. }
  assert (Hxy_le : INR (x * y * k) <= Rpower (INR M) (5 / 6) * INR k).
  { rewrite !mult_INR.
    replace (Rpower (INR M) (5 / 6)) with (Rpower (INR M) (1 / 3) * Rpower (INR M) (1 / 2))
      by (rewrite <- Rpower_plus; f_equal; lra).
    apply Rmult_le_compat_r; [lra | apply Rmult_le_compat; lra]. }
  assert (Hrhs : Rpower (INR (x * y * k)) (13 / 12) <= Rpower (INR M) (65 / 72) * Rpower (INR k) (13 / 12)).
  { apply Rle_trans with (Rpower (Rpower (INR M) (5 / 6) * INR k) (13 / 12)).
    - apply Rpower_le_mono_base; [apply lt_0_INR; nia | exact Hxy_le | lra].
    - rewrite <- Rpower_mult_distr by (try exact Hk_pos; unfold Rpower; apply exp_pos).
      rewrite Rpower_mult. replace (5 / 6 * (13 / 12)) with (65 / 72) by lra. right; reflexivity. }
  assert (HM_65 : 0 < Rpower (INR M) (65 / 72)) by (unfold Rpower; apply exp_pos).
  apply Rmult_le_reg_r with (Rpower (INR M) (65 / 72)); [exact HM_65 |].
  rewrite <- Rpower_plus. replace (7 / 72 + 65 / 72) with 1 by lra.
  rewrite Rpower_1 by exact HM_pos.
  replace (K * Rpower (INR k) (13 / 12) * Rpower (INR M) (65 / 72))
    with (K * (Rpower (INR M) (65 / 72) * Rpower (INR k) (13 / 12))) by ring.
  apply Rle_trans with (K * Rpower (INR (x * y * k)) (13 / 12));
    [exact HM_bound | apply Rmult_le_compat_l; [lra | exact Hrhs]].
Qed.

(** ========================================================================= *)
(** 3. EFFECTIVE FERMAT-CATALAN: [x^p + y^q = z^r] ([1/p + 1/q + 1/r < 1])    *)
(** ========================================================================= *)

Theorem abc_implies_fermat_catalan_bounded :
  abc_conjecture ->
  forall p q r : nat,
    (2 <= p)%nat -> (2 <= q)%nat -> (2 <= r)%nat ->
    / INR p + / INR q + / INR r < 1 ->
    exists K : R, 0 < K /\
      let delta := 1 - (/ INR p + / INR q + / INR r) in
      forall x y z : nat,
        (1 <= x)%nat -> (1 <= y)%nat -> (1 <= z)%nat ->
        Nat.gcd x y = 1%nat ->
        (x ^ p + y ^ q = z ^ r)%nat ->
        Rpower (INR (z ^ r)) (delta / 2) <= K.
Proof.
  intros Habc p q r Hp Hq Hr Hsum.
  set (delta := 1 - (/ INR p + / INR q + / INR r)).
  assert (Hdelta : 0 < delta) by (unfold delta; lra).
  assert (Hdelta1 : delta < 1).
  { unfold delta. assert (0 < / INR p) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
    assert (0 < / INR q) by (apply Rinv_0_lt_compat, lt_0_INR; lia).
    assert (0 < / INR r) by (apply Rinv_0_lt_compat, lt_0_INR; lia). lra. }
  destruct (Habc (delta / 2) ltac:(lra)) as [K [HK Hbound]].
  exists K. split; [exact HK |].
  cbv zeta. intros x y z Hx Hy Hz Hcop Heq.
  assert (Hxp : (1 <= x ^ p)%nat) by (pose proof (Nat.pow_nonzero x p ltac:(lia)); lia).
  assert (Hyq : (1 <= y ^ q)%nat) by (pose proof (Nat.pow_nonzero y q ltac:(lia)); lia).
  assert (Hzr : (1 <= z ^ r)%nat) by (pose proof (Nat.pow_nonzero z r ltac:(lia)); lia).
  assert (Hcop_pq : Nat.gcd (x ^ p) (y ^ q) = 1%nat) by (apply kuttaka_gcd_pow_pq; exact Hcop).
  assert (Htr : abc_triple (x ^ p) (y ^ q) (z ^ r)) by (unfold abc_triple; repeat split; assumption).
  pose proof (Hbound _ _ _ Htr) as Hbnd.
  assert (Hrad_le : (rad (x ^ p * y ^ q * z ^ r) <= x * y * z)%nat).
  { apply Nat.le_trans with (rad (x ^ p * y ^ q) * rad (z ^ r))%nat; [apply rad_mul_le; [nia | exact Hzr] |].
    apply Nat.le_trans with ((rad (x ^ p) * rad (y ^ q)) * rad (z ^ r))%nat;
      [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
    apply Nat.mul_le_mono; [apply Nat.mul_le_mono; apply rad_pow_le; lia | apply rad_pow_le; lia]. }
  assert (Hx_pos : 0 < INR x) by (apply lt_0_INR; lia).
  assert (Hy_pos : 0 < INR y) by (apply lt_0_INR; lia).
  assert (Hz_pos : 0 < INR z) by (apply lt_0_INR; lia).
  assert (Hzr_pos : 0 < INR (z ^ r)) by (apply lt_0_INR; lia).
  assert (Hp_pos : 0 < INR p) by (apply lt_0_INR; lia).
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hr_pos : 0 < INR r) by (apply lt_0_INR; lia).
  assert (Hx_le : INR x <= Rpower (INR (z ^ r)) (/ INR p)).
  { rewrite <- (Rpower_1 (INR x) Hx_pos). replace 1 with (INR p * / INR p) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact Hx_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact Hx_pos | rewrite <- pow_INR; apply le_INR; lia | left; apply Rinv_0_lt_compat; lra]. }
  assert (Hy_le : INR y <= Rpower (INR (z ^ r)) (/ INR q)).
  { rewrite <- (Rpower_1 (INR y) Hy_pos). replace 1 with (INR q * / INR q) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact Hy_pos.
    apply Rpower_le_mono_base; [apply pow_lt; exact Hy_pos | rewrite <- pow_INR; apply le_INR; lia | left; apply Rinv_0_lt_compat; lra]. }
  assert (Hz_le : INR z <= Rpower (INR (z ^ r)) (/ INR r)).
  { rewrite <- (Rpower_1 (INR z) Hz_pos). replace 1 with (INR r * / INR r) by (field; lra).
    rewrite <- Rpower_mult, Rpower_pow_INR by exact Hz_pos.
    rewrite <- pow_INR. right; reflexivity. }
  assert (Hxyz_le : INR (x * y * z) <= Rpower (INR (z ^ r)) (1 - delta)).
  { rewrite !mult_INR.
    replace (1 - delta) with (/ INR p + / INR q + / INR r) by (unfold delta; ring).
    rewrite !Rpower_plus.
    apply Rmult_le_compat; [nra | lra | apply Rmult_le_compat; lra | exact Hz_le]. }
  assert (Hexp_le : (1 - delta) * (1 + delta / 2) <= 1 - delta / 2) by nra.
  assert (Hzr_ge1 : 1 <= INR (z ^ r)) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hrad_R : Rpower (INR (rad (x ^ p * y ^ q * z ^ r))) (1 + delta / 2) <=
                   Rpower (INR (z ^ r)) (1 - delta / 2)).
  { apply Rle_trans with (Rpower (Rpower (INR (z ^ r)) (1 - delta)) (1 + delta / 2)).
    - apply Rpower_le_mono_base;
        [apply lt_0_INR; pose proof (rad_pos (x ^ p * y ^ q * z ^ r)); lia
        | apply Rle_trans with (INR (x * y * z)); [apply le_INR; exact Hrad_le | exact Hxyz_le] | lra].
    - rewrite Rpower_mult. unfold Rpower.
      assert (Hln : 0 <= ln (INR (z ^ r)))
        by (rewrite <- ln_1; destruct (Req_dec (INR (z ^ r)) 1) as [-> | Hne]; [lra | left; apply ln_increasing; lra]).
      assert (Hm1 : (1 - delta) * (1 + delta / 2) * ln (INR (z ^ r)) <= (1 - delta / 2) * ln (INR (z ^ r))) by nra.
      destruct (Rle_lt_or_eq_dec _ _ Hm1) as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  assert (Hdiv : 0 < Rpower (INR (z ^ r)) (1 - delta / 2)) by (unfold Rpower; apply exp_pos).
  apply Rmult_le_reg_r with (Rpower (INR (z ^ r)) (1 - delta / 2)); [exact Hdiv |].
  rewrite <- Rpower_plus. replace (delta / 2 + (1 - delta / 2)) with 1 by ring.
  rewrite Rpower_1 by exact Hzr_pos.
  apply Rle_trans with (K * Rpower (INR (rad (x ^ p * y ^ q * z ^ r))) (1 + delta / 2));
    [exact Hbnd | apply Rmult_le_compat_l; [lra | exact Hrad_R]].
Qed.

(** ========================================================================= *)
(** 4. CONGRUENT-NUMBER CURVE POINT COUNT (UNCONDITIONAL, FROM P112)          *)
(** ========================================================================= *)

Open Scope Z_scope.

Definition ec_point_count (A B : Z) (p : nat) : Z :=
  Z.of_nat p + 1 - ec_ap A B p.

(** For every congruent-number elliptic curve [E_n : y^2 = x^3 - n^2 x] and
    every prime [p == 3 (mod 4)], [#E_n(F_p) = p + 1] exactly. *)
Corollary congruent_number_ec_point_count : forall (n : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (Z.of_nat p) mod 4 = 3 ->
  ec_point_count (- (n * n)) 0 p = Z.of_nat p + 1.
Proof.
  intros n p Hp Hmod4. unfold ec_point_count.
  rewrite ec_ap_supersingular_3mod4 by assumption. lia.
Qed.

(** ========================================================================= *)
(** 5. QUADRATIC TWIST SIGN LAW VIA *KUTTAKA* MODULAR INVERSION               *)
(** ========================================================================= *)

Lemma Zsum_l_perm : forall l1 l2,
  Permutation l1 l2 -> Zsum_l l1 = Zsum_l l2.
Proof.
  intros l1 l2 Hperm. induction Hperm; cbn [Zsum_l fold_right]; lia.
Qed.

Lemma Zsum_l_map_scale : forall (A : Type) (c : Z) (f : A -> Z) (l : list A),
  Zsum_l (map (fun x => c * f x) l) = c * Zsum_l (map f l).
Proof.
  intros A c f l. induction l as [| h t IH]; cbn [map Zsum_l fold_right]; [ring | lia].
Qed.

Definition mul_mod_nat (p : nat) (d : Z) (x : nat) : nat :=
  Z.to_nat ((d * Z.of_nat x) mod Z.of_nat p).

Lemma mul_mod_nat_kuttaka_inv : forall (p : nat) (d : Z) (x : nat),
  Z.prime (Z.of_nat p) ->
  d mod Z.of_nat p <> 0 ->
  (x < p)%nat ->
  mul_mod_nat p (kuttaka_inv (Z.of_nat p) d) (mul_mod_nat p d x) = x.
Proof.
  intros p d x Hp Hd Hx.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  pose proof (kuttaka_inv_spec (Z.of_nat p) d Hp Hd) as Hinv.
  unfold mul_mod_nat.
  rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia).
  rewrite Z.mul_mod_idemp_r by lia.
  replace (kuttaka_inv (Z.of_nat p) d * (d * Z.of_nat x))
    with ((d * kuttaka_inv (Z.of_nat p) d) * Z.of_nat x) by ring.
  rewrite Z.mul_mod, Hinv, Z.mul_1_l, Z.mod_mod, Z.mod_small by lia.
  apply Nat2Z.id.
Qed.

Lemma mul_mod_nat_perm : forall (p : nat) (d : Z),
  Z.prime (Z.of_nat p) ->
  d mod Z.of_nat p <> 0 ->
  Permutation (map (mul_mod_nat p d) (seq 0 p)) (seq 0 p).
Proof.
  intros p d Hp Hd.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  pose proof (kuttaka_inv_spec (Z.of_nat p) d Hp Hd) as Hinv.
  apply NoDup_Permutation; [| apply seq_NoDup |].
  - apply NoDup_map_on; [apply seq_NoDup |].
    intros x y Hx Hy Heq. apply in_seq in Hx. apply in_seq in Hy.
    rewrite <- (mul_mod_nat_kuttaka_inv p d x Hp Hd ltac:(lia)),
            <- (mul_mod_nat_kuttaka_inv p d y Hp Hd ltac:(lia)), Heq.
    reflexivity.
  - intros y. split; intros Hy.
    + apply in_map_iff in Hy as [x [<- _]].
      apply in_seq. unfold mul_mod_nat.
      pose proof (Z.mod_pos_bound (d * Z.of_nat x) (Z.of_nat p) ltac:(lia)). lia.
    + apply in_seq in Hy. apply in_map_iff.
      exists (mul_mod_nat p (kuttaka_inv (Z.of_nat p) d) y). split.
      * unfold mul_mod_nat.
        rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia).
        rewrite Z.mul_mod_idemp_r by lia.
        replace (d * (kuttaka_inv (Z.of_nat p) d * Z.of_nat y))
          with ((d * kuttaka_inv (Z.of_nat p) d) * Z.of_nat y) by ring.
        rewrite Z.mul_mod, Hinv, Z.mul_1_l, Z.mod_mod, Z.mod_small by lia.
        apply Nat2Z.id.
      * apply in_seq. unfold mul_mod_nat.
        pose proof (Z.mod_pos_bound (kuttaka_inv (Z.of_nat p) d * Z.of_nat y) (Z.of_nat p) ltac:(lia)). lia.
Qed.

(** Quadratic twist sign law (unconditional, powered by *kuttaka* inversion):
    for any odd prime [p], any curve [E : y^2 = x^3 + A x + B], and any [d]
    with [d mod p <> 0], twisting to [E^(d) : y^2 = x^3 + d^2 A x + d^3 B]
    scales the Frobenius trace by the Legendre symbol [(d / p)]. *)
Theorem ec_ap_quadratic_twist : forall (A B d : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (2 < Z.of_nat p) ->
  d mod Z.of_nat p <> 0 ->
  ec_ap (d * d * A) (d * d * d * B) p = qleg (Z.of_nat p) d * ec_ap A B p.
Proof.
  intros A B d p Hp Hp2 Hd.
  unfold ec_ap.
  set (P := Z.of_nat p).
  assert (Hq_d3 : qleg P (d * d * d) = qleg P d).
  { replace (d * d * d) with ((d * d) * d) by ring.
    rewrite qleg_mul, qleg_sq_pos by assumption. ring. }
  assert (Hsum_eq :
    Zsum_l (map (fun x => qleg P (ec_rhs (d * d * A) (d * d * d * B) (Z.of_nat x))) (seq 0 p)) =
    qleg P d * Zsum_l (map (fun x => qleg P (ec_rhs A B (Z.of_nat x))) (seq 0 p))).
  { rewrite <- (Zsum_l_perm _ _ (Permutation_map _ (mul_mod_nat_perm p d Hp Hd))).
    rewrite map_map, <- Zsum_l_map_scale.
    f_equal. apply map_ext_in. intros x _.
    rewrite <- (qleg_mod P (ec_rhs (d * d * A) (d * d * d * B) (Z.of_nat (mul_mod_nat p d x)))) by lia.
    assert (Hmod : ec_rhs (d * d * A) (d * d * d * B) (Z.of_nat (mul_mod_nat p d x)) mod P =
                   (d * d * d * ec_rhs A B (Z.of_nat x)) mod P).
    { unfold mul_mod_nat. fold P.
      rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia).
      set (u := (d * Z.of_nat x) mod P).
      pose proof (Z_div_mod_eq_full (d * Z.of_nat x) P) as Hdiv.
      fold u in Hdiv. set (q := (d * Z.of_nat x) / P) in Hdiv.
      assert (Hu : u = d * Z.of_nat x - P * q) by lia.
      unfold ec_rhs. rewrite Hu.
      set (X := d * Z.of_nat x).
      replace ((X - P * q) * (X - P * q) * (X - P * q) + d * d * A * (X - P * q) + d * d * d * B)
        with ((X * X * X + d * d * A * X + d * d * d * B) +
              (- 3 * X * X * q + 3 * X * P * q * q - P * P * q * q * q - d * d * A * q) * P) by ring.
      rewrite Z.mod_add by lia.
      unfold X. f_equal. ring. }
    rewrite Hmod, qleg_mod by lia.
    rewrite qleg_mul by assumption. rewrite Hq_d3. reflexivity. }
  rewrite Hsum_eq. ring.
Qed.

(** Non-residue twist cancellation: when [(d / p) = -1], the curve [E] and
    its quadratic twist [E^(d)] have complementary point counts summing to
    [2 * (p + 1)]. *)
Corollary ec_point_count_nonresidue_twist : forall (A B d : Z) (p : nat),
  Z.prime (Z.of_nat p) ->
  (2 < Z.of_nat p) ->
  qleg (Z.of_nat p) d = - 1 ->
  ec_point_count A B p + ec_point_count (d * d * A) (d * d * d * B) p =
  2 * (Z.of_nat p + 1).
Proof.
  intros A B d p Hp Hp2 Hnr.
  assert (Hd : d mod Z.of_nat p <> 0).
  { intros H0. rewrite <- qleg_mod, H0, qleg_0 in Hnr by lia. lia. }
  unfold ec_point_count.
  rewrite ec_ap_quadratic_twist by assumption. rewrite Hnr. ring.
Qed.

(** ========================================================================= *)
(** 6. FULL-EXPONENT FERMAT REDUCTION (UNCONDITIONAL, VIA KUTTAKA)            *)
(** ========================================================================= *)

Lemma fermat_solution_div_exp : forall x y z d k : nat,
  (1 <= k)%nat ->
  fermat_solution x y z (d * k) ->
  fermat_solution (x ^ k) (y ^ k) (z ^ k) d.
Proof.
  intros x y z d k Hk [Hx [Hy [Hz [Hcop Heq]]]].
  unfold fermat_solution. repeat split.
  - pose proof (Nat.pow_nonzero x k ltac:(lia)); lia.
  - pose proof (Nat.pow_nonzero y k ltac:(lia)); lia.
  - pose proof (Nat.pow_nonzero z k ltac:(lia)); lia.
  - apply kuttaka_gcd_pow_pq; exact Hcop.
  - rewrite <- !Nat.pow_mul_r. rewrite Nat.mul_comm. exact Heq.
Qed.

Lemma nat_ge_3_has_flt_factor : forall n : nat,
  (3 <= n)%nat ->
  Nat.divide 3 n \/ Nat.divide 4 n \/
  exists p : nat, Z.prime (Z.of_nat p) /\ (5 <= p)%nat /\ Nat.divide p n.
Proof.
  intros n Hn.
  destruct (exists_prime_factor n ltac:(lia)) as [p [Hp Hpn]].
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  destruct (Nat.eq_dec p 2%nat) as [-> | Hne2].
  - destruct Hpn as [m Hm].
    assert (Hm2 : (2 <= m)%nat) by lia.
    destruct (exists_prime_factor m Hm2) as [q [Hq Hqm]].
    pose proof (Z.prime_ge_2 _ Hq) as Hq2.
    destruct (Nat.eq_dec q 2%nat) as [-> | Hqne2].
    + right; left. destruct Hqm as [r Hr]. exists r. lia.
    + destruct (Nat.eq_dec q 3%nat) as [-> | Hqne3].
      * left. destruct Hqm as [r Hr]. exists (2 * r)%nat. lia.
      * destruct (Nat.eq_dec q 4%nat) as [-> | Hqne4].
        -- exfalso. destruct Hq as [_ Hrel].
           exact (Hrel 2 ltac:(lia) ltac:(exists 2; lia)).
        -- right; right. exists q. split; [exact Hq | split; [lia |]].
           destruct Hqm as [r Hr]. exists (2 * r)%nat. lia.
  - destruct (Nat.eq_dec p 3%nat) as [-> | Hne3].
    + left; exact Hpn.
    + destruct (Nat.eq_dec p 4%nat) as [-> | Hne4].
      * exfalso. destruct Hp as [_ Hrel].
        exact (Hrel 2 ltac:(lia) ltac:(exists 2; lia)).
      * right; right. exists p. split; [exact Hp | split; [lia | exact Hpn]].
Qed.

(** Full-exponent Fermat reduction: if there are no Fermat solutions for
    [n = 3], [n = 4], and all primes [p >= 5] (e.g. from
    [P112_ShimuraModularity.modularity_and_ribet_implies_flt]), then there
    are NO nontrivial Fermat solutions for ANY [n >= 3]. *)
Theorem flt_3_4_and_primes_ge_5_implies_all_ge_3 :
  (forall x y z, ~ fermat_solution x y z 3) ->
  (forall x y z, ~ fermat_solution x y z 4) ->
  (forall x y z p, Z.prime (Z.of_nat p) -> (5 <= p)%nat -> ~ fermat_solution x y z p) ->
  forall x y z n, (3 <= n)%nat -> ~ fermat_solution x y z n.
Proof.
  intros H3 H4 Hp5 x y z n Hn Hsol.
  destruct (nat_ge_3_has_flt_factor n Hn) as [[k Hk] | [[k Hk] | [p [Hp [Hp_ge5 [k Hk]]]]]];
    assert (Hk1 : (1 <= k)%nat) by lia;
    rewrite Hk, Nat.mul_comm in Hsol.
  - exact (H3 _ _ _ (fermat_solution_div_exp x y z 3 k Hk1 Hsol)).
  - exact (H4 _ _ _ (fermat_solution_div_exp x y z 4 k Hk1 Hsol)).
  - exact (Hp5 _ _ _ p Hp Hp_ge5 (fermat_solution_div_exp x y z p k Hk1 Hsol)).
Qed.

