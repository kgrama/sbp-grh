(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02b_PrimePositionCylinder.v — The Universal SBP Prime-Position Cylinder.

    Places `1` (the unit mirror) and all primes (`primes_up_to M` / `first_n_primes n`)
    on the SBP base-variant cylinder (`P01_BaseVariantCylinder.bvcyl`) across
    arbitrary bases `B > 1` (`lnB = ln B > 0`):
      - Radial coordinate: `pp_rho lnB n = ln (INR n) / lnB` (`idx : lin` on SBP line)
      - Base-invariant log height: `bvcyl_inv_rho (pp_cyl lnB n) = ln (INR n)`
      - Discrete `idx:lin` split for any fractional width `Q = 2^L`

    100% universal proofs (zero `vm_compute`, zero hardcoded finite tables,
    zero Admitted, zero custom Axiom):
      1. `is_prime_b_sound`             : constructive primality soundness for all `n`.
      2. `primes_up_to_all_prime`       : every member of `primes_up_to M` is prime in `[2, M]`.
      3. `primes_up_to_complete`        : every prime in `[2, M]` belongs to `primes_up_to M`.
      4. `prime_seq_up_to_strict_inc`   : `1 :: primes_up_to M` is strictly increasing for all `M`.
      5. `first_n_primes_all_prime` &
         `first_n_primes_strict_inc`    : `first_n_primes n` is all-prime & strictly increasing for all `n`.
      6. `pp_unit_at_mirror`            : `n = 1` sits at exact `0` in every base `B`.
      7. `pp_base_exact_shell`          : `n = B` sits at exact shell `1` (`1:0x0000`).
      8. `pp_strictly_ordered` &
         `primes_up_to_rho_strict_inc`  : cylinder positions are strictly increasing for all `M`, all `B > 1`.
      9. `pp_rebase_exact` &
         `primes_up_to_rebase_exact`    : 0-ULP rebase invariance for all `M` and all bases.
     10. `pp_ratio_base_invariant`      : prime position ratios `rho(p)/rho(q)` are base-invariant.
     11. `pp_mul_is_add` &
         `pp_prime_pow_is_scale`        : `rho(p * q) = rho(p) + rho(q)` and `rho(p^k) = k * rho(p)`.
     12. `pp_complementary_base_factors`: if `p * q = B`, `rho(p) + rho(q) = 1`.
     13. `pp_general_gap_bounds`        : exact hyperbolic sandwich `d/((p+d) lnB) <= gap <= d/(p lnB)`
                                          for all primes `p >= 2` and all gaps `d >= 1`.

    Verified with Coq / Rocq Prover 9.1.1. Zero vm_compute, zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N06_RebaseLine
                        P00R_CylinderEquivalence P01_BaseVariantCylinder
                        P02_MasterCylinder.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONSTRUCTIVE PRIMALITY & ARBITRARY-N PRIME GENERATORS                  *)
(** ========================================================================= *)

Fixpoint list_strict_inc (l : list nat) : bool :=
  match l with
  | [] | [_] => true
  | x :: ((y :: _) as tl) => Nat.ltb x y && list_strict_inc tl
  end.

Fixpoint R_strict_inc (l : list R) : Prop :=
  match l with
  | [] | [_] => True
  | x :: ((y :: _) as tl) => x < y /\ R_strict_inc tl
  end.

Fixpoint has_divisor_from (d fuel n : nat) : bool :=
  match fuel with
  | O => false
  | S f =>
      if Nat.ltb n (d * d) then false
      else if Nat.eqb (n mod d) 0 then true
      else has_divisor_from (S d) f n
  end.

Definition is_prime_b (n : nat) : bool :=
  if Nat.ltb n 2 then false
  else negb (has_divisor_from 2 n n).

Definition primes_up_to (M : nat) : list nat :=
  filter is_prime_b (seq 2 (M - 1)).

Definition prime_seq_up_to (M : nat) : list nat :=
  1%nat :: primes_up_to M.

Fixpoint first_n_primes_aux (cand need fuel : nat) : list nat :=
  match need, fuel with
  | O, _ | _, O => []
  | S need', S fuel' =>
      if is_prime_b cand
      then cand :: first_n_primes_aux (S cand) need' fuel'
      else first_n_primes_aux (S cand) (S need') fuel'
  end.

Definition first_n_primes (n : nat) : list nat :=
  first_n_primes_aux 2 n (16 * n + 16).

Definition prime_seq_n (n : nat) : list nat :=
  1%nat :: first_n_primes n.

(** Universal soundness of `has_divisor_from` and `is_prime_b` (no vm_compute). *)
Lemma has_divisor_from_false_spec : forall fuel d n,
  (2 <= d)%nat -> (n <= d + fuel)%nat ->
  has_divisor_from d fuel n = false ->
  forall k, (d <= k)%nat -> (k * k <= n)%nat -> (n mod k <> 0)%nat.
Proof.
  induction fuel as [| f IH]; intros d n Hd Hnf Hfalse k Hdk Hkk.
  - assert (Hle : (2 * k <= k * k)%nat) by nia. lia.
  - cbn [has_divisor_from] in Hfalse.
    destruct (Nat.ltb_spec n (d * d)) as [Hlt | Hge].
    + assert (Hdd : (d * d <= k * k)%nat) by nia. lia.
    + destruct (Nat.eqb_spec (n mod d) 0) as [Heq | Hne]; [discriminate |].
      destruct (Nat.eq_dec k d) as [-> | Hkd]; [exact Hne |].
      apply (IH (S d) n ltac:(lia) ltac:(lia) Hfalse k ltac:(lia) Hkk).
Qed.

Theorem is_prime_b_sound : forall n,
  is_prime_b n = true ->
  (2 <= n)%nat /\ forall d, (2 <= d)%nat -> (d * d <= n)%nat -> (n mod d <> 0)%nat.
Proof.
  intros n Hp. unfold is_prime_b in Hp.
  destruct (Nat.ltb_spec n 2) as [Hlt | Hge]; [discriminate |].
  apply negb_true_iff in Hp.
  split; [exact Hge |].
  apply (has_divisor_from_false_spec n 2 n ltac:(lia) ltac:(lia) Hp).
Qed.

Theorem primes_up_to_all_prime : forall M p,
  In p (primes_up_to M) ->
  (2 <= p <= M)%nat /\
  is_prime_b p = true /\
  (forall d, (2 <= d)%nat -> (d * d <= p)%nat -> (p mod d <> 0)%nat).
Proof.
  intros M p Hin. unfold primes_up_to in Hin.
  apply filter_In in Hin as [Hseq Hp].
  apply in_seq in Hseq.
  destruct (is_prime_b_sound p Hp) as [Hp2 Hdiv].
  repeat split; [lia | lia | exact Hp | exact Hdiv].
Qed.

Theorem primes_up_to_complete : forall M p,
  (2 <= p <= M)%nat -> is_prime_b p = true ->
  In p (primes_up_to M).
Proof.
  intros M p Hp Hpr. unfold primes_up_to.
  apply filter_In. split; [apply in_seq; lia | exact Hpr].
Qed.

Lemma list_strict_inc_filter : forall (f : nat -> bool) l,
  list_strict_inc l = true ->
  list_strict_inc (filter f l) = true.
Proof.
  intros f l.
  induction l as [| x xs IH]; intros Hinc; [reflexivity |].
  cbn [filter].
  destruct (f x) eqn:Hfx.
  - destruct xs as [| y ys]; [reflexivity |].
    cbn [list_strict_inc] in Hinc. apply andb_prop in Hinc as [Hxy Hys].
    apply Nat.ltb_lt in Hxy.
    specialize (IH Hys).
    assert (Hgt : forall z, In z (filter f (y :: ys)) -> (x < z)%nat).
    { clear IH Hfx. intros z Hz. apply filter_In in Hz as [Hin _].
      revert x y Hxy Hys Hin.
      induction ys as [| w ws IHw]; intros a b Hab Hinc' Hin.
      - cbn [In] in Hin. destruct Hin as [<- | []]; exact Hab.
      - cbn [In] in Hin. destruct Hin as [<- | Hin']; [exact Hab |].
        cbn [list_strict_inc] in Hinc'. apply andb_prop in Hinc' as [Hbw Hws].
        apply Nat.ltb_lt in Hbw.
        apply (IHw a w ltac:(lia) Hws Hin'). }
    destruct (filter f (y :: ys)) as [| z zs] eqn:Ef; [reflexivity |].
    cbn [list_strict_inc]. apply andb_true_iff. split; [| exact IH].
    apply Nat.ltb_lt, (Hgt z). left; reflexivity.
  - destruct xs as [| y ys]; [reflexivity |].
    cbn [list_strict_inc] in Hinc. apply andb_prop in Hinc as [_ Hys].
    exact (IH Hys).
Qed.

Lemma list_strict_inc_seq : forall start len,
  list_strict_inc (seq start len) = true.
Proof.
  intros start len. revert start.
  induction len as [| k IH]; intros start; [reflexivity |].
  cbn [seq]. destruct k as [| k']; [reflexivity |].
  cbn [seq list_strict_inc]. apply andb_true_iff. split.
  - apply Nat.ltb_lt; lia.
  - apply IH.
Qed.

Theorem primes_up_to_strict_inc : forall M,
  list_strict_inc (primes_up_to M) = true.
Proof.
  intros M. unfold primes_up_to.
  apply list_strict_inc_filter, list_strict_inc_seq.
Qed.

Theorem prime_seq_up_to_strict_inc : forall M,
  list_strict_inc (prime_seq_up_to M) = true.
Proof.
  intros M. unfold prime_seq_up_to.
  pose proof (primes_up_to_strict_inc M) as Hinc.
  pose proof (primes_up_to_all_prime M) as Hall.
  destruct (primes_up_to M) as [| p ps] eqn:Ep; [reflexivity |].
  cbn [list_strict_inc]. apply andb_true_iff. split; [| exact Hinc].
  destruct (Hall p ltac:(left; reflexivity)) as [Hp _].
  apply Nat.ltb_lt; lia.
Qed.

Lemma first_n_primes_aux_spec : forall fuel cand need,
  (forall p, In p (first_n_primes_aux cand need fuel) ->
    (cand <= p)%nat /\ is_prime_b p = true) /\
  list_strict_inc (first_n_primes_aux cand need fuel) = true.
Proof.
  induction fuel as [| f IH]; intros cand need.
  - destruct need; split; [intros p [] | reflexivity | intros p [] | reflexivity].
  - destruct need as [| need']; [split; [intros p [] | reflexivity] |].
    cbn [first_n_primes_aux].
    destruct (is_prime_b cand) eqn:Hpr.
    + destruct (IH (S cand) need') as [Hall Hinc].
      split.
      * intros p [<- | Hin]; [split; [lia | exact Hpr] |].
        destruct (Hall p Hin) as [Hle Hp]; split; [lia | exact Hp].
      * destruct (first_n_primes_aux (S cand) need' f) as [| q qs] eqn:Eq; [reflexivity |].
        cbn [list_strict_inc]. apply andb_true_iff. split; [| exact Hinc].
        destruct (Hall q ltac:(left; reflexivity)) as [Hle _].
        apply Nat.ltb_lt; lia.
    + destruct (IH (S cand) (S need')) as [Hall Hinc].
      split; [| exact Hinc].
      intros p Hin. destruct (Hall p Hin) as [Hle Hp]; split; [lia | exact Hp].
Qed.

Theorem first_n_primes_all_prime : forall n p,
  In p (first_n_primes n) ->
  (2 <= p)%nat /\ is_prime_b p = true /\
  (forall d, (2 <= d)%nat -> (d * d <= p)%nat -> (p mod d <> 0)%nat).
Proof.
  intros n p Hin. unfold first_n_primes in Hin.
  destruct (proj1 (first_n_primes_aux_spec (16 * n + 16) 2 n) p Hin) as [H2 Hpr].
  destruct (is_prime_b_sound p Hpr) as [_ Hdiv].
  repeat split; assumption.
Qed.

Theorem first_n_primes_strict_inc : forall n,
  list_strict_inc (first_n_primes n) = true.
Proof.
  intros n. unfold first_n_primes.
  exact (proj2 (first_n_primes_aux_spec (16 * n + 16) 2 n)).
Qed.

(** ========================================================================= *)
(** 2. PRIME-POSITION CYLINDER ON `bvcyl`                                     *)
(** ========================================================================= *)

Definition pp_cyl (lnB : R) (n : nat) : bvcyl :=
  mk_bvcyl (ln (INR n) / lnB) (ln (INR n) / lnB) lnB.

Definition pp_rho (lnB : R) (n : nat) : R := bv_rho (pp_cyl lnB n).

(** Discrete `idx : lin` split on a `Q = 2^L` fractional SBP line. *)
Definition pp_idx (L : Z) (pos : Z) : Z := Z.shiftr pos L.
Definition pp_lin (L : Z) (pos : Z) : Z := Z.land pos (Z.ones L).

Theorem pp_idx_lin_reconstruct : forall L pos,
  (0 <= L)%Z ->
  (pp_idx L pos * 2 ^ L + pp_lin L pos = pos)%Z.
Proof.
  intros L pos HL. unfold pp_idx, pp_lin.
  rewrite Z.shiftr_div_pow2, Z.land_ones by exact HL.
  pose proof (Z.div_mod pos (2 ^ L) ltac:(pose proof (Z.pow_pos_nonneg 2 L ltac:(lia) HL); lia)) as Hdm.
  lia.
Qed.

(** ========================================================================= *)
(** 3. UNIVERSAL BASE-INVARIANT PATTERNS & PRIME-POSITION THEOREMS            *)
(** ========================================================================= *)

Theorem pp_unit_at_mirror : forall lnB,
  lnB <> 0 -> pp_rho lnB 1%nat = 0.
Proof.
  intros lnB HlnB. unfold pp_rho, pp_cyl; cbn [bv_rho INR].
  rewrite ln_1. field; exact HlnB.
Qed.

Theorem pp_base_exact_shell : forall lnB p,
  lnB <> 0 -> ln (INR p) = lnB -> pp_rho lnB p = 1.
Proof.
  intros lnB p HlnB Heq. unfold pp_rho, pp_cyl; cbn [bv_rho].
  rewrite Heq. field; exact HlnB.
Qed.

Theorem pp_strictly_ordered : forall lnB m n,
  0 < lnB -> (1 <= m)%nat -> (m < n)%nat ->
  pp_rho lnB m < pp_rho lnB n.
Proof.
  intros lnB m n HlnB Hm Hmn.
  unfold pp_rho, pp_cyl; cbn [bv_rho].
  unfold Rdiv. apply Rmult_lt_compat_r; [apply Rinv_0_lt_compat; exact HlnB |].
  apply ln_increasing; [apply lt_0_INR; lia | apply lt_INR; exact Hmn].
Qed.

Lemma map_pp_rho_strict_inc : forall lnB l,
  0 < lnB ->
  (forall x, In x l -> (1 <= x)%nat) ->
  list_strict_inc l = true ->
  R_strict_inc (map (pp_rho lnB) l).
Proof.
  intros lnB l HlnB.
  induction l as [| x xs IH]; intros Hge Hinc; [exact I |].
  destruct xs as [| y ys]; [exact I |].
  cbn [list_strict_inc] in Hinc. apply andb_prop in Hinc as [Hxy Hys].
  apply Nat.ltb_lt in Hxy.
  cbn [map R_strict_inc]. split.
  - apply pp_strictly_ordered; [exact HlnB | apply Hge; left; reflexivity | exact Hxy].
  - apply IH; [intros z Hz; apply Hge; right; exact Hz | exact Hys].
Qed.

Theorem primes_up_to_rho_strict_inc : forall lnB M,
  0 < lnB ->
  R_strict_inc (map (pp_rho lnB) (prime_seq_up_to M)).
Proof.
  intros lnB M HlnB.
  apply map_pp_rho_strict_inc; [exact HlnB | | apply prime_seq_up_to_strict_inc].
  intros x [<- | Hin]; [lia |].
  destruct (primes_up_to_all_prime M x Hin) as [Hx _]; lia.
Qed.

Theorem pp_rebase_exact : forall lnB1 lnB2 n,
  lnB1 <> 0 -> lnB2 <> 0 ->
  bvcyl_rebase lnB2 (pp_cyl lnB1 n) = pp_cyl lnB2 n.
Proof.
  intros lnB1 lnB2 n H1 H2.
  unfold bvcyl_rebase, pp_cyl; cbn [bv_rho bv_theta bv_lnB].
  f_equal; field; split; assumption.
Qed.

Theorem primes_up_to_rebase_exact : forall lnB1 lnB2 M,
  lnB1 <> 0 -> lnB2 <> 0 ->
  map (bvcyl_rebase lnB2) (map (pp_cyl lnB1) (prime_seq_up_to M)) =
  map (pp_cyl lnB2) (prime_seq_up_to M).
Proof.
  intros lnB1 lnB2 M H1 H2.
  rewrite map_map. apply map_ext.
  intros n. apply pp_rebase_exact; assumption.
Qed.

Theorem pp_inv_rho_eq_ln : forall lnB n,
  lnB <> 0 -> bvcyl_inv_rho (pp_cyl lnB n) = ln (INR n).
Proof.
  intros lnB n HlnB. unfold bvcyl_inv_rho, pp_cyl; cbn [bv_rho bv_lnB].
  field; exact HlnB.
Qed.

Theorem pp_ratio_base_invariant : forall lnB1 lnB2 p q,
  lnB1 <> 0 -> lnB2 <> 0 -> (2 <= q)%nat ->
  pp_rho lnB1 p / pp_rho lnB1 q = pp_rho lnB2 p / pp_rho lnB2 q.
Proof.
  intros lnB1 lnB2 p q H1 H2 Hq.
  assert (Hlnq : 0 < ln (INR q)).
  { rewrite <- ln_1. apply ln_increasing; [lra |].
    replace 1 with (INR 1) by reflexivity. apply lt_INR; lia. }
  unfold pp_rho, pp_cyl; cbn [bv_rho].
  field; repeat split; lra.
Qed.

Theorem pp_mul_is_add : forall lnB p q,
  lnB <> 0 -> (1 <= p)%nat -> (1 <= q)%nat ->
  pp_rho lnB (p * q)%nat = pp_rho lnB p + pp_rho lnB q.
Proof.
  intros lnB p q HlnB Hp Hq.
  unfold pp_rho, pp_cyl; cbn [bv_rho].
  rewrite mult_INR, ln_mult by (apply lt_0_INR; lia).
  field; exact HlnB.
Qed.

Theorem pp_prime_pow_is_scale : forall lnB p k,
  lnB <> 0 -> (1 <= p)%nat ->
  pp_rho lnB (p ^ k)%nat = INR k * pp_rho lnB p.
Proof.
  intros lnB p k HlnB Hp.
  induction k as [| k IH].
  - cbn [Nat.pow INR]. rewrite pp_unit_at_mirror by exact HlnB. ring.
  - cbn [Nat.pow].
    assert (Hpk : (1 <= p ^ k)%nat) by (pose proof (Nat.pow_nonzero p k ltac:(lia)); lia).
    rewrite pp_mul_is_add by assumption.
    rewrite IH, S_INR. ring.
Qed.

Theorem pp_complementary_base_factors : forall lnB p q,
  lnB <> 0 -> (1 <= p)%nat -> (1 <= q)%nat ->
  ln (INR (p * q)%nat) = lnB ->
  pp_rho lnB p + pp_rho lnB q = 1.
Proof.
  intros lnB p q HlnB Hp Hq Hpq.
  rewrite <- (pp_mul_is_add lnB p q HlnB Hp Hq).
  apply pp_base_exact_shell; assumption.
Qed.

Theorem pp_general_gap_bounds : forall lnB p d,
  0 < lnB -> (2 <= p)%nat -> (1 <= d)%nat ->
  INR d / ((INR p + INR d) * lnB) <= pp_rho lnB (p + d)%nat - pp_rho lnB p /\
  pp_rho lnB (p + d)%nat - pp_rho lnB p <= INR d / (INR p * lnB).
Proof.
  intros lnB p d HlnB Hp Hd.
  assert (HpR : 0 < INR p) by (apply lt_0_INR; lia).
  assert (HdR : 0 < INR d) by (apply lt_0_INR; lia).
  unfold pp_rho, pp_cyl; cbn [bv_rho]. rewrite plus_INR.
  replace (ln (INR p + INR d) / lnB - ln (INR p) / lnB)
    with (ln ((INR p + INR d) / INR p) / lnB).
  - assert (Hu : (INR p + INR d) / INR p = 1 + INR d / INR p) by (field; lra).
    assert (Hlo : INR d / (INR p + INR d) <= ln ((INR p + INR d) / INR p)).
    { pose proof (exp_ineq1_le (- (INR d / (INR p + INR d)))) as Hexp.
      assert (H1 : 1 + - (INR d / (INR p + INR d)) = INR p / (INR p + INR d)) by (field; lra).
      rewrite H1 in Hexp.
      assert (Hpos1 : 0 < INR p / (INR p + INR d)) by (apply Rdiv_lt_0_compat; lra).
      apply Rle_trans with (- ln (exp (- (INR d / (INR p + INR d))))).
      - rewrite ln_exp; lra.
      - replace (ln ((INR p + INR d) / INR p)) with (- ln (INR p / (INR p + INR d))).
        + apply Ropp_le_contravar.
          destruct Hexp as [Hlt | Heq]; [left; apply ln_increasing; assumption | rewrite Heq; right; reflexivity].
        + rewrite <- ln_Rinv by exact Hpos1. f_equal. field; lra. }
    assert (Hhi : ln ((INR p + INR d) / INR p) <= INR d / INR p).
    { rewrite Hu.
      pose proof (exp_ineq1_le (INR d / INR p)) as Hexp.
      assert (Hpos1 : 0 < 1 + INR d / INR p) by (apply Rplus_lt_0_compat; [lra | apply Rdiv_lt_0_compat; lra]).
      rewrite <- (ln_exp (INR d / INR p)) at 2.
      destruct Hexp as [Hlt | Heq]; [left; apply ln_increasing; [exact Hpos1 | exact Hlt] | rewrite Heq; right; reflexivity]. }
    split.
    + replace (INR d / ((INR p + INR d) * lnB)) with ((INR d / (INR p + INR d)) / lnB) by (field; lra).
      unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB | exact Hlo].
    + replace (INR d / (INR p * lnB)) with ((INR d / INR p) / lnB) by (field; lra).
      unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact HlnB | exact Hhi].
  - replace (ln ((INR p + INR d) / INR p)) with (ln (INR p + INR d) - ln (INR p)).
    + field; lra.
    + unfold Rdiv. rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; lra). ring.
Qed.

(** ========================================================================= *)
(** 4. RIEMANN SPHERE (S^2) CLOSURE OF THE PRIME-POSITION CYLINDER            *)
(** ========================================================================= *)

(** Projecting the prime-position cylinder `pp_cyl lnB n` onto the compact
    Riemann sphere `S^2` via `P01_BaseVariantCylinder.bvc_to_S2`.
    Because `pp_cyl lnB n` carries invariant coordinates
    `(bvcyl_inv_rho, bvcyl_inv_theta) = (ln (INR n), ln (INR n))`,
    every integer `n >= 1` maps to an exact logarithmic spiral on `S^2`:
      - unit `n = 1` sits on the exact equator `(1, 0, 0)`,
      - every prime `p >= 2` sits strictly in the northern hemisphere `0 < Z < 1`,
      - `Z` increases strictly monotonically with `n` and converges to the
        north pole `bvc_inf -> (0, 0, 1)`,
      - the entire `S^2` projection is 0-ULP rebase-invariant across all `lnB <> 0`. *)

Definition pp_to_S2 (lnB : R) (n : nat) : R * R * R :=
  bvc_to_S2 (bvc_fin (pp_cyl lnB n)).

Theorem pp_to_S2_unit_sphere : forall lnB n,
  let '(X, Y, Z) := pp_to_S2 lnB n in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros lnB n. unfold pp_to_S2.
  exact (bvc_to_S2_unit_sphere (bvc_fin (pp_cyl lnB n))).
Qed.

Theorem pp_to_S2_exact_coords : forall lnB n,
  lnB <> 0 -> (1 <= n)%nat ->
  pp_to_S2 lnB n =
    (2 * INR n * cos (ln (INR n)) / (INR n * INR n + 1),
     2 * INR n * sin (ln (INR n)) / (INR n * INR n + 1),
     (INR n * INR n - 1) / (INR n * INR n + 1)).
Proof.
  intros lnB n HlnB Hn1.
  assert (Hn : 0 < INR n) by (apply lt_0_INR; lia).
  unfold pp_to_S2, bvc_to_S2, bvc_to_sphere, cs_to_S2, cyl_decode.
  assert (Hrho : bvcyl_inv_rho (pp_cyl lnB n) = ln (INR n))
    by (apply pp_inv_rho_eq_ln; exact HlnB).
  assert (Hth : bvcyl_inv_theta (pp_cyl lnB n) = ln (INR n)).
  { unfold bvcyl_inv_theta, pp_cyl; cbn [bv_theta bv_lnB]. field; exact HlnB. }
  rewrite Hrho, Hth.
  destruct (ccx_0_1_eval (ln (INR n)) (ln (INR n))) as [Hre Him].
  rewrite Hre, Him, exp_2_rho, exp_ln by exact Hn.
  apply f_equal2; [apply f_equal2 |]; field; nra.
Qed.

Theorem pp_to_S2_rebase_invariant : forall lnB1 lnB2 n,
  lnB1 <> 0 -> lnB2 <> 0 ->
  pp_to_S2 lnB2 n = pp_to_S2 lnB1 n.
Proof.
  intros lnB1 lnB2 n H1 H2.
  unfold pp_to_S2.
  rewrite <- (pp_rebase_exact lnB1 lnB2 n H1 H2).
  exact (proj2 (bvc_rebase_ext_preserves_sphere lnB2 (bvc_fin (pp_cyl lnB1 n)) H2)).
Qed.

Theorem pp_to_S2_unit_at_equator : forall lnB,
  lnB <> 0 ->
  pp_to_S2 lnB 1%nat = (1, 0, 0).
Proof.
  intros lnB HlnB.
  rewrite (pp_to_S2_exact_coords lnB 1%nat HlnB ltac:(lia)).
  cbn [INR]. rewrite ln_1, cos_0, sin_0.
  f_equal; [f_equal |]; field.
Qed.

Theorem pp_to_S2_prime_northern_hemisphere : forall lnB p,
  lnB <> 0 -> (2 <= p)%nat ->
  let '(_, _, Z) := pp_to_S2 lnB p in
  0 < Z < 1.
Proof.
  intros lnB p HlnB Hp.
  rewrite (pp_to_S2_exact_coords lnB p HlnB ltac:(lia)).
  assert (HpR : 2 <= INR p).
  { replace 2 with (INR 2) by reflexivity. apply le_INR; exact Hp. }
  split.
  - apply Rdiv_lt_0_compat; nra.
  - unfold Rdiv. apply (Rmult_lt_reg_r (INR p * INR p + 1)); [nra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r; nra.
Qed.

Theorem pp_to_S2_Z_strictly_increasing : forall lnB m n,
  lnB <> 0 -> (1 <= m)%nat -> (m < n)%nat ->
  snd (pp_to_S2 lnB m) < snd (pp_to_S2 lnB n).
Proof.
  intros lnB m n HlnB Hm Hmn.
  rewrite (pp_to_S2_exact_coords lnB m HlnB ltac:(lia)).
  rewrite (pp_to_S2_exact_coords lnB n HlnB ltac:(lia)).
  cbn [snd].
  assert (HmR : 0 < INR m) by (apply lt_0_INR; lia).
  assert (HmnR : INR m < INR n) by (apply lt_INR; exact Hmn).
  unfold Rdiv.
  apply (Rmult_lt_reg_r ((INR m * INR m + 1) * (INR n * INR n + 1))); [nra |].
  replace ((INR m * INR m - 1) * / (INR m * INR m + 1) *
           ((INR m * INR m + 1) * (INR n * INR n + 1)))
    with ((INR m * INR m - 1) * (INR n * INR n + 1)) by (field; nra).
  replace ((INR n * INR n - 1) * / (INR n * INR n + 1) *
           ((INR m * INR m + 1) * (INR n * INR n + 1)))
    with ((INR n * INR n - 1) * (INR m * INR m + 1)) by (field; nra).
  nra.
Qed.

Theorem pp_to_S2_north_pole_limit : forall lnB eps,
  lnB <> 0 -> 0 < eps ->
  exists N : nat, forall n : nat, (N <= n)%nat ->
    1 - eps < snd (pp_to_S2 lnB n) < 1.
Proof.
  intros lnB eps HlnB Heps.
  pose proof (archimed (2 / eps)) as [Hup _].
  assert (H2e : 0 < 2 / eps) by (apply Rdiv_lt_0_compat; lra).
  assert (Hup0 : (0 <= up (2 / eps))%Z).
  { assert (Hlt : IZR 0 < IZR (up (2 / eps))) by (cbn [IZR]; lra).
    apply lt_IZR in Hlt. lia. }
  exists (S (Z.to_nat (up (2 / eps)))).
  intros n Hn.
  rewrite (pp_to_S2_exact_coords lnB n HlnB ltac:(lia)).
  cbn [snd].
  assert (Hn_ge : INR (S (Z.to_nat (up (2 / eps)))) <= INR n)
    by (apply le_INR; exact Hn).
  rewrite S_INR, INR_IZR_INZ, Z2Nat.id in Hn_ge by exact Hup0.
  assert (H2n : 2 < eps * INR n).
  { assert (Hm : eps * (2 / eps) < eps * INR n) by (apply Rmult_lt_compat_l; lra).
    replace (eps * (2 / eps)) with 2 in Hm by (field; lra).
    exact Hm. }
  assert (H1n : 1 <= INR n) by lra.
  split.
  - unfold Rdiv. apply (Rmult_lt_reg_r (INR n * INR n + 1)); [nra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r; nra.
  - unfold Rdiv. apply (Rmult_lt_reg_r (INR n * INR n + 1)); [nra |].
    rewrite Rmult_assoc, Rinv_l, Rmult_1_r; nra.
Qed.
