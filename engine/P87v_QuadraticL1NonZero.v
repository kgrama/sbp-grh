(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87v_QuadraticL1NonZero.v — Non-Vanishing & Positivity of Quadratic Dirichlet
    L-Functions at s = 1 for Every Odd Prime p (L(1, qleg_cyl p) > 0).

    Elementary Mertens hyperbola proof on the SBP cylinder stack (zero contour
    integrals, zero complex analysis, zero Admitted, zero custom Axiom):
      1. Real finite sum `Rsum1` and Abel summation with `|sum_{n<=N} qleg p n| <= p`
         (from `P87n.char_sum_bounded` + `P87u.qleg_all_odd_prime_char_sum_zero`).
      2. Elementary `sqrt` bounds: `h_sqrt K := sum_{k=1}^K 1/sqrt(k) - 2*sqrt(K)`
         is decreasing with `-2 <= h_sqrt K <= 0`, and harmonic dyadic growth
         `sum_{m=1}^{2^r} 1/m >= 1 + r/2`.
      3. Mertens hyperbola identity for `S(M^2) := sum_{n=1}^{M^2} a(n)/sqrt(n)`,
         where `a(n) = div_conv_qleg p n` (`N14_DivisorConvLine`).
      4. Lower bound `sum_{m=1}^M 1/m <= S(M^2)` (from `a(n) >= 0` and `a(m^2) >= 1`)
         vs upper bound `S(M^2) <= 2*M * Re(L(1, chi_p)) + 14*p + 2`.
      5. Contradiction if `Re(L(1, chi_p)) <= 0`, yielding:
         - `qleg_L1_pos`     : `0 < fst L /\ snd L = 0`
         - `qleg_L1_nonzero` : `L <> c_zero`
         - `qleg_L1_exists_pos` : combines with `P87u.qleg_all_odd_prime_L_converges_re_pos`.

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra List.
Import ListNotations.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        N12_QuadraticLine N14_DivisorConvLine
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet P87k_DirichletCylinderL
                        P87n_DirichletStripCylinder
                        P87o_QuadraticDirichletCylinder
                        P87u_AllOddPrimePeriodZero.

Open Scope R_scope.

Lemma Rdiv_le_0_compat : forall a b, 0 <= a -> 0 < b -> 0 <= a / b.
Proof. intros a b Ha Hb; unfold Rdiv; apply Rmult_le_pos; [exact Ha | left; apply Rinv_0_lt_compat; exact Hb]. Qed.

(** ========================================================================= *)
(** 1. REAL FINITE SUMS & ABEL SUMMATION                                      *)
(** ========================================================================= *)

Fixpoint Rsum1 (f : nat -> R) (N : nat) : R :=
  match N with
  | 0%nat => 0
  | S k => Rsum1 f k + f (S k)
  end.

Lemma Rsum1_ext : forall f g N,
  (forall k, (1 <= k <= N)%nat -> f k = g k) ->
  Rsum1 f N = Rsum1 g N.
Proof.
  intros f g N H; induction N as [| k IH]; [reflexivity |].
  cbn [Rsum1]; rewrite IH by (intros j Hj; apply H; lia); rewrite H by lia; reflexivity.
Qed.

Lemma Rsum1_add : forall f g N,
  Rsum1 (fun k => f k + g k) N = Rsum1 f N + Rsum1 g N.
Proof.
  intros f g N; induction N as [| k IH]; cbn [Rsum1]; [ring | rewrite IH; ring].
Qed.

Lemma Rsum1_scale : forall c f N,
  Rsum1 (fun k => c * f k) N = c * Rsum1 f N.
Proof.
  intros c f N; induction N as [| k IH]; cbn [Rsum1]; [ring | rewrite IH; ring].
Qed.

Lemma Rsum1_le : forall f g N,
  (forall k, (1 <= k <= N)%nat -> f k <= g k) ->
  Rsum1 f N <= Rsum1 g N.
Proof.
  intros f g N H; induction N as [| k IH]; cbn [Rsum1]; [lra |].
  assert (H1 : Rsum1 f k <= Rsum1 g k) by (apply IH; intros j Hj; apply H; lia).
  assert (H2 : f (S k) <= g (S k)) by (apply H; lia).
  lra.
Qed.

Lemma Rsum1_abs_le : forall f N,
  Rabs (Rsum1 f N) <= Rsum1 (fun k => Rabs (f k)) N.
Proof.
  intros f N; induction N as [| k IH]; cbn [Rsum1].
  - rewrite Rabs_R0; lra.
  - eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma Rsum1_const : forall c N,
  Rsum1 (fun _ => c) N = INR N * c.
Proof.
  intros c N; induction N as [| k IH]; cbn [Rsum1]; [simpl; ring |].
  rewrite IH, S_INR; ring.
Qed.

Lemma Rsum1_swap : forall f A B,
  Rsum1 (fun i => Rsum1 (fun j => f i j) B) A =
  Rsum1 (fun j => Rsum1 (fun i => f i j) A) B.
Proof.
  intros f A B; induction A as [| a IH]; cbn [Rsum1].
  - induction B as [| b IHb]; cbn [Rsum1]; [reflexivity | rewrite <- IHb; ring].
  - rewrite IH, <- Rsum1_add; apply Rsum1_ext; intros j _; reflexivity.
Qed.

Lemma Rsum1_split : forall f a b,
  (a <= b)%nat ->
  Rsum1 f b = Rsum1 f a + Rsum1 (fun k => f (a + k)%nat) (b - a).
Proof.
  intros f a b Hab.
  remember (b - a)%nat as d eqn:Ed.
  replace b with (a + d)%nat by lia. clear Hab Ed b.
  induction d as [| d' IH].
  - rewrite Nat.add_0_r; cbn [Rsum1]; ring.
  - replace (a + S d')%nat with (S (a + d'))%nat by lia.
    cbn [Rsum1]; rewrite IH; replace (a + S d')%nat with (S (a + d'))%nat by lia; ring.
Qed.

Lemma Rsum1_zero_if_gt : forall f N M,
  (N <= M)%nat ->
  (forall k, (N < k <= M)%nat -> f k = 0) ->
  Rsum1 f M = Rsum1 f N.
Proof.
  intros f N M HNM Hz.
  rewrite (Rsum1_split f N M HNM).
  assert (H0 : Rsum1 (fun k => f (N + k)%nat) (M - N) = 0).
  { rewrite (Rsum1_ext _ (fun _ => 0)) by (intros k Hk; apply Hz; lia).
    rewrite Rsum1_const; ring. }
  rewrite H0; ring.
Qed.

(** Real Abel summation identity on `1 .. N`. *)
Lemma abel_sum_1 : forall c w N,
  (1 <= N)%nat ->
  Rsum1 (fun k => c k * w k) N =
  Rsum1 c N * w N +
  Rsum1 (fun k => Rsum1 c k * (w k - w (S k))) (N - 1).
Proof.
  intros c w N HN.
  destruct N as [| m]; [lia |].
  replace (S m - 1)%nat with m by lia.
  clear HN; induction m as [| m' IH].
  - cbn [Rsum1]; ring.
  - cbn [Rsum1] in *.
    rewrite IH; ring.
Qed.

(** Real Abel summation bound on `1 .. N` when `|Rsum1 c k| <= M_c`. *)
Lemma abel_bound_1 : forall c w N M_c,
  (1 <= N)%nat -> 0 <= M_c ->
  (forall k, Rabs (Rsum1 c k) <= M_c) ->
  Rabs (Rsum1 (fun k => c k * w k) N) <=
  M_c * (Rabs (w N) + Rsum1 (fun k => Rabs (w k - w (S k))) (N - 1)).
Proof.
  intros c w N M_c HN HM Hc.
  rewrite (abel_sum_1 c w N HN).
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_mult.
  assert (H1 : Rabs (Rsum1 c N) * Rabs (w N) <= M_c * Rabs (w N))
    by (apply Rmult_le_compat_r; [apply Rabs_pos | apply Hc]).
  assert (H2 : Rabs (Rsum1 (fun k => Rsum1 c k * (w k - w (S k))) (N - 1)) <=
               M_c * Rsum1 (fun k => Rabs (w k - w (S k))) (N - 1)).
  { eapply Rle_trans; [apply Rsum1_abs_le |].
    rewrite <- Rsum1_scale; apply Rsum1_le; intros k _.
    rewrite Rabs_mult; apply Rmult_le_compat_r; [apply Rabs_pos | apply Hc]. }
  lra.
Qed.

(** Real Abel summation bound on a tail `a + 1 .. b` for nonneg decreasing `w`. *)
Lemma abel_tail_decr_bound : forall c w a b M_c,
  (a < b)%nat -> 0 <= M_c ->
  (forall k, Rabs (Rsum1 c k) <= M_c) ->
  (forall k, (a < k <= b)%nat -> 0 <= w k) ->
  (forall k, (a < k < b)%nat -> w (S k) <= w k) ->
  Rabs (Rsum1 (fun k => c k * w k) b - Rsum1 (fun k => c k * w k) a) <=
  2 * M_c * w (S a).
Proof.
  intros c w a b M_c Hab HM Hc Hwpos Hwdec.
  set (w' := fun k => if Nat.leb k a then w (S a) else w k).
  assert (Hdiff : Rsum1 (fun k => c k * w k) b - Rsum1 (fun k => c k * w k) a =
                  Rsum1 c b * w b - Rsum1 c a * w (S a) +
                  Rsum1 (fun k => Rsum1 c (a + k)%nat * (w (a + k)%nat - w (S (a + k))%nat)) (b - a - 1)).
  { remember (b - a - 1)%nat as d eqn:Ed.
    replace b with (S a + d)%nat by lia.
    clear Hab Ed Hwpos Hwdec b w'.
    induction d as [| d' IH].
    - replace (S a + 0)%nat with (S a) by lia.
      cbn [Rsum1]; ring.
    - replace (S a + S d')%nat with (S (S a + d'))%nat by lia.
      cbn [Rsum1].
      replace (Rsum1 (fun k => c k * w k) (S a + d') + c (S (S a + d')) * w (S (S a + d')) -
               Rsum1 (fun k => c k * w k) a)
        with ((Rsum1 (fun k => c k * w k) (S a + d') - Rsum1 (fun k => c k * w k) a) +
              c (S (S a + d')) * w (S (S a + d'))) by ring.
      rewrite IH.
      replace (a + S d')%nat with (S a + d')%nat by lia.
      replace (S (S a + d'))%nat with (S (a + S d'))%nat by lia.
      cbn [Rsum1]; ring. }
  rewrite Hdiff.
  assert (Ht1 : Rabs (Rsum1 c b * w b - Rsum1 c a * w (S a)) <= M_c * w b + M_c * w (S a)).
  { eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_Ropp, !Rabs_mult.
    rewrite (Rabs_pos_eq (w b)), (Rabs_pos_eq (w (S a))) by (apply Hwpos; lia).
    pose proof (Hc b); pose proof (Hc a).
    assert (0 <= w b) by (apply Hwpos; lia); assert (0 <= w (S a)) by (apply Hwpos; lia).
    nra. }
  assert (Ht2 : Rabs (Rsum1 (fun k => Rsum1 c (a + k)%nat * (w (a + k)%nat - w (S (a + k))%nat)) (b - a - 1)) <=
                M_c * (w (S a) - w b)).
  { eapply Rle_trans; [apply Rsum1_abs_le |].
    assert (Htel : Rsum1 (fun k => w (a + k)%nat - w (S (a + k))%nat) (b - a - 1) = w (S a) - w b).
    { remember (b - a - 1)%nat as d eqn:Ed.
      replace b with (S a + d)%nat by lia.
      clear Hab Ed Hwpos Hwdec Ht1 Hdiff b w'.
      induction d as [| d' IH].
      - cbn [Rsum1]; replace (S a + 0)%nat with (S a) by lia; ring.
      - cbn [Rsum1]; rewrite IH.
        replace (a + S d')%nat with (S a + d')%nat by lia.
        replace (S a + S d')%nat with (S (S a + d'))%nat by lia; ring. }
    rewrite <- Htel, <- Rsum1_scale.
    apply Rsum1_le; intros k Hk.
    rewrite Rabs_mult.
    assert (Hnn : 0 <= w (a + k)%nat - w (S (a + k))%nat) by (pose proof (Hwdec (a + k)%nat ltac:(lia)); lra).
    rewrite (Rabs_pos_eq _ Hnn).
    apply Rmult_le_compat_r; [exact Hnn | apply Hc]. }
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

(** Bridge `Rsum1 (qleg p)` to `P87n.char_sum_bounded` + `P87u.qleg_all_odd_prime_char_sum_zero`. *)
Lemma qleg_Rsum1_eq_char_sum : forall p N,
  char_sum (qleg_cyl p) N = (Rsum1 (fun k => IZR (qleg p (Z.of_nat k))) N, 0).
Proof.
  intros p N; induction N as [| k IH]; [reflexivity |].
  unfold char_sum, c_sum_from1 in *; cbn [c_sum Rsum1].
  rewrite IH; unfold qleg_cyl.
  rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
  unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma qleg_partial_sum_bound : forall p N,
  Z.prime p -> (2 < p)%Z ->
  Rabs (Rsum1 (fun k => IZR (qleg p (Z.of_nat k))) N) <= IZR p.
Proof.
  intros p N Hp Hp2.
  pose proof (char_sum_bounded (Z.to_nat p) (qleg_cyl p)
                (qleg_cyl_is_dirichlet p Hp Hp2)
                (qleg_all_odd_prime_char_sum_zero p Hp Hp2) N) as Hb.
  rewrite qleg_Rsum1_eq_char_sum in Hb.
  assert (Habs : Rabs (Rsum1 (fun k => IZR (qleg p (Z.of_nat k))) N) =
                 c_abs (Rsum1 (fun k => IZR (qleg p (Z.of_nat k))) N, 0)).
  { unfold c_abs, c_norm2; cbn [fst snd]; rewrite Rmult_0_l, Rplus_0_r; symmetry; apply sqrt_Rsqr_abs. }
  rewrite <- Habs in Hb.
  rewrite INR_IZR_INZ, Z2Nat.id in Hb by lia; exact Hb.
Qed.

(** ========================================================================= *)
(** 2. ELEMENTARY SQRT & HARMONIC BOUNDS                                      *)
(** ========================================================================= *)

Definition inv_sqrt_sum (K : nat) : R := Rsum1 (fun k => / sqrt (INR k)) K.
Definition h_sqrt (K : nat) : R := inv_sqrt_sum K - 2 * sqrt (INR K).

Lemma sqrt_INR_pos : forall k, (1 <= k)%nat -> 0 < sqrt (INR k).
Proof.
  intros k Hk; apply sqrt_lt_R0; apply lt_0_INR; lia.
Qed.

Lemma h_sqrt_step_le : forall k,
  (1 <= k)%nat -> h_sqrt (S k) <= h_sqrt k.
Proof.
  intros k Hk.
  unfold h_sqrt, inv_sqrt_sum; cbn [Rsum1].
  assert (Hs1 : 0 < sqrt (INR k)) by (apply sqrt_INR_pos; lia).
  assert (Hs2 : 0 < sqrt (INR (S k))) by (apply sqrt_INR_pos; lia).
  assert (Hle : sqrt (INR k) <= sqrt (INR (S k))) by (apply sqrt_le_1_alt, le_INR; lia).
  assert (Hsq : sqrt (INR (S k)) * sqrt (INR (S k)) - sqrt (INR k) * sqrt (INR k) = 1).
  { rewrite !sqrt_sqrt by (apply pos_INR). rewrite S_INR; ring. }
  assert (Hkey : / sqrt (INR (S k)) <= 2 * (sqrt (INR (S k)) - sqrt (INR k))).
  { apply Rmult_le_reg_l with (r := sqrt (INR (S k)) * (sqrt (INR (S k)) + sqrt (INR k))); [nra |].
    replace (sqrt (INR (S k)) * (sqrt (INR (S k)) + sqrt (INR k)) * / sqrt (INR (S k)))
      with (sqrt (INR (S k)) + sqrt (INR k)) by (field; lra).
    replace (sqrt (INR (S k)) * (sqrt (INR (S k)) + sqrt (INR k)) * (2 * (sqrt (INR (S k)) - sqrt (INR k))))
      with (2 * sqrt (INR (S k)) * (sqrt (INR (S k)) * sqrt (INR (S k)) - sqrt (INR k) * sqrt (INR k))) by ring.
    rewrite Hsq; lra. }
  lra.
Qed.

Lemma h_sqrt_antitone : forall a b,
  (1 <= a <= b)%nat -> h_sqrt b <= h_sqrt a.
Proof.
  intros a b [Ha Hab].
  induction Hab as [| b' Hab' IH]; [lra |].
  eapply Rle_trans; [apply h_sqrt_step_le; lia | exact IH].
Qed.

Lemma h_sqrt_bounds : forall K,
  (1 <= K)%nat -> - 2 <= h_sqrt K <= 0.
Proof.
  intros K HK; split.
  - assert (Hlow : forall m, 2 * sqrt (INR (S m)) - 2 <= inv_sqrt_sum m).
    { induction m as [| m' IH].
      - unfold inv_sqrt_sum; cbn [Rsum1]; replace (INR 1) with 1 by reflexivity; rewrite sqrt_1; lra.
      - unfold inv_sqrt_sum in *; cbn [Rsum1].
        assert (Hs1 : 0 < sqrt (INR (S m'))) by (apply sqrt_INR_pos; lia).
        assert (Hs2 : 0 < sqrt (INR (S (S m')))) by (apply sqrt_INR_pos; lia).
        assert (Hle : sqrt (INR (S m')) <= sqrt (INR (S (S m')))) by (apply sqrt_le_1_alt, le_INR; lia).
        assert (Hsq : sqrt (INR (S (S m'))) * sqrt (INR (S (S m'))) - sqrt (INR (S m')) * sqrt (INR (S m')) = 1).
        { rewrite !sqrt_sqrt by (apply pos_INR). rewrite S_INR; ring. }
        assert (Hkey : 2 * (sqrt (INR (S (S m'))) - sqrt (INR (S m'))) <= / sqrt (INR (S m'))).
        { apply Rmult_le_reg_l with (r := sqrt (INR (S m')) * (sqrt (INR (S (S m'))) + sqrt (INR (S m')))); [nra |].
          replace (sqrt (INR (S m')) * (sqrt (INR (S (S m'))) + sqrt (INR (S m'))) * / sqrt (INR (S m')))
            with (sqrt (INR (S (S m'))) + sqrt (INR (S m'))) by (field; lra).
          replace (sqrt (INR (S m')) * (sqrt (INR (S (S m'))) + sqrt (INR (S m'))) *
                   (2 * (sqrt (INR (S (S m'))) - sqrt (INR (S m')))))
            with (2 * sqrt (INR (S m')) *
                  (sqrt (INR (S (S m'))) * sqrt (INR (S (S m'))) - sqrt (INR (S m')) * sqrt (INR (S m')))) by ring.
          rewrite Hsq; lra. }
        lra. }
    unfold h_sqrt.
    pose proof (Hlow K).
    assert (sqrt (INR K) <= sqrt (INR (S K))) by (apply sqrt_le_1_alt, le_INR; lia).
    lra.
  - eapply Rle_trans; [apply (h_sqrt_antitone 1 K ltac:(lia)) |].
    unfold h_sqrt, inv_sqrt_sum; cbn [Rsum1]; replace (INR 1) with 1 by reflexivity; rewrite sqrt_1; lra.
Qed.

Lemma inv_sqrt_sum_le : forall K,
  (1 <= K)%nat -> inv_sqrt_sum K <= 2 * sqrt (INR K).
Proof.
  intros K HK; pose proof (proj2 (h_sqrt_bounds K HK)); unfold h_sqrt in *; lra.
Qed.

Lemma harmonic_dyadic_lower : forall r,
  1 + INR r / 2 <= Rsum1 (fun m => / INR m) (Nat.pow 2 r).
Proof.
  induction r as [| r' IH].
  - cbn [Nat.pow Rsum1 INR]; lra.
  - assert (Hpow : (Nat.pow 2 r' <= Nat.pow 2 (S r'))%nat) by (cbn [Nat.pow]; lia).
    rewrite (Rsum1_split _ (Nat.pow 2 r') (Nat.pow 2 (S r')) Hpow).
    assert (Hdiff : (Nat.pow 2 (S r') - Nat.pow 2 r' = Nat.pow 2 r')%nat) by (cbn [Nat.pow]; lia).
    rewrite Hdiff.
    assert (Hblock : / 2 <= Rsum1 (fun k => / INR (Nat.pow 2 r' + k)) (Nat.pow 2 r')).
    { assert (Hge : Rsum1 (fun _ => / INR (Nat.pow 2 (S r'))) (Nat.pow 2 r') <=
                    Rsum1 (fun k => / INR (Nat.pow 2 r' + k)) (Nat.pow 2 r')).
      { apply Rsum1_le; intros k Hk.
        apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; cbn [Nat.pow]; lia]. }
      rewrite Rsum1_const in Hge.
      assert (Hhalf : INR (Nat.pow 2 r') * / INR (Nat.pow 2 (S r')) = / 2).
      { assert (Hp : 0 < INR (Nat.pow 2 r')) by (apply lt_0_INR; pose proof (Nat.pow_lower_bound 2 r' ltac:(lia)); lia).
        replace (Nat.pow 2 (S r')) with (2 * Nat.pow 2 r')%nat by (cbn [Nat.pow]; lia).
        rewrite mult_INR; replace (INR 2) with 2 by (simpl; ring); field; lra. }
      lra. }
    rewrite S_INR; lra.
Qed.

(** ========================================================================= *)
(** 3. MERTENS HYPERBOLA IDENTITY                                             *)
(** ========================================================================= *)

Definition S_mertens (p : Z) (M : nat) : R :=
  Rsum1 (fun n => IZR (div_conv_qleg p n) / sqrt (INR n)) (M * M).

Lemma Zsum_l_div_conv_eq_Rsum1 : forall p n,
  (1 <= n)%nat ->
  IZR (div_conv_qleg p n) =
  Rsum1 (fun d => if Nat.eqb (n mod d) 0 then IZR (qleg p (Z.of_nat d)) else 0) n.
Proof.
  intros p n Hn.
  assert (Hgen : forall a len,
    IZR (Zsum_l (map (fun d => qleg p (Z.of_nat d))
                     (filter (fun d => Nat.eqb (n mod d) 0) (seq a len)))) =
    Rsum1 (fun j => if Nat.eqb (n mod (a + j - 1)%nat) 0
                    then IZR (qleg p (Z.of_nat (a + j - 1)%nat)) else 0) len).
  { intros a len; revert a; induction len as [| l IH]; intros a; [reflexivity |].
    rewrite seq_S, filter_app, map_app, Zsum_l_app, plus_IZR, IH; cbn [filter map Zsum_l Rsum1].
    replace (a + S l - 1)%nat with (a + l)%nat by lia.
    destruct (Nat.eqb (n mod (a + l)) 0); cbn [map Zsum_l]; [rewrite Z.add_0_r |]; ring. }
  unfold div_conv_qleg, divisors; rewrite Hgen.
  apply Rsum1_ext; intros k Hk; replace (1 + k - 1)%nat with k by lia; reflexivity.
Qed.

Lemma S_mertens_double_sum : forall p M,
  (1 <= M)%nat ->
  S_mertens p M =
  Rsum1 (fun d => Rsum1 (fun k =>
    if Nat.leb (d * k) (M * M)
    then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * (/ sqrt (INR k))
    else 0) (M * M)) (M * M).
Proof.
  intros p M HM.
  unfold S_mertens.
  set (N := (M * M)%nat).
  assert (H1 : Rsum1 (fun n => IZR (div_conv_qleg p n) / sqrt (INR n)) N =
               Rsum1 (fun n => Rsum1 (fun d =>
                 if Nat.eqb (n mod d) 0
                 then IZR (qleg p (Z.of_nat d)) / sqrt (INR n)
                 else 0) N) N).
  { apply Rsum1_ext; intros n Hn.
    rewrite Zsum_l_div_conv_eq_Rsum1 by lia.
    unfold Rdiv; rewrite Rmult_comm, <- Rsum1_scale.
    rewrite (Rsum1_zero_if_gt _ n N ltac:(lia)).
    - apply Rsum1_ext; intros d Hd.
      destruct (Nat.eqb (n mod d) 0); ring.
    - intros d Hd.
      rewrite (proj2 (Nat.eqb_neq _ _)); [ring |].
      rewrite Nat.mod_small by lia; lia. }
  rewrite H1, Rsum1_swap.
  apply Rsum1_ext; intros d Hd.
  (* For fixed d in 1..N, sum over n = 1..N with d | n equals sum over k = 1..N with d*k <= N *)
  assert (Hcol : forall K, (K <= N)%nat ->
    Rsum1 (fun n => if Nat.eqb (n mod d) 0 then IZR (qleg p (Z.of_nat d)) / sqrt (INR n) else 0) K =
    Rsum1 (fun k => if Nat.leb (d * k) K then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) N).
  { intros K HK; induction K as [| K' IH].
    - cbn [Rsum1]; symmetry.
      rewrite (Rsum1_ext _ (fun _ => 0)).
      + rewrite Rsum1_const; ring.
      + intros k Hk; rewrite (proj2 (Nat.leb_gt _ _)) by nia; reflexivity.
    - cbn [Rsum1]; rewrite IH by lia.
      destruct (Nat.eqb_spec (S K' mod d) 0) as [Hdiv | Hndiv].
      + assert (Hex : exists k0, (1 <= k0 <= N)%nat /\ (d * k0 = S K')%nat).
        { exists (S K' / d)%nat; pose proof (Nat.div_mod (S K') d ltac:(lia)); split; nia. }
        destruct Hex as [k0 [Hk0 Hdk0]].
        assert (Hstep : Rsum1 (fun k => if Nat.leb (d * k) (S K') then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) N =
                        Rsum1 (fun k => if Nat.leb (d * k) K' then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) N +
                        IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k0)).
        { assert (Hadd : Rsum1 (fun k => (if Nat.leb (d * k) K' then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) +
                                         (if Nat.eqb k k0 then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0)) N =
                         Rsum1 (fun k => if Nat.leb (d * k) (S K') then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) N).
          { apply Rsum1_ext; intros k Hk.
            destruct (Nat.eqb_spec k k0) as [-> | Hne].
            - rewrite (proj2 (Nat.leb_gt _ _)) by lia; rewrite (proj2 (Nat.leb_le _ _)) by lia; ring.
            - destruct (Nat.leb_spec (d * k) K') as [Hle | Hgt].
              + rewrite (proj2 (Nat.leb_le _ _)) by lia; ring.
              + rewrite (proj2 (Nat.leb_gt _ _)) by nia; ring. }
          rewrite <- Hadd, Rsum1_add; f_equal.
          assert (Hsing : forall m, (k0 <= m)%nat ->
            Rsum1 (fun k => if Nat.eqb k k0 then IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k) else 0) m =
            IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * / sqrt (INR k0)).
          { intros m Hm; induction m as [| m' IHm]; [lia |].
            cbn [Rsum1]; destruct (Nat.eqb_spec (S m') k0) as [<- | Hne].
            - rewrite (Rsum1_ext _ (fun _ => 0)) by (intros j Hj; rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity).
              rewrite Rsum1_const; ring.
            - rewrite IHm by lia; ring. }
          apply Hsing; lia. }
        rewrite Hstep; f_equal.
        rewrite <- Hdk0, mult_INR, sqrt_mult by (apply pos_INR).
        unfold Rdiv; rewrite Rinv_mult; ring.
      + rewrite Rplus_0_r; apply Rsum1_ext; intros k Hk.
        destruct (Nat.leb_spec (d * k) K') as [Hle | Hgt].
        * rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity.
        * rewrite (proj2 (Nat.leb_gt _ _)); [reflexivity |].
          destruct (Nat.eq_dec (d * k) (S K')) as [Heq | Hne]; [| lia].
          exfalso; apply Hndiv; rewrite <- Heq, Nat.mul_comm, Nat.Div0.mod_mul; reflexivity. }
  apply Hcol; lia.
Qed.

Theorem mertens_hyperbola_identity : forall p M,
  (1 <= M)%nat ->
  S_mertens p M =
  Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * inv_sqrt_sum (M * M / d)%nat) M +
  Rsum1 (fun k => / sqrt (INR k) *
    (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) (M * M / k)%nat -
     Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M)) M.
Proof.
  intros p M HM.
  rewrite S_mertens_double_sum by exact HM.
  assert (Hle : (M <= M * M)%nat) by nia.
  rewrite (Rsum1_split _ M (M * M) Hle).
  f_equal.
  - (* Piece 1: d in 1..M *)
    apply Rsum1_ext; intros d Hd.
    unfold inv_sqrt_sum; rewrite <- Rsum1_scale.
    assert (Hkd : (M * M / d <= M * M)%nat) by (apply Nat.Div0.div_le_upper_bound; nia).
    rewrite (Rsum1_zero_if_gt _ (M * M / d)%nat (M * M) Hkd).
    + apply Rsum1_ext; intros k Hk.
      assert (Hdk : (d * k <= M * M)%nat).
      { pose proof (Nat.div_mod (M * M) d ltac:(lia)); nia. }
      rewrite (proj2 (Nat.leb_le _ _)) by exact Hdk; reflexivity.
    + intros k Hk.
      assert (Hdk : (M * M < d * k)%nat).
      { pose proof (Nat.div_mod (M * M) d ltac:(lia));
        pose proof (Nat.mod_upper_bound (M * M) d ltac:(lia)); nia. }
      rewrite (proj2 (Nat.leb_gt _ _)) by exact Hdk; reflexivity.
  - (* Piece 2 - Piece 3: d in M+1 .. M*M *)
    rewrite Rsum1_swap.
    rewrite (Rsum1_zero_if_gt _ M (M * M) Hle).
    + apply Rsum1_ext; intros k Hk.
      assert (Hmk : (M <= M * M / k)%nat).
      { apply Nat.div_le_lower_bound; nia. }
      assert (Hkm : (M * M / k <= M * M)%nat) by (apply Nat.Div0.div_le_upper_bound; nia).
      rewrite (Rsum1_split (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M (M * M / k)%nat Hmk).
      ring_simplify (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M +
                     Rsum1 (fun d => IZR (qleg p (Z.of_nat (M + d))) / sqrt (INR (M + d))) (M * M / k - M) -
                     Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M).
      rewrite <- Rsum1_scale.
      rewrite (Rsum1_zero_if_gt _ (M * M / k - M)%nat (M * M - M)%nat ltac:(lia)).
      * apply Rsum1_ext; intros j Hj.
        assert (Hdk : ((M + j) * k <= M * M)%nat).
        { pose proof (Nat.div_mod (M * M) k ltac:(lia)); nia. }
        rewrite (proj2 (Nat.leb_le _ _)) by exact Hdk; ring.
      * intros j Hj.
        assert (Hdk : (M * M < (M + j) * k)%nat).
        { pose proof (Nat.div_mod (M * M) k ltac:(lia));
          pose proof (Nat.mod_upper_bound (M * M) k ltac:(lia)); nia. }
        rewrite (proj2 (Nat.leb_gt _ _)) by exact Hdk; reflexivity.
    + intros k Hk.
      rewrite (Rsum1_ext _ (fun _ => 0)).
      * rewrite Rsum1_const; ring.
      * intros j Hj; rewrite (proj2 (Nat.leb_gt _ _)) by nia; reflexivity.
Qed.

(** ========================================================================= *)
(** 4. LOWER BOUND & UPPER BOUND ON S_mertens p M                             *)
(** ========================================================================= *)

Theorem S_mertens_lower : forall p M,
  Z.prime p -> (2 < p)%Z ->
  Rsum1 (fun m => / INR m) M <= S_mertens p M.
Proof.
  intros p M Hp Hp2.
  induction M as [| m IH]; [unfold S_mertens; cbn [Nat.mul Rsum1]; lra |].
  unfold S_mertens in *.
  assert (Hle : (m * m <= S m * S m)%nat) by nia.
  rewrite (Rsum1_split _ (m * m) (S m * S m) Hle).
  assert (Hdiff : (S m * S m - m * m = S (2 * m))%nat) by lia.
  rewrite Hdiff; cbn [Rsum1].
  assert (Hmid : 0 <= Rsum1 (fun k => IZR (div_conv_qleg p (m * m + k)) / sqrt (INR (m * m + k))) (2 * m)).
  { rewrite <- (Rmult_0_r (INR (2 * m))), <- Rsum1_const.
    apply Rsum1_le; intros k Hk.
    apply Rdiv_le_0_compat; [| apply sqrt_INR_pos; lia].
    apply IZR_le, (div_conv_qleg_nonneg p _ Hp Hp2); lia. }
  assert (Hlast : / INR (S m) <= IZR (div_conv_qleg p (m * m + S (2 * m))) / sqrt (INR (m * m + S (2 * m)))).
  { replace (m * m + S (2 * m))%nat with (S m * S m)%nat by lia.
    rewrite mult_INR, sqrt_square by (apply pos_INR).
    assert (H1 : 1 <= IZR (div_conv_qleg p (S m * S m)))
      by (apply IZR_le, (div_conv_qleg_sq_ge_1 p _ Hp Hp2); lia).
    assert (HpSm : 0 < INR (S m)) by (apply lt_0_INR; lia).
    assert (0 < / INR (S m)) by (apply Rinv_0_lt_compat; exact HpSm); unfold Rdiv; nra. }
  lra.
Qed.

Lemma dirichlet_L_partial_qleg_1 : forall p N,
  dirichlet_L_partial (qleg_cyl p) (1, 0) N =
  (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N, 0).
Proof.
  intros p N; induction N as [| k IH].
  - reflexivity.
  - unfold dirichlet_L_partial, dirichlet_partial, c_sum_from1 in *; cbn [c_sum Rsum1].
    rewrite IH.
    unfold qleg_cyl; rewrite (quad_val_to_cyl_decode _ (qleg_range p (Z.of_nat (S k)))).
    unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, cval_exp; cbn [fst snd].
    replace (- 0 * ln (INR (S k))) with 0 by ring.
    replace ((Ropp 1 * ln (INR (S k)) - 0) / 1) with (- ln (INR (S k))) by field.
    rewrite cos_0, sin_0, exp_Ropp, exp_ln by (apply lt_0_INR; lia).
    unfold c_mul, c_add, Rdiv; cbn [fst snd]; f_equal; ring.
Qed.

Lemma qleg_L1_tail_bound : forall p L M,
  Z.prime p -> (2 < p)%Z -> (1 <= M)%nat ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <= 2 * IZR p / INR M.
Proof.
  intros p L M Hp Hp2 HM Hlim.
  destruct (Rle_lt_dec (Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M))
                       (2 * IZR p / INR M)) as [Hok | Hgt]; [exact Hok | exfalso].
  set (eps := (Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) - 2 * IZR p / INR M) / 2).
  assert (Heps : 0 < eps) by (unfold eps; lra).
  destruct Hlim as [Hlim_re _].
  destruct (Hlim_re eps Heps) as [N0 HN0].
  set (N := Nat.max N0 (S M)).
  pose proof (HN0 N ltac:(unfold N; lia)) as Hre.
  rewrite dirichlet_L_partial_qleg_1 in Hre; cbn [fst] in Hre; unfold R_dist in Hre.
  assert (Htail : Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
                        Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <= 2 * IZR p / INR M).
  { assert (H1 : Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * / INR d) N -
                       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * / INR d) M) <=
                 2 * IZR p * / INR (S M)).
    { apply (abel_tail_decr_bound (fun d => IZR (qleg p (Z.of_nat d))) (fun d => / INR d) M N (IZR p)).
      - unfold N; lia.
      - apply IZR_le; lia.
      - intros k; apply qleg_partial_sum_bound; assumption.
      - intros k Hk; left; apply Rinv_0_lt_compat, lt_0_INR; lia.
      - intros k Hk; apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; lia]. }
    eapply Rle_trans; [exact H1 |].
    unfold Rdiv; apply Rmult_le_compat_l; [assert (0 <= IZR p) by (apply IZR_le; lia); lra |].
    apply Rinv_le_contravar; [apply lt_0_INR; lia | apply le_INR; lia]. }
  assert (Htri : Rabs (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M) <=
                 Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N - fst L) +
                 Rabs (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
                       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)).
  { replace (fst L - Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)
      with (-(Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N - fst L) +
            (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) N -
             Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M)) by ring.
    eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  unfold eps in *; lra.
Qed.

Theorem S_mertens_upper : forall p L M,
  Z.prime p -> (2 < p)%Z -> (1 <= M)%nat ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  S_mertens p M <= 2 * INR M * fst L + 14 * IZR p + 2.
Proof.
  intros p L M Hp Hp2 HM Hlim.
  assert (Hp0 : 0 <= IZR p) by (apply IZR_le; lia).
  assert (HMpos : 0 < INR M) by (apply lt_0_INR; lia).
  rewrite mertens_hyperbola_identity by exact HM.
  (* Bound Piece 2 - Piece 3 <= 4 * p *)
  assert (Hpiece2 :
    Rsum1 (fun k => / sqrt (INR k) *
      (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) (M * M / k)%nat -
       Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M)) M <= 4 * IZR p).
  { assert (H1 : Rsum1 (fun k => / sqrt (INR k) *
                   (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) (M * M / k)%nat -
                    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d)) M)) M <=
                 Rsum1 (fun k => / sqrt (INR k) * (2 * IZR p / sqrt (INR M))) M).
    { apply Rsum1_le; intros k Hk.
      apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia |].
      destruct (Nat.eq_dec M (M * M / k)%nat) as [Heq | Hne].
      - rewrite <- Heq; unfold Rdiv; rewrite Rminus_diag_eq by reflexivity.
        apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia].
      - assert (Hlt : (M < M * M / k)%nat) by (assert (M <= M * M / k)%nat by (apply Nat.div_le_lower_bound; nia); lia).
        eapply Rle_trans; [apply Rle_abs |].
        eapply Rle_trans.
        + apply (abel_tail_decr_bound (fun d => IZR (qleg p (Z.of_nat d))) (fun d => / sqrt (INR d)) M (M * M / k)%nat (IZR p)).
          * exact Hlt.
          * exact Hp0.
          * intros j; apply qleg_partial_sum_bound; assumption.
          * intros j Hj; left; apply Rinv_0_lt_compat, sqrt_INR_pos; lia.
          * intros j Hj; apply Rinv_le_contravar; [apply sqrt_INR_pos; lia | apply sqrt_le_1_alt, le_INR; lia].
        + unfold Rdiv; apply Rmult_le_compat_l; [lra |].
          apply Rinv_le_contravar; [apply sqrt_INR_pos; lia | apply sqrt_le_1_alt, le_INR; lia]. }
    eapply Rle_trans; [exact H1 |].
    rewrite (Rsum1_ext _ (fun k => (2 * IZR p / sqrt (INR M)) * / sqrt (INR k))) by (intros; ring).
    rewrite Rsum1_scale.
    fold (inv_sqrt_sum M).
    assert (Hs : inv_sqrt_sum M <= 2 * sqrt (INR M)) by (apply inv_sqrt_sum_le; exact HM).
    assert (HsM : 0 < sqrt (INR M)) by (apply sqrt_INR_pos; exact HM).
    eapply Rle_trans; [apply Rmult_le_compat_l; [apply Rdiv_le_0_compat; lra | exact Hs] |].
    replace (2 * IZR p / sqrt (INR M) * (2 * sqrt (INR M))) with (4 * IZR p) by (field; lra); lra. }
  (* Split Piece 1 into Main + FloorError + HsqrtError *)
  set (K := fun d => (M * M / d)%nat).
  assert (Hpiece1_split :
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * inv_sqrt_sum (K d)) M =
    2 * INR M * Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M +
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) * (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d)))) M +
    Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * (h_sqrt (K d) / sqrt (INR d))) M).
  { rewrite <- Rsum1_scale, <- !Rsum1_add; apply Rsum1_ext; intros d Hd.
    unfold h_sqrt.
    assert (Hsd : 0 < sqrt (INR d)) by (apply sqrt_INR_pos; lia).
    assert (Hsq : sqrt (INR d) * sqrt (INR d) = INR d) by (apply sqrt_sqrt, pos_INR).
    unfold Rdiv.
    replace (/ INR d) with (/ sqrt (INR d) * / sqrt (INR d))
      by (rewrite <- Rinv_mult, Hsq; reflexivity); ring. }
  rewrite Hpiece1_split.
  (* 1a. Main term <= 2 * M * fst L + 4 * p *)
  assert (Hmain : 2 * INR M * Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M <=
                  2 * INR M * fst L + 4 * IZR p).
  { pose proof (qleg_L1_tail_bound p L M Hp Hp2 HM Hlim) as Htb.
    assert (Hle_tb : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M - fst L <= 2 * IZR p / INR M)
      by (unfold Rabs in Htb; destruct (Rcase_abs _) in Htb; lra).
    assert (Hmul : 2 * INR M * (Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / INR d) M - fst L) <=
                   2 * INR M * (2 * IZR p / INR M)) by (apply Rmult_le_compat_l; lra).
    replace (2 * INR M * (2 * IZR p / INR M)) with (4 * IZR p) in Hmul by (field; lra).
    lra. }
  (* 1b. Floor error <= 2 *)
  assert (Hfloor : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) / sqrt (INR d) *
                     (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d)))) M <= 2).
  { eapply Rle_trans; [apply Rle_abs |].
    eapply Rle_trans; [apply Rsum1_abs_le |].
    assert (H2 : Rsum1 (fun d => Rabs (IZR (qleg p (Z.of_nat d)) / sqrt (INR d) *
                   (2 * (sqrt (INR (K d)) - INR M / sqrt (INR d))))) M <=
                 Rsum1 (fun _ => 2 / INR M) M).
    { apply Rsum1_le; intros d Hd.
      assert (Hsd : 0 < sqrt (INR d)) by (apply sqrt_INR_pos; lia).
      assert (Hsq : sqrt (INR d) * sqrt (INR d) = INR d) by (apply sqrt_sqrt, pos_INR).
      assert (Hqabs : Rabs (IZR (qleg p (Z.of_nat d))) <= 1).
      { destruct (qleg_range p (Z.of_nat d)) as [H | [H | H]]; rewrite H;
          unfold Rabs; destruct (Rcase_abs _); lra. }
      assert (HKrng : INR M * INR M / INR d - 1 <= INR (K d) <= INR M * INR M / INR d).
      { unfold K; pose proof (Nat.div_mod (M * M) d ltac:(lia)) as Hdm;
        pose proof (Nat.mod_upper_bound (M * M) d ltac:(lia)) as Hmod.
        assert (HdmR : INR (M * M) = INR d * INR (M * M / d) + INR (M * M mod d))
          by (rewrite <- mult_INR, <- plus_INR, <- Hdm; reflexivity).
        rewrite mult_INR in HdmR.
        assert (HmodR : 0 <= INR (M * M mod d) /\ INR (M * M mod d) < INR d)
          by (split; [apply pos_INR | apply lt_INR; exact Hmod]).
        assert (Hdpos : 0 < INR d) by (apply lt_0_INR; lia).
        split; [apply Rmult_le_reg_l with (r := INR d); [lra | field_simplify; lra] |
                apply Rmult_le_reg_l with (r := INR d); [lra | field_simplify; lra]]. }
      assert (Hdiff_bd : Rabs (sqrt (INR (K d)) - INR M / sqrt (INR d)) <= sqrt (INR d) / INR M).
      { assert (HsqM : (INR M / sqrt (INR d)) * (INR M / sqrt (INR d)) = INR M * INR M / INR d).
        { unfold Rdiv; replace (/ INR d) with (/ sqrt (INR d) * / sqrt (INR d)) by (rewrite <- Rinv_mult, Hsq; reflexivity); ring. }
        assert (Hle : sqrt (INR (K d)) <= INR M / sqrt (INR d)).
        { replace (INR M / sqrt (INR d)) with (sqrt (INR M * INR M / INR d)).
          - apply sqrt_le_1_alt; exact (proj2 HKrng).
          - rewrite <- HsqM, sqrt_square; [reflexivity | apply Rdiv_le_0_compat; lra]. }
        rewrite Rabs_left1 by lra.
        assert (Hsum_pos : INR M / sqrt (INR d) <= INR M / sqrt (INR d) + sqrt (INR (K d)))
          by (pose proof (sqrt_pos (INR (K d))); lra).
        apply Rmult_le_reg_l with (r := INR M / sqrt (INR d) + sqrt (INR (K d)));
          [assert (0 < INR M / sqrt (INR d)) by (apply Rdiv_lt_0_compat; lra); lra |].
        replace ((INR M / sqrt (INR d) + sqrt (INR (K d))) * - (sqrt (INR (K d)) - INR M / sqrt (INR d)))
          with ((INR M / sqrt (INR d)) * (INR M / sqrt (INR d)) - sqrt (INR (K d)) * sqrt (INR (K d))) by ring.
        rewrite HsqM, sqrt_sqrt by (apply pos_INR).
        assert (Hrhs : 1 <= (INR M / sqrt (INR d) + sqrt (INR (K d))) * (sqrt (INR d) / INR M)).
        { replace ((INR M / sqrt (INR d) + sqrt (INR (K d))) * (sqrt (INR d) / INR M))
            with (1 + sqrt (INR (K d)) * (sqrt (INR d) / INR M)) by (field; lra).
          assert (0 <= sqrt (INR (K d)) * (sqrt (INR d) / INR M))
            by (apply Rmult_le_pos; [apply sqrt_pos | apply Rdiv_le_0_compat; lra]); lra. }
        lra. }
      unfold Rdiv at 1; rewrite !Rabs_mult, Rabs_pos_eq with (x := 2) by lra.
      rewrite Rabs_pos_eq with (x := / sqrt (INR d)) by (left; apply Rinv_0_lt_compat; exact Hsd).
      eapply Rle_trans.
      - apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rabs_pos | left; apply Rinv_0_lt_compat; exact Hsd] |
                                apply Rmult_le_pos; [lra | apply Rabs_pos] |
                                apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hsd | exact Hqabs] |
                                apply Rmult_le_compat_l; [lra | exact Hdiff_bd]].
      - replace (1 * / sqrt (INR d) * (2 * (sqrt (INR d) / INR M))) with (2 / INR M) by (field; lra); lra. }
    eapply Rle_trans; [exact H2 | rewrite Rsum1_const; replace (INR M * (2 / INR M)) with 2 by (field; lra); lra]. }
  (* 1c. h_sqrt error <= 6 * p *)
  assert (Hherr : Rsum1 (fun d => IZR (qleg p (Z.of_nat d)) * (h_sqrt (K d) / sqrt (INR d))) M <= 6 * IZR p).
  { eapply Rle_trans; [apply Rle_abs |].
    eapply Rle_trans; [apply (abel_bound_1 _ (fun d => h_sqrt (K d) / sqrt (INR d)) M (IZR p) HM Hp0
                                (fun j => qleg_partial_sum_bound p j Hp Hp2)) |].
    assert (HK1 : forall d, (1 <= d <= M)%nat -> (1 <= K d)%nat).
    { intros d Hd; unfold K; apply Nat.div_le_lower_bound; nia. }
    assert (HKdec : forall d, (1 <= d < M)%nat -> (K (S d) <= K d)%nat).
    { intros d Hd; unfold K; apply Nat.div_le_compat_l; lia. }
    assert (HbM : Rabs (h_sqrt (K M) / sqrt (INR M)) <= 2).
    { pose proof (h_sqrt_bounds (K M) (HK1 M ltac:(lia))).
      assert (HsM : 1 <= sqrt (INR M)) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
      unfold Rdiv; rewrite Rabs_mult, Rabs_pos_eq with (x := / sqrt (INR M)) by (left; apply Rinv_0_lt_compat; lra).
      assert (Rabs (h_sqrt (K M)) <= 2) by (apply Rabs_le; lra).
      assert (/ sqrt (INR M) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
      pose proof (Rabs_pos (h_sqrt (K M))); assert (0 < / sqrt (INR M)) by (apply Rinv_0_lt_compat; lra); nra. }
    assert (Hvar : Rsum1 (fun d => Rabs (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))) (M - 1) <= 4).
    { assert (Hstep : Rsum1 (fun d => Rabs (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))) (M - 1) <=
                      Rsum1 (fun d => (h_sqrt (K (S d)) - h_sqrt (K d)) + 2 * (/ sqrt (INR d) - / sqrt (INR (S d)))) (M - 1)).
      { apply Rsum1_le; intros d Hd.
        assert (Hsd : 1 <= sqrt (INR d)) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hsd1 : 1 <= sqrt (INR (S d))) by (rewrite <- sqrt_1; apply sqrt_le_1_alt; replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hinc : h_sqrt (K d) <= h_sqrt (K (S d)))
          by (apply h_sqrt_antitone; split; [apply HK1; lia | apply HKdec; lia]).
        pose proof (h_sqrt_bounds (K (S d)) (HK1 (S d) ltac:(lia))) as Hb1.
        assert (Hinv : / sqrt (INR (S d)) <= / sqrt (INR d))
          by (apply Rinv_le_contravar; [lra | apply sqrt_le_1_alt, le_INR; lia]).
        replace (h_sqrt (K d) / sqrt (INR d) - h_sqrt (K (S d)) / sqrt (INR (S d)))
          with ((h_sqrt (K d) - h_sqrt (K (S d))) / sqrt (INR d) +
                h_sqrt (K (S d)) * (/ sqrt (INR d) - / sqrt (INR (S d)))) by (unfold Rdiv; ring).
        eapply Rle_trans; [apply Rabs_triang |].
        unfold Rdiv; rewrite !Rabs_mult.
        rewrite Rabs_pos_eq with (x := / sqrt (INR d)) by (left; apply Rinv_0_lt_compat; lra).
        rewrite Rabs_pos_eq with (x := / sqrt (INR d) - / sqrt (INR (S d))) by lra.
        rewrite Rabs_left1 with (a := h_sqrt (K d) - h_sqrt (K (S d))) by lra.
        assert (Rabs (h_sqrt (K (S d))) <= 2) by (apply Rabs_le; lra).
        assert (/ sqrt (INR d) <= 1) by (rewrite <- Rinv_1; apply Rinv_le_contravar; lra).
        pose proof (Rabs_pos (h_sqrt (K (S d)))); assert (0 < / sqrt (INR d)) by (apply Rinv_0_lt_compat; lra); nra. }
      eapply Rle_trans; [exact Hstep |].
      rewrite Rsum1_add, Rsum1_scale.
      assert (Htel_gen : forall (g : nat -> R) m, Rsum1 (fun d => g (S d) - g d) m = g (S m) - g 1%nat)
        by (intros g m; induction m as [| m' IH]; cbn [Rsum1]; [ring | rewrite IH; ring]).
      assert (Htel1 : Rsum1 (fun d => h_sqrt (K (S d)) - h_sqrt (K d)) (M - 1) = h_sqrt (K M) - h_sqrt (K 1%nat)).
      { rewrite (Htel_gen (fun d => h_sqrt (K d)) (M - 1)%nat); replace (S (M - 1)) with M by lia; reflexivity. }
      assert (Htel2 : Rsum1 (fun d => / sqrt (INR d) - / sqrt (INR (S d))) (M - 1) = / sqrt (INR 1) - / sqrt (INR M)).
      { replace (Rsum1 (fun d => / sqrt (INR d) - / sqrt (INR (S d))) (M - 1))
          with ((- 1) * Rsum1 (fun d => / sqrt (INR (S d)) - / sqrt (INR d)) (M - 1))
          by (rewrite <- Rsum1_scale; apply Rsum1_ext; intros; ring).
        rewrite (Htel_gen (fun d => / sqrt (INR d)) (M - 1)%nat); replace (S (M - 1)) with M by lia; ring. }
      rewrite Htel1, Htel2.
      pose proof (h_sqrt_bounds (K M) (HK1 M ltac:(lia))).
      pose proof (h_sqrt_bounds (K 1%nat) (HK1 1%nat ltac:(lia))).
      replace (INR 1) with 1 by reflexivity; rewrite sqrt_1, Rinv_1.
      assert (0 < / sqrt (INR M)) by (apply Rinv_0_lt_compat, sqrt_INR_pos; exact HM).
      lra. }
    nra. }
  eapply Rle_trans; [apply Rplus_le_compat; [apply Rplus_le_compat; [apply Rplus_le_compat; [exact Hmain | exact Hfloor] | exact Hherr] | exact Hpiece2] | lra].
Qed.

(** ========================================================================= *)
(** 5. MAIN THEOREMS: L(1, qleg_cyl p) > 0 AND L(1, qleg_cyl p) <> 0          *)
(** ========================================================================= *)

Theorem qleg_L1_pos : forall p L,
  Z.prime p -> (2 < p)%Z ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  0 < fst L /\ snd L = 0.
Proof.
  intros p L Hp Hp2 Hlim.
  assert (Him : snd L = 0).
  { destruct (Req_dec (snd L) 0) as [H0 | Hnz]; [exact H0 | exfalso].
    destruct Hlim as [_ Hlim_im].
    destruct (Hlim_im (Rabs (snd L)) (Rabs_pos_lt _ Hnz)) as [N HN].
    pose proof (HN N (Nat.le_refl N)) as Hc.
    rewrite dirichlet_L_partial_qleg_1 in Hc; cbn [snd] in Hc; unfold R_dist in Hc.
    rewrite Rminus_0_l, Rabs_Ropp in Hc; lra. }
  split; [| exact Him].
  destruct (Rlt_le_dec 0 (fst L)) as [Hpos | Hle]; [exact Hpos | exfalso].
  set (r := (28 * Z.to_nat p + 4)%nat).
  set (M := Nat.pow 2 r).
  assert (HM : (1 <= M)%nat) by (unfold M; apply Nat.pow_lower_bound; lia).
  pose proof (harmonic_dyadic_lower r) as Hlow1.
  pose proof (S_mertens_lower p M Hp Hp2) as Hlow2.
  pose proof (S_mertens_upper p L M Hp Hp2 HM Hlim) as Hup.
  assert (Hnonpos : 2 * INR M * fst L <= 0) by (assert (0 <= INR M) by apply pos_INR; nra).
  assert (Hr : INR r = 28 * IZR p + 4).
  { unfold r; rewrite plus_INR, mult_INR, (INR_IZR_INZ (Z.to_nat p)), Z2Nat.id by lia.
    replace (INR 28) with 28 by (simpl; ring); replace (INR 4) with 4 by (simpl; ring); ring. }
  fold M in Hlow1; lra.
Qed.

Theorem qleg_L1_nonzero : forall p L,
  Z.prime p -> (2 < p)%Z ->
  c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L ->
  L <> c_zero.
Proof.
  intros p L Hp Hp2 Hlim Hz.
  destruct (qleg_L1_pos p L Hp Hp2 Hlim) as [Hpos _].
  rewrite Hz in Hpos; unfold c_zero in Hpos; cbn [fst] in Hpos; lra.
Qed.

Theorem qleg_L1_exists_pos : forall p,
  Z.prime p -> (2 < p)%Z ->
  exists L : C,
    c_lim (dirichlet_L_partial (qleg_cyl p) (1, 0)) L /\
    0 < fst L /\ snd L = 0.
Proof.
  intros p Hp Hp2.
  destruct (qleg_all_odd_prime_L_converges_re_pos p (1, 0) Hp Hp2 ltac:(cbn [fst]; lra)) as [L Hlim].
  destruct (qleg_L1_pos p L Hp Hp2 Hlim) as [Hpos Him].
  exists L; split; [exact Hlim | split; [exact Hpos | exact Him]].
Qed.
