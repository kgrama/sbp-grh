(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P87v_QuadraticL1NonZeroCore.v — Real Finite Sums, Abel Summation,
    Sqrt/Harmonic Bounds, and Mertens Hyperbola Identity for Quadratic
    Dirichlet L-Functions at s = 1.

    Core infrastructure for [P87v_QuadraticL1NonZero]:
      1. Real finite sum `Rsum1` and Abel summation with `|sum_{n<=N} qleg p n| <= p`
         (from `P87n.char_sum_bounded` + `P87u.qleg_all_odd_prime_char_sum_zero`).
      2. Elementary `sqrt` bounds: `h_sqrt K := sum_{k=1}^K 1/sqrt(k) - 2*sqrt(K)`
         is decreasing with `-2 <= h_sqrt K <= 0`, and harmonic dyadic growth
         `sum_{m=1}^{2^r} 1/m >= 1 + r/2`.
      3. Mertens hyperbola identity for `S(M^2) := sum_{n=1}^{M^2} a(n)/sqrt(n)`,
         where `a(n) = div_conv_qleg p n` (`N14_DivisorConvLine`).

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
