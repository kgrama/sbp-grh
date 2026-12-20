(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N21_EisensteinLine.v — Pure 1D Eisenstein Divisor-Power & Real-Analytic
 *   Eisenstein Summand Line (N21 pure 1D axis layer).
 *
 *  Built strictly on [Stdlib] + [N13_SignedCFLine] (zero [P*] imports,
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom]):
 *    1. Divisor-power sum [sigma_pow k n := sum_{d | n} d^k] (generalizing
 *       [N14_DivisorConvLine] to weight [k + 1] Eisenstein Fourier coefficients):
 *         - [sigma_pow_1]:     [sigma_pow k 1 = 1]
 *         - [sigma_pow_pos]:   [1 <= n -> 1 <= sigma_pow k n]
 *         - [sigma_pow_prime]: [Z.prime (Z.of_nat p) -> sigma_pow k p = 1 + p ^ k]
 *         - [eisenstein_euler_factor]: exact link to [N13_SignedCFLine.mat2_euler_poly]:
 *             [mat2_euler_poly [[1, 0], [0, p^k]] z = 1 - sigma_k(p)*z + p^k * z^2].
 *    2. Real-analytic Eisenstein summand on the upper half-plane [y > 0] over
 *       non-sentinel pairs [(m, n) <> (0, 0)]:
 *         [eisenstein_term s x y m n := exp (s * ln y) / exp (s * ln ((m*x + n)^2 + (m*y)^2))]
 *         - [eisenstein_term_pos]:        strictly positive off the [(0, 0)] sentinel
 *         - [eisenstein_term_T_invar]:    exact [T]-shift invariance [x -> x + 1]
 *         - [eisenstein_term_S_invar]:    exact [S]-inversion invariance [z -> -1/z]
 *                                         (the modular S-mirror [m, n -> n, -m]!).
 *
 *  Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra.
From SBP Require Import N13_SignedCFLine.
Import ListNotations.

(** ========================================================================= *)
(** 1. DIVISOR-POWER SUM sigma_k(n) & HECKE-EULER POLYNOMIAL                  *)
(** ========================================================================= *)

Open Scope nat_scope.

Definition list_sum_nat (l : list nat) : nat :=
  fold_right Nat.add 0 l.

Definition divisors_nat (n : nat) : list nat :=
  filter (fun d => Nat.eqb (n mod d) 0) (seq 1 n).

Definition sigma_pow (k n : nat) : nat :=
  list_sum_nat (map (fun d => d ^ k) (divisors_nat n)).

Lemma list_sum_nat_app : forall l1 l2,
  list_sum_nat (l1 ++ l2) = list_sum_nat l1 + list_sum_nat l2.
Proof.
  induction l1 as [| x xs IH]; intros l2; simpl; [lia | rewrite IH; lia].
Qed.

Lemma list_sum_nat_ge_elem : forall x l,
  In x l -> x <= list_sum_nat l.
Proof.
  intros x l. induction l as [| y ys IH]; intros Hin; simpl in *.
  - contradiction.
  - destruct Hin as [<- | Hin]; [lia | specialize (IH Hin); lia].
Qed.

Theorem sigma_pow_1 : forall k, sigma_pow k 1 = 1.
Proof.
  intros k. unfold sigma_pow, divisors_nat, list_sum_nat.
  simpl. rewrite Nat.pow_1_l. lia.
Qed.

Theorem sigma_pow_pos : forall k n,
  1 <= n -> 1 <= sigma_pow k n.
Proof.
  intros k n Hn. unfold sigma_pow.
  assert (Hin1 : In 1 (divisors_nat n)).
  { unfold divisors_nat. apply filter_In. split.
    - apply in_seq. lia.
    - rewrite Nat.mod_1_r. reflexivity. }
  assert (Hpow : In (1 ^ k) (map (fun d => d ^ k) (divisors_nat n))).
  { apply in_map_iff. exists 1. split; [reflexivity | exact Hin1]. }
  pose proof (list_sum_nat_ge_elem (1 ^ k) _ Hpow) as Hle.
  rewrite Nat.pow_1_l in Hle. exact Hle.
Qed.

Lemma filter_seq_prime_interior : forall p a len,
  Z.prime (Z.of_nat p) ->
  2 <= a -> a + len <= p ->
  filter (fun d => Nat.eqb (p mod d) 0) (seq a len) = [].
Proof.
  intros p a len Hp. revert a.
  induction len as [| len' IH]; intros a Ha Hle; simpl; [reflexivity |].
  assert (Hndiv : Nat.eqb (p mod a) 0 = false).
  { apply Nat.eqb_neq. intros Hmod.
    pose proof (Nat.div_mod p a ltac:(lia)) as Hdm.
    rewrite Hmod in Hdm.
    destruct Hp as [_ Hprim].
    apply (Hprim (Z.of_nat a) ltac:(lia)).
    exists (Z.of_nat (p / a)). lia. }
  rewrite Hndiv. apply IH; lia.
Qed.

Theorem sigma_pow_prime : forall k p,
  Z.prime (Z.of_nat p) ->
  sigma_pow k p = 1 + p ^ k.
Proof.
  intros k p Hp.
  pose proof (Z.prime_ge_2 _ Hp) as Hp2.
  unfold sigma_pow, divisors_nat.
  assert (Hseq : seq 1 p = [1] ++ seq 2 (p - 2) ++ [p]).
  { replace p with (1 + ((p - 2) + 1)) at 1 by lia.
    rewrite seq_app, seq_app. simpl.
    replace (S (S (p - 2))) with p by lia. reflexivity. }
  rewrite Hseq, !filter_app.
  rewrite (filter_seq_prime_interior p 2 (p - 2) Hp ltac:(lia) ltac:(lia)).
  simpl.
  rewrite Nat.Div0.mod_same. simpl.
  rewrite Nat.pow_1_l. lia.
Qed.

(** Local Hecke-Euler polynomial of the weight-(k+1) Eisenstein series at prime [p],
    matching [N13_SignedCFLine.mat2_euler_poly] of [diag(1, p^k)]. *)
Theorem eisenstein_euler_factor : forall k p (z : Z),
  Z.prime (Z.of_nat p) ->
  mat2_euler_poly (mk_mat2 1 0 0 (Z.of_nat (p ^ k))) z =
  (1 - Z.of_nat (sigma_pow k p) * z + Z.of_nat (p ^ k) * z * z)%Z.
Proof.
  intros k p z Hp.
  rewrite mat2_euler_poly_char.
  unfold mat2_trace, mat2_det; cbn [m11 m12 m21 m22].
  rewrite (sigma_pow_prime k p Hp).
  rewrite Nat2Z.inj_add.
  change (Z.of_nat 1) with 1%Z.
  ring.
Qed.

(** ========================================================================= *)
(** 2. REAL-ANALYTIC EISENSTEIN SUMMAND & MODULAR S/T INVARIANCE              *)
(** ========================================================================= *)

Open Scope R_scope.

Definition eisenstein_denom (x y : R) (m n : Z) : R :=
  (IZR m * x + IZR n) * (IZR m * x + IZR n) + (IZR m * y) * (IZR m * y).

Definition eisenstein_term (s x y : R) (m n : Z) : R :=
  exp (s * ln y) / exp (s * ln (eisenstein_denom x y m n)).

Lemma eisenstein_denom_pos : forall x y m n,
  0 < y -> (m <> 0%Z \/ n <> 0%Z) ->
  0 < eisenstein_denom x y m n.
Proof.
  intros x y m n Hy Hmn. unfold eisenstein_denom.
  destruct (Z.eq_dec m 0%Z) as [-> | Hm].
  - destruct Hmn as [Hc | Hn]; [contradiction |].
    assert (HnR : IZR n <> 0) by (intro H; apply Hn, eq_IZR; exact H).
    change (IZR 0) with 0.
    assert (Hnsq : 0 < IZR n * IZR n)
      by (destruct (Rtotal_order (IZR n) 0) as [Hlt | [Heq | Hgt]]; nra).
    lra.
  - assert (HmR : IZR m <> 0) by (intro H; apply Hm, eq_IZR; exact H).
    assert (Hmy : IZR m * y <> 0) by (intro H; apply Rmult_integral in H as [|]; lra).
    assert (Hmy_sq : 0 < (IZR m * y) * (IZR m * y))
      by (destruct (Rtotal_order (IZR m * y) 0) as [Hlt | [Heq | Hgt]]; nra).
    pose proof (Rle_0_sqr (IZR m * x + IZR n)) as Hsq.
    unfold Rsqr in Hsq. lra.
Qed.

Theorem eisenstein_term_pos : forall s x y m n,
  0 < y -> (m <> 0%Z \/ n <> 0%Z) ->
  0 < eisenstein_term s x y m n.
Proof.
  intros s x y m n Hy Hmn. unfold eisenstein_term.
  apply Rdiv_lt_0_compat; apply exp_pos.
Qed.

(** Exact [T]-shift invariance ([z -> z + 1]): shifts [(m, n)] to [(m, m + n)]. *)
Theorem eisenstein_term_T_invar : forall s x y m n,
  eisenstein_term s (x + 1) y m n = eisenstein_term s x y m (m + n)%Z.
Proof.
  intros s x y m n. unfold eisenstein_term, eisenstein_denom.
  rewrite plus_IZR.
  replace (IZR m * (x + 1) + IZR n) with (IZR m * x + (IZR m + IZR n)) by ring.
  reflexivity.
Qed.

(** Exact [S]-inversion invariance ([z -> -1/z]): reflects [(m, n)] to [(n, -m)],
    matching the SBP [kuttaka_mat 0] mirror swap. *)
Theorem eisenstein_term_S_invar : forall s x y m n,
  0 < y -> (m <> 0%Z \/ n <> 0%Z) ->
  let r2 := x * x + y * y in
  eisenstein_term s (- x / r2) (y / r2) m n = eisenstein_term s x y n (- m)%Z.
Proof.
  intros s x y m n Hy Hmn r2.
  assert (Hr2 : 0 < r2) by (unfold r2; nra).
  assert (Hden_nm : 0 < eisenstein_denom x y n (- m)%Z).
  { apply eisenstein_denom_pos; [exact Hy | lia]. }
  assert (Hden_eq : eisenstein_denom (- x / r2) (y / r2) m n =
                    eisenstein_denom x y n (- m)%Z / r2).
  { unfold eisenstein_denom. rewrite opp_IZR.
    unfold r2 in *. field. nra. }
  unfold eisenstein_term.
  rewrite Hden_eq.
  assert (Hinv : 0 < / r2) by (apply Rinv_0_lt_compat; exact Hr2).
  assert (Hln1 : ln (y / r2) = ln y - ln r2).
  { unfold Rdiv. rewrite ln_mult, ln_Rinv by assumption. ring. }
  assert (Hln2 : ln (eisenstein_denom x y n (- m)%Z / r2) =
                 ln (eisenstein_denom x y n (- m)%Z) - ln r2).
  { unfold Rdiv. rewrite ln_mult, ln_Rinv by assumption. ring. }
  rewrite Hln1, Hln2.
  replace (s * (ln y - ln r2)) with (s * ln y + (- (s * ln r2))) by ring.
  replace (s * (ln (eisenstein_denom x y n (- m)%Z) - ln r2))
     with (s * ln (eisenstein_denom x y n (- m)%Z) + (- (s * ln r2))) by ring.
  rewrite !exp_plus.
  pose proof (exp_pos (- (s * ln r2))).
  pose proof (exp_pos (s * ln (eisenstein_denom x y n (- m)%Z))).
  field. split; lra.
Qed.

(** ========================================================================= *)
(** 3. CUSP CLOSURE OF THE UPPER HALF-PLANE (H -> H_bar = H U {inf} U Q)      *)
(**    VIA MODULAR T/S & KUTTAKA REDUCTION                                    *)
(** ========================================================================= *)

Inductive uhp_ext : Type :=
  | uhp_int (x y : R)
  | uhp_inf
  | uhp_cusp (p q : Z).

Definition uhp_valid (z : uhp_ext) : Prop :=
  match z with
  | uhp_int _ y => 0 < y
  | uhp_inf => True
  | uhp_cusp _ q => q <> 0%Z
  end.

Definition uhp_eq (z1 z2 : uhp_ext) : Prop :=
  match z1, z2 with
  | uhp_int x1 y1, uhp_int x2 y2 => x1 = x2 /\ y1 = y2
  | uhp_inf, uhp_inf => True
  | uhp_cusp p1 q1, uhp_cusp p2 q2 => (p1 * q2 = p2 * q1)%Z
  | _, _ => False
  end.

Definition uhp_T (z : uhp_ext) : uhp_ext :=
  match z with
  | uhp_int x y => uhp_int (x + 1) y
  | uhp_inf => uhp_inf
  | uhp_cusp p q => uhp_cusp (p + q)%Z q
  end.

Definition uhp_T_pow (k : Z) (z : uhp_ext) : uhp_ext :=
  match z with
  | uhp_int x y => uhp_int (x + IZR k) y
  | uhp_inf => uhp_inf
  | uhp_cusp p q => uhp_cusp (p + k * q)%Z q
  end.

Definition uhp_S (z : uhp_ext) : uhp_ext :=
  match z with
  | uhp_int x y => uhp_int (- x / (x * x + y * y)) (y / (x * x + y * y))
  | uhp_inf => uhp_cusp 0%Z 1%Z
  | uhp_cusp p q => if Z.eqb p 0%Z then uhp_inf else uhp_cusp (- q)%Z p
  end.

Theorem uhp_T_preserves_valid : forall z,
  uhp_valid z -> uhp_valid (uhp_T z).
Proof.
  intros [x y | | p q] Hz; simpl in *; exact Hz.
Qed.

Theorem uhp_T_pow_preserves_valid : forall k z,
  uhp_valid z -> uhp_valid (uhp_T_pow k z).
Proof.
  intros k [x y | | p q] Hz; simpl in *; exact Hz.
Qed.

Theorem uhp_S_preserves_valid : forall z,
  uhp_valid z -> uhp_valid (uhp_S z).
Proof.
  intros [x y | | p q] Hz; simpl in *.
  - apply Rdiv_lt_0_compat; [exact Hz | nra].
  - lia.
  - destruct (Z.eqb_spec p 0%Z) as [-> | Hp]; simpl; [exact I | exact Hp].
Qed.

(** Exact order-2 modular S-mirror on the entire closed surface [H_bar]. *)
Theorem uhp_S_involutive : forall z,
  uhp_valid z -> uhp_eq (uhp_S (uhp_S z)) z.
Proof.
  intros [x y | | p q] Hz; simpl in *.
  - assert (Hr2 : 0 < x * x + y * y) by nra.
    assert (Hden : (- x / (x * x + y * y)) * (- x / (x * x + y * y)) +
                   (y / (x * x + y * y)) * (y / (x * x + y * y)) =
                   / (x * x + y * y)).
    { field. nra. }
    rewrite Hden. split; field; nra.
  - exact I.
  - destruct (Z.eqb_spec p 0%Z) as [-> | Hp]; simpl.
    + lia.
    + destruct (Z.eqb_spec (- q)%Z 0%Z) as [Hnq | Hnq]; simpl; [lia | ring].
Qed.

(** The unique interior fixed point of the modular S-mirror is [z = i]. *)
Theorem uhp_S_unique_int_fixpoint : forall x y,
  0 < y ->
  (uhp_S (uhp_int x y) = uhp_int x y <-> x = 0 /\ y = 1).
Proof.
  intros x y Hy. split.
  - intros Heq. injection Heq as Hx Hy'.
    assert (Hr2 : 0 < x * x + y * y) by nra.
    assert (Hy1 : y = y * (x * x + y * y)).
    { rewrite <- Hy' at 2. field. nra. }
    assert (Hr1 : x * x + y * y = 1) by nra.
    rewrite Hr1 in Hx.
    assert (Hx0 : x = 0) by lra.
    subst x. nra.
  - intros [-> ->]. simpl. f_equal; field.
Qed.

Theorem uhp_S_swaps_inf_and_zero :
  uhp_S uhp_inf = uhp_cusp 0%Z 1%Z /\ uhp_S (uhp_cusp 0%Z 1%Z) = uhp_inf.
Proof.
  split; reflexivity.
Qed.

(** Modular [SL_2(Z)]-orbit reachability on [H_bar] generated by [T^k], [S], and [uhp_eq]. *)
Inductive uhp_mod_orbit : uhp_ext -> uhp_ext -> Prop :=
  | uhp_orbit_refl : forall z,
      uhp_mod_orbit z z
  | uhp_orbit_eq : forall z1 z2 z3,
      uhp_eq z1 z2 -> uhp_mod_orbit z2 z3 -> uhp_mod_orbit z1 z3
  | uhp_orbit_T_pow : forall k z1 z2,
      uhp_mod_orbit (uhp_T_pow k z1) z2 -> uhp_mod_orbit z1 z2
  | uhp_orbit_S : forall z1 z2,
      uhp_mod_orbit (uhp_S z1) z2 -> uhp_mod_orbit z1 z2.

Lemma uhp_cusp_reduces_to_inf_aux : forall n p q,
  (Z.abs q <= Z.of_nat n)%Z ->
  q <> 0%Z ->
  uhp_mod_orbit (uhp_cusp p q) uhp_inf.
Proof.
  induction n as [| n' IH]; intros p q Hle Hq.
  - lia.
  - apply (uhp_orbit_T_pow (- sdiv_z p q)%Z).
    simpl.
    replace (p + - sdiv_z p q * q)%Z with (srem_z p q) by (unfold srem_z; ring).
    apply uhp_orbit_S.
    simpl.
    destruct (Z.eqb_spec (srem_z p q) 0%Z) as [Hr0 | Hrnz].
    + apply uhp_orbit_refl.
    + pose proof (srem_z_abs_half p q Hq) as Hhalf.
      apply (IH (- q)%Z (srem_z p q)); lia.
Qed.

(** Kuttaka Cusp Closure Theorem: every valid rational boundary cusp [p / q]
    of [H_bar] reduces to the sentinel cusp [uhp_inf] in finitely many modular
    [T^k] and [S] steps via [N13_SignedCFLine] signed division/remainder. *)
Theorem uhp_cusp_reduces_to_inf : forall p q,
  q <> 0%Z ->
  uhp_mod_orbit (uhp_cusp p q) uhp_inf.
Proof.
  intros p q Hq.
  apply (uhp_cusp_reduces_to_inf_aux (Z.to_nat (Z.abs q)) p q); lia.
Qed.
