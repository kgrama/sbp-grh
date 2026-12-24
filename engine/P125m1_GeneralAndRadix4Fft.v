(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125m1_GeneralAndRadix4Fft.v — General Cooley-Tukey Radix-r FFT and
 *   Explicit Radix-4 Quarter-Turn FFT on the SBP Polar Cylinder ([P00R]).
 *
 *  Part 1 of the radix-4 & radix-13 FFT suite ([P125m1]–[P125m3]):
 *    1. General Cooley-Tukey radix-[r] FFT ([fft_radix], [N = r^L] for any
 *       [1 <= r]), exact butterfly ([cooley_tukey_radix_butterfly_exact]),
 *       DFT equivalence ([fft_radix_eq_dft]), Parseval conservation
 *       ([fft_radix_parseval]), and base independence
 *       ([fft_radix_base_independent]).
 *    2. Explicit radix-4 FFT ([fft_radix4], [N = 4^L]) using the exact
 *       quarter-turn roots [(1, -i, -1, +i)] with zero trig in the butterfly
 *       ([cooley_tukey_radix4_butterfly_exact], [fft_radix4_eq_dft],
 *       [fft_radix4_eq_fft_radix2], [fft_radix4_parseval],
 *       [fft_radix4_wavy_plane_prime_power_invariant]).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical] imports.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
From SBP Require Import N05_ContinuousLine
                        N07_ComplexLine
                        N09_RadialDecayLine
                        P00P_SbpLogHeights
                        P00R_CylinderEquivalence
                        P85f_ComplexDirichlet
                        P87k_DirichletCylinderL
                        P125j_ZetaSubstitutedDirichletL
                        P125k_ComplexFftWavyPlane.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. GENERAL COOLEY-TUKEY RADIX-r FFT (N = r^L, ANY r >= 1)                 *)
(** ========================================================================= *)

Lemma c_sum_add_range : forall f a b,
  c_sum f (a + b)%nat = c_add (c_sum f a) (c_sum (fun j => f (a + j)%nat) b).
Proof.
  intros f a b; induction b as [| b' IH].
  - rewrite Nat.add_0_r; cbn [c_sum].
    destruct (c_sum f a); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - replace (a + S b')%nat with (S (a + b')) by lia; cbn [c_sum].
    rewrite IH.
    destruct (c_sum f a), (c_sum (fun j => f (a + j)%nat) b'), (f (a + b')%nat);
      unfold c_add; cbn [fst snd]; f_equal; ring.
Qed.

Lemma c_sum_mod_split : forall f r M,
  c_sum f (r * M)%nat = c_sum (fun j => c_sum (fun m => f (r * m + j)%nat) M) r.
Proof.
  intros f r M; induction M as [| M' IH].
  - rewrite Nat.mul_0_r; cbn [c_sum].
    clear; induction r as [| r' IHr]; cbn [c_sum]; [reflexivity |].
    rewrite <- IHr; unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - replace (r * S M')%nat with (r * M' + r)%nat by lia.
    rewrite c_sum_add_range, IH.
    rewrite <- c_sum_add.
    apply c_sum_ext; intros j Hj.
    cbn [c_sum]; reflexivity.
Qed.

Lemma omega_scale : forall r M k,
  (1 <= r)%nat -> (1 <= M)%nat ->
  omega (r * M)%nat (Z.of_nat r * k)%Z = omega M k.
Proof.
  intros r M k Hr HM.
  assert (HrR : INR r <> 0) by (apply not_0_INR; lia).
  assert (HMR : INR M <> 0) by (apply not_0_INR; lia).
  unfold omega; rewrite mult_IZR, <- INR_IZR_INZ, mult_INR.
  f_equal; field; split; assumption.
Qed.

Lemma omega_scale_r : forall r M k,
  (1 <= r)%nat -> (1 <= M)%nat ->
  omega (r * M)%nat (Z.of_nat M * k)%Z = omega r k.
Proof.
  intros r M k Hr HM.
  rewrite (Nat.mul_comm r M).
  exact (omega_scale M r k HM Hr).
Qed.

Lemma nat_pow_pos : forall r L, (1 <= r)%nat -> (1 <= Nat.pow r L)%nat.
Proof.
  intros r L Hr; induction L as [| L' IH]; cbn [Nat.pow]; [lia | nia].
Qed.

Definition polyphase (r M j : nat) (xs : list C) : list C :=
  map (fun m => nth (r * m + j)%nat xs c_zero) (seq 0 M).

Lemma length_polyphase : forall r M j xs,
  length (polyphase r M j xs) = M.
Proof.
  intros r M j xs; unfold polyphase; rewrite length_map, length_seq; reflexivity.
Qed.

Lemma nth_polyphase : forall r M j xs m,
  (m < M)%nat ->
  nth m (polyphase r M j xs) c_zero = nth (r * m + j)%nat xs c_zero.
Proof.
  intros r M j xs m Hm; unfold polyphase.
  exact (nth_map_seq (fun m => nth (r * m + j)%nat xs c_zero) c_zero M m Hm).
Qed.

Lemma length_flat_map_const : forall {A B : Type} (f : A -> list B) (l : list A) (M : nat),
  (forall a, In a l -> length (f a) = M) ->
  length (flat_map f l) = (length l * M)%nat.
Proof.
  intros A B f l M; induction l as [| x xs IH]; intro Hlen; cbn [flat_map length].
  - reflexivity.
  - rewrite length_app, (Hlen x (or_introl eq_refl)).
    rewrite (IH (fun a Ha => Hlen a (or_intror Ha))); lia.
Qed.

Lemma nth_flat_map_seq : forall {A : Type} (f : nat -> list A) (d : A) (r M q k : nat),
  (forall i, (i < r)%nat -> length (f i) = M) ->
  (q < r)%nat -> (k < M)%nat ->
  nth (q * M + k)%nat (flat_map f (seq 0 r)) d = nth k (f q) d.
Proof.
  intros A f d r M q k.
  assert (Hgen : forall (r0 s q0 : nat),
    (forall i, (s <= i < s + r0)%nat -> length (f i) = M) ->
    (q0 < r0)%nat -> (k < M)%nat ->
    nth (q0 * M + k)%nat (flat_map f (seq s r0)) d = nth k (f (s + q0)%nat) d).
  { induction r0 as [| r0' IH]; intros s q0 Hlen Hq0 Hk; [lia |].
    cbn [seq flat_map].
    destruct q0 as [| q0'].
    - cbn [Nat.mul Nat.add]; rewrite Nat.add_0_r.
      rewrite app_nth1; [reflexivity | rewrite (Hlen s ltac:(lia)); exact Hk].
    - rewrite app_nth2.
      + rewrite (Hlen s ltac:(lia)).
        replace (S q0' * M + k - M)%nat with (q0' * M + k)%nat by (cbn [Nat.mul]; lia).
        rewrite (IH (S s) q0' (fun i Hi => Hlen i ltac:(lia)) ltac:(lia) Hk).
        do 2 f_equal; lia.
      + rewrite (Hlen s ltac:(lia)); cbn [Nat.mul]; lia. }
  intros Hlen Hq Hk.
  exact (Hgen r 0%nat q (fun i Hi => Hlen i ltac:(lia)) Hq Hk).
Qed.

(** Exact general Cooley-Tukey radix-[r] butterfly identity on [P00R]. *)
Theorem cooley_tukey_radix_butterfly_exact :
  forall (r M : nat) (xs : list C) (q k : nat),
    (1 <= r)%nat ->
    (1 <= M)%nat ->
    length xs = (r * M)%nat ->
    (q < r)%nat ->
    (k < M)%nat ->
    dft_bin (r * M)%nat xs (q * M + k)%nat =
    c_sum (fun j =>
      c_mul (omega r (Z.of_nat (q * j)))
            (c_mul (omega (r * M)%nat (Z.of_nat (k * j)))
                   (dft_bin M (polyphase r M j xs) k))) r.
Proof.
  intros r M xs q k Hr HM _ Hq Hk.
  unfold dft_bin.
  rewrite c_sum_mod_split.
  apply c_sum_ext; intros j Hj.
  rewrite <- !c_sum_mul_l.
  apply c_sum_ext; intros m Hm.
  rewrite (nth_polyphase r M j xs m Hm).
  assert (Homega :
    omega (r * M)%nat (Z.of_nat ((q * M + k) * (r * m + j))) =
    c_mul (omega r (Z.of_nat (q * j)))
          (c_mul (omega (r * M)%nat (Z.of_nat (k * j)))
                 (omega M (Z.of_nat (k * m))))).
  { replace (Z.of_nat ((q * M + k) * (r * m + j)))
      with ((Z.of_nat M * Z.of_nat (q * j)) +
            (Z.of_nat (k * j) +
             (Z.of_nat r * Z.of_nat (k * m) +
              Z.of_nat (q * m) * Z.of_nat (r * M))))%Z by lia.
    rewrite <- !omega_add by nia.
    rewrite (omega_mul_N (r * M)%nat (Z.of_nat (q * m)) ltac:(nia)).
    rewrite (omega_scale r M (Z.of_nat (k * m)) Hr HM).
    rewrite (omega_scale_r r M (Z.of_nat (q * j)) Hr HM).
    destruct (omega r (Z.of_nat (q * j))),
             (omega (r * M)%nat (Z.of_nat (k * j))),
             (omega M (Z.of_nat (k * m)));
      unfold c_mul, c_one; cbn [fst snd]; f_equal; ring. }
  rewrite Homega.
  destruct (nth (r * m + j)%nat xs c_zero),
           (omega r (Z.of_nat (q * j))),
           (omega (r * M)%nat (Z.of_nat (k * j))),
           (omega M (Z.of_nat (k * m)));
    unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

Fixpoint fft_radix (r L : nat) (xs : list C) : list C :=
  match L with
  | O => [nth 0%nat xs c_zero]
  | S L' =>
      let M := Nat.pow r L' in
      let subs := map (fun j => fft_radix r L' (polyphase r M j xs)) (seq 0 r) in
      flat_map (fun q =>
        map (fun k =>
          c_sum (fun j =>
            c_mul (omega r (Z.of_nat (q * j)))
                  (c_mul (omega (r * M)%nat (Z.of_nat (k * j)))
                         (nth k (nth j subs []) c_zero))) r)
          (seq 0 M))
        (seq 0 r)
  end.

Theorem fft_radix_eq_dft :
  forall (r L : nat) (xs : list C),
    (1 <= r)%nat ->
    length xs = Nat.pow r L ->
    fft_radix r L xs = dft xs.
Proof.
  intros r L xs Hr; revert xs.
  induction L as [| L' IH]; intros xs Hlen.
  - cbn [Nat.pow] in Hlen.
    destruct xs as [| x0 [| x1 xr]]; cbn [length] in Hlen; try discriminate.
    unfold fft_radix, dft, dft_bin; cbn [length seq map nth c_sum].
    rewrite omega_0; destruct x0; unfold c_add, c_mul, c_zero, c_one; cbn [fst snd]; do 2 f_equal; ring.
  - set (M := Nat.pow r L').
    assert (HM_pos : (1 <= M)%nat) by (unfold M; exact (nat_pow_pos r L' Hr)).
    assert (HlenR : length xs = (r * M)%nat) by (rewrite Hlen; cbn [Nat.pow]; unfold M; reflexivity).
    assert (HlenP : forall j, length (polyphase r M j xs) = M)
      by (intro j; exact (length_polyphase r M j xs)).
    assert (Hfft_len : length (fft_radix r (S L') xs) = (r * M)%nat).
    { cbn [fft_radix]; fold M.
      rewrite length_flat_map_const with (M := M).
      - rewrite length_seq; reflexivity.
      - intros q _; rewrite length_map, length_seq; reflexivity. }
    apply (nth_ext _ _ c_zero c_zero).
    + rewrite Hfft_len; unfold dft; rewrite length_map, length_seq, HlenR; reflexivity.
    + intros idx Hidx.
      rewrite Hfft_len in Hidx.
      assert (HM_ne : M <> 0%nat) by lia.
      set (q := Nat.div idx M).
      set (k := Nat.modulo idx M).
      assert (Hidx_eq : idx = (q * M + k)%nat)
        by (unfold q, k; rewrite (Nat.div_mod idx M HM_ne) at 1; lia).
      assert (Hq : (q < r)%nat)
        by (unfold q; apply Nat.Div0.div_lt_upper_bound; rewrite Nat.mul_comm; exact Hidx).
      assert (Hk : (k < M)%nat)
        by (unfold k; apply Nat.mod_upper_bound; exact HM_ne).
      rewrite Hidx_eq.
      cbn [fft_radix]; fold M.
      rewrite nth_flat_map_seq with (M := M).
      * rewrite nth_map_seq by exact Hk.
        rewrite (nth_dft (r * M)%nat xs (q * M + k)%nat HlenR ltac:(rewrite <- Hidx_eq; exact Hidx)).
        rewrite (cooley_tukey_radix_butterfly_exact r M xs q k Hr HM_pos HlenR Hq Hk).
        apply c_sum_ext; intros j Hj.
        do 2 f_equal.
        rewrite nth_map_seq by exact Hj.
        rewrite (IH (polyphase r M j xs) (HlenP j)).
        exact (nth_dft M (polyphase r M j xs) k (HlenP j) Hk).
      * intros i _; rewrite length_map, length_seq; reflexivity.
      * exact Hq.
      * exact Hk.
Qed.

Theorem fft_radix_parseval :
  forall (r L : nat) (xs : list C),
    (1 <= r)%nat ->
    length xs = Nat.pow r L ->
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix r L xs) c_zero)) (Nat.pow r L) =
    INR (Nat.pow r L) * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) (Nat.pow r L).
Proof.
  intros r L xs Hr Hlen.
  set (N := Nat.pow r L) in *.
  assert (HN : (1 <= N)%nat) by (unfold N; exact (nat_pow_pos r L Hr)).
  rewrite (fft_radix_eq_dft r L xs Hr Hlen).
  rewrite <- (dft_parseval_exact N xs HN Hlen).
  assert (Hext : forall K, (K <= N)%nat ->
    Rsum_nat (fun k => c_norm2 (nth k (dft xs) c_zero)) K =
    Rsum_nat (fun k => c_norm2 (dft_bin N xs k)) K).
  { induction K as [| k IH]; intro HK; cbn [Rsum_nat]; [reflexivity |].
    rewrite (IH ltac:(lia)); f_equal; f_equal.
    exact (nth_dft N xs k Hlen ltac:(lia)). }
  exact (Hext N (le_n N)).
Qed.

Theorem fft_radix_base_independent :
  forall (r1 r2 L1 L2 : nat) (xs : list C),
    (1 <= r1)%nat -> (1 <= r2)%nat ->
    length xs = Nat.pow r1 L1 ->
    length xs = Nat.pow r2 L2 ->
    fft_radix r1 L1 xs = fft_radix r2 L2 xs.
Proof.
  intros r1 r2 L1 L2 xs Hr1 Hr2 Hl1 Hl2.
  rewrite (fft_radix_eq_dft r1 L1 xs Hr1 Hl1).
  rewrite (fft_radix_eq_dft r2 L2 xs Hr2 Hl2).
  reflexivity.
Qed.

(** ========================================================================= *)
(** 2. EXPLICIT RADIX-4 FFT (N = 4^L) WITH QUARTER-TURN BUTTERFLY (1,-i,-1,i) *)
(** ========================================================================= *)

Definition c_mul_neg_i (z : C) : C := (snd z, - fst z).

Lemma omega_4_0 : omega 4 0%Z = (1, 0).
Proof. exact (omega_0 4). Qed.

Lemma omega_4_1 : omega 4 1%Z = (0, -1).
Proof.
  rewrite omega_eval; cbn [IZR INR].
  replace (- 2 * PI * 1 / (1 + 1 + 1 + 1)) with (- (PI / 2)) by field.
  rewrite cos_neg, sin_neg, cos_PI2, sin_PI2; reflexivity.
Qed.

Lemma omega_4_2 : omega 4 2%Z = (-1, 0).
Proof.
  rewrite omega_eval; cbn [IZR INR].
  replace (- 2 * PI * 2 / (1 + 1 + 1 + 1)) with (- PI) by field.
  rewrite cos_neg, sin_neg, cos_PI, sin_PI; f_equal; ring.
Qed.

Lemma omega_4_3 : omega 4 3%Z = (0, 1).
Proof.
  rewrite omega_eval; cbn [IZR INR].
  replace (- 2 * PI * 3 / (1 + 1 + 1 + 1)) with (- (PI + PI / 2)) by field.
  rewrite cos_neg, sin_neg, cos_plus, sin_plus, cos_PI, sin_PI, cos_PI2, sin_PI2;
    f_equal; ring.
Qed.

Definition radix4_y0 (a b c d : C) : C := c_add (c_add a c) (c_add b d).
Definition radix4_y1 (a b c d : C) : C := c_add (c_sub a c) (c_mul_neg_i (c_sub b d)).
Definition radix4_y2 (a b c d : C) : C := c_sub (c_add a c) (c_add b d).
Definition radix4_y3 (a b c d : C) : C := c_sub (c_sub a c) (c_mul_neg_i (c_sub b d)).

(** Exact factored radix-4 butterfly: 8 complex add/sub + 1 sign-swap [-i]. *)
Theorem cooley_tukey_radix4_butterfly_exact :
  forall (M : nat) (xs : list C) (k : nat),
    (1 <= M)%nat ->
    length xs = (4 * M)%nat ->
    (k < M)%nat ->
    let a := dft_bin M (polyphase 4 M 0 xs) k in
    let b := c_mul (omega (4 * M)%nat (Z.of_nat k)) (dft_bin M (polyphase 4 M 1 xs) k) in
    let c := c_mul (omega (4 * M)%nat (Z.of_nat (2 * k))) (dft_bin M (polyphase 4 M 2 xs) k) in
    let d := c_mul (omega (4 * M)%nat (Z.of_nat (3 * k))) (dft_bin M (polyphase 4 M 3 xs) k) in
    dft_bin (4 * M)%nat xs k = radix4_y0 a b c d /\
    dft_bin (4 * M)%nat xs (M + k)%nat = radix4_y1 a b c d /\
    dft_bin (4 * M)%nat xs (2 * M + k)%nat = radix4_y2 a b c d /\
    dft_bin (4 * M)%nat xs (3 * M + k)%nat = radix4_y3 a b c d.
Proof.
  intros M xs k HM Hlen Hk a b c d.
  assert (Hsum4 : forall f, c_sum f 4 =
    c_add (c_add (c_add (c_add c_zero (f 0%nat)) (f 1%nat)) (f 2%nat)) (f 3%nat))
    by (intro f; reflexivity).
  assert (Hr0 : forall x0 x1 x2 x3 : C,
    c_add (c_add (c_add (c_add c_zero (c_mul c_one (c_mul c_one x0))) (c_mul c_one x1)) (c_mul c_one x2)) (c_mul c_one x3) = radix4_y0 x0 x1 x2 x3)
    by (intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold radix4_y0, c_add, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  assert (Hr1 : forall x0 x1 x2 x3 : C,
    c_add (c_add (c_add (c_add c_zero (c_mul c_one (c_mul c_one x0))) (c_mul (0, -1) x1)) (c_mul (-1, 0) x2)) (c_mul (0, 1) x3) = radix4_y1 x0 x1 x2 x3)
    by (intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold radix4_y1, c_mul_neg_i, c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  assert (Hr2 : forall x0 x1 x2 x3 : C,
    c_add (c_add (c_add (c_add c_zero (c_mul c_one (c_mul c_one x0))) (c_mul (-1, 0) x1)) (c_mul c_one x2)) (c_mul (-1, 0) x3) = radix4_y2 x0 x1 x2 x3)
    by (intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold radix4_y2, c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  assert (Hr3 : forall x0 x1 x2 x3 : C,
    c_add (c_add (c_add (c_add c_zero (c_mul c_one (c_mul c_one x0))) (c_mul (0, 1) x1)) (c_mul (-1, 0) x2)) (c_mul (0, -1) x3) = radix4_y3 x0 x1 x2 x3)
    by (intros [a1 a2] [b1 b2] [c1 c2] [d1 d2]; unfold radix4_y3, c_mul_neg_i, c_add, c_sub, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring).
  assert (H0 : dft_bin (4 * M)%nat xs (0 * M + k)%nat = radix4_y0 a b c d).
  { rewrite (cooley_tukey_radix_butterfly_exact 4 M xs 0 k ltac:(lia) HM Hlen ltac:(lia) Hk).
    rewrite Hsum4.
    replace (k * 0)%nat with 0%nat by lia; replace (k * 1)%nat with k by lia;
    replace (k * 2)%nat with (2 * k)%nat by lia; replace (k * 3)%nat with (3 * k)%nat by lia.
    replace (0 * 0)%nat with 0%nat by lia; replace (0 * 1)%nat with 0%nat by lia;
    replace (0 * 2)%nat with 0%nat by lia; replace (0 * 3)%nat with 0%nat by lia.
    change (Z.of_nat 0%nat) with 0%Z; rewrite !omega_0; exact (Hr0 a b c d). }
  assert (H1 : dft_bin (4 * M)%nat xs (1 * M + k)%nat = radix4_y1 a b c d).
  { rewrite (cooley_tukey_radix_butterfly_exact 4 M xs 1 k ltac:(lia) HM Hlen ltac:(lia) Hk).
    rewrite Hsum4.
    replace (k * 0)%nat with 0%nat by lia; replace (k * 1)%nat with k by lia;
    replace (k * 2)%nat with (2 * k)%nat by lia; replace (k * 3)%nat with (3 * k)%nat by lia.
    replace (1 * 0)%nat with 0%nat by lia; replace (1 * 1)%nat with 1%nat by lia;
    replace (1 * 2)%nat with 2%nat by lia; replace (1 * 3)%nat with 3%nat by lia.
    change (Z.of_nat 0%nat) with 0%Z; change (Z.of_nat 1%nat) with 1%Z;
    change (Z.of_nat 2%nat) with 2%Z; change (Z.of_nat 3%nat) with 3%Z.
    rewrite !omega_0, omega_4_1, omega_4_2, omega_4_3; exact (Hr1 a b c d). }
  assert (H2 : dft_bin (4 * M)%nat xs (2 * M + k)%nat = radix4_y2 a b c d).
  { rewrite (cooley_tukey_radix_butterfly_exact 4 M xs 2 k ltac:(lia) HM Hlen ltac:(lia) Hk).
    rewrite Hsum4.
    replace (k * 0)%nat with 0%nat by lia; replace (k * 1)%nat with k by lia;
    replace (k * 2)%nat with (2 * k)%nat by lia; replace (k * 3)%nat with (3 * k)%nat by lia.
    replace (2 * 0)%nat with 0%nat by lia; replace (2 * 1)%nat with 2%nat by lia;
    replace (2 * 2)%nat with 4%nat by lia; replace (2 * 3)%nat with 6%nat by lia.
    change (Z.of_nat 0%nat) with 0%Z; change (Z.of_nat 2%nat) with 2%Z.
    replace (Z.of_nat 4) with (0 + Z.of_nat 4)%Z by reflexivity; replace (Z.of_nat 6) with (2 + Z.of_nat 4)%Z by reflexivity.
    rewrite (omega_period 4 0%Z ltac:(lia)), (omega_period 4 2%Z ltac:(lia)), !omega_0, omega_4_2; exact (Hr2 a b c d). }
  assert (H3 : dft_bin (4 * M)%nat xs (3 * M + k)%nat = radix4_y3 a b c d).
  { rewrite (cooley_tukey_radix_butterfly_exact 4 M xs 3 k ltac:(lia) HM Hlen ltac:(lia) Hk).
    rewrite Hsum4.
    replace (k * 0)%nat with 0%nat by lia; replace (k * 1)%nat with k by lia;
    replace (k * 2)%nat with (2 * k)%nat by lia; replace (k * 3)%nat with (3 * k)%nat by lia.
    replace (3 * 0)%nat with 0%nat by lia; replace (3 * 1)%nat with 3%nat by lia;
    replace (3 * 2)%nat with 6%nat by lia; replace (3 * 3)%nat with 9%nat by lia.
    change (Z.of_nat 0%nat) with 0%Z; change (Z.of_nat 3%nat) with 3%Z.
    replace (Z.of_nat 6) with (2 + Z.of_nat 4)%Z by reflexivity; replace (Z.of_nat 9) with (1 + 2 * Z.of_nat 4)%Z by reflexivity.
    rewrite (omega_period 4 2%Z ltac:(lia)), <- (omega_add 4 1%Z (2 * Z.of_nat 4)%Z ltac:(lia)), (omega_mul_N 4 2%Z ltac:(lia)).
    rewrite !omega_0, omega_4_1, omega_4_2, omega_4_3.
    replace (c_mul (0, -1) c_one) with (0, -1) by (unfold c_mul, c_one; cbn [fst snd]; f_equal; ring).
    exact (Hr3 a b c d). }
  repeat split.
  - replace k with (0 * M + k)%nat by lia; exact H0.
  - replace (M + k)%nat with (1 * M + k)%nat by lia; exact H1.
  - exact H2.
  - exact H3.
Qed.

Fixpoint fft_radix4 (L : nat) (xs : list C) : list C :=
  match L with
  | O => [nth 0%nat xs c_zero]
  | S L' =>
      let M := Nat.pow 4 L' in
      let E0 := fft_radix4 L' (polyphase 4 M 0 xs) in
      let E1 := fft_radix4 L' (polyphase 4 M 1 xs) in
      let E2 := fft_radix4 L' (polyphase 4 M 2 xs) in
      let E3 := fft_radix4 L' (polyphase 4 M 3 xs) in
      let a k := nth k E0 c_zero in
      let b k := c_mul (omega (4 * M)%nat (Z.of_nat k)) (nth k E1 c_zero) in
      let c k := c_mul (omega (4 * M)%nat (Z.of_nat (2 * k))) (nth k E2 c_zero) in
      let d k := c_mul (omega (4 * M)%nat (Z.of_nat (3 * k))) (nth k E3 c_zero) in
      map (fun k => radix4_y0 (a k) (b k) (c k) (d k)) (seq 0 M) ++
      map (fun k => radix4_y1 (a k) (b k) (c k) (d k)) (seq 0 M) ++
      map (fun k => radix4_y2 (a k) (b k) (c k) (d k)) (seq 0 M) ++
      map (fun k => radix4_y3 (a k) (b k) (c k) (d k)) (seq 0 M)
  end.

Theorem fft_radix4_eq_dft :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 4 L ->
    fft_radix4 L xs = dft xs.
Proof.
  induction L as [| L' IH]; intros xs Hlen.
  - cbn [Nat.pow] in Hlen.
    destruct xs as [| x0 [| x1 xr]]; cbn [length] in Hlen; try discriminate.
    unfold fft_radix4, dft, dft_bin; cbn [length seq map nth c_sum].
    rewrite omega_0; destruct x0; unfold c_add, c_mul, c_zero, c_one; cbn [fst snd]; do 2 f_equal; ring.
  - set (M := Nat.pow 4 L').
    assert (HM_pos : (1 <= M)%nat) by (unfold M; exact (nat_pow_pos 4 L' ltac:(lia))).
    assert (Hlen4 : length xs = (4 * M)%nat) by (rewrite Hlen; cbn [Nat.pow]; unfold M; lia).
    assert (Hlp : forall j, length (polyphase 4 M j xs) = M)
      by (intro j; exact (length_polyphase 4 M j xs)).
    apply (nth_ext _ _ c_zero c_zero).
    + cbn [fft_radix4]; fold M.
      rewrite !length_app, !length_map, !length_seq; unfold dft; rewrite length_map, length_seq; lia.
    + intros idx Hidx.
      cbn [fft_radix4] in Hidx |- *; fold M in Hidx |- *.
      rewrite !length_app, !length_map, !length_seq in Hidx.
      assert (Hidx4 : (idx < 4 * M)%nat) by lia.
      rewrite (IH _ (Hlp 0%nat)), (IH _ (Hlp 1%nat)), (IH _ (Hlp 2%nat)), (IH _ (Hlp 3%nat)).
      rewrite (nth_dft (4 * M)%nat xs idx Hlen4 Hidx4).
      destruct (lt_dec idx M) as [H0 | Hge0].
      * rewrite app_nth1 by (rewrite length_map, length_seq; exact H0).
        rewrite nth_map_seq by exact H0.
        rewrite !(nth_dft M _ idx (Hlp _) H0).
        symmetry; exact (proj1 (cooley_tukey_radix4_butterfly_exact M xs idx HM_pos Hlen4 H0)).
      * rewrite app_nth2 by (rewrite length_map, length_seq; lia).
        rewrite length_map, length_seq.
        destruct (lt_dec (idx - M) M) as [H1 | Hge1].
        -- rewrite app_nth1 by (rewrite length_map, length_seq; exact H1).
           rewrite nth_map_seq by exact H1.
           set (k := (idx - M)%nat).
           rewrite !(nth_dft M _ k (Hlp _) H1).
           replace idx with (M + k)%nat by lia.
           symmetry; exact (proj1 (proj2 (cooley_tukey_radix4_butterfly_exact M xs k HM_pos Hlen4 H1))).
        -- rewrite app_nth2 by (rewrite length_map, length_seq; lia).
           rewrite length_map, length_seq.
           destruct (lt_dec (idx - M - M) M) as [H2 | Hge2].
           ++ rewrite app_nth1 by (rewrite length_map, length_seq; exact H2).
              rewrite nth_map_seq by exact H2.
              set (k := (idx - M - M)%nat).
              rewrite !(nth_dft M _ k (Hlp _) H2).
              replace idx with (2 * M + k)%nat by lia.
              symmetry; exact (proj1 (proj2 (proj2 (cooley_tukey_radix4_butterfly_exact M xs k HM_pos Hlen4 H2)))).
           ++ rewrite app_nth2 by (rewrite length_map, length_seq; lia).
              rewrite length_map, length_seq.
              set (k := (idx - M - M - M)%nat).
              assert (H3 : (k < M)%nat) by lia.
              rewrite nth_map_seq by exact H3.
              rewrite !(nth_dft M _ k (Hlp _) H3).
              replace idx with (3 * M + k)%nat by lia.
              symmetry; exact (proj2 (proj2 (proj2 (cooley_tukey_radix4_butterfly_exact M xs k HM_pos Hlen4 H3)))).
Qed.

Lemma pow4_eq_pow2 : forall L, Nat.pow 4 L = Nat.pow 2 (2 * L).
Proof.
  induction L as [| L' IH].
  - reflexivity.
  - replace (2 * S L')%nat with (S (S (2 * L'))) by lia.
    cbn [Nat.pow]; rewrite <- IH; lia.
Qed.

Theorem fft_radix4_eq_fft_radix2 :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 4 L ->
    fft_radix4 L xs = fft_radix2 (2 * L) xs.
Proof.
  intros L xs Hlen.
  rewrite (fft_radix4_eq_dft L xs Hlen).
  rewrite (fft_radix2_eq_dft (2 * L) xs (eq_trans Hlen (pow4_eq_pow2 L))).
  reflexivity.
Qed.

Theorem fft_radix4_parseval :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 4 L ->
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 L xs) c_zero)) (Nat.pow 4 L) =
    INR (Nat.pow 4 L) * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) (Nat.pow 4 L).
Proof.
  intros L xs Hlen.
  rewrite (fft_radix4_eq_fft_radix2 L xs Hlen), (pow4_eq_pow2 L).
  exact (fft_radix2_parseval (2 * L) xs (eq_trans Hlen (pow4_eq_pow2 L))).
Qed.

Theorem fft_radix4_wavy_plane_prime_power_invariant :
  forall (L M : nat) (chi : nat -> cyl_val) (p : nat) (r th sg dt : R),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    chi p = cyl_finite r th ->
    let N := Nat.pow 4 L in
    let xs_untwisted := map (fun n => nat_cpow_neg p (sg, INR n * dt)) (seq 0 N) in
    let xs_twisted   := map (fun n => c_mul (cyl_decode (chi p))
                                            (nat_cpow_neg p (sg, INR n * dt))) (seq 0 N) in
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 L xs_twisted) c_zero)) N =
      INR N * INR N * exp (- 2 * sg * ln (INR p)) /\
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 L xs_twisted) c_zero)) N =
      Rsum_nat (fun k => c_norm2 (nth k (fft_radix4 L xs_untwisted) c_zero)) N.
Proof.
  intros L M chi p r th sg dt Hchi Hp Hcp N xs_untwisted xs_twisted.
  assert (Hlu : length xs_untwisted = Nat.pow 4 L) by (unfold xs_untwisted, N; rewrite length_map, length_seq; reflexivity).
  assert (Hlt : length xs_twisted = Nat.pow 4 L) by (unfold xs_twisted, N; rewrite length_map, length_seq; reflexivity).
  rewrite (fft_radix4_eq_fft_radix2 L xs_twisted Hlt).
  rewrite (fft_radix4_eq_fft_radix2 L xs_untwisted Hlu).
  unfold xs_untwisted, xs_twisted, N; rewrite (pow4_eq_pow2 L).
  exact (fft_wavy_plane_prime_power_invariant (2 * L) M chi p r th sg dt Hchi Hp Hcp).
Qed.
