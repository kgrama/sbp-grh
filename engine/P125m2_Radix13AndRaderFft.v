(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125m2_Radix13AndRaderFft.v — Circular Convolution, Mixed-Radix 4x3 FFT,
 *   Rader's Prime-13 FFT, and Recursive Radix-13 FFT on [P00R].
 *
 *  Part 2 of the radix-4 & radix-13 FFT suite ([P125m1]–[P125m3]):
 *    1. General circular convolution theorem ([dft_cyclic_conv_exact]) and
 *       mixed-radix [4 x 3] length-12 FFT ([fft_mixed_4x3_eq_dft]) reusing the
 *       exact quarter-turn radix-4 butterfly from [P125m1].
 *    2. Rader's prime-13 DFT ([rader_dft13]) via the cyclic unit group
 *       [(Z/13Z)* = <2> ~= C_12], computing the 12-point cyclic convolution
 *       with [fft_mixed_4x3] ([rader_dft13_eq_dft]).
 *    3. Recursive radix-13 FFT ([fft_radix13] and Rader-backed
 *       [fft_radix13_rader], [N = 13^L]), equivalence with [dft], Parseval
 *       energy conservation, and wavy-plane prime-power twist invariance.
 *
 *  Note: modular exponentiation uses [pow_mod] (never unary [Nat.pow 7 11]),
 *  keeping every intermediate natural <= 84.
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
                        P125k_ComplexFftWavyPlane
                        P125m1_GeneralAndRadix4Fft.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CIRCULAR CONVOLUTION THEOREM & MIXED-RADIX 4 x 3 LENGTH-12 FFT         *)
(** ========================================================================= *)

Lemma omega_mod_eq : forall M z,
  (1 <= M)%nat ->
  omega M z = omega M (z mod Z.of_nat M)%Z.
Proof.
  intros M z HM.
  pose proof (Z.div_mod z (Z.of_nat M) ltac:(lia)) as Hdm.
  rewrite Hdm at 1.
  rewrite (Z.mul_comm (Z.of_nat M) (z / Z.of_nat M)).
  rewrite <- omega_add by exact HM.
  rewrite omega_mul_N by exact HM.
  destruct (omega M (z mod Z.of_nat M)); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
Qed.

Lemma omega_ne_one_mod : forall M z,
  (1 <= M)%nat ->
  (z mod Z.of_nat M <> 0)%Z ->
  omega M z <> c_one.
Proof.
  intros M z HM Hnz.
  rewrite (omega_mod_eq M z HM).
  pose proof (Z.mod_pos_bound z (Z.of_nat M) ltac:(lia)) as [Hlo Hhi].
  set (r := Z.to_nat (z mod Z.of_nat M)).
  replace (z mod Z.of_nat M)%Z with (Z.of_nat r) by (unfold r; apply Z2Nat.id; lia).
  apply omega_ne_one_of_lt; lia.
Qed.

Lemma c_sum_indicator : forall M (f : nat -> C) idx,
  (idx < M)%nat ->
  c_sum (fun n => if Nat.eqb n idx then f n else c_zero) M = f idx.
Proof.
  intros M f idx Hidx; induction M as [| M' IH]; [lia |].
  cbn [c_sum].
  destruct (Nat.eqb_spec M' idx) as [-> | Hne].
  - assert (Hz : forall K, (K <= idx)%nat ->
      c_sum (fun n => if Nat.eqb n idx then f n else c_zero) K = c_zero).
    { induction K as [| k IHk]; intro HK; cbn [c_sum]; [reflexivity |].
      destruct (Nat.eqb_spec k idx); [lia |].
      rewrite (IHk ltac:(lia)); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring. }
    rewrite (Hz idx (le_n idx)).
    destruct (f idx); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
  - rewrite (IH ltac:(lia)).
    destruct (f idx); unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Definition cyclic_conv_bin (M : nat) (a b : list C) (q : nat) : C :=
  c_sum (fun m => c_mul (nth m a c_zero) (nth ((q + M - m) mod M)%nat b c_zero)) M.

(** Exact circular convolution theorem via DFT & IDFT on [P00R]. *)
Theorem dft_cyclic_conv_exact :
  forall (M : nat) (a b : list C) (q : nat),
    (1 <= M)%nat ->
    length a = M ->
    length b = M ->
    (q < M)%nat ->
    idft_bin M (map (fun k => c_mul (dft_bin M a k) (dft_bin M b k)) (seq 0 M)) q =
    cyclic_conv_bin M a b q.
Proof.
  intros M a b q HM Ha Hb Hq.
  assert (HMR : INR M <> 0) by (apply not_0_INR; lia).
  unfold idft_bin, cyclic_conv_bin.
  rewrite c_sum_ext with (g := fun k =>
    c_sum (fun m => c_sum (fun n =>
      c_mul (c_mul (nth m a c_zero) (nth n b c_zero))
            (omega M ((Z.of_nat m + Z.of_nat n - Z.of_nat q) * Z.of_nat k)%Z)) M) M).
  - rewrite c_sum_swap.
    rewrite c_sum_ext with (g := fun m =>
      c_scale (INR M) (c_mul (nth m a c_zero) (nth ((q + M - m) mod M)%nat b c_zero))).
    + assert (Hpull : forall K,
        c_sum (fun m => c_scale (INR M)
          (c_mul (nth m a c_zero) (nth ((q + M - m) mod M)%nat b c_zero))) K =
        c_scale (INR M) (c_sum (fun m =>
          c_mul (nth m a c_zero) (nth ((q + M - m) mod M)%nat b c_zero)) K)).
      { induction K as [| k IH]; cbn [c_sum];
          [unfold c_scale, c_zero; cbn [fst snd]; f_equal; ring |].
        rewrite IH; destruct (c_sum _ _), (c_mul _ _); unfold c_scale, c_add; cbn [fst snd]; f_equal; ring. }
      rewrite Hpull.
      destruct (c_sum _ M) as [sr si]; unfold c_scale; cbn [fst snd]; f_equal; field; exact HMR.
    + intros m Hm.
      rewrite c_sum_swap.
      set (idx := ((q + M - m) mod M)%nat).
      assert (Hidx_lt : (idx < M)%nat) by (unfold idx; apply Nat.mod_upper_bound; lia).
      rewrite c_sum_ext with (g := fun n =>
        if Nat.eqb n idx
        then c_scale (INR M) (c_mul (nth m a c_zero) (nth n b c_zero))
        else c_zero).
      * exact (c_sum_indicator M (fun n => c_scale (INR M) (c_mul (nth m a c_zero) (nth n b c_zero))) idx Hidx_lt).
      * intros n Hn.
        rewrite c_sum_mul_l.
        assert (Hz_iff : ((Z.of_nat m + Z.of_nat n - Z.of_nat q) mod Z.of_nat M = 0)%Z <-> n = idx).
        { split.
          - intro Hmod.
            pose proof (Z.div_mod (Z.of_nat m + Z.of_nat n - Z.of_nat q) (Z.of_nat M) ltac:(lia)) as Hdm.
            rewrite Hmod, Z.add_0_r in Hdm.
            assert (Hsum_eq : (m + n = q)%nat \/ (m + n = q + M)%nat).
            { set (t := ((Z.of_nat m + Z.of_nat n - Z.of_nat q) / Z.of_nat M)%Z) in *.
              assert (t = 0 \/ t = 1)%Z by nia; lia. }
            unfold idx.
            destruct Hsum_eq as [H0 | H1].
            + replace (q + M - m)%nat with (n + M)%nat by lia.
              rewrite Nat.Div0.add_mod, Nat.Div0.mod_same, Nat.add_0_r, !Nat.Div0.mod_mod, Nat.mod_small by lia; reflexivity.
            + replace (q + M - m)%nat with n by lia.
              symmetry; apply Nat.mod_small; exact Hn.
          - intros ->.
            unfold idx.
            pose proof (Nat.div_mod (q + M - m) M ltac:(lia)) as Hdm.
            assert (Hval : (q < m /\ (q + M - m) mod M = q + M - m)%nat \/ (m <= q /\ (q + M - m) mod M = q - m)%nat).
            { destruct (le_dec m q).
              - right; split; [lia |].
                replace (q + M - m)%nat with ((q - m) + 1 * M)%nat by lia.
                rewrite Nat.Div0.mod_add, Nat.mod_small by lia; lia.
              - left; split; [lia | apply Nat.mod_small; lia]. }
            destruct Hval as [[Hqm Hv] | [Hmq Hv]]; rewrite Hv.
            + replace (Z.of_nat m + Z.of_nat (q + M - m) - Z.of_nat q)%Z with (1 * Z.of_nat M)%Z by lia.
              apply Z_mod_mult.
            + replace (Z.of_nat m + Z.of_nat (q - m) - Z.of_nat q)%Z with 0%Z by lia.
              reflexivity. }
        destruct (Nat.eqb_spec n idx) as [Heq | Hne].
        -- assert (Hz0 : ((Z.of_nat m + Z.of_nat n - Z.of_nat q) mod Z.of_nat M = 0)%Z)
             by (apply Hz_iff; exact Heq).
           rewrite c_sum_ext with (g := fun _ => omega M 0%Z).
           ++ rewrite (proj1 (root_of_unity_orthogonality M HM)).
              destruct (c_mul (nth m a c_zero) (nth n b c_zero));
                unfold c_mul, c_scale; cbn [fst snd]; f_equal; ring.
           ++ intros k _; rewrite omega_mod_eq by exact HM.
              rewrite Z.mul_mod, Hz0, Z.mul_0_l, Z.mod_0_l by lia.
              reflexivity.
        -- assert (Hnz : ((Z.of_nat m + Z.of_nat n - Z.of_nat q) mod Z.of_nat M <> 0)%Z)
             by (intro H0; apply Hne; apply Hz_iff; exact H0).
           rewrite (proj2 (root_of_unity_orthogonality M HM)
                      (Z.of_nat m + Z.of_nat n - Z.of_nat q)%Z
                      (omega_ne_one_mod M _ HM Hnz)).
           destruct (c_mul (nth m a c_zero) (nth n b c_zero));
             unfold c_mul, c_zero; cbn [fst snd]; f_equal; ring.
  - intros k Hk.
    rewrite nth_map_seq by exact Hk.
    unfold dft_bin.
    rewrite <- c_sum_mul_r, <- c_sum_mul_r.
    apply c_sum_ext; intros m Hm.
    rewrite <- c_sum_mul_l, <- c_sum_mul_r.
    apply c_sum_ext; intros n Hn.
    assert (Homega :
      c_mul (c_mul (omega M (Z.of_nat (k * m))) (omega M (Z.of_nat (k * n))))
            (omega M (- Z.of_nat (k * q))%Z) =
      omega M ((Z.of_nat m + Z.of_nat n - Z.of_nat q) * Z.of_nat k)%Z).
    { rewrite !omega_add by exact HM; f_equal; lia. }
    rewrite <- Homega.
    destruct (nth m a c_zero), (nth n b c_zero),
             (omega M (Z.of_nat (k * m))), (omega M (Z.of_nat (k * n))),
             (omega M (- Z.of_nat (k * q))%Z);
      unfold c_mul; cbn [fst snd]; f_equal; ring.
Qed.

(** Mixed-radix [4 x 3] length-12 FFT reusing the exact quarter-turn butterfly. *)
Definition fft_mixed_4x3 (xs : list C) : list C :=
  let E0 := dft (polyphase 4 3 0 xs) in
  let E1 := dft (polyphase 4 3 1 xs) in
  let E2 := dft (polyphase 4 3 2 xs) in
  let E3 := dft (polyphase 4 3 3 xs) in
  let a k := nth k E0 c_zero in
  let b k := c_mul (omega 12 (Z.of_nat k)) (nth k E1 c_zero) in
  let c k := c_mul (omega 12 (Z.of_nat (2 * k))) (nth k E2 c_zero) in
  let d k := c_mul (omega 12 (Z.of_nat (3 * k))) (nth k E3 c_zero) in
  map (fun k => radix4_y0 (a k) (b k) (c k) (d k)) (seq 0 3) ++
  map (fun k => radix4_y1 (a k) (b k) (c k) (d k)) (seq 0 3) ++
  map (fun k => radix4_y2 (a k) (b k) (c k) (d k)) (seq 0 3) ++
  map (fun k => radix4_y3 (a k) (b k) (c k) (d k)) (seq 0 3).

Theorem fft_mixed_4x3_eq_dft :
  forall (xs : list C),
    length xs = 12%nat ->
    fft_mixed_4x3 xs = dft xs.
Proof.
  intros xs Hlen.
  assert (Hlp : forall j, length (polyphase 4 3 j xs) = 3%nat)
    by (intro j; exact (length_polyphase 4 3 j xs)).
  apply (nth_ext _ _ c_zero c_zero).
  - unfold fft_mixed_4x3, dft; rewrite !length_app, !length_map, !length_seq; lia.
  - intros idx Hidx.
    unfold fft_mixed_4x3 in Hidx |- *.
    rewrite !length_app, !length_map, !length_seq in Hidx.
    assert (Hidx12 : (idx < 12)%nat) by lia.
    rewrite (nth_dft 12%nat xs idx Hlen Hidx12).
    destruct (lt_dec idx 3) as [H0 | Hge0].
    + rewrite app_nth1 by (rewrite length_map, length_seq; exact H0).
      rewrite nth_map_seq by exact H0.
      rewrite !(nth_dft 3%nat _ idx (Hlp _) H0).
      symmetry; exact (proj1 (cooley_tukey_radix4_butterfly_exact 3%nat xs idx ltac:(lia) Hlen H0)).
    + rewrite app_nth2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq.
      destruct (lt_dec (idx - 3) 3) as [H1 | Hge1].
      * rewrite app_nth1 by (rewrite length_map, length_seq; exact H1).
        rewrite nth_map_seq by exact H1.
        set (k := (idx - 3)%nat).
        rewrite !(nth_dft 3%nat _ k (Hlp _) H1).
        replace idx with (3 + k)%nat by lia.
        symmetry; exact (proj1 (proj2 (cooley_tukey_radix4_butterfly_exact 3%nat xs k ltac:(lia) Hlen H1))).
      * rewrite app_nth2 by (rewrite length_map, length_seq; lia).
        rewrite length_map, length_seq.
        destruct (lt_dec (idx - 3 - 3) 3) as [H2 | Hge2].
        -- rewrite app_nth1 by (rewrite length_map, length_seq; exact H2).
           rewrite nth_map_seq by exact H2.
           set (k := (idx - 3 - 3)%nat).
           rewrite !(nth_dft 3%nat _ k (Hlp _) H2).
           replace idx with (2 * 3 + k)%nat by lia.
           symmetry; exact (proj1 (proj2 (proj2 (cooley_tukey_radix4_butterfly_exact 3%nat xs k ltac:(lia) Hlen H2)))).
        -- rewrite app_nth2 by (rewrite length_map, length_seq; lia).
           rewrite length_map, length_seq.
           set (k := (idx - 3 - 3 - 3)%nat).
           assert (H3 : (k < 3)%nat) by lia.
           rewrite nth_map_seq by exact H3.
           rewrite !(nth_dft 3%nat _ k (Hlp _) H3).
           replace idx with (3 * 3 + k)%nat by lia.
           symmetry; exact (proj2 (proj2 (proj2 (cooley_tukey_radix4_butterfly_exact 3%nat xs k ltac:(lia) Hlen H3)))).
Qed.

(** ========================================================================= *)
(** 2. RADER'S PRIME-13 FFT VIA (Z/13Z)* = <2> ~= C_12                        *)
(** ========================================================================= *)

Fixpoint pow_mod (b m p : nat) : nat :=
  match m with
  | O => (1 mod p)%nat
  | S m' => ((b * pow_mod b m' p) mod p)%nat
  end.

Lemma pow_mod_add : forall b x y p,
  (1 <= p)%nat ->
  pow_mod b (x + y)%nat p = ((pow_mod b x p * pow_mod b y p) mod p)%nat.
Proof.
  intros b x y p Hp; induction x as [| x' IH]; cbn [Nat.add pow_mod].
  - rewrite Nat.Div0.mul_mod_idemp_l, Nat.mul_1_l.
    destruct y; cbn [pow_mod]; symmetry;
      [apply Nat.Div0.mod_mod | apply Nat.Div0.mod_mod].
  - rewrite IH, Nat.Div0.mul_mod_idemp_r, Nat.mul_assoc, <- Nat.Div0.mul_mod_idemp_l; reflexivity.
Qed.

Lemma pow_mod_2_12 : pow_mod 2 12 13 = 1%nat.
Proof. reflexivity. Qed.

Lemma pow_mod_2_period : forall m, pow_mod 2 (m + 12)%nat 13 = pow_mod 2 m 13.
Proof.
  intro m; rewrite (pow_mod_add 2 m 12 13 ltac:(lia)), pow_mod_2_12, Nat.mul_1_r.
  destruct m; cbn [pow_mod]; [reflexivity | apply Nat.Div0.mod_mod].
Qed.

Lemma pow_mod_2_mod12 : forall m, pow_mod 2 (m mod 12)%nat 13 = pow_mod 2 m 13.
Proof.
  intro m.
  assert (Hstep : forall q r, pow_mod 2 (r + 12 * q)%nat 13 = pow_mod 2 r 13).
  { induction q as [| q' IH]; intro r; [rewrite Nat.mul_0_r, Nat.add_0_r; reflexivity |].
    replace (r + 12 * S q')%nat with ((r + 12 * q') + 12)%nat by lia.
    rewrite pow_mod_2_period, IH; reflexivity. }
  pose proof (Nat.div_mod m 12 ltac:(lia)) as Hdm.
  rewrite Hdm at 2.
  rewrite Nat.add_comm, Hstep; reflexivity.
Qed.

Definition rader13_pow (m : nat) : nat := pow_mod 2 m 13.
Definition rader13_inv_pow (m : nat) : nat := pow_mod 7 m 13.
Definition rader13_log (x : nat) : nat :=
  nth x [0; 0; 1; 4; 2; 9; 5; 11; 3; 8; 10; 7; 6]%nat 0%nat.

Lemma rader13_inv_eq_pow : forall m,
  (m < 12)%nat -> rader13_inv_pow m = rader13_pow ((12 - m) mod 12)%nat.
Proof.
  intro m; do 12 (destruct m as [| m]; [intro; reflexivity |]); lia.
Qed.

Lemma rader13_mul_pow : forall q m,
  (q < 12)%nat -> (m < 12)%nat ->
  ((rader13_pow q * rader13_inv_pow m) mod 13)%nat = rader13_pow ((q + 12 - m) mod 12)%nat.
Proof.
  intros q m Hq Hm.
  unfold rader13_pow.
  rewrite (rader13_inv_eq_pow m Hm).
  unfold rader13_pow.
  rewrite <- (pow_mod_add 2 q ((12 - m) mod 12)%nat 13 ltac:(lia)).
  rewrite <- (pow_mod_2_mod12 (q + (12 - m) mod 12)%nat).
  f_equal.
  rewrite Nat.Div0.add_mod_idemp_r.
  replace (q + (12 - m))%nat with (q + 12 - m)%nat by lia; reflexivity.
Qed.

Lemma rader13_log_spec : forall x,
  (1 <= x < 13)%nat -> (rader13_log x < 12)%nat /\ rader13_pow (rader13_log x) = x.
Proof.
  intros x [Hlo Hhi]; destruct x as [| x]; [lia |].
  do 12 (destruct x as [| x]; [split; [cbn; lia | reflexivity] |]); lia.
Qed.

Lemma c_sum_rader13_perm : forall f : nat -> C,
  c_sum (fun m => f (rader13_inv_pow m)) 12 = c_sum (fun j => f (S j)) 12.
Proof.
  intro f.
  change (c_sum (fun m => f (rader13_inv_pow m)) 12) with
    (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add c_zero
      (f 1%nat)) (f 7%nat)) (f 10%nat)) (f 5%nat)) (f 9%nat)) (f 11%nat))
      (f 12%nat)) (f 6%nat)) (f 3%nat)) (f 8%nat)) (f 4%nat)) (f 2%nat)).
  change (c_sum (fun j => f (S j)) 12) with
    (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add (c_add c_zero
      (f 1%nat)) (f 2%nat)) (f 3%nat)) (f 4%nat)) (f 5%nat)) (f 6%nat))
      (f 7%nat)) (f 8%nat)) (f 9%nat)) (f 10%nat)) (f 11%nat)) (f 12%nat)).
  destruct (f 1%nat), (f 2%nat), (f 3%nat), (f 4%nat), (f 5%nat), (f 6%nat),
           (f 7%nat), (f 8%nat), (f 9%nat), (f 10%nat), (f 11%nat), (f 12%nat).
  unfold c_add, c_zero; cbn [fst snd]; f_equal; ring.
Qed.

Definition rader13_a (xs : list C) : list C :=
  map (fun m => nth (rader13_inv_pow m) xs c_zero) (seq 0 12).

Definition rader13_b : list C :=
  map (fun m => omega 13 (Z.of_nat (rader13_pow m))) (seq 0 12).

Definition rader13_conv (xs : list C) : list C :=
  let A := fft_mixed_4x3 (rader13_a xs) in
  let B := fft_mixed_4x3 rader13_b in
  let AB := map (fun k => c_mul (nth k A c_zero) (nth k B c_zero)) (seq 0 12) in
  map (fun q => idft_bin 12 AB q) (seq 0 12).

Definition rader_dft13 (xs : list C) : list C :=
  c_sum (fun n => nth n xs c_zero) 13 ::
  map (fun k => c_add (nth 0%nat xs c_zero)
                      (nth (rader13_log k) (rader13_conv xs) c_zero))
      (seq 1 12).

(** Exact Rader-13 DFT equivalence, coupled to the mixed-radix [4 x 3] FFT. *)
Theorem rader_dft13_eq_dft :
  forall (xs : list C),
    length xs = 13%nat ->
    rader_dft13 xs = dft xs.
Proof.
  intros xs Hlen.
  assert (Hla : length (rader13_a xs) = 12%nat)
    by (unfold rader13_a; rewrite length_map, length_seq; reflexivity).
  assert (Hlb : length rader13_b = 12%nat)
    by (unfold rader13_b; rewrite length_map, length_seq; reflexivity).
  apply (nth_ext _ _ c_zero c_zero).
  - unfold rader_dft13, dft; cbn [length]; rewrite !length_map, !length_seq, Hlen; reflexivity.
  - intros k Hk.
    unfold rader_dft13 in Hk; cbn [length] in Hk; rewrite length_map, length_seq in Hk.
    rewrite (nth_dft 13%nat xs k Hlen ltac:(lia)).
    destruct k as [| k'].
    + unfold rader_dft13, dft_bin; cbn [nth].
      apply c_sum_ext; intros n _.
      replace (0 * n)%nat with 0%nat by lia; change (Z.of_nat 0%nat) with 0%Z; rewrite omega_0.
      destruct (nth n xs c_zero); unfold c_mul, c_one; cbn [fst snd]; f_equal; ring.
    + assert (Hk_rng : (1 <= S k' < 13)%nat) by lia.
      unfold rader_dft13; cbn [nth].
      assert (Hseq : nth k' (map (fun k => c_add (nth 0%nat xs c_zero)
                                                 (nth (rader13_log k) (rader13_conv xs) c_zero))
                                 (seq 1 12)) c_zero =
                     c_add (nth 0%nat xs c_zero)
                           (nth (rader13_log (S k')) (rader13_conv xs) c_zero)).
      { assert (Hgen : forall (f : nat -> C) s M j, (j < M)%nat ->
          nth j (map f (seq s M)) c_zero = f (s + j)%nat).
        { clear; intros f s M; revert s; induction M as [| M' IH]; intros s j Hj; [lia |].
          destruct j as [| j']; cbn [seq map nth]; [f_equal; lia | rewrite (IH (S s) j' ltac:(lia)); f_equal; lia]. }
        exact (Hgen _ 1%nat 12%nat k' ltac:(lia)). }
      rewrite Hseq.
      destruct (rader13_log_spec (S k') Hk_rng) as [Hq_lt Hq_pow].
      set (q := rader13_log (S k')).
      unfold rader13_conv; rewrite (nth_map_seq _ c_zero 12%nat q Hq_lt).
      rewrite (fft_mixed_4x3_eq_dft (rader13_a xs) Hla).
      rewrite (fft_mixed_4x3_eq_dft rader13_b Hlb).
      assert (HAB : map (fun j => c_mul (nth j (dft (rader13_a xs)) c_zero)
                                        (nth j (dft rader13_b) c_zero)) (seq 0 12) =
                    map (fun j => c_mul (dft_bin 12 (rader13_a xs) j)
                                        (dft_bin 12 rader13_b j)) (seq 0 12)).
      { apply map_ext_in; intros j Hj; apply in_seq in Hj.
        rewrite (nth_dft 12%nat (rader13_a xs) j Hla ltac:(lia)).
        rewrite (nth_dft 12%nat rader13_b j Hlb ltac:(lia)); reflexivity. }
      rewrite HAB.
      rewrite (dft_cyclic_conv_exact 12%nat (rader13_a xs) rader13_b q ltac:(lia) Hla Hlb Hq_lt).
      unfold cyclic_conv_bin.
      rewrite c_sum_ext with (g := fun m =>
        c_mul (nth (rader13_inv_pow m) xs c_zero)
              (omega 13 (Z.of_nat (S k' * rader13_inv_pow m)))).
      * rewrite (c_sum_rader13_perm (fun n => c_mul (nth n xs c_zero) (omega 13 (Z.of_nat (S k' * n))))).
        unfold dft_bin.
        replace 13%nat with (1 + 12)%nat by lia.
        rewrite c_sum_add_range; cbn [c_sum Nat.add].
        replace (S k' * 0)%nat with 0%nat by lia; change (Z.of_nat 0%nat) with 0%Z; rewrite omega_0.
        set (S12 := c_sum (fun j => c_mul (nth (S j) xs c_zero) (omega 13 (Z.of_nat (S k' * S j)))) 12).
        destruct (nth 0%nat xs c_zero), S12;
          unfold c_add, c_mul, c_one, c_zero; cbn [fst snd]; f_equal; ring.
      * intros m Hm.
        unfold rader13_a, rader13_b.
        rewrite (nth_map_seq _ c_zero 12%nat m Hm).
        rewrite (nth_map_seq _ c_zero 12%nat ((q + 12 - m) mod 12)%nat (Nat.mod_upper_bound (q + 12 - m)%nat 12%nat ltac:(lia))).
        f_equal.
        rewrite (omega_mod_eq 13%nat (Z.of_nat (S k' * rader13_inv_pow m)) ltac:(lia)).
        rewrite <- (Nat2Z.inj_mod (S k' * rader13_inv_pow m) 13%nat).
        f_equal; f_equal.
        rewrite <- Hq_pow.
        exact (eq_sym (rader13_mul_pow q m Hq_lt Hm)).
Qed.

(** ========================================================================= *)
(** 3. RECURSIVE RADIX-13 FFT (N = 13^L)                                      *)
(** ========================================================================= *)

Definition fft_radix13 (L : nat) (xs : list C) : list C := fft_radix 13 L xs.

Fixpoint fft_radix13_rader (L : nat) (xs : list C) : list C :=
  match L with
  | O => [nth 0%nat xs c_zero]
  | S L' =>
      let M := Nat.pow 13 L' in
      let subs := map (fun j => fft_radix13_rader L' (polyphase 13 M j xs)) (seq 0 13) in
      let inner k := rader_dft13 (map (fun j =>
        c_mul (omega (13 * M)%nat (Z.of_nat (k * j)))
              (nth k (nth j subs []) c_zero)) (seq 0 13)) in
      let cols := map inner (seq 0 M) in
      flat_map (fun q => map (fun k => nth q (nth k cols []) c_zero) (seq 0 M)) (seq 0 13)
  end.

Theorem fft_radix13_eq_dft :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 13 L ->
    fft_radix13 L xs = dft xs.
Proof.
  intros L xs Hlen; exact (fft_radix_eq_dft 13 L xs ltac:(lia) Hlen).
Qed.

Theorem fft_radix13_rader_eq_dft :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 13 L ->
    fft_radix13_rader L xs = dft xs.
Proof.
  induction L as [| L' IH]; intros xs Hlen.
  - cbn [Nat.pow] in Hlen.
    destruct xs as [| x0 [| x1 xr]]; cbn [length] in Hlen; try discriminate.
    unfold fft_radix13_rader, dft, dft_bin; cbn [length seq map nth c_sum].
    rewrite omega_0; destruct x0; unfold c_add, c_mul, c_zero, c_one; cbn [fst snd]; do 2 f_equal; ring.
  - set (M := Nat.pow 13 L').
    assert (HM_pos : (1 <= M)%nat) by (unfold M; exact (nat_pow_pos 13 L' ltac:(lia))).
    assert (Hlen13 : length xs = (13 * M)%nat) by (rewrite Hlen; cbn [Nat.pow]; unfold M; reflexivity).
    assert (Hlp : forall j, length (polyphase 13 M j xs) = M)
      by (intro j; exact (length_polyphase 13 M j xs)).
    assert (Hfft_len : length (fft_radix13_rader (S L') xs) = (13 * M)%nat).
    { cbn [fft_radix13_rader]; fold M.
      rewrite length_flat_map_const with (M := M).
      - rewrite length_seq; reflexivity.
      - intros q _; rewrite length_map, length_seq; reflexivity. }
    apply (nth_ext _ _ c_zero c_zero).
    + rewrite Hfft_len; unfold dft; rewrite length_map, length_seq, Hlen13; reflexivity.
    + intros idx Hidx.
      rewrite Hfft_len in Hidx.
      assert (HM_ne : M <> 0%nat) by lia.
      set (q := Nat.div idx M).
      set (k := Nat.modulo idx M).
      assert (Hidx_eq : idx = (q * M + k)%nat)
        by (unfold q, k; rewrite (Nat.div_mod idx M HM_ne) at 1; lia).
      assert (Hq : (q < 13)%nat)
        by (unfold q; apply Nat.Div0.div_lt_upper_bound; rewrite Nat.mul_comm; exact Hidx).
      assert (Hk : (k < M)%nat)
        by (unfold k; apply Nat.mod_upper_bound; exact HM_ne).
      rewrite Hidx_eq.
      cbn [fft_radix13_rader]; fold M.
      rewrite nth_flat_map_seq with (M := M).
      * rewrite nth_map_seq by exact Hk.
        rewrite nth_map_seq by exact Hk.
        set (vec := map (fun j =>
          c_mul (omega (13 * M)%nat (Z.of_nat (k * j)))
                (nth k (nth j (map (fun j0 => fft_radix13_rader L' (polyphase 13 M j0 xs)) (seq 0 13)) []) c_zero))
          (seq 0 13)).
        assert (Hlv : length vec = 13%nat) by (unfold vec; rewrite length_map, length_seq; reflexivity).
        rewrite (rader_dft13_eq_dft vec Hlv).
        rewrite (nth_dft 13%nat vec q Hlv Hq).
        rewrite (nth_dft (13 * M)%nat xs (q * M + k)%nat Hlen13 ltac:(rewrite <- Hidx_eq; exact Hidx)).
        rewrite (cooley_tukey_radix_butterfly_exact 13 M xs q k ltac:(lia) HM_pos Hlen13 Hq Hk).
        unfold dft_bin; apply c_sum_ext; intros j Hj.
        unfold vec; rewrite nth_map_seq by exact Hj.
        rewrite nth_map_seq by exact Hj.
        rewrite (IH (polyphase 13 M j xs) (Hlp j)).
        rewrite (nth_dft M (polyphase 13 M j xs) k (Hlp j) Hk).
        rewrite (c_mul_comm _ (omega 13 (Z.of_nat (q * j)))); reflexivity.
      * intros i _; rewrite length_map, length_seq; reflexivity.
      * exact Hq.
      * exact Hk.
Qed.

Theorem fft_radix13_rader_eq_fft_radix13 :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 13 L ->
    fft_radix13_rader L xs = fft_radix13 L xs.
Proof.
  intros L xs Hlen.
  rewrite (fft_radix13_rader_eq_dft L xs Hlen).
  rewrite (fft_radix13_eq_dft L xs Hlen).
  reflexivity.
Qed.

Theorem fft_radix13_rader_parseval :
  forall (L : nat) (xs : list C),
    length xs = Nat.pow 13 L ->
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs) c_zero)) (Nat.pow 13 L) =
    INR (Nat.pow 13 L) * Rsum_nat (fun n => c_norm2 (nth n xs c_zero)) (Nat.pow 13 L).
Proof.
  intros L xs Hlen.
  rewrite (fft_radix13_rader_eq_fft_radix13 L xs Hlen).
  exact (fft_radix_parseval 13 L xs ltac:(lia) Hlen).
Qed.

Theorem fft_radix13_wavy_plane_prime_power_invariant :
  forall (L M : nat) (chi : nat -> cyl_val) (p : nat) (r th sg dt : R),
    is_dirichlet_cyl M chi ->
    is_prime_nat p ->
    chi p = cyl_finite r th ->
    let N := Nat.pow 13 L in
    let xs_untwisted := map (fun n => nat_cpow_neg p (sg, INR n * dt)) (seq 0 N) in
    let xs_twisted   := map (fun n => c_mul (cyl_decode (chi p))
                                            (nat_cpow_neg p (sg, INR n * dt))) (seq 0 N) in
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs_twisted) c_zero)) N =
      INR N * INR N * exp (- 2 * sg * ln (INR p)) /\
    Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs_twisted) c_zero)) N =
      Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs_untwisted) c_zero)) N.
Proof.
  intros L M chi p r th sg dt Hchi Hp Hcp N xs_untwisted xs_twisted.
  assert (Hlu : length xs_untwisted = N) by (unfold xs_untwisted; rewrite length_map, length_seq; reflexivity).
  assert (Hlt : length xs_twisted = N) by (unfold xs_twisted; rewrite length_map, length_seq; reflexivity).
  assert (Hsum_val : forall (f : nat -> C),
    (forall n, (n < N)%nat -> c_norm2 (f n) = exp (- 2 * sg * ln (INR p))) ->
    Rsum_nat (fun n => c_norm2 (f n)) N = INR N * exp (- 2 * sg * ln (INR p))).
  { intros f Hf.
    assert (Hgen : forall K, (K <= N)%nat ->
      Rsum_nat (fun n => c_norm2 (f n)) K = INR K * exp (- 2 * sg * ln (INR p))).
    { induction K as [| k IH]; intro HK; cbn [Rsum_nat]; [cbn [INR]; ring |].
      rewrite (IH ltac:(lia)), (Hf k ltac:(lia)), S_INR; ring. }
    exact (Hgen N (le_n N)). }
  assert (Htw_e : Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs_twisted) c_zero)) N =
                  INR N * INR N * exp (- 2 * sg * ln (INR p))).
  { unfold N; rewrite (fft_radix13_rader_parseval L xs_twisted Hlt); fold N.
    rewrite Hsum_val; [ring |].
    intros n Hn; unfold xs_twisted; rewrite nth_map_seq by exact Hn.
    pose proof (char_phase_absorption_exact M chi p (sg, INR n * dt) Hchi Hp) as Habs.
    rewrite Hcp in Habs; destruct Habs as [_ [_ [_ [Hmul [_ _]]]]].
    rewrite Hcp, Hmul, <- c_abs_sq, nat_cpow_neg_abs; cbn [fst]; rewrite <- exp_plus; f_equal; ring. }
  assert (Hun_e : Rsum_nat (fun k => c_norm2 (nth k (fft_radix13_rader L xs_untwisted) c_zero)) N =
                  INR N * INR N * exp (- 2 * sg * ln (INR p))).
  { unfold N; rewrite (fft_radix13_rader_parseval L xs_untwisted Hlu); fold N.
    rewrite Hsum_val; [ring |].
    intros n Hn; unfold xs_untwisted; rewrite nth_map_seq by exact Hn.
    rewrite <- c_abs_sq, nat_cpow_neg_abs; cbn [fst]; rewrite <- exp_plus; f_equal; ring. }
  split; [exact Htw_e | lra].
Qed.
