(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P125d9_GraySpiralPrimeCF.v — Exact Euler Continued Fraction for the
 *   Petersson Prime Margin, 1D Gray Spiral Bit-Parity Global Sign Cancellation,
 *   and Exact Phase-Discrepancy Equivalence to ERH.
 *
 *  Scope (explicit and mathematically honest):
 *    1. Unconditional ([euler_cf_sum_exact], [petersson_margin_cf_sum_exact]):
 *       sums the single-prime Petersson margin [2*sqrt(p) - |a_p| >= 1/(4*sqrt p)]
 *       from [P125d6] **exactly** as a generalized Euler continued fraction via
 *       [N13b_RamanujanCFLine] ([gcf_p], [gcf_q]).
 *    2. Unconditional ([gray_spiral_parity_telescopes],
 *       [gray_spiral_parity_is_odd_and_1bit], [gray_spiral_alt_cf_cancel],
 *       [gray_spiral_petersson_cf_and_cyl]):
 *       on the [N07_ComplexLine] / [N04_GrayLine] 1D Gray spiral, the [W]-bit
 *       XOR parity of [gray_encode w] telescopes to [Z.odd w] and flips on every
 *       1-bit spiral step. Weighting the Petersson margin floor [1/(4*sqrt p)]
 *       by this Gray-spiral alternating parity yields a positive-numerator Euler
 *       CF with **unconditional global sign cancellation**
 *         [|S n - S m| <= 1 / (4 * sqrt (INR p_m))]  (genuine [O(p_m^{-1/2})])
 *       and concrete [SiegelLowerCyl] + [PeterssonUpperCyl] supplies at growing
 *       lever [sqrt (INR p_m)] and constant budget [1/4].
 *    3. Exact equivalence ([gray_spiral_discrepancy_iff_pp_wedge]):
 *       given any Gray-spiral CF tail [G] with unconditional [O(X^(beta - 1))]
 *       decay, [pp_wedge_hyp] (and [Hdec_beta_prop] for [0 < beta < 1]) is
 *       strictly [<->] equivalent to bounding the phase discrepancy
 *         [|pp_prime_rem_cyl - G X| <= O_eps(X^(beta - 1 + eps))].
 *       Because the Gray-spiral parity is deterministic ([+1, -1, +1, -1, ...])
 *       whereas the arithmetic Dirichlet signs in [pp_prime_rem_cyl] vary
 *       irregularly across primes, closing this discrepancy at [beta < 1]
 *       remains open.
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [vm_compute], zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Bool List Reals Lra Lia.
From SBP Require Import N04_GrayLine
                        N05_ContinuousLine
                        N07_ComplexLine
                        N13b_RamanujanCFLine
                        N15_VonMangoldtLine
                        P00C_Integers
                        P00D_GrayAdder
                        P01_BaseVariantCylinder
                        P02b_PrimePositionCylinder
                        P03a_SiegelBoundCylinder
                        P03b_PeterssonBoundCylinder
                        P85n1_PrimeAbelCancel
                        P87ap4c_BetaAbelCont
                        P87ar_PrimeCylinderSum
                        P125d6_PeterssonSqrtWedge
                        P125d8_PeterssonUpperCylSupply.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. EXACT EULER CF SUMMATION & THE PETERSSON PRIME MARGIN                  *)
(** ========================================================================= *)

Definition euler_cf_a (u : nat -> R) (k : nat) : R :=
  match k with
  | O => 0
  | S O => u 1%nat
  | S (S _ as m) => - (u (S m) / u m)
  end.

Definition euler_cf_b (u : nat -> R) (k : nat) : R :=
  match k with
  | O => 0
  | S O => 1
  | S (S _ as m) => 1 + u (S m) / u m
  end.

Theorem euler_cf_sum_exact :
  forall (u : nat -> R) (k : nat),
    (forall j : nat, (1 <= j <= k)%nat -> u j <> 0) ->
    gcf_q (euler_cf_a u) (euler_cf_b u) k = 1 /\
    gcf_p (euler_cf_a u) (euler_cf_b u) k = Rsum_l (map u (seq 1 k)) /\
    gcf_p (euler_cf_a u) (euler_cf_b u) k / gcf_q (euler_cf_a u) (euler_cf_b u) k =
      Rsum_l (map u (seq 1 k)).
Proof.
  intros u k Hnz.
  assert (Hinv : forall n : nat,
    (forall j : nat, (1 <= j <= n)%nat -> u j <> 0) ->
    gcf_q (euler_cf_a u) (euler_cf_b u) n = 1 /\
    gcf_p (euler_cf_a u) (euler_cf_b u) n = Rsum_l (map u (seq 1 n)) /\
    (forall m : nat, n = S m ->
      gcf_q (euler_cf_a u) (euler_cf_b u) m = 1 /\
      gcf_p (euler_cf_a u) (euler_cf_b u) m = Rsum_l (map u (seq 1 m)))).
  { induction n as [| n' IH].
    - intros _; split; [cbn [gcf_q]; reflexivity |].
      split; [cbn [gcf_p euler_cf_b seq map Rsum_l]; ring |].
      intros m Hm; discriminate.
    - intro Hn.
      destruct (IH (fun j Hj => Hn j ltac:(lia))) as [Hq' [Hp' Hprev]].
      destruct n' as [| m].
      + split; [cbn [gcf_q euler_cf_b]; reflexivity |].
        split; [cbn [gcf_p euler_cf_a euler_cf_b seq map Rsum_l]; ring |].
        intros m0 Hm0; inversion Hm0; subst.
        split; [exact Hq' | exact Hp'].
      + destruct (Hprev m eq_refl) as [Hq_m Hp_m].
        assert (Hnz_m : u (S m) <> 0) by (apply Hn; lia).
        assert (Hq_SS : gcf_q (euler_cf_a u) (euler_cf_b u) (S (S m)) = 1).
        { change (gcf_q (euler_cf_a u) (euler_cf_b u) (S (S m)))
            with (euler_cf_b u (S (S m)) * gcf_q (euler_cf_a u) (euler_cf_b u) (S m) +
                  euler_cf_a u (S (S m)) * gcf_q (euler_cf_a u) (euler_cf_b u) m).
          rewrite Hq', Hq_m.
          unfold euler_cf_a, euler_cf_b. ring. }
        assert (Hp_SS : gcf_p (euler_cf_a u) (euler_cf_b u) (S (S m)) =
                        Rsum_l (map u (seq 1 (S (S m))))).
        { change (gcf_p (euler_cf_a u) (euler_cf_b u) (S (S m)))
            with (euler_cf_b u (S (S m)) * gcf_p (euler_cf_a u) (euler_cf_b u) (S m) +
                  euler_cf_a u (S (S m)) * gcf_p (euler_cf_a u) (euler_cf_b u) m).
          rewrite Hp', Hp_m.
          replace (seq 1 (S m)) with (seq 1 m ++ [S m])%list
            by (rewrite (seq_S m 1); f_equal; f_equal; lia).
          replace (seq 1 (S (S m))) with (seq 1 m ++ [S m; S (S m)])%list
            by (rewrite (seq_S (S m) 1), (seq_S m 1), <- app_assoc; cbn [app];
                f_equal; f_equal; lia).
          rewrite !map_app, !Rsum_l_app; cbn [map Rsum_l].
          unfold euler_cf_a, euler_cf_b.
          field; exact Hnz_m. }
        split; [exact Hq_SS |].
        split; [exact Hp_SS |].
        intros m0 Hm0; inversion Hm0; subst.
        split; [exact Hq' | exact Hp']. }
  destruct (Hinv k Hnz) as [Hq [Hp _]].
  split; [exact Hq | split; [exact Hp |]].
  rewrite Hq, Hp; field.
Qed.

Lemma Rsum_l_map_seq_nth :
  forall (d : nat) (f : nat -> R) (l : list nat) (start : nat),
    Rsum_l (map (fun k => f (nth (k - start) l d)) (seq start (length l))) =
    Rsum_l (map f l).
Proof.
  intros d f l; induction l as [| x rest IH]; intros start; simpl.
  - reflexivity.
  - rewrite Nat.sub_diag; simpl.
    f_equal.
    rewrite <- (IH (S start)).
    apply Rsum_l_map_ext; intros k Hk.
    apply in_seq in Hk.
    replace (k - start)%nat with (S (k - S start))%nat by lia.
    reflexivity.
Qed.

Definition pet_margin_term (lnB : R) (a : nat -> Z) (ps : list nat) (k : nat) : R :=
  let p := nth (k - 1) ps 2%nat in
  bvcyl_inv_rho (pp_cyl lnB p) * (2 * sqrt (INR p) - Rabs (IZR (a p))).

Theorem petersson_margin_cf_sum_exact :
  forall (lnB : R) (a : nat -> Z) (X : nat),
    lnB <> 0 ->
    (1 <= X)%nat ->
    (forall p : nat, In p (primes_up_to X) -> Rabs (IZR (a p)) <= 2 * sqrt (INR p)) ->
    let ps := primes_up_to X in
    let N := length ps in
    let u := pet_margin_term lnB a ps in
    (forall j : nat, (1 <= j <= N)%nat ->
       0 < bvcyl_inv_rho (pp_cyl lnB (nth (j - 1) ps 2%nat)) /
             (4 * sqrt (INR (nth (j - 1) ps 2%nat))) /\
       bvcyl_inv_rho (pp_cyl lnB (nth (j - 1) ps 2%nat)) /
         (4 * sqrt (INR (nth (j - 1) ps 2%nat))) <= u j) /\
    gcf_q (euler_cf_a u) (euler_cf_b u) N = 1 /\
    gcf_p (euler_cf_a u) (euler_cf_b u) N / gcf_q (euler_cf_a u) (euler_cf_b u) N =
      pp_petersson_margin_sum lnB a X /\
    pp_theta_cyl lnB X / (4 * sqrt (INR X)) <=
      gcf_p (euler_cf_a u) (euler_cf_b u) N / gcf_q (euler_cf_a u) (euler_cf_b u) N.
Proof.
  intros lnB a X HlnB HX Hbd ps N u.
  destruct (pp_petersson_margin_sum_lower_theta lnB lnB a X HlnB HlnB HX Hbd)
    as [_ [Hgap Hlow]].
  assert (Hln2_pos : 0 < ln 2).
  { rewrite <- ln_1; apply ln_increasing; lra. }
  assert (Hterm : forall j : nat, (1 <= j <= N)%nat ->
    0 < bvcyl_inv_rho (pp_cyl lnB (nth (j - 1) ps 2%nat)) /
          (4 * sqrt (INR (nth (j - 1) ps 2%nat))) /\
    bvcyl_inv_rho (pp_cyl lnB (nth (j - 1) ps 2%nat)) /
      (4 * sqrt (INR (nth (j - 1) ps 2%nat))) <= u j).
  { intros j [Hj1 HjN].
    set (p := nth (j - 1) ps 2%nat).
    assert (Hin : In p ps) by (apply nth_In; unfold N in HjN; lia).
    destruct (primes_up_to_all_prime X p Hin) as [[Hp2 _] _].
    destruct (Hgap p Hin) as [_ Hm_p].
    assert (Hp_pos : 0 < INR p) by (apply lt_0_INR; lia).
    assert (Hsp_pos : 0 < sqrt (INR p)) by (apply sqrt_lt_R0; exact Hp_pos).
    assert (Hln_eq : bvcyl_inv_rho (pp_cyl lnB p) = ln (INR p))
      by exact (pp_inv_rho_eq_ln lnB p HlnB).
    assert (Hln_pos : 0 < bvcyl_inv_rho (pp_cyl lnB p)).
    { rewrite Hln_eq.
      apply Rlt_le_trans with (ln 2); [exact Hln2_pos |].
      destruct (Nat.eq_dec p 2) as [-> | Hne].
      - replace (INR 2) with 2 by (cbn [INR]; lra); lra.
      - left; apply ln_increasing; [lra |].
        replace 2 with (INR 2) by (cbn [INR]; lra); apply lt_INR; lia. }
    split.
    - unfold Rdiv; apply Rmult_lt_0_compat;
        [exact Hln_pos | apply Rinv_0_lt_compat; lra].
    - unfold u, pet_margin_term; fold p; unfold Rdiv.
      apply Rmult_le_compat_l; [lra | exact Hm_p]. }
  assert (Hnz : forall j : nat, (1 <= j <= N)%nat -> u j <> 0).
  { intros j Hj; destruct (Hterm j Hj) as [Hp Hle]; lra. }
  destruct (euler_cf_sum_exact u N Hnz) as [Hq [_ Hdiv]].
  assert (Hsum_eq : Rsum_l (map u (seq 1 N)) = pp_petersson_margin_sum lnB a X).
  { unfold u, pet_margin_term, pp_petersson_margin_sum, N.
    exact (Rsum_l_map_seq_nth 2%nat
             (fun p => bvcyl_inv_rho (pp_cyl lnB p) * (2 * sqrt (INR p) - Rabs (IZR (a p))))
             ps 1%nat). }
  rewrite Hsum_eq in Hdiv.
  split; [exact Hterm |].
  split; [exact Hq |].
  split; [exact Hdiv |].
  rewrite Hdiv; exact Hlow.
Qed.

(** ========================================================================= *)
(** 2. 1D GRAY SPIRAL BIT-PARITY TELESCOPING & GLOBAL SIGN CANCELLATION       *)
(** ========================================================================= *)

Fixpoint z_bit_parity (W : nat) (x : Z) : bool :=
  match W with
  | O => false
  | S W' => xorb (Z.testbit x (Z.of_nat W')) (z_bit_parity W' x)
  end.

Definition gray_spiral_sign (k : nat) : R :=
  if Z.odd (Z.of_nat k) then - 1 else 1.

Theorem gray_spiral_parity_telescopes :
  forall (W : nat) (w : Z),
    (0 <= w)%Z ->
    z_bit_parity W (gray_encode w) = xorb (Z.testbit w (Z.of_nat W)) (Z.testbit w 0%Z).
Proof.
  intros W w Hw; induction W as [| W' IH].
  - cbn [z_bit_parity Z.of_nat]; destruct (Z.testbit w 0%Z); reflexivity.
  - cbn [z_bit_parity]; rewrite IH.
    unfold gray_encode; rewrite Z.lxor_spec, Z.shiftr_spec by lia.
    replace (Z.of_nat W' + 1)%Z with (Z.of_nat (S W')) by lia.
    destruct (Z.testbit w (Z.of_nat W')), (Z.testbit w (Z.of_nat (S W'))), (Z.testbit w 0%Z);
      reflexivity.
Qed.

Theorem gray_spiral_parity_is_odd_and_1bit :
  forall (W : nat) (w : Z),
    (0 <= w < 2 ^ Z.of_nat W)%Z ->
    z_bit_parity W (gray_encode w) = Z.odd w /\
    (let d := Z.lxor (gray_encode w) (gray_encode (w + 1)) in
       d <> 0%Z /\ Z.land d (d - 1) = 0%Z) /\
    z_bit_parity (S W) (gray_encode (w + 1)) = negb (z_bit_parity W (gray_encode w)).
Proof.
  intros W w Hw.
  assert (Hpar_w : z_bit_parity W (gray_encode w) = Z.odd w).
  { rewrite (gray_spiral_parity_telescopes W w ltac:(lia)).
    rewrite (testbit_high_0 (Z.of_nat W) w (Z.of_nat W) ltac:(lia) Hw ltac:(lia)).
    rewrite Z.bit0_odd; destruct (Z.odd w); reflexivity. }
  assert (Hw1_rng : (0 <= w + 1 < 2 ^ Z.of_nat (S W))%Z).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; lia. }
  assert (Hpar_w1 : z_bit_parity (S W) (gray_encode (w + 1)) = Z.odd (w + 1)).
  { rewrite (gray_spiral_parity_telescopes (S W) (w + 1) ltac:(lia)).
    rewrite (testbit_high_0 (Z.of_nat (S W)) (w + 1) (Z.of_nat (S W)) ltac:(lia) Hw1_rng ltac:(lia)).
    rewrite Z.bit0_odd; destruct (Z.odd (w + 1)); reflexivity. }
  split; [exact Hpar_w |].
  split; [exact (cx_gray_1bit_spiral_step w ltac:(lia)) |].
  rewrite Hpar_w1, Hpar_w, Z.odd_add, Z.odd_1.
  destruct (Z.odd w); reflexivity.
Qed.

Lemma gray_spiral_sign_succ :
  forall m : nat, gray_spiral_sign (S m) = - gray_spiral_sign m.
Proof.
  intro m; unfold gray_spiral_sign.
  rewrite Nat2Z.inj_succ, Z.odd_succ, <- Z.negb_odd.
  destruct (Z.odd (Z.of_nat m)); simpl; ring.
Qed.

Lemma Rabs_gray_spiral_sign :
  forall m : nat, Rabs (gray_spiral_sign m) = 1.
Proof.
  intro m; unfold gray_spiral_sign.
  destruct (Z.odd (Z.of_nat m)); unfold Rabs; destruct Rcase_abs; lra.
Qed.

Fixpoint alt_sum_list (l : list R) : R :=
  match l with
  | [] => 0
  | x :: rest => x - alt_sum_list rest
  end.

Fixpoint list_noninc_R (l : list R) : Prop :=
  match l with
  | [] => True
  | [_] => True
  | x :: (y :: _) as rest => y <= x /\ list_noninc_R rest
  end.

Lemma alt_sum_list_leibniz :
  forall l : list R,
    Forall (fun x => 0 <= x) l ->
    list_noninc_R l ->
    0 <= alt_sum_list l /\
    match l with
    | [] => True
    | x :: _ => alt_sum_list l <= x
    end.
Proof.
  induction l as [| x rest IH]; intros Hall Hni.
  - cbn [alt_sum_list]; split; [lra | exact I].
  - inversion Hall as [| ? ? Hx Hrest]; subst.
    destruct rest as [| y ys].
    + cbn [alt_sum_list]; lra.
    + destruct Hni as [Hyx Hni'].
      destruct (IH Hrest Hni') as [Hlo Hhi].
      cbn [alt_sum_list] in *; lra.
Qed.

Lemma Rsum_l_gray_signed_eq_alt :
  forall (u : nat -> R) (len m : nat),
    Rsum_l (map (fun j => gray_spiral_sign (j - 1) * u j) (seq (S m) len)) =
    gray_spiral_sign m * alt_sum_list (map u (seq (S m) len)).
Proof.
  intros u len; induction len as [| k IH]; intros m; cbn [seq map Rsum_l alt_sum_list].
  - ring.
  - replace (S m - 1)%nat with m by lia.
    rewrite IH, gray_spiral_sign_succ; ring.
Qed.

Lemma list_noninc_R_map_seq :
  forall (u : nat -> R) (len start : nat),
    (forall j : nat, (start <= j < start + len - 1)%nat -> u (S j) <= u j) ->
    list_noninc_R (map u (seq start len)).
Proof.
  intros u len; induction len as [| k IH]; intros start Hdec.
  - exact I.
  - destruct k as [| k']; [exact I |].
    cbn [seq map list_noninc_R].
    split.
    + apply Hdec; lia.
    + apply IH; intros j Hj; apply Hdec; lia.
Qed.

Theorem gray_spiral_alt_cf_cancel :
  forall (u : nat -> R) (N : nat),
    (forall j : nat, (1 <= j <= N)%nat -> 0 < u j) ->
    (forall j : nat, (1 <= j < N)%nat -> u (S j) <= u j) ->
    let v := fun j : nat => gray_spiral_sign (j - 1) * u j in
    let S_cf := fun k : nat => gcf_p (euler_cf_a v) (euler_cf_b v) k /
                               gcf_q (euler_cf_a v) (euler_cf_b v) k in
    (forall j : nat, (2 <= j <= N)%nat ->
       euler_cf_a v j = u j / u (j - 1)%nat /\
       0 < euler_cf_a v j /\
       euler_cf_b v j = 1 - u j / u (j - 1)%nat /\
       0 <= euler_cf_b v j) /\
    (forall k : nat, (k <= N)%nat ->
       gcf_q (euler_cf_a v) (euler_cf_b v) k = 1 /\
       S_cf k = Rsum_l (map v (seq 1 k))) /\
    (forall m n : nat, (m < n <= N)%nat ->
       Rabs (S_cf n - S_cf m) <= u (S m)).
Proof.
  intros u N Hpos Hdec v S_cf.
  assert (Hnz : forall j : nat, (1 <= j <= N)%nat -> v j <> 0).
  { intros j Hj; unfold v.
    pose proof (Hpos j Hj).
    intro Hz.
    assert (Habs0 : Rabs (gray_spiral_sign (j - 1) * u j) = 0)
      by (rewrite Hz, Rabs_R0; reflexivity).
    rewrite Rabs_mult, (Rabs_gray_spiral_sign (j - 1)), Rmult_1_l,
            (Rabs_pos_eq (u j) ltac:(lra)) in Habs0; lra. }
  assert (Hcf_coeff : forall j : nat, (2 <= j <= N)%nat ->
    euler_cf_a v j = u j / u (j - 1)%nat /\
    0 < euler_cf_a v j /\
    euler_cf_b v j = 1 - u j / u (j - 1)%nat /\
    0 <= euler_cf_b v j).
  { intros j [Hj2 HjN].
    destruct j as [| [| j']]; [lia | lia |].
    replace (S (S j') - 1)%nat with (S j') by lia.
    replace (S j' - 1)%nat with j' by lia.
    assert (Hu1 : 0 < u (S j')) by (apply Hpos; lia).
    assert (Hu2 : 0 < u (S (S j'))) by (apply Hpos; lia).
    assert (Hle : u (S (S j')) <= u (S j')) by (apply Hdec; lia).
    assert (Hratio : - (v (S (S j')) / v (S j')) = u (S (S j')) / u (S j')).
    { unfold v; replace (S (S j') - 1)%nat with (S j') by lia;
      replace (S j' - 1)%nat with j' by lia.
      rewrite gray_spiral_sign_succ.
      assert (Hgs : gray_spiral_sign j' <> 0).
      { intro Hz; pose proof (Rabs_gray_spiral_sign j'); rewrite Hz, Rabs_R0 in *; lra. }
      field; split; lra. }
    assert (Ha : euler_cf_a v (S (S j')) = u (S (S j')) / u (S j')) by (cbn [euler_cf_a]; exact Hratio).
    assert (Hb : euler_cf_b v (S (S j')) = 1 - u (S (S j')) / u (S j'))
      by (cbn [euler_cf_b]; lra).
    split; [exact Ha |].
    split; [rewrite Ha; unfold Rdiv; apply Rmult_lt_0_compat; [exact Hu2 | apply Rinv_0_lt_compat; exact Hu1] |].
    split; [exact Hb |].
    rewrite Hb; unfold Rdiv.
    apply Rmult_le_compat_r with (r := / u (S j')) in Hle; [| left; apply Rinv_0_lt_compat; exact Hu1].
    replace (u (S j') * / u (S j')) with 1 in Hle by (field; lra); lra. }
  assert (Hsum : forall k : nat, (k <= N)%nat ->
    gcf_q (euler_cf_a v) (euler_cf_b v) k = 1 /\
    S_cf k = Rsum_l (map v (seq 1 k))).
  { intros k Hk.
    destruct (euler_cf_sum_exact v k (fun j Hj => Hnz j ltac:(lia))) as [Hq [_ Hdiv]].
    exact (conj Hq Hdiv). }
  assert (Hcancel : forall m n : nat, (m < n <= N)%nat ->
    Rabs (S_cf n - S_cf m) <= u (S m)).
  { intros m n [Hmn HnN].
    rewrite (proj2 (Hsum n HnN)), (proj2 (Hsum m ltac:(lia))).
    replace (seq 1 n) with (seq 1 m ++ seq (S m) (n - m))%list
      by (replace (S m) with (1 + m)%nat by lia;
          rewrite <- seq_app; f_equal; lia).
    rewrite map_app, Rsum_l_app.
    replace (Rsum_l (map v (seq 1 m)) + Rsum_l (map v (seq (S m) (n - m))) -
             Rsum_l (map v (seq 1 m)))
      with (Rsum_l (map v (seq (S m) (n - m)))) by ring.
    unfold v; rewrite Rsum_l_gray_signed_eq_alt.
    rewrite Rabs_mult, Rabs_gray_spiral_sign, Rmult_1_l.
    assert (Hall : Forall (fun x => 0 <= x) (map u (seq (S m) (n - m)))).
    { apply Forall_forall; intros x Hx; apply in_map_iff in Hx as [j [<- Hj]].
      apply in_seq in Hj; left; apply Hpos; lia. }
    assert (Hni : list_noninc_R (map u (seq (S m) (n - m)))).
    { apply list_noninc_R_map_seq; intros j Hj; apply Hdec; lia. }
    destruct (alt_sum_list_leibniz (map u (seq (S m) (n - m))) Hall Hni) as [Hlo Hhi].
    rewrite (Rabs_pos_eq _ Hlo).
    replace (n - m)%nat with (S (n - m - 1))%nat in * by lia.
    cbn [seq map] in *; exact Hhi. }
  exact (conj Hcf_coeff (conj Hsum Hcancel)).
Qed.

(** Adjacent strict-increase helper for [list_strict_inc]. *)
Lemma list_strict_inc_nth_step :
  forall (d : nat) (l : list nat) (i : nat),
    list_strict_inc l = true ->
    (S i < length l)%nat ->
    (nth i l d < nth (S i) l d)%nat.
Proof.
  intros d l; induction l as [| x rest IH]; intros i Hinc Hlen; [simpl in Hlen; lia |].
  destruct rest as [| y ys]; [simpl in Hlen; lia |].
  cbn [list_strict_inc] in Hinc; apply andb_prop in Hinc as [Hxy Hrest].
  destruct i as [| i'].
  - cbn [nth]; apply Nat.ltb_lt; exact Hxy.
  - cbn [length] in Hlen.
    apply (IH i' Hrest).
    cbn [length]; lia.
Qed.

Definition pet_floor_term (ps : list nat) (k : nat) : R :=
  / (4 * sqrt (INR (nth (k - 1) ps 2%nat))).

Theorem gray_spiral_petersson_cf_and_cyl :
  forall (X m n : nat),
    let ps := primes_up_to X in
    (m < n <= length ps)%nat ->
    let v := fun j : nat => gray_spiral_sign (j - 1) * pet_floor_term ps j in
    let S_cf := fun k : nat => gcf_p (euler_cf_a v) (euler_cf_b v) k /
                               gcf_q (euler_cf_a v) (euler_cf_b v) k in
    let p_m := nth m ps 2%nat in
    Rabs (S_cf n - S_cf m) <= / (4 * sqrt (INR p_m)) /\
    exists (diag off_diag : R),
      SiegelLowerCyl unit (fun _ => exp 1) Rabs (fun _ H => / Rabs H)
                     0 0 0 1 0 /\
      PeterssonUpperCyl 0 0 0 1 (sqrt (INR p_m)) (Rabs (S_cf n - S_cf m)) (1 / 4) diag off_diag /\
      0 < diag / 2 /\
      diag / 2 <= diag + off_diag.
Proof.
  intros X m n ps [Hmn HnN] v S_cf p_m.
  assert (Hinc : list_strict_inc ps = true) by apply primes_up_to_strict_inc.
  assert (Hpos : forall j : nat, (1 <= j <= length ps)%nat -> 0 < pet_floor_term ps j).
  { intros j [Hj1 HjN]; unfold pet_floor_term.
    assert (Hin : In (nth (j - 1) ps 2%nat) ps) by (apply nth_In; lia).
    destruct (primes_up_to_all_prime X (nth (j - 1) ps 2%nat) Hin) as [[Hp2 _] _].
    apply Rinv_0_lt_compat.
    pose proof (sqrt_lt_R0 (INR (nth (j - 1) ps 2%nat)) (lt_0_INR (nth (j - 1) ps 2%nat) ltac:(lia))); lra. }
  assert (Hdec : forall j : nat, (1 <= j < length ps)%nat ->
    pet_floor_term ps (S j) <= pet_floor_term ps j).
  { intros j [Hj1 HjN]; unfold pet_floor_term.
    replace (S j - 1)%nat with j by lia.
    set (i := (j - 1)%nat).
    change (j - 1)%nat with i.
    assert (Hji : j = S i) by (unfold i; lia).
    assert (Hlt : (nth i ps 2%nat < nth (S i) ps 2%nat)%nat)
      by (apply list_strict_inc_nth_step; [exact Hinc | lia]).
    assert (Hin : In (nth i ps 2%nat) ps) by (apply nth_In; lia).
    destruct (primes_up_to_all_prime X (nth i ps 2%nat) Hin) as [[Hp2 _] _].
    rewrite Hji.
    apply Rinv_le_contravar.
    - pose proof (sqrt_lt_R0 (INR (nth i ps 2%nat)) (lt_0_INR (nth i ps 2%nat) ltac:(lia))); lra.
    - pose proof (sqrt_le_1_alt (INR (nth i ps 2%nat)) (INR (nth (S i) ps 2%nat))
                    (le_INR (nth i ps 2%nat) (nth (S i) ps 2%nat) ltac:(lia))); lra. }
  destruct (gray_spiral_alt_cf_cancel (pet_floor_term ps) (length ps) Hpos Hdec)
    as [_ [_ Hcancel]].
  assert (Hbd : Rabs (S_cf n - S_cf m) <= / (4 * sqrt (INR p_m))).
  { pose proof (Hcancel m n (conj Hmn HnN)) as Hc.
    unfold pet_floor_term in Hc; replace (S m - 1)%nat with m in Hc by lia.
    exact Hc. }
  assert (Hin_m : In p_m ps) by (apply nth_In; lia).
  destruct (primes_up_to_all_prime X p_m Hin_m) as [[Hpm2 _] _].
  assert (Hsp_pos : 0 < sqrt (INR p_m))
    by (apply sqrt_lt_R0, lt_0_INR; lia).
  split; [exact Hbd |].
  apply petersson_siegel_supply_from_bound; [exact Hsp_pos |].
  apply Rmult_le_compat_l with (r := sqrt (INR p_m)) in Hbd; [| lra].
  replace (sqrt (INR p_m) * / (4 * sqrt (INR p_m))) with (1 / 4) in Hbd by (field; lra).
  exact Hbd.
Qed.

(** ========================================================================= *)
(** 3. EXACT GRAY-SPIRAL-TO-ERH PHASE-DISCREPANCY EQUIVALENCE                 *)
(** ========================================================================= *)

Definition pp_gray_discrepancy_bound
    (lnB : R) (q_n : nat) (phi_q c_q beta : R) (G : nat -> R) : Prop :=
  forall eps : R, 0 < eps ->
    exists C0 : R, 0 <= C0 /\
      forall X : nat, (1 <= X)%nat ->
        Rabs (pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q - G X) <=
          C0 * exp ((beta - 1 + eps) * bvcyl_inv_rho (pp_cyl lnB X)).

Theorem gray_spiral_discrepancy_iff_pp_wedge :
  forall (lnB : R) (q_n : nat) (phi_q c_q beta C_G : R) (G : nat -> R),
    lnB <> 0 ->
    0 <= C_G ->
    (forall X : nat, (1 <= X)%nat ->
       Rabs (G X) <= C_G * exp ((beta - 1) * bvcyl_inv_rho (pp_cyl lnB X))) ->
    (pp_gray_discrepancy_bound lnB q_n phi_q c_q beta G <->
     pp_wedge_hyp lnB q_n phi_q c_q beta) /\
    (0 < phi_q -> 0 < beta < 1 ->
       (pp_gray_discrepancy_bound lnB q_n phi_q c_q beta G <->
        Hdec_beta_prop q_n phi_q c_q beta)).
Proof.
  intros lnB q_n phi_q c_q beta C_G G HlnB HCG HG.
  assert (Hexp_mono : forall (eps : R) (X : nat),
    0 < eps -> (1 <= X)%nat ->
    exp ((beta - 1) * bvcyl_inv_rho (pp_cyl lnB X)) <=
    exp ((beta - 1 + eps) * bvcyl_inv_rho (pp_cyl lnB X))).
  { intros eps X Heps HX.
    rewrite (pp_inv_rho_eq_ln lnB X HlnB).
    assert (HL_nn : 0 <= ln (INR X)).
    { rewrite <- ln_1.
      destruct (Nat.eq_dec X 1) as [-> | Hne].
      - cbn [INR]; lra.
      - left; apply ln_increasing; [lra | exact (lt_INR 1 X ltac:(lia))]. }
    destruct (Rle_lt_or_eq_dec _ _ HL_nn) as [HL_pos | HL0].
    - left; apply exp_increasing; nra.
    - rewrite <- HL0; right; f_equal; ring. }
  assert (Hcan_iff : pp_gray_discrepancy_bound lnB q_n phi_q c_q beta G <->
                     pp_sum_beta_cancel lnB q_n phi_q c_q beta).
  { split; intros H eps Heps; destruct (H eps Heps) as [C0 [HC0 Hbd]];
      exists (C0 + C_G); split; try lra; intros X HX.
    - pose proof (Hbd X HX) as H1.
      pose proof (HG X HX) as H2.
      pose proof (Hexp_mono eps X Heps HX) as Hm.
      set (rem := pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q) in *.
      replace rem with ((rem - G X) + G X) by ring.
      eapply Rle_trans; [apply Rabs_triang | nra].
    - pose proof (Hbd X HX) as H1.
      pose proof (HG X HX) as H2.
      pose proof (Hexp_mono eps X Heps HX) as Hm.
      set (rem := pp_prime_rem_cyl lnB 1%Z q_n X phi_q c_q) in *.
      replace (rem - G X) with (rem + - G X) by ring.
      eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; nra]. }
  pose proof (pp_wedge_hyp_iff_pp_sum_beta_cancel lnB q_n phi_q c_q beta HlnB) as Hw.
  split; [tauto |].
  intros Hphi Hbeta.
  pose proof (proj2 (pp_sum_beta_cancel_rebase_and_Hdec lnB lnB q_n phi_q c_q beta
                       HlnB HlnB Hphi Hbeta)) as Hdec.
  tauto.
Qed.
