(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N13e_DTupleKuttakaLinePlastic.v — Generalized Degree-d Plastic Equation,
    Irrationality, Vandermonde Eigen-Scaling, and Master Theorem.

    Real-analytic and Diophantine companion for [N13e_DTupleKuttakaLine]:
      1. Generalized degree-d plastic equation [1 - x/(x^d - 1) = 0]
         ([x^d - x - 1 = 0]): existence, uniqueness, and irrationality
         ([gen_plastic_root_irrational]) for all [d >= 2].
      2. Uniform real Vandermonde eigen-scaling ([gen_plastic_eigen_iter]).
      3. Unified master theorem ([dkuttaka_master]).

    Verified with Rocq / Coq. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith ZArith Reals List Lra Lia.
From SBP Require Import N13e_DTupleKuttakaLineCore.
Import ListNotations.

Open Scope R_scope.

(* ============================================================================
 * Generalized Degree-d Plastic Equation, Irrationality, & Vandermonde Scaling
 * ============================================================================ *)

Definition gen_plastic_g (d : nat) (x : R) : R :=
  1 - x / (pow x d - 1).

Definition gen_plastic_poly (d : nat) (x : R) : R :=
  pow x d - x - 1.

Theorem gen_plastic_g_zero_iff :
  forall (d : nat) (x : R),
    pow x d - 1 <> 0 ->
    (gen_plastic_g d x = 0 <-> gen_plastic_poly d x = 0).
Proof.
  intros d x Hne.
  unfold gen_plastic_g, gen_plastic_poly.
  replace (1 - x / (pow x d - 1)) with ((pow x d - x - 1) / (pow x d - 1))
    by (field; exact Hne).
  split; intro H.
  - apply (f_equal (fun u => u * (pow x d - 1))) in H.
    replace ((pow x d - x - 1) / (pow x d - 1) * (pow x d - 1))
      with (pow x d - x - 1) in H by (field; exact Hne).
    lra.
  - rewrite H; unfold Rdiv; ring.
Qed.

Lemma pow_ge_1_R : forall (x : R) (d : nat), 1 <= x -> 1 <= pow x d.
Proof.
  intros x d Hx; induction d as [| d' IH]; cbn [pow]; [lra | nra].
Qed.

Lemma pow_sub_gt_diff_ge_2 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    x < y ->
    y - x < pow y d - pow x d.
Proof.
  induction d as [| d' IH]; intros x y Hd Hx Hxy; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - cbn [pow]; nra.
  - assert (Hd' : (2 <= d')%nat) by lia.
    pose proof (IH x y Hd' Hx Hxy) as Hprev.
    assert (Hy1 : 1 < y) by lra.
    pose proof (pow_ge_1_R x d' Hx) as Hx_pow.
    cbn [pow].
    replace (y * pow y d' - x * pow x d')
      with (y * (pow y d' - pow x d') + (y - x) * pow x d') by ring.
    nra.
Qed.

Theorem gen_plastic_poly_strict_mono_ge_1 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    x < y ->
    gen_plastic_poly d x < gen_plastic_poly d y.
Proof.
  intros d x y Hd Hx Hxy.
  unfold gen_plastic_poly.
  pose proof (pow_sub_gt_diff_ge_2 d x y Hd Hx Hxy) as Hdiff.
  lra.
Qed.

Lemma gen_plastic_poly_continuous :
  forall d : nat, continuity (gen_plastic_poly d).
Proof.
  intros d x.
  assert (Hid : continuity_pt (fun u : R => u) x).
  { intros eps Heps; exists eps; split; [exact Heps |].
    intros y [_ Hy]; exact Hy. }
  assert (Hpow : continuity_pt (fun u : R => pow u d) x).
  { induction d as [| d' IH]; cbn [pow].
    - apply continuity_pt_const; unfold constant; reflexivity.
    - apply continuity_pt_mult; [exact Hid | exact IH]. }
  unfold gen_plastic_poly.
  apply continuity_pt_minus.
  - apply continuity_pt_minus; [exact Hpow | exact Hid].
  - apply continuity_pt_const; unfold constant; reflexivity.
Qed.

Lemma pow_2_ge_d_add_2 : forall d : nat, (2 <= d)%nat -> INR d + 2 <= pow 2 d.
Proof.
  induction d as [| d' IH]; intro Hd; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - cbn [pow INR]; lra.
  - pose proof (IH ltac:(lia)) as Hprev.
    replace (INR (S d')) with (INR d' + 1) by (rewrite S_INR; ring).
    cbn [pow].
    assert (Hd1 : 2 <= INR d') by (replace 2 with (INR 2) by (cbn [INR]; lra); apply le_INR; lia).
    lra.
Qed.

Theorem gen_plastic_root_exists :
  forall d : nat,
    (2 <= d)%nat ->
    exists rho : R,
      1 <= rho <= 2 /\
      1 < rho /\
      gen_plastic_poly d rho = 0 /\
      gen_plastic_g d rho = 0.
Proof.
  intros d Hd.
  assert (Hlt12 : 1 < 2) by lra.
  assert (Hf1 : gen_plastic_poly d 1 < 0).
  { unfold gen_plastic_poly; rewrite pow1; lra. }
  assert (Hf2 : 0 < gen_plastic_poly d 2).
  { unfold gen_plastic_poly; pose proof (pow_2_ge_d_add_2 d Hd) as Hp2.
    assert (Hd2 : 2 <= INR d) by (replace 2 with (INR 2) by (cbn [INR]; lra); apply le_INR; lia).
    lra. }
  destruct (IVT (gen_plastic_poly d) 1 2
                (gen_plastic_poly_continuous d) Hlt12 Hf1 Hf2)
    as [rho [[Hlo Hhi] Hroot]].
  assert (Hgt1 : 1 < rho).
  { destruct (Rle_lt_or_eq_dec 1 rho Hlo) as [Hlt | Heq]; [exact Hlt |].
    exfalso; rewrite <- Heq in Hroot; lra. }
  assert (Hden : pow rho d - 1 <> 0).
  { pose proof (pow_sub_gt_diff_ge_2 d 1 rho Hd ltac:(lra) Hgt1) as Hdiff.
    rewrite pow1 in Hdiff; lra. }
  exists rho; split; [exact (conj Hlo Hhi) | split; [exact Hgt1 | split; [exact Hroot |]]].
  exact (proj2 (gen_plastic_g_zero_iff d rho Hden) Hroot).
Qed.

Theorem gen_plastic_root_unique_ge_1 :
  forall (d : nat) (x y : R),
    (2 <= d)%nat ->
    1 <= x ->
    1 <= y ->
    gen_plastic_poly d x = 0 ->
    gen_plastic_poly d y = 0 ->
    x = y.
Proof.
  intros d x y Hd Hx Hy Hpx Hpy.
  destruct (Rtotal_order x y) as [Hlt | [Heq | Hgt]].
  - pose proof (gen_plastic_poly_strict_mono_ge_1 d x y Hd Hx Hlt); lra.
  - exact Heq.
  - pose proof (gen_plastic_poly_strict_mono_ge_1 d y x Hd Hy Hgt); lra.
Qed.

Lemma Zabs_pow_ge_add_2 : forall (d : nat) (z : Z),
  (2 <= d)%nat ->
  (2 <= Z.abs z)%Z ->
  (Z.abs z + 2 <= (Z.abs z) ^ Z.of_nat d)%Z.
Proof.
  induction d as [| d' IH]; intros z Hd Hz; [lia |].
  destruct (Nat.eq_dec d' 1) as [-> | Hne].
  - change (Z.of_nat 2) with 2%Z; rewrite Z.pow_2_r; nia.
  - pose proof (IH z ltac:(lia) Hz) as Hprev.
    replace (Z.of_nat (S d')) with (1 + Z.of_nat d')%Z by lia.
    rewrite Z.pow_add_r, Z.pow_1_r by lia.
    nia.
Qed.

Theorem gen_plastic_int_no_root :
  forall (d : nat) (z : Z),
    (2 <= d)%nat ->
    (z ^ Z.of_nat d - z - 1 <> 0)%Z.
Proof.
  intros d z Hd Heq.
  assert (Hz : (z = -1 \/ z = 0 \/ z = 1 \/ 2 <= Z.abs z)%Z) by lia.
  destruct Hz as [-> | [-> | [-> | Hge2]]].
  - assert (Habs : (Z.abs ((-1) ^ Z.of_nat d) = 1)%Z).
    { rewrite Z.abs_pow; replace (Z.abs (-1)) with 1%Z by lia; apply Z.pow_1_l; lia. }
    assert (Hpow : ((-1) ^ Z.of_nat d = 0)%Z) by lia.
    rewrite Hpow in Habs; discriminate.
  - rewrite Z.pow_0_l in Heq by lia; lia.
  - rewrite Z.pow_1_l in Heq by lia; lia.
  - pose proof (Zabs_pow_ge_add_2 d z Hd Hge2) as Hpow.
    rewrite <- Z.abs_pow in Hpow.
    assert (Hzpow : (z ^ Z.of_nat d = z + 1)%Z) by lia.
    rewrite Hzpow in Hpow; lia.
Qed.

Lemma Z_divide_pow_coprime_1 :
  forall (m : nat) (q' p' : Z),
    (1 <= m)%nat ->
    (0 < q')%Z ->
    Z.gcd q' p' = 1%Z ->
    Z.divide q' (p' ^ Z.of_nat m) ->
    q' = 1%Z.
Proof.
  intros m q' p' Hm Hq Hcop Hdiv.
  assert (Hp : Z.divide q' p').
  { induction m as [| m' IH]; [lia |].
    destruct (Nat.eq_dec m' 0) as [-> | Hne].
    - change (Z.of_nat 1) with 1%Z in Hdiv; rewrite Z.pow_1_r in Hdiv; exact Hdiv.
    - replace (Z.of_nat (S m')) with (1 + Z.of_nat m')%Z in Hdiv by lia.
      rewrite Z.pow_add_r, Z.pow_1_r in Hdiv by lia.
      apply Z.gauss in Hdiv; [exact (IH ltac:(lia) Hdiv) | exact Hcop]. }
  assert (Hg : Z.divide q' 1%Z).
  { rewrite <- Hcop; apply Z.gcd_greatest; [apply Z.divide_refl | exact Hp]. }
  apply Z.divide_1_r_nonneg; [lia | exact Hg].
Qed.

Lemma Rinv_pow_eq : forall (x : R) (n : nat), x <> 0 -> pow (/ x) n * pow x n = 1.
Proof.
  intros x n Hx; induction n as [| n' IH]; cbn [pow]; [lra |].
  replace (/ x * pow (/ x) n' * (x * pow x n'))
    with ((/ x * x) * (pow (/ x) n' * pow x n')) by ring.
  rewrite Rinv_l, IH by exact Hx; ring.
Qed.

Theorem gen_plastic_root_irrational :
  forall (d : nat) (rho : R),
    (2 <= d)%nat ->
    gen_plastic_poly d rho = 0 ->
    forall (p : Z) (q : nat),
      (1 <= q)%nat ->
      rho <> IZR p / INR q.
Proof.
  intros d rho Hd Hroot p q Hq Heq.
  rewrite Heq in Hroot; unfold gen_plastic_poly in Hroot.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hpow_pos : 0 < pow (INR q) d) by (apply pow_lt; exact Hq_pos).
  apply (f_equal (fun u => u * pow (INR q) d)) in Hroot.
  rewrite Rmult_0_l in Hroot.
  assert (Hclear : (pow (IZR p / INR q) d - IZR p / INR q - 1) * pow (INR q) d =
                   pow (IZR p) d - IZR p * pow (INR q) (d - 1) - pow (INR q) d).
  { replace ((pow (IZR p / INR q) d - IZR p / INR q - 1) * pow (INR q) d)
      with (pow (IZR p) d * (pow (/ INR q) d * pow (INR q) d)
            - IZR p * (/ INR q * pow (INR q) d) - pow (INR q) d)
      by (unfold Rdiv; rewrite Rpow_mult_distr; ring).
    rewrite (Rinv_pow_eq (INR q) d ltac:(lra)), Rmult_1_r.
    destruct d as [| d']; [lia |].
    replace (S d' - 1)%nat with d' by lia.
    cbn [pow]; field; lra. }
  rewrite Hclear in Hroot.
  rewrite INR_IZR_INZ in Hroot.
  set (qz := Z.of_nat q) in *.
  assert (Hqz : (1 <= qz)%Z) by (unfold qz; lia).
  rewrite !pow_IZR, <- mult_IZR, <- !minus_IZR in Hroot.
  change 0 with (IZR 0) in Hroot.
  apply eq_IZR in Hroot.
  set (g := Z.gcd p qz).
  assert (Hg_pos : (0 < g)%Z).
  { unfold g; pose proof (Z.gcd_nonneg p qz).
    assert (Hnz : Z.gcd p qz <> 0%Z) by (intro Hz; apply Z.gcd_eq_0_r in Hz; lia).
    lia. }
  destruct (Z.gcd_divide_l p qz) as [p' Hp'].
  destruct (Z.gcd_divide_r p qz) as [q' Hq'].
  fold g in Hp', Hq'.
  assert (Hq'_pos : (0 < q')%Z) by nia.
  assert (Hcop : Z.gcd p' q' = 1%Z).
  { assert (Hmul : (Z.gcd p' q' * g = g * 1)%Z).
    { rewrite <- Z.gcd_mul_mono_r_nonneg by lia.
      rewrite <- Hp', <- Hq'; unfold g; lia. }
    nia. }
  set (dz := Z.of_nat d).
  set (d1z := Z.of_nat (d - 1)).
  assert (Hdz : (2 <= dz)%Z) by (unfold dz; lia).
  assert (Hd1z : (1 <= d1z)%Z) by (unfold d1z; lia).
  assert (Hg_d : (0 < g ^ dz)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (Hz_fact : (g ^ dz * (p' ^ dz - p' * q' ^ d1z - q' ^ dz) = 0)%Z).
  { fold dz d1z in Hroot.
    rewrite Hp', Hq' in Hroot.
    assert (Heq_exp : (dz = 1 + d1z)%Z) by (unfold dz, d1z; lia).
    rewrite !Z.pow_mul_l in Hroot.
    replace (p' * g * (q' ^ d1z * g ^ d1z))%Z
      with ((p' * q' ^ d1z) * (g ^ 1 * g ^ d1z))%Z in Hroot by (rewrite Z.pow_1_r; ring).
    rewrite <- Z.pow_add_r in Hroot by lia.
    rewrite <- Heq_exp in Hroot.
    rewrite <- Hroot; ring. }
  assert (Hred : (p' ^ dz - p' * q' ^ d1z - q' ^ dz = 0)%Z) by nia.
  assert (Hdiv_p : Z.divide q' (p' ^ dz)).
  { exists (p' * q' ^ (d1z - 1) + q' ^ d1z)%Z.
    replace ((p' * q' ^ (d1z - 1) + q' ^ d1z) * q')%Z
      with (p' * (q' ^ 1 * q' ^ (d1z - 1)) + q' ^ 1 * q' ^ d1z)%Z by (rewrite Z.pow_1_r; ring).
    rewrite <- !Z.pow_add_r by lia.
    replace (1 + (d1z - 1))%Z with d1z by lia.
    replace (1 + d1z)%Z with dz by (unfold dz, d1z; lia).
    lia. }
  assert (Hq1 : q' = 1%Z).
  { apply (Z_divide_pow_coprime_1 d q' p' ltac:(lia) Hq'_pos);
      [rewrite Z.gcd_comm; exact Hcop | exact Hdiv_p]. }
  rewrite Hq1 in Hred.
  rewrite !Z.pow_1_l in Hred by lia.
  replace (p' ^ dz - p' * 1 - 1)%Z with (p' ^ dz - p' - 1)%Z in Hred by ring.
  unfold dz in Hred.
  exact (gen_plastic_int_no_root d p' Hd Hred).
Qed.

Record dtuple_R : Type := mk_dtR {
  dtr_a : R;
  dtr_mid : list R;
  dtr_c : R
}.

Fixpoint vandermonde_R (alpha : R) (start len : nat) : list R :=
  match len with
  | O => []
  | S len' => pow alpha start :: vandermonde_R alpha (S start) len'
  end.

Lemma vandermonde_R_snoc : forall (alpha : R) (start len : nat),
  vandermonde_R alpha start len ++ [pow alpha (start + len)] =
  vandermonde_R alpha start (S len).
Proof.
  intros alpha start len; revert start.
  induction len as [| len' IH]; intro start; simpl.
  - rewrite Nat.add_0_r; reflexivity.
  - f_equal.
    replace (start + S len')%nat with (S start + len')%nat by lia.
    exact (IH (S start)).
Qed.

Definition gen_plastic_R_step (v : dtuple_R) : dtuple_R :=
  match dtr_mid v with
  | [] => mk_dtR (dtr_c v) [] (dtr_a v + dtr_c v)
  | m :: ms => mk_dtR m (ms ++ [dtr_c v]) (dtr_a v + m)
  end.

Fixpoint gen_plastic_R_iter (k : nat) (v : dtuple_R) : dtuple_R :=
  match k with
  | O => v
  | S k' => gen_plastic_R_step (gen_plastic_R_iter k' v)
  end.

Theorem gen_plastic_eigen_iter :
  forall (d : nat) (rho : R) (k : nat),
    (2 <= d)%nat ->
    gen_plastic_poly d rho = 0 ->
    gen_plastic_R_iter k (mk_dtR 1 (vandermonde_R rho 1 (d - 2)) (pow rho (d - 1))) =
    mk_dtR (pow rho k) (vandermonde_R rho (S k) (d - 2)) (pow rho (k + d - 1)).
Proof.
  intros d rho k Hd Hroot.
  unfold gen_plastic_poly in Hroot.
  assert (Hpow_d : pow rho d = rho + 1) by lra.
  induction k as [| k' IH].
  - cbn [gen_plastic_R_iter pow]; rewrite Nat.add_0_l; reflexivity.
  - cbn [gen_plastic_R_iter].
    rewrite IH.
    unfold gen_plastic_R_step; cbn [dtr_a dtr_mid dtr_c].
    remember (d - 2)%nat as m eqn:Hm.
    destruct m as [| m']; cbn [vandermonde_R].
    + assert (Hd2 : d = 2%nat) by lia; subst d.
      replace (k' + 2 - 1)%nat with (S k') by lia.
      replace (S k' + 2 - 1)%nat with (S (S k')) by lia.
      cbn [Nat.sub vandermonde_R].
      f_equal.
      cbn [pow] in Hpow_d; cbn [pow].
      replace (rho * (rho * pow rho k')) with ((rho * (rho * 1)) * pow rho k') by ring.
      rewrite Hpow_d; ring.
    + f_equal.
      * replace (k' + d - 1)%nat with (S (S k') + m')%nat by lia.
        apply vandermonde_R_snoc.
      * replace (S k' + d - 1)%nat with (k' + d)%nat by lia.
        rewrite pow_add, Hpow_d.
        change (pow rho (S k')) with (rho * pow rho k').
        ring.
Qed.

Theorem dkuttaka_master :
  (forall (k : nat) (t : dtuple),
    dt_dim (dkuttaka_iter k t) = dt_dim t /\
    (2 ^ Z.of_nat k * Z.abs (dt_c (dkuttaka_iter k t)) <= Z.abs (dt_c t))%Z /\
    list_gcd (dt_to_list (dkuttaka_iter k t)) = list_gcd (dt_to_list t) /\
    dke_t (dkuttaka_ext_iter k t) = dchain_fwd (dke_chain (dkuttaka_ext_iter k t)) t /\
    dchain_inv (dke_chain (dkuttaka_ext_iter k t)) (dke_t (dkuttaka_ext_iter k t)) = t /\
    (dchain_det (dt_dim t) (dke_chain (dkuttaka_ext_iter k t)) *
     dchain_det (dt_dim t) (dke_chain (dkuttaka_ext_iter k t)) = 1)%Z) /\
  (forall d : nat, (2 <= d)%nat ->
    exists rho : R,
      1 <= rho <= 2 /\
      gen_plastic_g d rho = 0 /\
      gen_plastic_poly d rho = 0 /\
      (forall rho' : R, 1 <= rho' -> gen_plastic_poly d rho' = 0 -> rho' = rho) /\
      (forall (p : Z) (q : nat), (1 <= q)%nat -> rho <> IZR p / INR q) /\
      (forall k : nat,
        gen_plastic_R_iter k (mk_dtR 1 (vandermonde_R rho 1 (d - 2)) (pow rho (d - 1))) =
        mk_dtR (pow rho k) (vandermonde_R rho (S k) (d - 2)) (pow rho (k + d - 1)))).
Proof.
  split.
  - intros k t.
    destruct (dkuttaka_bezout_unimodular_inv k t) as [Hf [Hi Hd]].
    exact (conj (dkuttaka_dim_inv k t)
          (conj (dkuttaka_halving k t)
          (conj (dkuttaka_gcd_inv k t)
          (conj Hf (conj Hi Hd))))).
  - intros d Hd.
    destruct (gen_plastic_root_exists d Hd) as [rho [Hband [_ [Hroot Hg]]]].
    exists rho.
    split; [exact Hband |].
    split; [exact Hg |].
    split; [exact Hroot |].
    split; [intros rho' Hge Hrp; exact (gen_plastic_root_unique_ge_1 d rho' rho Hd Hge ltac:(lra) Hrp Hroot) |].
    split; [exact (gen_plastic_root_irrational d rho Hd Hroot) |].
    intro k; exact (gen_plastic_eigen_iter d rho k Hd Hroot).
Qed.
