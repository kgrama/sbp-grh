(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P204_ClassicalHandSolved.v — Formalizations of Results From the Classical
 *   Hand-Solved Companions (`erdos-szemeredi.tex`, `effective-roth.tex`,
 *   `dedekind-artin.tex`, `ns-prelinimary.tex`).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified under Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rpower Lra.
From SBP Require Import N15_VonMangoldtLine
                        P110_Roth P115a_ArithmeticPinpoints
                        P116i_NsPhaseTransitionCriticality P202h_ErdosSzemeredi.
Import ListNotations.

(** ========================================================================= *)
(** 1. ERDOS-SZEMEREDI (#19, papers/erdos-szemeredi.tex)                      *)
(** ========================================================================= *)

Open Scope R_scope.

Lemma INR_pos_of_nonempty {A : Type} (xs : list A) :
  (1 <= length xs)%nat -> 0 < INR (length xs).
Proof.
  intros H. apply lt_0_INR; lia.
Qed.

(** Cauchy-Schwarz inequality on real lists (erdos-szemeredi.tex, Lemma 2.1). *)
Theorem cauchy_schwarz_list : forall xs : list R,
  Rsum_l xs * Rsum_l xs <= INR (length xs) * Rsum_l (map (fun x => x * x) xs).
Proof.
  induction xs as [| x xs IH]; cbn [Rsum_l map length].
  - cbn [INR]. lra.
  - rewrite S_INR.
    set (S := Rsum_l xs) in *.
    set (Q := Rsum_l (map (fun y => y * y) xs)) in *.
    set (n := INR (length xs)) in *.
    destruct xs as [| y ys].
    + cbn [Rsum_l map length INR] in *. unfold n, S, Q. cbn [Rsum_l map length INR]. lra.
    + assert (Hn : 0 < n) by (unfold n; apply lt_0_INR; cbn [length]; lia).
      assert (Hcs : 0 <= n * (x * x) - 2 * (x * S) + Q).
      { pose proof (Rle_0_sqr (n * x - S)) as Hsq; unfold Rsqr in Hsq.
        apply Rmult_le_reg_l with n; [exact Hn |].
        rewrite Rmult_0_r.
        replace (n * (n * (x * x) - 2 * (x * S) + Q))
          with ((n * x - S) * (n * x - S) + (n * Q - S * S)) by ring.
        lra. }
      lra.
Qed.

Open Scope nat_scope.

Theorem geo_prod_cover_NoDup : forall a r N,
  1 <= a -> 2 <= r ->
  NoDup (geo_prod_cover a r N).
Proof.
  intros a r N Ha Hr. unfold geo_prod_cover.
  assert (Hnd : NoDup (seq 0 (2 * N - 1))) by apply seq_NoDup.
  induction Hnd as [| s ss Hnin _ IH]; simpl; [constructor |].
  constructor; [| exact IH].
  intros Hin. apply in_map_iff in Hin as [s' [Heq Hs']].
  assert (Hpow : r ^ s' = r ^ s) by nia.
  assert (Hs_eq : s' = s).
  { destruct (Nat.lt_total s' s) as [Hlt | [He | Hgt]]; [| exact He |].
    - pose proof (Nat.pow_lt_mono_r r s' s ltac:(lia) Hlt). lia.
    - pose proof (Nat.pow_lt_mono_r r s s' ltac:(lia) Hgt). lia. }
  subst s'. exact (Hnin Hs').
Qed.

(** Every element of [geo_prod_cover a r N] is an actual product [x * y]
    with [x, y in geo_prog a r N], closing the Card #19 cardinality gap. *)
Theorem geo_prod_cover_exact_mem : forall a r N z,
  In z (geo_prod_cover a r N) ->
  exists x y, In x (geo_prog a r N) /\ In y (geo_prog a r N) /\ z = x * y.
Proof.
  intros a r N z Hz. unfold geo_prod_cover in Hz.
  apply in_map_iff in Hz as [s [<- Hs]].
  apply in_seq in Hs.
  destruct (Nat.lt_ge_cases s N) as [Hlt | Hge].
  - exists (a * r ^ 0), (a * r ^ s). repeat split.
    + unfold geo_prog. apply in_map_iff. exists 0. split; [reflexivity | apply in_seq; lia].
    + unfold geo_prog. apply in_map_iff. exists s. split; [reflexivity | apply in_seq; lia].
    + rewrite Nat.pow_0_r. ring.
  - exists (a * r ^ (N - 1)), (a * r ^ (s - (N - 1))). repeat split.
    + unfold geo_prog. apply in_map_iff. exists (N - 1). split; [reflexivity | apply in_seq; lia].
    + unfold geo_prog. apply in_map_iff. exists (s - (N - 1)). split; [reflexivity | apply in_seq; lia].
    + replace ((a * r ^ (N - 1)) * (a * r ^ (s - (N - 1))))
        with (a * a * (r ^ (N - 1) * r ^ (s - (N - 1)))) by ring.
      rewrite <- Nat.pow_add_r. replace (N - 1 + (s - (N - 1))) with s by lia. reflexivity.
Qed.

Definition ap_prog (a d N : nat) : list nat :=
  map (fun k => a + k * d) (seq 0 N).

Definition ap_sum_cover (a d N : nat) : list nat :=
  map (fun s => 2 * a + s * d) (seq 0 (2 * N - 1)).

Theorem ap_sumset_exact_NoDup : forall a d N,
  1 <= d ->
  NoDup (ap_sum_cover a d N) /\
  length (ap_sum_cover a d N) = 2 * N - 1 /\
  (forall x y, In x (ap_prog a d N) -> In y (ap_prog a d N) -> In (x + y) (ap_sum_cover a d N)) /\
  (forall z, In z (ap_sum_cover a d N) ->
     exists x y, In x (ap_prog a d N) /\ In y (ap_prog a d N) /\ z = x + y).
Proof.
  intros a d N Hd. repeat split.
  - unfold ap_sum_cover. assert (Hnd : NoDup (seq 0 (2 * N - 1))) by apply seq_NoDup.
    induction Hnd as [| s ss Hnin _ IH]; simpl; [constructor |].
    constructor; [| exact IH].
    intros Hin. apply in_map_iff in Hin as [s' [Heq Hs']].
    assert (s' = s) by nia. subst s'. exact (Hnin Hs').
  - unfold ap_sum_cover. rewrite length_map, length_seq. reflexivity.
  - intros x y Hx Hy. unfold ap_prog in Hx, Hy.
    apply in_map_iff in Hx as [i [<- Hi]].
    apply in_map_iff in Hy as [j [<- Hj]].
    apply in_seq in Hi. apply in_seq in Hj.
    unfold ap_sum_cover. apply in_map_iff.
    exists (i + j). split; [lia | apply in_seq; lia].
  - intros z Hz. unfold ap_sum_cover in Hz.
    apply in_map_iff in Hz as [s [<- Hs]].
    apply in_seq in Hs.
    destruct (Nat.lt_ge_cases s N) as [Hlt | Hge].
    + exists (a + 0 * d), (a + s * d). repeat split.
      * unfold ap_prog. apply in_map_iff. exists 0. split; [reflexivity | apply in_seq; lia].
      * unfold ap_prog. apply in_map_iff. exists s. split; [reflexivity | apply in_seq; lia].
      * lia.
    + exists (a + (N - 1) * d), (a + (s - (N - 1)) * d). repeat split.
      * unfold ap_prog. apply in_map_iff. exists (N - 1). split; [reflexivity | apply in_seq; lia].
      * unfold ap_prog. apply in_map_iff. exists (s - (N - 1)). split; [reflexivity | apply in_seq; lia].
      * nia.
Qed.

Open Scope R_scope.

Lemma ln_pow_R : forall n x : R,
  0 < x -> forall k : nat, ln (x ^ k) = INR k * ln x.
Proof.
  intros _ x Hx k. induction k as [| k' IH]; cbn [pow].
  - rewrite ln_1; cbn [INR]; ring.
  - rewrite S_INR, ln_mult; [rewrite IH; ring | exact Hx | apply pow_lt; exact Hx].
Qed.

(** Elekes 5/4 exponent algebra from the Szemeredi-Trotter bound (erdos-szemeredi.tex). *)
Theorem elekes_five_fourths_from_st : forall A S P C : R,
  0 < A -> 0 < S -> 0 < P -> 0 < C ->
  A ^ 3 <= C * Rpower (S * P * (A * A)) (2 / 3) ->
  Rpower C (- (3 / 4)) * Rpower A (5 / 4) <= Rmax S P.
Proof.
  intros A S P C HA HS HP HC Hst.
  set (M := Rmax S P).
  assert (HM_pos : 0 < M) by (unfold M; pose proof (Rmax_l S P); lra).
  assert (HSP_le : S * P <= M * M).
  { pose proof (Rmax_l S P). pose proof (Rmax_r S P). unfold M. nra. }
  assert (H1 : 0 < S * P * (A * A))
    by (repeat apply Rmult_lt_0_compat; assumption).
  assert (Haa_nonneg : 0 <= A * A) by (pose proof (Rle_0_sqr A); unfold Rsqr in *; lra).
  assert (HR_mono : Rpower (S * P * (A * A)) (2 / 3) <= Rpower (M * M * (A * A)) (2 / 3)).
  { unfold Rpower.
    assert (H2 : S * P * (A * A) <= M * M * (A * A))
      by (apply Rmult_le_compat_r; [exact Haa_nonneg | exact HSP_le]).
    destruct H2 as [Hlt | ->]; [| right; reflexivity].
    left. apply exp_increasing, Rmult_lt_compat_l; [lra | apply ln_increasing; assumption]. }
  assert (Hrhs : Rpower (M * M * (A * A)) (2 / 3) = Rpower (M * A) (4 / 3)).
  { unfold Rpower.
    replace (M * M * (A * A)) with ((M * A) * (M * A)) by ring.
    rewrite ln_mult by (apply Rmult_lt_0_compat; assumption).
    f_equal; field. }
  assert (Hcube : A ^ 3 <= C * Rpower (M * A) (4 / 3)).
  { apply Rle_trans with (C * Rpower (S * P * (A * A)) (2 / 3)); [exact Hst |].
    rewrite <- Hrhs. apply Rmult_le_compat_l; [lra | exact HR_mono]. }
  assert (Hpos_ma : 0 < M * A) by (apply Rmult_lt_0_compat; assumption).
  assert (Ha3_pos : 0 < A ^ 3) by (apply pow_lt; exact HA).
  assert (Hstep : Rpower (A ^ 3) 3 <= Rpower (C * Rpower (M * A) (4 / 3)) 3).
  { unfold Rpower.
    destruct Hcube as [Hlt | Heq]; [| rewrite Heq; right; reflexivity].
    left. apply exp_increasing, Rmult_lt_compat_l; [lra | apply ln_increasing; [exact Ha3_pos | exact Hlt]]. }
  assert (Hlhs_pow : Rpower (A ^ 3) 3 = A ^ 9).
  { unfold Rpower. rewrite (ln_pow_R 0 A HA 3).
    rewrite <- (exp_ln (A ^ 9)) by (apply pow_lt; exact HA).
    f_equal. rewrite (ln_pow_R 0 A HA 9). cbn [INR]. ring. }
  assert (Hrhs_pow : Rpower (C * Rpower (M * A) (4 / 3)) 3 = C ^ 3 * (M ^ 4 * A ^ 4)).
  { unfold Rpower.
    rewrite ln_mult, ln_exp by (try exact HC; apply exp_pos).
    replace (3 * (ln C + 4 / 3 * ln (M * A))) with (3 * ln C + 4 * ln (M * A)) by field.
    rewrite exp_plus, ln_mult by assumption.
    replace (3 * ln C) with (INR 3 * ln C) by (cbn [INR]; ring).
    rewrite <- (ln_pow_R 0 C HC 3).
    replace (4 * (ln M + ln A)) with (INR 4 * ln M + INR 4 * ln A) by (cbn [INR]; ring).
    rewrite <- (ln_pow_R 0 M HM_pos 4), <- (ln_pow_R 0 A HA 4).
    rewrite exp_plus, !exp_ln by (apply pow_lt; assumption).
    ring. }
  rewrite Hlhs_pow, Hrhs_pow in Hstep.
  assert (Ha4 : 0 < A ^ 4) by (apply pow_lt; exact HA).
  assert (Ha5 : A ^ 5 <= C ^ 3 * M ^ 4).
  { apply Rmult_le_reg_r with (A ^ 4); [exact Ha4 |].
    replace (A ^ 5 * A ^ 4) with (A ^ 9) by ring.
    replace (C ^ 3 * M ^ 4 * A ^ 4) with (C ^ 3 * (M ^ 4 * A ^ 4)) by ring. exact Hstep. }
  assert (Hc3 : 0 < C ^ 3) by (apply pow_lt; exact HC).
  assert (Hm4 : 0 < M ^ 4) by (apply pow_lt; exact HM_pos).
  assert (HM4 : 0 < C ^ 3 * M ^ 4) by (apply Rmult_lt_0_compat; assumption).
  assert (Ha5p : 0 < A ^ 5) by (apply pow_lt; exact HA).
  assert (H4th : Rpower (A ^ 5) (1 / 4) <= Rpower (C ^ 3 * M ^ 4) (1 / 4)).
  { unfold Rpower.
    destruct Ha5 as [Hlt | Heq]; [| rewrite Heq; right; reflexivity].
    left. apply exp_increasing, Rmult_lt_compat_l; [lra | apply ln_increasing; [exact Ha5p | exact Hlt]]. }
  replace (Rpower (A ^ 5) (1 / 4)) with (Rpower A (5 / 4)) in H4th.
  - replace (Rpower (C ^ 3 * M ^ 4) (1 / 4)) with (Rpower C (3 / 4) * M) in H4th.
    + apply Rmult_le_reg_l with (Rpower C (3 / 4)); [unfold Rpower; apply exp_pos |].
      rewrite <- Rmult_assoc.
      replace (Rpower C (3 / 4) * Rpower C (- (3 / 4))) with 1
        by (unfold Rpower; rewrite <- exp_plus; replace (3/4 * ln C + - (3/4) * ln C) with 0 by field; rewrite exp_0; reflexivity).
      lra.
    + unfold Rpower.
      rewrite ln_mult by assumption.
      rewrite (ln_pow_R 0 C HC 3), (ln_pow_R 0 M HM_pos 4).
      cbn [INR].
      replace (1 / 4 * ((1 + 1 + 1) * ln C + (1 + 1 + 1 + 1) * ln M))
        with (3 / 4 * ln C + ln M) by field.
      rewrite exp_plus, exp_ln by exact HM_pos. reflexivity.
  - unfold Rpower. rewrite (ln_pow_R 0 A HA 5). cbn [INR]. f_equal; field.
Qed.

(** ========================================================================= *)
(** 2. EFFECTIVE ROTH (#16, papers/effective-roth.tex)                        *)
(** ========================================================================= *)

Theorem liouville_effective_bound : forall (alpha M : R) (d : nat) (p : Z) (q : nat),
  0 < M -> (1 <= q)%nat ->
  1 <= Rpower (INR q) (INR d) * M * Rabs (alpha - IZR p / INR q) ->
  (/ M) / Rpower (INR q) (INR d) <= Rabs (alpha - IZR p / INR q).
Proof.
  intros alpha M d p q HM Hq Hle.
  assert (Hpow : 0 < Rpower (INR q) (INR d)) by (unfold Rpower; apply exp_pos).
  apply Rmult_le_reg_l with (Rpower (INR q) (INR d) * M); [nra |].
  replace (Rpower (INR q) (INR d) * M * (/ M / Rpower (INR q) (INR d))) with 1
    by (field; lra).
  exact Hle.
Qed.

Lemma nonsquare_nat_irrational_Z : forall D : nat,
  (~ exists m : nat, (m * m = D)%nat) ->
  forall (p : Z) (q : nat), (1 <= q)%nat ->
    (1 * p * p + 0 * p * Z.of_nat q + (- Z.of_nat D) * Z.of_nat q * Z.of_nat q <> 0)%Z.
Proof.
  intros D Hns p q Hq Heq.
  set (m := Z.to_nat (Z.abs p)).
  assert (Hpq : (m * m = D * (q * q))%nat).
  { unfold m. nia. }
  set (g := Nat.gcd m q).
  assert (Hg_pos : (1 <= g)%nat).
  { destruct (Nat.eq_dec g 0) as [Hg0 | Hgnz]; [| lia].
    exfalso. pose proof (Nat.gcd_divide_r m q) as Hdiv.
    fold g in Hdiv. rewrite Hg0 in Hdiv. destruct Hdiv as [k Hk]. lia. }
  destruct (Nat.gcd_divide_l m q) as [m' Hm'].
  destruct (Nat.gcd_divide_r m q) as [q' Hq'].
  fold g in Hm', Hq'.
  assert (Hq'_pos : (1 <= q')%nat) by nia.
  assert (Hmul_eq : (m' * m' = D * (q' * q'))%nat).
  { assert (H1 : (m * m = (g * g) * (m' * m'))%nat) by (rewrite Hm'; ring).
    assert (H2 : (D * (q * q) = (g * g) * (D * (q' * q')))%nat) by (rewrite Hq'; ring).
    rewrite H1, H2 in Hpq.
    assert (Hgg : (1 <= g * g)%nat) by nia. nia. }
  assert (Hcop : Nat.gcd m' q' = 1%nat).
  { apply Nat.divide_1_r.
    set (d := Nat.gcd m' q').
    assert (Hd1 : Nat.divide (d * g) m).
    { destruct (Nat.gcd_divide_l m' q') as [u Hu]. fold d in Hu.
      exists u. rewrite Hm', Hu. ring. }
    assert (Hd2 : Nat.divide (d * g) q).
    { destruct (Nat.gcd_divide_r m' q') as [v Hv]. fold d in Hv.
      exists v. rewrite Hq', Hv. ring. }
    pose proof (Nat.gcd_greatest m q (d * g) Hd1 Hd2) as Hdg.
    fold g in Hdg. destruct Hdg as [w Hw].
    destruct w as [| w']; [cbn in Hw; lia |].
    destruct d as [| [| d']]; [cbn in Hw; lia | reflexivity |].
    exfalso.
    assert (H2g : (2 * g <= S (S d') * g)%nat) by (cbn [Nat.mul]; lia).
    assert (Hw1 : (S (S d') * g <= S w' * (S (S d') * g))%nat) by (cbn [Nat.mul]; lia).
    lia. }
  assert (Hq'_div_m2 : Nat.divide q' (m' * m')%nat) by (exists (D * q')%nat; rewrite Hmul_eq; ring).
  assert (Hq'_div_m : Nat.divide q' m') by (apply (Nat.gauss q' m' m' Hq'_div_m2); rewrite Nat.gcd_comm; exact Hcop).
  assert (Hq'_eq1 : q' = 1%nat).
  { apply Nat.divide_1_r. rewrite <- Hcop. apply Nat.gcd_greatest; [exact Hq'_div_m | apply Nat.divide_refl]. }
  apply Hns. exists m'. rewrite Hmul_eq, Hq'_eq1. lia.
Qed.

(** Card #16: [effective-roth.tex] generalizes [effective_roth_sqrt2]
    to ALL non-square [sqrt (INR D)]. *)
Theorem effective_roth_all_nonsquare_sqrt : forall D : nat,
  (~ exists m : nat, (m * m = D)%nat) ->
  roth_statement (sqrt (INR D)).
Proof.
  intros D Hns.
  apply (effective_roth_quadratic 1 0 (- Z.of_nat D) (sqrt (INR D))).
  - rewrite Rmult_1_l, Rmult_0_l, Rplus_0_r, opp_IZR, <- INR_IZR_INZ.
    rewrite sqrt_sqrt; [ring | apply pos_INR].
  - exact (nonsquare_nat_irrational_Z D Hns).
Qed.

(** ========================================================================= *)
(** 3. ARTIN (#04) & DEDEKIND (#10, papers/dedekind-artin.tex)                *)
(** ========================================================================= *)

Open Scope nat_scope.

Definition sum_weighted_nat (ws : list (nat * ((R * R) -> nat))) (s : R * R) : nat :=
  sum_nat (map (fun wf => fst wf * snd wf s) ws).

(** Card #04 (Brauer monomial / effective positive-cone holomorphy):
    any conic combination of holomorphic 1D/induced factors satisfies [artin_holomorphy_pinpoint]. *)
Theorem brauer_monomial_holomorphy :
  forall ws : list (nat * ((R * R) -> nat)),
  Forall (fun wf => artin_holomorphy_pinpoint (snd wf)) ws ->
  artin_holomorphy_pinpoint (sum_weighted_nat ws).
Proof.
  intros ws Hall s Hs. unfold sum_weighted_nat.
  induction Hall as [| [c f] rest Hf Hrest IH]; simpl; [reflexivity |].
  unfold artin_holomorphy_pinpoint in Hf. cbn [snd] in Hf.
  rewrite (Hf s Hs). unfold sum_weighted_nat in IH. rewrite IH. lia.
Qed.

(** Card #10 (Heilbronn identity for Aramata-Brauer, dedekind-artin.tex Thm. 4.3):
    if [|G| * q_ord s = sum n_C * cyc_ord C s] and each cyclic quotient factor
    has zero pole order off [s = (1, 0)], then the Galois Dedekind quotient is entire. *)
Theorem aramata_brauer_galois_quotient :
  forall (G_order : nat) (q_ord : (R * R) -> nat)
         (cyc_factors : list (nat * ((R * R) -> nat))),
  1 <= G_order ->
  (forall s : R * R, s <> (1, 0)%R -> G_order * q_ord s = sum_weighted_nat cyc_factors s) ->
  Forall (fun wf => artin_holomorphy_pinpoint (snd wf)) cyc_factors ->
  artin_holomorphy_pinpoint q_ord.
Proof.
  intros G_order q_ord cyc_factors HG Hid Hall s Hs.
  pose proof (Hid s Hs) as Heq.
  pose proof (brauer_monomial_holomorphy cyc_factors Hall s Hs) as Hz.
  rewrite Hz in Heq.
  destruct (q_ord s) eqn:Eq; [reflexivity | nia].
Qed.

(** ========================================================================= *)
(** 4. ERH / NS CRITICALITY (#20, papers/ns-prelinimary.tex)                  *)
(** ========================================================================= *)

Open Scope R_scope.

(** Exact blow-up instant T(Omega0) for unforced supercritical enstrophy
    (ns-prelinimary.tex Thm. 3.4): at [t = T], [r(T) = 0]. *)
Theorem ns_exact_blowup_time_vanishes : forall nu lam1 C_S Omega0 : R,
  0 < nu -> 0 < lam1 -> 0 < C_S ->
  let Omega_star := (nu * lam1 / C_S) * (nu * lam1 / C_S) in
  Omega_star < Omega0 ->
  let r0 := / sqrt Omega0 in
  let r_star := / sqrt Omega_star in
  let T := (2 / (nu * lam1)) * ln (sqrt Omega0 / (sqrt Omega0 - sqrt Omega_star)) in
  r_star + (r0 - r_star) * exp ((1 / 2) * nu * lam1 * T) = 0.
Proof.
  intros nu lam1 C_S Omega0 Hnu Hlam HCS Omega_star Hgt r0 r_star T.
  assert (Hos_pos : 0 < Omega_star).
  { unfold Omega_star. assert (0 < nu * lam1 / C_S) by (apply Rdiv_lt_0_compat; nra). nra. }
  assert (HOm_pos : 0 < Omega0) by lra.
  assert (Hsq_os : 0 < sqrt Omega_star) by (apply sqrt_lt_R0; exact Hos_pos).
  assert (Hsq_0 : 0 < sqrt Omega0) by (apply sqrt_lt_R0; exact HOm_pos).
  assert (Hsq_lt : sqrt Omega_star < sqrt Omega0) by (apply sqrt_lt_1; lra).
  assert (Hden_pos : 0 < sqrt Omega0 - sqrt Omega_star) by lra.
  assert (Harg_pos : 0 < sqrt Omega0 / (sqrt Omega0 - sqrt Omega_star))
    by (apply Rdiv_lt_0_compat; assumption).
  unfold T.
  replace ((1 / 2) * nu * lam1 * ((2 / (nu * lam1)) * ln (sqrt Omega0 / (sqrt Omega0 - sqrt Omega_star))))
    with (ln (sqrt Omega0 / (sqrt Omega0 - sqrt Omega_star))) by (field; lra).
  rewrite exp_ln by exact Harg_pos.
  unfold r_star, r0. field; lra.
Qed.
