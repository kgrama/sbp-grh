(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P110a_ABCRothBridge.v — Direct Bridge from [P109_ABC.abc_conjecture]
 *   to Roth's Exponent-2 Inequality for Irrational [n]-th Roots [m^(1/n)].
 *
 *  Uses SBP's signed *kuttaka* ([P87s_KuttakaModularInversion.kuttaka_bezout_gcd])
 *  for all fraction reduction, coprimality of powers, common-factor bounding,
 *  and coprime difference formation — with zero [Nat.gauss].
 *
 *  Composes:
 *    - N13_SignedCFLine            (`ke_a`, `ke_M`, `m11`, `m12`, `kuttaka_ext_iter`)
 *    - N15_VonMangoldtLine         (`ln_le_compat`)
 *    - N16_RadicalLine             (`rad`, `rad_pos`, `rad_le`, `rad_div_le`,
 *                                   `rad_mul_le`, `rad_pow_le`)
 *    - N18_LiouvilleLine           (`geom_sum`, `pow_diff_factor`, `geom_sum_bound`)
 *    - P87s_KuttakaModularInversion (`kuttaka_bezout_gcd`)
 *    - P109_ABC                    (`abc_conjecture`, `abc_triple`)
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Rpower Lra Arith PeanoNat ZArith Lia.
From SBP Require Import N13_SignedCFLine N15_VonMangoldtLine
                        N16_RadicalLine N18_LiouvilleLine
                        P87s_KuttakaModularInversion P109_ABC.

Open Scope R_scope.

Lemma Rpower_pow_INR : forall x n,
  0 < x -> Rpower x (INR n) = x ^ n.
Proof.
  intros x n Hx. induction n as [| k IH].
  - cbn [INR pow]. unfold Rpower. rewrite Rmult_0_l, exp_0. reflexivity.
  - rewrite S_INR. cbn [pow].
    unfold Rpower in *. rewrite Rmult_plus_distr_r, Rmult_1_l, exp_plus, exp_ln by exact Hx.
    rewrite IH. ring.
Qed.

Lemma Rpower_le_mono_base : forall x y e,
  0 < x -> x <= y -> 0 <= e -> Rpower x e <= Rpower y e.
Proof.
  intros x y e Hx Hxy He. unfold Rpower.
  assert (Hln : ln x <= ln y) by (apply ln_le_compat; assumption).
  destruct (Rle_lt_or_eq_dec _ _ (Rmult_le_compat_l e _ _ He Hln)) as [Hlt | ->];
    [left; apply exp_increasing; exact Hlt | right; reflexivity].
Qed.

(** Constructive *kuttaka* GCD on [nat] via [P87s_KuttakaModularInversion]. *)
Definition kuttaka_gcd_nat (a b : nat) : nat :=
  Z.to_nat (Z.abs (ke_a (kuttaka_ext_iter b (Z.of_nat a) (Z.of_nat b)))).

Lemma kuttaka_gcd_nat_spec : forall a b : nat,
  kuttaka_gcd_nat a b = Nat.gcd a b /\
  exists s t : Z, (s * Z.of_nat a + t * Z.of_nat b = Z.of_nat (kuttaka_gcd_nat a b))%Z.
Proof.
  intros a b.
  pose proof (kuttaka_bezout_gcd (Z.of_nat a) (Z.of_nat b)) as [_ [Hgcd Hlin]].
  rewrite (Z.abs_eq (Z.of_nat b)), Nat2Z.id in Hgcd, Hlin by lia.
  set (st := kuttaka_ext_iter b (Z.of_nat a) (Z.of_nat b)) in *.
  unfold kuttaka_gcd_nat; fold st.
  split.
  - rewrite Hgcd.
    pose proof (Z.gcd_nonneg (Z.of_nat a) (Z.of_nat b)) as Hgnn.
    apply Nat.divide_antisym.
    + apply Nat.gcd_greatest.
      * destruct (Z.gcd_divide_l (Z.of_nat a) (Z.of_nat b)) as [k Hk].
        exists (Z.to_nat k). nia.
      * destruct (Z.gcd_divide_r (Z.of_nat a) (Z.of_nat b)) as [k Hk].
        exists (Z.to_nat k). nia.
    + destruct (Nat.gcd_divide_l a b) as [ka Hka].
      destruct (Nat.gcd_divide_r a b) as [kb Hkb].
      assert (Hd : Z.divide (Z.of_nat (Nat.gcd a b)) (Z.gcd (Z.of_nat a) (Z.of_nat b)))
        by (apply Z.gcd_greatest; [exists (Z.of_nat ka); lia | exists (Z.of_nat kb); lia]).
      destruct Hd as [k Hk]. exists (Z.to_nat k). nia.
  - rewrite Z2Nat.id by (apply Z.abs_nonneg).
    destruct (Z_le_gt_dec 0 (ke_a st)) as [Hnn | Hneg].
    + exists (m11 (ke_M st)), (m12 (ke_M st)). lia.
    + exists (- m11 (ke_M st))%Z, (- m12 (ke_M st))%Z. lia.
Qed.

Lemma kuttaka_bezout_coprime : forall a b : nat,
  (exists s t : Z, (s * Z.of_nat a + t * Z.of_nat b = 1)%Z) ->
  Nat.gcd a b = 1%nat.
Proof.
  intros a b [s [t Hst]].
  destruct (Nat.gcd_divide_l a b) as [ka Hka].
  destruct (Nat.gcd_divide_r a b) as [kb Hkb].
  assert (Hdiv : Z.divide (Z.of_nat (Nat.gcd a b)) 1%Z).
  { exists (s * Z.of_nat ka + t * Z.of_nat kb)%Z. nia. }
  apply Z.divide_1_r_nonneg in Hdiv; lia.
Qed.

Lemma kuttaka_coprime_reduce : forall a b : nat,
  (1 <= b)%nat ->
  let g := kuttaka_gcd_nat a b in
  (1 <= g)%nat /\ a = (a / g * g)%nat /\ b = (b / g * g)%nat /\
  Nat.gcd (a / g) (b / g) = 1%nat.
Proof.
  intros a b Hb g.
  destruct (kuttaka_gcd_nat_spec a b) as [Hg [s [t Hst]]].
  fold g in Hg, Hst.
  assert (Hg1 : (1 <= g)%nat).
  { destruct (Nat.eq_dec g 0%nat) as [H0 | Hnz];
      [rewrite Hg in H0; apply Nat.gcd_eq_0_r in H0; lia | lia]. }
  assert (Ha : a = (a / g * g)%nat).
  { destruct (Nat.gcd_divide_l a b) as [k Hk]. rewrite <- Hg in Hk.
    rewrite Hk, Nat.div_mul by lia. reflexivity. }
  assert (Hb_eq : b = (b / g * g)%nat).
  { destruct (Nat.gcd_divide_r a b) as [k Hk]. rewrite <- Hg in Hk.
    rewrite Hk, Nat.div_mul by lia. reflexivity. }
  repeat split; try assumption.
  apply kuttaka_bezout_coprime. exists s, t. nia.
Qed.

Lemma kuttaka_bezout_pow : forall a b n : nat,
  Nat.gcd a b = 1%nat ->
  exists s t : Z, (s * Z.of_nat (a ^ n) + t * Z.of_nat (b ^ n) = 1)%Z.
Proof.
  intros a b n Hcop.
  assert (Hmul : forall x1 x2 y : nat,
    (exists s t : Z, (s * Z.of_nat x1 + t * Z.of_nat y = 1)%Z) ->
    (exists s t : Z, (s * Z.of_nat x2 + t * Z.of_nat y = 1)%Z) ->
    exists s t : Z, (s * Z.of_nat (x1 * x2) + t * Z.of_nat y = 1)%Z).
  { intros x1 x2 y [s1 [t1 H1]] [s2 [t2 H2]].
    exists (s1 * s2)%Z, (s1 * Z.of_nat x1 * t2 + t1 * s2 * Z.of_nat x2 + t1 * t2 * Z.of_nat y)%Z.
    rewrite Nat2Z.inj_mul. nia. }
  assert (Hpow_l : forall x y k : nat,
    (exists s t : Z, (s * Z.of_nat x + t * Z.of_nat y = 1)%Z) ->
    exists s t : Z, (s * Z.of_nat (x ^ k) + t * Z.of_nat y = 1)%Z).
  { intros x y k Hxy. induction k as [| k' IH]; cbn [Nat.pow].
    - exists 1%Z, 0%Z. lia.
    - apply Hmul; assumption. }
  destruct (kuttaka_gcd_nat_spec a b) as [Hg [s0 [t0 Hst0]]].
  rewrite Hg, Hcop in Hst0.
  destruct (Hpow_l a b n ltac:(exists s0, t0; exact Hst0)) as [s1 [t1 Hst1]].
  destruct (Hpow_l b (a ^ n)%nat n ltac:(exists t1, s1; lia)) as [s2 [t2 Hst2]].
  exists t2, s2. lia.
Qed.

Lemma kuttaka_gcd_sub_coprime : forall u v : nat,
  (u <= v)%nat -> Nat.gcd u v = 1%nat -> Nat.gcd u (v - u) = 1%nat.
Proof.
  intros u v Hle Hcop.
  destruct (kuttaka_gcd_nat_spec u v) as [Hg [s [t Hst]]].
  rewrite Hg, Hcop in Hst.
  apply kuttaka_bezout_coprime.
  exists (s + t)%Z, t. rewrite Nat2Z.inj_sub by exact Hle. lia.
Qed.

(** [P109_ABC.abc_conjecture] implies Roth's exponent-2 lower bound for every
    irrational [n]-th root [m^(1/n)] ([m >= 2], [n >= 2]). *)
Theorem abc_implies_nth_root_lower : forall (m n : nat),
  abc_conjecture ->
  (2 <= m)%nat -> (2 <= n)%nat ->
  let alpha := Rpower (INR m) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall (p : Z) (q : nat), (1 <= q)%nat ->
        C / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q).
Proof.
  intros m n Habc Hm Hn alpha Hirr eps Heps.
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; lia).
  assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
  assert (Halpha_pos : 0 < alpha) by (unfold alpha, Rpower; apply exp_pos).
  assert (Halpha_pow : alpha ^ n = INR m).
  { rewrite <- Rpower_pow_INR by exact Halpha_pos.
    unfold alpha. rewrite Rpower_mult.
    replace (/ INR n * INR n) with 1 by (field; lra).
    apply Rpower_1; exact Hm_pos. }
  set (eps1 := eps / INR n).
  assert (Heps1 : 0 < eps1) by (unfold eps1; apply Rdiv_lt_0_compat; lra).
  destruct (Habc eps1 Heps1) as [K [HK Hbound]].
  set (B := alpha + 1).
  set (M := INR n * B ^ (n - 1)).
  assert (HM_pos : 0 < M) by (unfold M, B; apply Rmult_lt_0_compat; [lra | apply pow_lt; lra]).
  set (K1 := Rpower K (/ (1 + eps1)) * (INR m * B)).
  assert (HK1_pos : 0 < K1) by (unfold K1, B; apply Rmult_lt_0_compat; [unfold Rpower; apply exp_pos | nra]).
  set (C0 := Rmin (Rmin 1 alpha) (/ (M * K1))).
  assert (HC_pos : 0 < C0).
  { unfold C0. apply Rmin_pos; [apply Rmin_pos; lra | apply Rinv_0_lt_compat; nra]. }
  exists C0. split; [exact HC_pos |].
  intros p q Hq.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hq1 : 1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (Hpow_q_ge1 : 1 <= Rpower (INR q) (2 + eps)).
  { unfold Rpower. rewrite <- exp_0.
    assert (Hln : 0 <= ln (INR q)) by (rewrite <- ln_1; apply ln_le_compat; lra).
    destruct (Req_dec (ln (INR q)) 0) as [Hz | Hnz];
      [rewrite Hz, Rmult_0_r; right; reflexivity | left; apply exp_increasing; nra]. }
  destruct (Rle_lt_dec 1 (Rabs (alpha - IZR p / INR q))) as [Hfar | Hnear].
  - apply Rle_trans with 1; [| exact Hfar].
    apply Rle_trans with C0; [| apply Rle_trans with (Rmin 1 alpha); apply Rmin_l].
    apply Rmult_le_reg_r with (Rpower (INR q) (2 + eps)); [lra |].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
  - destruct (Z_le_gt_dec p 0%Z) as [Hp0 | Hp_pos].
    + assert (HpR : IZR p / INR q <= 0).
      { pose proof (IZR_le _ _ Hp0). assert (0 < / INR q) by (apply Rinv_0_lt_compat; lra).
        unfold Rdiv. nra. }
      apply Rle_trans with alpha.
      * apply Rle_trans with C0; [| apply Rle_trans with (Rmin 1 alpha); [apply Rmin_l | apply Rmin_r]].
        apply Rmult_le_reg_r with (Rpower (INR q) (2 + eps)); [lra |].
        unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
      * rewrite Rabs_pos_eq by lra. lra.
    + set (pn := Z.to_nat p).
      assert (Hpn_eq : IZR p = INR pn) by (unfold pn; rewrite INR_IZR_INZ, Z2Nat.id by lia; reflexivity).
      assert (Hpn1 : (1 <= pn)%nat) by (unfold pn; lia).
      set (g := kuttaka_gcd_nat pn q).
      destruct (kuttaka_coprime_reduce pn q Hq) as [Hg1 [Hpn_g [Hq_g Hcop0]]].
      fold g in Hg1, Hpn_g, Hq_g, Hcop0.
      set (p0 := (pn / g)%nat) in *. set (q0 := (q / g)%nat) in *.
      assert (Hp0_1 : (1 <= p0)%nat) by nia.
      assert (Hq0_1 : (1 <= q0)%nat) by nia.
      assert (Hq0_le : (q0 <= q)%nat) by nia.
      assert (Hfrac_eq : IZR p / INR q = INR p0 / INR q0).
      { rewrite Hpn_eq, Hpn_g, Hq_g, !mult_INR.
        assert (HgR : 0 < INR g) by (apply lt_0_INR; lia).
        assert (Hq0R : 0 < INR q0) by (apply lt_0_INR; lia).
        field. split; lra. }
      rewrite Hfrac_eq in *.
      assert (Hq0_pos : 0 < INR q0) by (apply lt_0_INR; lia).
      assert (Hp0_pos : 0 < INR p0) by (apply lt_0_INR; lia).
      assert (Hp0_le : INR p0 <= B * INR q0).
      { unfold B. apply Rabs_def2 in Hnear as [Hhi Hlo].
        apply Rmult_le_reg_r with (/ INR q0); [apply Rinv_0_lt_compat; exact Hq0_pos |].
        replace ((alpha + 1) * INR q0 * / INR q0) with (alpha + 1) by (field; lra).
        unfold Rdiv in Hhi, Hlo. lra. }
      set (u := (p0 ^ n)%nat). set (v := (m * q0 ^ n)%nat).
      assert (Hu_pos : (1 <= u)%nat) by (unfold u; pose proof (Nat.pow_nonzero p0 n ltac:(lia)); lia).
      assert (Hv_pos : (1 <= v)%nat) by (unfold v; pose proof (Nat.pow_nonzero q0 n ltac:(lia)); nia).
      assert (Huv_ne : u <> v).
      { intros Heq. apply (Hirr (Z.of_nat p0) q0 Hq0_1).
        rewrite <- INR_IZR_INZ.
        assert (Hpow_eq : (INR p0 / INR q0) ^ n = alpha ^ n).
        { rewrite Halpha_pow. unfold Rdiv. rewrite Rpow_mult_distr, pow_inv, <- !pow_INR.
          assert (HuvR : INR u = INR v) by (f_equal; exact Heq).
          unfold u, v in HuvR. rewrite mult_INR in HuvR.
          assert (Hqn_pos : 0 < INR (q0 ^ n)) by (apply lt_0_INR; pose proof (Nat.pow_nonzero q0 n ltac:(lia)); lia).
          rewrite HuvR. field; lra. }
        assert (H0 : 0 < INR p0 / INR q0) by (apply Rdiv_lt_0_compat; lra).
        rewrite <- (Rpower_1 alpha Halpha_pos), <- (Rpower_1 (INR p0 / INR q0) H0).
        replace 1 with (INR n * / INR n) by (field; lra).
        rewrite <- !Rpower_mult, !Rpower_pow_INR by assumption.
        rewrite Hpow_eq. reflexivity. }
      set (d0 := kuttaka_gcd_nat u v).
      destruct (kuttaka_coprime_reduce u v Hv_pos) as [Hd0_1 [Hu_d0 [Hv_d0 Hcop']]].
      fold d0 in Hd0_1, Hu_d0, Hv_d0, Hcop'.
      set (u' := (u / d0)%nat) in *. set (v' := (v / d0)%nat) in *.
      assert (Hd0_le_m : (d0 <= m)%nat).
      { destruct (kuttaka_bezout_pow p0 q0 n Hcop0) as [sp [tq Hbez]].
        assert (HdivZ : Z.divide (Z.of_nat d0) (Z.of_nat m)).
        { exists (sp * Z.of_nat m * Z.of_nat u' + tq * Z.of_nat v')%Z.
          assert (Hu_eq : Z.of_nat (p0 ^ n) = (Z.of_nat u' * Z.of_nat d0)%Z) by (unfold u in Hu_d0; lia).
          assert (Hv_eq : (Z.of_nat m * Z.of_nat (q0 ^ n) = Z.of_nat v' * Z.of_nat d0)%Z) by (unfold v in Hv_d0; nia).
          assert (Hm_bez : (Z.of_nat m = sp * Z.of_nat m * Z.of_nat (p0 ^ n) + tq * (Z.of_nat m * Z.of_nat (q0 ^ n)))%Z) by nia.
          transitivity (sp * Z.of_nat m * Z.of_nat (p0 ^ n) + tq * (Z.of_nat m * Z.of_nat (q0 ^ n)))%Z;
            [exact Hm_bez | rewrite Hu_eq, Hv_eq; ring]. }
        destruct HdivZ as [kz Hkz].
        assert (Hk_pos : (1 <= kz)%Z) by nia. nia. }
      assert (Hd0_bounds : (1 <= d0 <= m)%nat) by lia.
      assert (Hu'_1 : (1 <= u')%nat) by nia.
      assert (Hv'_1 : (1 <= v')%nat) by nia.
      set (w' := if Nat.ltb u' v' then (v' - u')%nat else (u' - v')%nat).
      assert (Hw'_1 : (1 <= w')%nat) by (unfold w'; destruct (Nat.ltb_spec u' v'); nia).
      assert (Hw'_eq : INR w' * INR d0 = Rabs (INR u - INR v)).
      { unfold w'. destruct (Nat.ltb_spec u' v').
        - assert (Huv_lt : (u < v)%nat) by nia.
          rewrite Rabs_left by (apply Rlt_minus, lt_INR; exact Huv_lt).
          rewrite minus_INR by lia. rewrite Hu_d0, Hv_d0, !mult_INR. ring.
        - assert (Hvu_lt : (v < u)%nat) by nia.
          rewrite Rabs_right by (pose proof (lt_INR _ _ Hvu_lt); lra).
          rewrite minus_INR by lia. rewrite Hu_d0, Hv_d0, !mult_INR. ring. }
      assert (Hrad_le : (rad (u' * w' * v') <= m * p0 * q0 * w')%nat).
      { assert (Hu'_rad : (rad u' <= p0)%nat).
        { apply Nat.le_trans with (rad u);
            [apply rad_div_le; [exact Hu'_1 | exact Hu_pos | exists d0; rewrite Nat.mul_comm; exact Hu_d0]
            | unfold u; apply rad_pow_le; lia]. }
        assert (Hv'_rad : (rad v' <= m * q0)%nat).
        { apply Nat.le_trans with (rad v);
            [apply rad_div_le; [exact Hv'_1 | exact Hv_pos | exists d0; rewrite Nat.mul_comm; exact Hv_d0] |].
          unfold v.
          assert (Hqn1 : (1 <= q0 ^ n)%nat) by (pose proof (Nat.pow_nonzero q0 n ltac:(lia)); lia).
          apply Nat.le_trans with (rad m * rad (q0 ^ n))%nat; [apply rad_mul_le; lia |].
          apply Nat.mul_le_mono; [apply rad_le; lia | apply rad_pow_le; lia]. }
        assert (Hw'_rad : (rad w' <= w')%nat) by (apply rad_le; exact Hw'_1).
        apply Nat.le_trans with (rad (u' * w') * rad v')%nat; [apply rad_mul_le; [nia | exact Hv'_1] |].
        apply Nat.le_trans with ((rad u' * rad w') * rad v')%nat; [apply Nat.mul_le_mono_r, rad_mul_le; assumption |].
        apply Nat.le_trans with ((p0 * w') * (m * q0))%nat;
          [apply Nat.mul_le_mono; [apply Nat.mul_le_mono; assumption | exact Hv'_rad] |].
        replace ((p0 * w') * (m * q0))%nat with (m * p0 * q0 * w')%nat by ring. lia. }
      assert (Habc_v' : INR v' <= K * Rpower (INR (m * p0 * q0 * w')) (1 + eps1)).
      { assert (Hrad_pos : 0 < INR (rad (u' * w' * v')%nat))
          by (apply lt_0_INR; pose proof (rad_pos (u' * w' * v')%nat); lia).
        assert (Hrad_R : Rpower (INR (rad (u' * w' * v')%nat)) (1 + eps1) <=
                         Rpower (INR (m * p0 * q0 * w')%nat) (1 + eps1))
          by (apply Rpower_le_mono_base; [exact Hrad_pos | apply le_INR; exact Hrad_le | lra]).
        destruct (Nat.ltb_spec u' v') as [Hlt | Hge].
        - assert (Htr : abc_triple u' w' v').
          { unfold abc_triple, w'.
            repeat split; try lia. apply kuttaka_gcd_sub_coprime; [lia | exact Hcop']. }
          pose proof (Hbound u' w' v' Htr) as Hbnd. nra.
        - assert (Htr : abc_triple v' w' u').
          { unfold abc_triple, w'.
            repeat split; try lia. apply kuttaka_gcd_sub_coprime; [lia | rewrite Nat.gcd_comm; exact Hcop']. }
          pose proof (Hbound v' w' u' Htr) as Hbnd.
          replace (v' * w' * u')%nat with (u' * w' * v')%nat in Hbnd by ring.
          assert (Hv'u' : INR v' <= INR u') by (apply le_INR; lia). nra. }
      assert (Hq0n_le_v' : INR q0 ^ n <= INR v').
      { rewrite <- pow_INR. apply le_INR.
        assert (Hv_ge : (q0 ^ n * d0 <= v)%nat) by (unfold v; nia). nia. }
      assert (Harg_le : INR (m * p0 * q0 * w')%nat <= (INR m * B) * (INR q0 * INR q0) * Rabs (INR u - INR v)).
      { rewrite !mult_INR.
        assert (Hw'_le : INR w' <= Rabs (INR u - INR v)).
        { rewrite <- Hw'_eq. assert (1 <= INR d0) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
          assert (0 <= INR w') by apply pos_INR. nra. }
        assert (H1 : INR m * INR p0 * INR q0 <= INR m * B * (INR q0 * INR q0))
          by (replace (INR m * B * (INR q0 * INR q0)) with (INR m * (B * INR q0) * INR q0) by ring;
              apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]).
        apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra] | apply pos_INR | exact H1 | exact Hw'_le]. }
      assert (Habs_uv_pos : 0 < Rabs (INR u - INR v))
        by (rewrite <- Hw'_eq; apply Rmult_lt_0_compat; apply lt_0_INR; lia).
      assert (Hq0n_bound :
        INR q0 ^ n <= K * Rpower ((INR m * B) * (INR q0 * INR q0) * Rabs (INR u - INR v)) (1 + eps1)).
      { apply Rle_trans with (INR v'); [exact Hq0n_le_v' |].
        apply Rle_trans with (K * Rpower (INR (m * p0 * q0 * w')%nat) (1 + eps1)); [exact Habc_v' |].
        apply Rmult_le_compat_l; [lra |].
        apply Rpower_le_mono_base; [apply lt_0_INR; apply Nat.mul_pos_pos; [apply Nat.mul_pos_pos; [apply Nat.mul_pos_pos; lia | lia] | lia] | exact Harg_le | lra]. }
      assert (Hinv_e : 0 < / (1 + eps1)) by (apply Rinv_0_lt_compat; lra).
      pose proof (Rpower_le_mono_base _ _ (/ (1 + eps1)) ltac:(apply pow_lt; exact Hq0_pos) Hq0n_bound ltac:(left; exact Hinv_e)) as Hpow_inv.
      rewrite <- Rpower_pow_INR in Hpow_inv by exact Hq0_pos.
      rewrite Rpower_mult in Hpow_inv.
      rewrite <- Rpower_mult_distr in Hpow_inv by (try exact HK; unfold Rpower; apply exp_pos).
      rewrite Rpower_mult in Hpow_inv.
      replace ((1 + eps1) * / (1 + eps1)) with 1 in Hpow_inv by (field; lra).
      rewrite Rpower_1 in Hpow_inv by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [unfold B; nra | nra] | exact Habs_uv_pos]).
      replace (Rpower K (/ (1 + eps1)) * (INR m * B * (INR q0 * INR q0) * Rabs (INR u - INR v)))
        with (K1 * (INR q0 * INR q0) * Rabs (INR u - INR v)) in Hpow_inv by (unfold K1; ring).
      assert (Hpoly_diff : Rabs ((INR p0 / INR q0) ^ n - alpha ^ n) = Rabs (INR u - INR v) / (INR q0 ^ n)).
      { rewrite Halpha_pow.
        replace ((INR p0 / INR q0) ^ n - INR m) with ((INR u - INR v) / (INR q0 ^ n)).
        - unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ INR q0 ^ n))
            by (left; apply Rinv_0_lt_compat, pow_lt; exact Hq0_pos). reflexivity.
        - unfold u, v, Rdiv. rewrite mult_INR, !pow_INR, Rpow_mult_distr, pow_inv.
          field. apply pow_nonzero; lra. }
      assert (Hpoly_lb : / K1 / Rpower (INR q) (2 + eps) <= Rabs ((INR p0 / INR q0) ^ n - alpha ^ n)).
      { rewrite Hpoly_diff.
        assert (Hexp_le : INR n - INR n * / (1 + eps1) <= eps).
        { apply Rmult_le_reg_r with (1 + eps1); [lra |].
          replace ((INR n - INR n * / (1 + eps1)) * (1 + eps1))
            with (INR n * eps1) by (field; lra).
          replace (INR n * eps1) with eps by (unfold eps1; field; lra).
          nra. }
        assert (Hq0_ge1 : 1 <= INR q0) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
        assert (Hpow_cmp : Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1))) <= Rpower (INR q) (2 + eps)).
        { apply Rle_trans with (Rpower (INR q0) (2 + eps)).
          - unfold Rpower.
            assert (Hln : 0 <= ln (INR q0)) by (rewrite <- ln_1; apply ln_le_compat; lra).
            assert (Hmul : (2 + (INR n - INR n * / (1 + eps1))) * ln (INR q0) <= (2 + eps) * ln (INR q0)) by nra.
            destruct (Rle_lt_or_eq_dec _ _ Hmul) as [Hlt | ->];
              [left; apply exp_increasing; exact Hlt | right; reflexivity].
          - apply Rpower_le_mono_base; [exact Hq0_pos | apply le_INR; exact Hq0_le | lra]. }
        apply Rle_trans with (/ K1 / Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1)))).
        - unfold Rdiv. apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HK1_pos |].
          apply Rinv_le_contravar; [unfold Rpower; apply exp_pos | exact Hpow_cmp].
        - apply Rmult_le_reg_r with (K1 * (INR q0 ^ n) * Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1))));
            [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact HK1_pos | apply pow_lt; exact Hq0_pos] | unfold Rpower; apply exp_pos] |].
          replace (/ K1 / Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1))) *
                   (K1 * INR q0 ^ n * Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1)))))
            with (INR q0 ^ n) by (field; repeat split; try lra; apply Rgt_not_eq; unfold Rpower; apply exp_pos).
          replace (Rabs (INR u - INR v) / INR q0 ^ n *
                   (K1 * INR q0 ^ n * Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1)))))
            with (K1 * Rabs (INR u - INR v) * Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1))))
            by (field; apply pow_nonzero; lra).
          replace (Rpower (INR q0) (2 + (INR n - INR n * / (1 + eps1))))
            with ((INR q0 * INR q0) * (INR q0 ^ n) / Rpower (INR q0) (INR n * / (1 + eps1))).
          + apply Rmult_le_reg_r with (Rpower (INR q0) (INR n * / (1 + eps1))); [unfold Rpower; apply exp_pos |].
            replace (K1 * Rabs (INR u - INR v) *
                     (INR q0 * INR q0 * INR q0 ^ n / Rpower (INR q0) (INR n * / (1 + eps1))) *
                     Rpower (INR q0) (INR n * / (1 + eps1)))
              with (INR q0 ^ n * (K1 * (INR q0 * INR q0) * Rabs (INR u - INR v)))
              by (field; apply Rgt_not_eq; unfold Rpower; apply exp_pos).
            apply Rmult_le_compat_l; [apply pow_le; lra | exact Hpow_inv].
          + rewrite <- Rpower_pow_INR by exact Hq0_pos.
            replace (INR q0 * INR q0) with (exp (2 * ln (INR q0))).
            * unfold Rpower, Rdiv. rewrite <- exp_Ropp, <- !exp_plus. f_equal; ring.
            * replace (2 * ln (INR q0)) with (ln (INR q0) + ln (INR q0)) by ring.
              rewrite exp_plus, exp_ln by exact Hq0_pos. reflexivity. }
      assert (Hpoly_ub : Rabs ((INR p0 / INR q0) ^ n - alpha ^ n) <= M * Rabs (alpha - INR p0 / INR q0)).
      { rewrite pow_diff_factor, Rabs_mult.
        replace (Rabs (INR p0 / INR q0 - alpha)) with (Rabs (alpha - INR p0 / INR q0))
          by (rewrite <- Rabs_Ropp; f_equal; ring).
        assert (Hgs : 0 <= geom_sum n (INR p0 / INR q0) alpha <= M).
        { unfold M. apply geom_sum_bound; [| unfold B; lra].
          split; [left; apply Rdiv_lt_0_compat; lra |].
          apply Rmult_le_reg_r with (INR q0); [exact Hq0_pos |].
          unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. lra. }
        rewrite (Rabs_pos_eq (geom_sum n (INR p0 / INR q0) alpha)) by lra.
        pose proof (Rabs_pos (alpha - INR p0 / INR q0)). nra. }
      apply Rle_trans with (/ (M * K1) / Rpower (INR q) (2 + eps)).
      * unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | unfold C0; apply Rmin_r].
      * apply Rmult_le_reg_l with M; [exact HM_pos |].
        replace (M * (/ (M * K1) / Rpower (INR q) (2 + eps)))
          with (/ K1 / Rpower (INR q) (2 + eps)) by (field; repeat split; lra).
        lra.
Qed.
