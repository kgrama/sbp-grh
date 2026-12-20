(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P202e_SbpRidout.v — Ridout's S-Unit Diophantine Approximation Bound
 *   via [P00T_ArakelovDivisor], [P109_ABC], and [P110a_ABCRothBridge]
 *
 *  Proves:
 *    1. [S_smooth_arakelov_balance]: for an [S]-smooth integer [q = fac_prod facs],
 *       the finite [P00T_ArakelovDivisor] degree exactly equals [pc_log_rho lnB q]
 *       (so the [S]-adic product [prod_{l in S} |q|_l = 1/q] cancels archimedean
 *       height).
 *    2. [abc_implies_ridout_nth_root]: assuming [P109_ABC.abc_conjecture], for
 *       every irrational [n]-th root [alpha = m^(1/n)] ([m >= 2, n >= 2]),
 *       every finite prime-product ceiling [R_S >= 1], and every [eps > 0],
 *       there is [C > 0] such that for every [S]-smooth denominator [q >= 1]
 *       ([rad q <= R_S]) and every [p : Z]:
 *         [C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)]
 *       and equivalently (in Ridout's exact [S]-adic form):
 *         [C / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q) * (/ INR q)].
 *    3. [im_abc_implies_ridout_nth_root]: lifted directly onto [int_master]
 *       ([P02d_IntegerMaster] / [P201b_IntMasterRoth.im_rat]).
 *
 *  Zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Lia Reals Rpower Lra.
Import ListNotations.
From SBP Require Import N16_RadicalLine P00S_ProjCylinder P00T_ArakelovDivisor
                        P02d_IntegerMaster P109_ABC P110a_ABCRothBridge
                        P201b_IntMasterRoth.

Open Scope R_scope.

(** An integer [q >= 1] is [S]-smooth if its radical is bounded by [list_prod_nat S]. *)
Definition is_S_smooth (S : list nat) (q : nat) : Prop :=
  (1 <= q)%nat /\ (rad q <= list_prod_nat S)%nat.

(** Arakelov balance for an [S]-smooth integer [q = fac_prod facs]:
    the finite [P00T_ArakelovDivisor] degree exactly equals [pc_log_rho lnB q]. *)
Theorem S_smooth_arakelov_balance : forall lnB facs,
  lnB <> 0 ->
  Forall (fun pe => (1 <= fst pe)%nat) facs ->
  ad_finite_deg lnB (ad_finite (ad_principal_list lnB facs)) =
  pc_log_rho lnB (fac_prod facs).
Proof.
  intros lnB facs HlnB Hpos.
  pose proof (arakelov_product_formula lnB facs HlnB Hpos) as Hprod.
  unfold ad_deg, ad_principal_list in Hprod; simpl in Hprod.
  unfold ad_principal_list; simpl. lra.
Qed.

(** Polynomial difference upper bound: for [0 <= x <= B], [0 <= y <= B],
    [|x^n - y^n| <= n * B^(n-1) * |x - y|]. *)
Lemma pow_diff_lip : forall (n : nat) (B x y : R),
  (1 <= n)%nat ->
  0 <= x -> x <= B -> 0 <= y -> y <= B ->
  Rabs (x ^ n - y ^ n) <= INR n * B ^ (n - 1) * Rabs (x - y).
Proof.
  intros n B x y Hn Hx0 HxB Hy0 HyB.
  destruct n as [| n']; [lia |].
  replace (S n' - 1)%nat with n' by lia.
  induction n' as [| k IH].
  - simpl. rewrite !Rmult_1_r, Rmult_1_l. lra.
  - replace (x ^ S (S k) - y ^ S (S k))
      with (x * (x ^ S k - y ^ S k) + y ^ S k * (x - y)) by (simpl; ring).
    apply Rle_trans with (Rabs (x * (x ^ S k - y ^ S k)) + Rabs (y ^ S k * (x - y)));
      [apply Rabs_triang |].
    rewrite !Rabs_mult.
    rewrite (Rabs_pos_eq x Hx0), (Rabs_pos_eq (y ^ S k) (pow_le y (S k) Hy0)).
    assert (IHk : Rabs (x ^ S k - y ^ S k) <= INR (S k) * B ^ k * Rabs (x - y))
      by (apply IH; lia).
    assert (Hy_pow : y ^ S k <= B ^ S k) by (apply pow_incr; lra).
    assert (Hx_term : x * Rabs (x ^ S k - y ^ S k) <= B * (INR (S k) * B ^ k * Rabs (x - y))).
    { apply Rmult_le_compat; [exact Hx0 | apply Rabs_pos | exact HxB | exact IHk]. }
    assert (Hy_term : y ^ S k * Rabs (x - y) <= B ^ S k * Rabs (x - y)).
    { apply Rmult_le_compat_r; [apply Rabs_pos | exact Hy_pow]. }
    rewrite S_INR.
    replace (B ^ S k) with (B * B ^ k) in * by reflexivity.
    nra.
Qed.

(** [P109_ABC.abc_conjecture] implies Ridout's theorem for every irrational
    [n]-th root [alpha = m^(1/n)] and every [S]-smooth denominator [q]
    ([rad q <= R_S]): the approximation exponent sharpens from [2 + eps]
    to [1 + eps], i.e., [|alpha - p/q| * (1/q) >= C / q^(2 + eps)]. *)
Theorem abc_implies_ridout_nth_root : forall (m n R_S : nat),
  abc_conjecture ->
  (2 <= m)%nat -> (2 <= n)%nat -> (1 <= R_S)%nat ->
  let alpha := Rpower (INR m) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall (p : Z) (q : nat),
        (1 <= q)%nat -> (rad q <= R_S)%nat ->
        C / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q) /\
        C / Rpower (INR q) (2 + eps) <= Rabs (alpha - IZR p / INR q) * (/ INR q).
Proof.
  intros m n R_S Habc Hm Hn HRS alpha Hirr eps Heps.
  assert (Hm_pos : 0 < INR m) by (apply lt_0_INR; lia).
  assert (Hn_pos : 0 < INR n) by (apply lt_0_INR; lia).
  assert (HRS_pos : 0 < INR R_S) by (apply lt_0_INR; lia).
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
  set (K1 := Rpower K (/ (1 + eps1)) * (INR m * B * INR R_S)).
  assert (HK1_pos : 0 < K1)
    by (unfold K1, B; apply Rmult_lt_0_compat;
        [unfold Rpower; apply exp_pos |
         apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra]]).
  set (C0 := Rmin (Rmin 1 alpha) (/ (M * K1))).
  assert (HC_pos : 0 < C0).
  { unfold C0. apply Rmin_pos; [apply Rmin_pos; lra | apply Rinv_0_lt_compat; nra]. }
  exists C0. split; [exact HC_pos |].
  intros p q Hq Hrad_q.
  assert (Hq_pos : 0 < INR q) by (apply lt_0_INR; lia).
  assert (Hq1 : 1 <= INR q) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  (* The second inequality follows immediately from the first by multiplying by [/ INR q]. *)
  assert (Hmain : C0 / Rpower (INR q) (1 + eps) <= Rabs (alpha - IZR p / INR q)).
  { assert (Hpow_q_ge1 : 1 <= Rpower (INR q) (1 + eps)).
    { unfold Rpower. rewrite <- exp_0 at 1.
      assert (Hln : 0 <= ln (INR q))
        by (destruct (Rle_lt_or_eq_dec 1 (INR q) Hq1) as [Hlt | <-];
            [left; rewrite <- ln_1; apply ln_increasing; lra | rewrite ln_1; lra]).
      destruct (Req_dec (ln (INR q)) 0) as [Hz | Hnz];
        [rewrite Hz, Rmult_0_r; right; reflexivity | left; apply exp_increasing; apply Rmult_lt_0_compat; lra]. }
    destruct (Rle_lt_dec 1 (Rabs (alpha - IZR p / INR q))) as [Hfar | Hnear].
    - apply Rle_trans with 1; [| exact Hfar].
      apply Rle_trans with C0; [| apply Rle_trans with (Rmin 1 alpha); apply Rmin_l].
      apply Rmult_le_reg_r with (Rpower (INR q) (1 + eps)); [lra |].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
    - destruct (Z_le_gt_dec p 0%Z) as [Hp0 | Hp_pos].
      + assert (HpR : IZR p / INR q <= 0).
        { pose proof (IZR_le _ _ Hp0). assert (0 < / INR q) by (apply Rinv_0_lt_compat; lra).
          unfold Rdiv. nra. }
        apply Rle_trans with alpha.
        * apply Rle_trans with C0; [| apply Rle_trans with (Rmin 1 alpha); [apply Rmin_l | apply Rmin_r]].
          apply Rmult_le_reg_r with (Rpower (INR q) (1 + eps)); [lra |].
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
        assert (Hrad_q0 : (rad q0 <= R_S)%nat).
        { eapply Nat.le_trans; [| exact Hrad_q].
          apply rad_div_le; [exact Hq0_1 | exact Hq | exists g; lia]. }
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
        destruct (kuttaka_coprime_reduce u v Hv_pos) as [Hd0_1 [Hu_d0 [Hv_d0 Hcop_uv]]].
        fold d0 in Hd0_1, Hu_d0, Hv_d0, Hcop_uv.
        set (u' := (u / d0)%nat) in *. set (v' := (v / d0)%nat) in *.
        assert (Hu'_1 : (1 <= u')%nat) by nia.
        assert (Hv'_1 : (1 <= v')%nat) by nia.
        assert (Huv'_ne : u' <> v') by (intros Heq; apply Huv_ne; nia).
        assert (Hd0_le_m : (d0 <= m)%nat).
        { destruct (kuttaka_bezout_pow p0 q0 n Hcop0) as [sp [tq Hbez]].
          assert (HdivZ : (exists kz : Z, Z.of_nat m = kz * Z.of_nat d0)%Z).
          { exists (sp * Z.of_nat m * Z.of_nat u' + tq * Z.of_nat v')%Z.
            assert (Hu_eq : Z.of_nat (p0 ^ n) = (Z.of_nat u' * Z.of_nat d0)%Z) by (unfold u in Hu_d0; lia).
            assert (Hv_eq : (Z.of_nat m * Z.of_nat (q0 ^ n) = Z.of_nat v' * Z.of_nat d0)%Z) by (unfold v in Hv_d0; nia).
            assert (Hm_bez : (Z.of_nat m = sp * Z.of_nat m * Z.of_nat (p0 ^ n) + tq * (Z.of_nat m * Z.of_nat (q0 ^ n)))%Z) by nia.
            transitivity (sp * Z.of_nat m * Z.of_nat (p0 ^ n) + tq * (Z.of_nat m * Z.of_nat (q0 ^ n)))%Z;
              [exact Hm_bez | rewrite Hu_eq, Hv_eq; ring]. }
          destruct HdivZ as [kz Hkz].
          assert (Hk_pos : (1 <= kz)%Z) by nia. nia. }
        set (w' := (if (u' <? v')%nat then v' - u' else u' - v')%nat).
        assert (Hw'_1 : (1 <= w')%nat) by (unfold w'; destruct (Nat.ltb_spec u' v'); lia).
        assert (Hw'_eq : INR d0 * INR w' = Rabs (INR u - INR v)).
        { unfold w'. destruct (Nat.ltb_spec u' v') as [Hlt | Hge].
          - assert (Huv_lt : (u < v)%nat) by nia.
            rewrite Rabs_left by (apply Rlt_minus, lt_INR; exact Huv_lt).
            rewrite minus_INR by lia. rewrite Hu_d0, Hv_d0, !mult_INR. ring.
          - assert (Hvu_lt : (v < u)%nat) by nia.
            rewrite Rabs_right by (pose proof (lt_INR _ _ Hvu_lt); lra).
            rewrite minus_INR by lia. rewrite Hu_d0, Hv_d0, !mult_INR. ring. }
        assert (Hq0n_le_v' : INR q0 ^ n <= INR v').
        { rewrite <- pow_INR. apply le_INR.
          assert (Hv_eq : (d0 * v' = m * q0 ^ n)%nat) by (unfold v in Hv_d0; lia).
          nia. }
        assert (Habc_v' : INR v' <= K * Rpower (INR (m * p0 * R_S * w')%nat) (1 + eps1)).
        { assert (Hrad_le : (rad (u' * v' * w') <= m * p0 * R_S * w')%nat).
          { assert (Hrad_uv : (rad (u' * v') <= m * p0 * R_S)%nat).
            { assert (Hdiv_uv : Nat.divide (u' * v') (u * v)) by (exists (d0 * d0)%nat; nia).
              assert (Huv_pos : (1 <= u * v)%nat) by nia.
              eapply Nat.le_trans; [apply rad_div_le; [nia | exact Huv_pos | exact Hdiv_uv] |].
              unfold u, v.
              eapply Nat.le_trans; [apply rad_mul_le; [exact Hu_pos | exact Hv_pos] |].
              assert (Hqn_1 : (1 <= q0 ^ n)%nat) by (pose proof (Nat.pow_nonzero q0 n ltac:(lia)); lia).
              assert (Hrp : (rad (p0 ^ n) <= p0)%nat) by (apply rad_pow_le; lia).
              assert (Hrq : (rad (q0 ^ n) <= R_S)%nat)
                by (eapply Nat.le_trans; [apply rad_pow_le_rad; lia | exact Hrad_q0]).
              assert (Hrm : (rad m <= m)%nat) by (apply rad_le; lia).
              assert (Hrmq : (rad (m * q0 ^ n) <= m * R_S)%nat)
                by (eapply Nat.le_trans; [apply rad_mul_le; [lia | exact Hqn_1] | apply Nat.mul_le_mono; assumption]).
              replace (m * p0 * R_S)%nat with (p0 * (m * R_S))%nat by ring.
              apply Nat.mul_le_mono; assumption. }
            eapply Nat.le_trans; [apply rad_mul_le; [nia | exact Hw'_1] |].
            pose proof (rad_le w' Hw'_1) as Hrw. nia. }
          assert (Habc_max : INR (Nat.max u' v') <= K * Rpower (INR (rad (u' * v' * w'))) (1 + eps1)).
          { unfold w'. destruct (Nat.ltb_spec u' v') as [Hlt | Hge].
            - replace (Nat.max u' v') with v' by lia.
              assert (Htr : abc_triple u' (v' - u') v').
              { repeat split; [lia | lia | lia |].
                apply kuttaka_gcd_sub_coprime; [lia | exact Hcop_uv]. }
              pose proof (Hbound u' (v' - u')%nat v' Htr) as Hb0.
              replace (u' * (v' - u') * v')%nat with (u' * v' * (v' - u'))%nat in Hb0 by ring.
              exact Hb0.
            - replace (Nat.max u' v') with u' by lia.
              assert (Htr : abc_triple v' (u' - v') u').
              { repeat split; [lia | lia | lia |].
                apply kuttaka_gcd_sub_coprime; [lia | rewrite Nat.gcd_comm; exact Hcop_uv]. }
              pose proof (Hbound v' (u' - v')%nat u' Htr) as Hb0.
              replace (v' * (u' - v') * u')%nat with (u' * v' * (u' - v'))%nat in Hb0 by ring.
              exact Hb0. }
          apply Rle_trans with (INR (Nat.max u' v')); [apply le_INR; lia |].
          apply Rle_trans with (K * Rpower (INR (rad (u' * v' * w'))) (1 + eps1)); [exact Habc_max |].
          apply Rmult_le_compat_l; [lra |].
          apply Rpower_le_mono_base; [apply lt_0_INR; apply rad_pos | apply le_INR; exact Hrad_le | lra]. }
        assert (Harg_le : INR (m * p0 * R_S * w')%nat <= (INR m * B * INR R_S) * INR q0 * Rabs (INR u - INR v)).
        { rewrite !mult_INR.
          assert (Hw'_le : INR w' <= Rabs (INR u - INR v)).
          { rewrite <- Hw'_eq. assert (1 <= INR d0) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
            assert (0 <= INR w') by apply pos_INR. nra. }
          assert (H1 : INR m * INR p0 * INR R_S <= INR m * B * INR R_S * INR q0)
            by (replace (INR m * B * INR R_S * INR q0) with (INR m * (B * INR q0) * INR R_S) by ring;
                apply Rmult_le_compat_r; [lra | apply Rmult_le_compat_l; lra]).
          apply Rmult_le_compat; [apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra] | apply pos_INR | exact H1 | exact Hw'_le]. }
        assert (Habs_uv_pos : 0 < Rabs (INR u - INR v))
          by (rewrite <- Hw'_eq; apply Rmult_lt_0_compat; apply lt_0_INR; lia).
        assert (Hq0n_bound :
          INR q0 ^ n <= K * Rpower ((INR m * B * INR R_S) * INR q0 * Rabs (INR u - INR v)) (1 + eps1)).
        { apply Rle_trans with (INR v'); [exact Hq0n_le_v' |].
          apply Rle_trans with (K * Rpower (INR (m * p0 * R_S * w')%nat) (1 + eps1)); [exact Habc_v' |].
          apply Rmult_le_compat_l; [lra |].
          apply Rpower_le_mono_base; [apply lt_0_INR; nia | exact Harg_le | lra]. }
        assert (Hinv_e : 0 < / (1 + eps1)) by (apply Rinv_0_lt_compat; lra).
        pose proof (Rpower_le_mono_base _ _ (/ (1 + eps1)) ltac:(apply pow_lt; exact Hq0_pos) Hq0n_bound ltac:(left; exact Hinv_e)) as Hpow_inv.
        rewrite <- Rpower_pow_INR in Hpow_inv by exact Hq0_pos.
        rewrite Rpower_mult in Hpow_inv.
        rewrite <- Rpower_mult_distr in Hpow_inv by (try exact HK; unfold Rpower; apply exp_pos).
        rewrite Rpower_mult in Hpow_inv.
        replace ((1 + eps1) * / (1 + eps1)) with 1 in Hpow_inv by (field; lra).
        rewrite Rpower_1 in Hpow_inv
          by (apply Rmult_lt_0_compat;
              [apply Rmult_lt_0_compat;
               [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; unfold B; lra | lra] | exact Hq0_pos]
              | exact Habs_uv_pos]).
        replace (Rpower K (/ (1 + eps1)) * (INR m * B * INR R_S * INR q0 * Rabs (INR u - INR v)))
          with (K1 * INR q0 * Rabs (INR u - INR v)) in Hpow_inv by (unfold K1; ring).
        assert (Hpoly_diff : Rabs ((INR p0 / INR q0) ^ n - alpha ^ n) = Rabs (INR u - INR v) / (INR q0 ^ n)).
        { rewrite Halpha_pow.
          replace ((INR p0 / INR q0) ^ n - INR m) with ((INR u - INR v) / (INR q0 ^ n)).
          - unfold Rdiv. rewrite Rabs_mult, (Rabs_pos_eq (/ INR q0 ^ n))
              by (left; apply Rinv_0_lt_compat, pow_lt; exact Hq0_pos). reflexivity.
          - unfold u, v, Rdiv. rewrite mult_INR, !pow_INR, Rpow_mult_distr, pow_inv.
            field. apply pow_nonzero; lra. }
        assert (Hpoly_lb : / K1 / Rpower (INR q) (1 + eps) <= Rabs ((INR p0 / INR q0) ^ n - alpha ^ n)).
        { rewrite Hpoly_diff.
          assert (Hexp_le : INR n - INR n * / (1 + eps1) <= eps).
          { apply Rmult_le_reg_r with (1 + eps1); [lra |].
            replace ((INR n - INR n * / (1 + eps1)) * (1 + eps1)) with (INR n * eps1) by (field; lra).
            replace (INR n * eps1) with eps by (unfold eps1; field; lra). nra. }
          assert (Hq0_ge1 : 1 <= INR q0) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
          assert (Hpow_cmp : Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1))) <= Rpower (INR q) (1 + eps)).
          { apply Rle_trans with (Rpower (INR q0) (1 + eps)).
            - unfold Rpower.
              assert (Hln : 0 <= ln (INR q0))
                by (destruct (Rle_lt_or_eq_dec 1 (INR q0) Hq0_ge1) as [Hlt | <-];
                    [left; rewrite <- ln_1; apply ln_increasing; lra | rewrite ln_1; lra]).
              assert (Hmul : (1 + (INR n - INR n * / (1 + eps1))) * ln (INR q0) <= (1 + eps) * ln (INR q0)) by nra.
              destruct (Rle_lt_or_eq_dec _ _ Hmul) as [Hlt | ->];
                [left; apply exp_increasing; exact Hlt | right; reflexivity].
            - apply Rpower_le_mono_base; [exact Hq0_pos | apply le_INR; exact Hq0_le | lra]. }
          apply Rle_trans with (/ K1 / Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1)))).
          - unfold Rdiv. apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact HK1_pos |].
            apply Rinv_le_contravar; [unfold Rpower; apply exp_pos | exact Hpow_cmp].
          - apply Rmult_le_reg_r with (K1 * (INR q0 ^ n) * Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1))));
              [apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [exact HK1_pos | apply pow_lt; exact Hq0_pos] | unfold Rpower; apply exp_pos] |].
            replace (/ K1 / Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1))) *
                     (K1 * INR q0 ^ n * Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1)))))
              with (INR q0 ^ n) by (field; repeat split; try lra; apply Rgt_not_eq; unfold Rpower; apply exp_pos).
            replace (Rabs (INR u - INR v) / INR q0 ^ n *
                     (K1 * INR q0 ^ n * Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1)))))
              with (K1 * Rabs (INR u - INR v) * Rpower (INR q0) (1 + (INR n - INR n * / (1 + eps1))))
              by (field; apply pow_nonzero; lra).
            rewrite Rpower_plus, Rpower_1 by exact Hq0_pos.
            rewrite <- Rpower_pow_INR by exact Hq0_pos.
            replace (K1 * Rabs (INR u - INR v) * (INR q0 * Rpower (INR q0) (INR n - INR n * / (1 + eps1))))
              with ((K1 * INR q0 * Rabs (INR u - INR v)) * Rpower (INR q0) (INR n - INR n * / (1 + eps1))) by ring.
            replace (INR n) with (INR n * / (1 + eps1) + (INR n - INR n * / (1 + eps1))) at 1 by ring.
            rewrite Rpower_plus.
            apply Rmult_le_compat_r; [left; unfold Rpower; apply exp_pos | exact Hpow_inv]. }
        assert (Hlip : Rabs ((INR p0 / INR q0) ^ n - alpha ^ n) <= M * Rabs (INR p0 / INR q0 - alpha)).
        { apply pow_diff_lip; [lia | left; apply Rdiv_lt_0_compat; lra |
            apply Rmult_le_reg_r with (INR q0); [exact Hq0_pos | unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; nra] |
            lra | unfold B; lra]. }
        rewrite (Rabs_minus_sym (INR p0 / INR q0) alpha) in Hlip.
        apply Rle_trans with (/ (M * K1) / Rpower (INR q) (1 + eps)).
        * unfold Rdiv. apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; unfold Rpower; apply exp_pos |].
          unfold C0. apply Rmin_r.
        * apply Rmult_le_reg_l with M; [exact HM_pos |].
          replace (M * (/ (M * K1) / Rpower (INR q) (1 + eps))) with (/ K1 / Rpower (INR q) (1 + eps))
            by (field; repeat split; try lra; apply Rgt_not_eq; unfold Rpower; apply exp_pos).
          lra. }
  split; [exact Hmain |].
  replace (2 + eps) with ((1 + eps) + 1) by ring.
  rewrite Rpower_plus, Rpower_1 by exact Hq_pos.
  replace (C0 / (Rpower (INR q) (1 + eps) * INR q))
    with ((C0 / Rpower (INR q) (1 + eps)) * (/ INR q))
    by (field; split; [lra | apply Rgt_not_eq; unfold Rpower; apply exp_pos]).
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hq_pos | exact Hmain].
Qed.

(** Ridout's theorem lifted directly onto [int_master] states with [S]-smooth
    denominator [im_n m]. *)
Corollary im_abc_implies_ridout_nth_root : forall (base n : nat) (S : list nat),
  abc_conjecture ->
  (2 <= base)%nat -> (2 <= n)%nat ->
  Forall (fun l => (1 <= l)%nat) S ->
  let alpha := Rpower (INR base) (/ INR n) in
  (forall (p : Z) (q : nat), (1 <= q)%nat -> alpha <> IZR p / INR q) ->
  forall eps : R, 0 < eps ->
    exists C : R, 0 < C /\
      forall m : int_master,
        is_S_smooth S (im_n m) ->
        C / Rpower (INR (im_n m)) (2 + eps) <= Rabs (alpha - im_rat m) * (/ INR (im_n m)).
Proof.
  intros base n S Habc Hb Hn HS alpha Hirr eps Heps.
  assert (HRS : (1 <= list_prod_nat S)%nat) by (apply list_prod_nat_pos; exact HS).
  destruct (abc_implies_ridout_nth_root base n (list_prod_nat S) Habc Hb Hn HRS Hirr eps Heps)
    as [C [HC Hbound]].
  exists C. split; [exact HC |].
  intros m [H1 Hrad]. unfold im_rat.
  exact (proj2 (Hbound (im_signed m) (im_n m) H1 Hrad)).
Qed.
