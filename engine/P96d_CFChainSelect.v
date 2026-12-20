(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P96d_CFChainSelect.v — the gap from leading zeros, and a three-stage
    continued fraction whose stages are rebases.

    A new add/sub variant of P94: before the operation starts, the leading
    zeros of the gap word give its class, and the class chooses a
    three-stage CF chain. Stage j rebases its numerator into conditioning
    base j; the stage's partial denominator carries the same rebase constant,
    so the CF value is unchanged (cf3_equiv) and each stage works on a
    conditioned linear. The ln CF's first divide absorbs the rebase as its
    inverse constant K = q / sigma (merged_rebase), the form P96c measures.

    THE GAP FROM THE OPERANDS
      gap_xor        a - b = (a xor b) - 2 (b land lnot a), every a b in Z
      gap_le_xor     0 <= b <= a: a - b <= a xor b, so the octave of a xor b
                     (its leading zeros) bounds the gap's from above
                     (P85s xor_prefix_gap is the same bound)
      gap_eq_xor     b land lnot a = 0: a - b = a xor b
      clz32          leading zeros of a 32-bit word by bit tests from bit 31
      gap_class      0 < g < 2^32: 2^(31 - clz32 g) <= g < 2^(32 - clz32 g)
    The two operands alone give the class exactly only when the borrow term
    b land lnot a is 0: a = 0xC1000000, b = 0xC0FFFFFF have gap 1 (clz 31)
    and a xor b = 0x01FFFFFF (clz 7) (borrow_example).

    THE CHAIN
      cf3            b0 + a1 / (b1 + a2 / (b2 + a3 / b3))
      cf3_equiv      stage constants c1 c2 c3 <> 0 (the three rebases):
                     numerators c_(j-1) c_j a_j, denominators c_j b_j,
                     same value
      merged_rebase  (s x - q)/(s x + q) = (x - q/s)/(x + q/s): the rebase s
                     of the ln CF input is the constant K = q / s in its
                     first divide
      chain_choice   the chain is a function of clz32 of the gap alone,
                     fixed before the CF runs (chain_choice_class)

    CONDITIONED, THE LN IS LINEAR (no ln evaluated)
      ln_ratio_u     ln(gs/K) = ln(1+u) - ln(1-u), u = (gs - K)/(gs + K)
      bucket_u       |gs - K| <= d K, 0 <= d < 2: |u| <= d / (2 - d)
      ln_linear      |u| <= U < 1: |ln(1+u) - ln(1-u) - 2u| <= 2U^2/(1-U^2) |u|
                     (P96a mvt_lip)
      no_ln_code     bucket half width d = 2/257: 2u is ln(gs/K) within
                     65536/65535 code at 2^23 codes per neper; the rebase
                     divide alone replaces the ln
    The exp of the gap is not removed here: the sum's t = e^-x is linear in
    the in-slot residue only with P96a's chord error (piece_error).

    THE DIFFERENCE BY REBASE (cf_dif_rb), c = ln B of the word's base
      cls_K, cls_L   per clz32 class j: the rebase inverse constant K_j and
                     L_j = round(2^23 ln(K_j c / 2^23)); native e, c = 1;
                     only L_j depends on the base
      rb_window      0 < g < 2^24: 10000 |g - K_j| <= 4143 K_j, so
                     |u| <= 0.2611 by bucket_u
      ln_gap_split   ln(g c / q) = ln(K c / q) + ln(1+u) - ln(1-u), any base c
      diff_split_rb  corr_diff x = ln x + ln((1 - e^-x)/x)
      cf_dif_rb      g < 2 Np: L_j + ln CF(u, 3 levels) - ln CF of the exp
                     CF denominator term; g >= 2 Np: P96c
      rb_reference   values the Python mirror returns
    THE REBASE BOUNDS THE ARITHMETIC (rb_operands)
      Every gap under 2 Np, the 3-level ln CF on u (ln_cf_u_stages):
        |num q| < 2^47, |u| <= 2796204, u^2 < 2^47, 0 <= v <= 932069,
        9 v q < 2^47, partial denominators >= 40744665, 24398236, 8068142,
        |2 u q| < 2^47, result |n| <= 5814540 (ln 2 * 2^23).
      Every multiply and divide operand fits 48 signed bits.
    Measured (Python integer mirror, 300000 gaps log-uniform over
    1 .. 144229622, f64 reference): difference max 3.6 codes at 3 ln CF
    levels on u, 5.6 at 2. Fixed op count for every gap.

    No admissions. The Z theorems are closed under the global context; the R
    theorems use the Stdlib reals axioms.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Psatz.
From SBP Require Import P96a_ChordPieceError P85d_HeterodyneDifference.
From SBP Require Import P96_ChainCorrection P96c_CFChain.
From Stdlib Require Import List.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** 1. THE GAP AND THE XOR OF THE OPERANDS                                    *)
(** ========================================================================= *)

Lemma split_bits : forall x y, x = Z.land x y + Z.land x (Z.lnot y).
Proof.
  intros x y. rewrite Z.add_nocarry_lxor.
  - apply Z.bits_inj'. intros n Hn.
    rewrite Z.lxor_spec, !Z.land_spec, Z.lnot_spec by lia.
    destruct (Z.testbit x n), (Z.testbit y n); reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, Z.lnot_spec, Z.bits_0 by lia.
    destruct (Z.testbit x n), (Z.testbit y n); reflexivity.
Qed.

Lemma xor_split : forall a b,
  Z.lxor a b = Z.land a (Z.lnot b) + Z.land b (Z.lnot a).
Proof.
  intros a b. rewrite Z.add_nocarry_lxor.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.lxor_spec, !Z.land_spec, !Z.lnot_spec by lia.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
  - apply Z.bits_inj'. intros n Hn.
    rewrite !Z.land_spec, !Z.lnot_spec, Z.bits_0 by lia.
    destruct (Z.testbit a n), (Z.testbit b n); reflexivity.
Qed.

Theorem gap_xor : forall a b,
  a - b = Z.lxor a b - 2 * Z.land b (Z.lnot a).
Proof.
  intros a b.
  pose proof (split_bits a b) as Ha. pose proof (split_bits b a) as Hb.
  pose proof (xor_split a b) as Hx. rewrite (Z.land_comm b a) in Hb.
  lia.
Qed.

Theorem gap_le_xor : forall a b, 0 <= b <= a -> a - b <= Z.lxor a b.
Proof.
  intros a b Hab. rewrite gap_xor.
  assert (0 <= Z.land b (Z.lnot a)) by (apply Z.land_nonneg; lia).
  lia.
Qed.

Theorem gap_eq_xor : forall a b,
  Z.land b (Z.lnot a) = 0 -> a - b = Z.lxor a b.
Proof. intros a b H. rewrite gap_xor, H. ring. Qed.

(** Leading zeros of a 32-bit word, by bit tests from bit 31 down. *)
Fixpoint clz_aux (n : nat) (g : Z) : Z :=
  match n with
  | O => 0
  | S n' => if Z.testbit g (Z.of_nat n') then 0 else 1 + clz_aux n' g
  end.

Definition clz32 (g : Z) : Z := clz_aux 32 g.

Lemma clz_aux_spec : forall n g, 0 < g < 2 ^ Z.of_nat n ->
  clz_aux n g = Z.of_nat n - 1 - Z.log2 g.
Proof.
  induction n as [| n IH]; intros g Hg.
  - simpl in Hg. lia.
  - pose proof (Z.log2_nonneg g).
    assert (Hl : Z.log2 g < Z.of_nat (S n)) by (apply Z.log2_lt_pow2; lia).
    change (clz_aux (S n) g)
      with (if Z.testbit g (Z.of_nat n) then 0 else 1 + clz_aux n g).
    rewrite Nat2Z.inj_succ in *.
    destruct (Z.testbit g (Z.of_nat n)) eqn:Tb; cbv iota beta.
    + assert (Z.log2 g = Z.of_nat n).
      { destruct (Z.eq_dec (Z.log2 g) (Z.of_nat n)) as [E | E]; [exact E |].
        rewrite Z.bits_above_log2 in Tb by lia. discriminate. }
      lia.
    + assert (Z.log2 g <> Z.of_nat n).
      { intros E. rewrite <- E, Z.bit_log2 in Tb by lia. discriminate. }
      rewrite IH; [lia |]. split; [lia |]. apply Z.log2_lt_pow2; lia.
Qed.

(** The gap's class: clz of the gap word bounds it by two powers of the
    word's bit weights. *)
Theorem gap_class : forall g, 0 < g < 2 ^ 32 ->
  2 ^ (31 - clz32 g) <= g < 2 ^ (32 - clz32 g).
Proof.
  intros g Hg. unfold clz32. rewrite clz_aux_spec by (change (Z.of_nat 32) with 32; lia).
  pose proof (Z.log2_spec g ltac:(lia)) as [H1 H2].
  change (Z.of_nat 32) with 32.
  replace (31 - (32 - 1 - Z.log2 g)) with (Z.log2 g) by lia.
  replace (32 - (32 - 1 - Z.log2 g)) with (Z.succ (Z.log2 g)) by lia.
  lia.
Qed.

(** A borrow puts the top differing bit above the gap's. *)
Theorem borrow_example :
  let a := 3238002688 in let b := 3238002687 in
  a - b = 1 /\ clz32 (a - b) = 31 /\ clz32 (Z.lxor a b) = 7.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** ========================================================================= *)
(** 2. THE CHAIN, CHOSEN BEFORE THE OPERATION                                 *)
(** ========================================================================= *)

(** Three stage constants per octave. *)
Record Chain := mkChain { st1 : Z; st2 : Z; st3 : Z }.

(** The chain the gap's clz class selects; a table, fixed before the CF. *)
Definition chain_choice (table : Z -> Chain) (g : Z) : Chain :=
  table (clz32 g).

Theorem chain_choice_class : forall table g g',
  clz32 g = clz32 g' -> chain_choice table g = chain_choice table g'.
Proof. intros table g g' H. unfold chain_choice. rewrite H. reflexivity. Qed.

(** ========================================================================= *)
(** 3. REBASE STAGES DO NOT CHANGE THE CF                                     *)
(** ========================================================================= *)

Open Scope R_scope.

Definition cf3 (b0 a1 b1 a2 b2 a3 b3 : R) : R :=
  b0 + a1 / (b1 + a2 / (b2 + a3 / b3)).

(** Stage j rebases by c_j: its numerator by c_(j-1) c_j, its partial
    denominator by c_j. *)
Theorem cf3_equiv : forall b0 a1 b1 a2 b2 a3 b3 c1 c2 c3,
  c1 <> 0 -> c2 <> 0 -> c3 <> 0 -> b3 <> 0 ->
  b2 + a3 / b3 <> 0 -> b1 + a2 / (b2 + a3 / b3) <> 0 ->
  cf3 b0 a1 b1 a2 b2 a3 b3
  = cf3 b0 (c1 * a1) (c1 * b1) (c1 * c2 * a2) (c2 * b2) (c2 * c3 * a3) (c3 * b3).
Proof.
  intros b0 a1 b1 a2 b2 a3 b3 c1 c2 c3 H1 H2 H3 Hb3 Hd2 Hd1. unfold cf3.
  assert (E3 : c2 * c3 * a3 / (c3 * b3) = c2 * (a3 / b3)) by (field; tauto).
  rewrite E3.
  replace (c2 * b2 + c2 * (a3 / b3)) with (c2 * (b2 + a3 / b3)) by ring.
  set (X := b2 + a3 / b3) in *.
  assert (E2 : c1 * c2 * a2 / (c2 * X) = c1 * (a2 / X)) by (field; tauto).
  rewrite E2.
  replace (c1 * b1 + c1 * (a2 / X)) with (c1 * (b1 + a2 / X)) by ring.
  set (Y := b1 + a2 / X) in *.
  f_equal. field. tauto.
Qed.

(** The ln CF input rebased by s is the constant K = q / s in its first
    divide. *)
Theorem merged_rebase : forall x s q, 0 < s -> 0 < q -> s * x + q <> 0 ->
  (s * x - q) / (s * x + q) = (x - q / s) / (x + q / s).
Proof.
  intros x s q Hs Hq Hd.
  assert (x + q / s <> 0).
  { intros C. apply Hd. replace (s * x + q) with (s * (x + q / s)) by (field; lra).
    rewrite C. ring. }
  field. repeat split; try assumption; lra.
Qed.

(** ========================================================================= *)
(** 4. CONDITIONED BY REBASE, THE LN IS THE FIRST DIVIDE                       *)
(** ========================================================================= *)

(** ln((1+u)/(1-u)) - 2u, the tail the first divide leaves. *)
Definition lin_err (u : R) : R := ln (1 + u) - ln (1 - u) - 2 * u.

Lemma d_lin_err : forall x, -1 < x < 1 ->
  derivable_pt_lim lin_err x (2 * x ^ 2 / (1 - x ^ 2)).
Proof.
  intros x Hx.
  assert (H : derivable_pt_lim
    (comp ln (fct_cte 1 + id) - comp ln (fct_cte 1 - id) - mult_real_fct 2 id)%F x
    (/ (1 + x) * (0 + 1) - / (1 - x) * (0 - 1) - 2 * 1)).
  { apply derivable_pt_lim_minus; [apply derivable_pt_lim_minus |].
    - apply (derivable_pt_lim_comp (fct_cte 1 + id)%F ln x).
      + apply derivable_pt_lim_plus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
      + apply derivable_pt_lim_ln. unfold plus_fct, fct_cte, id. lra.
    - apply (derivable_pt_lim_comp (fct_cte 1 - id)%F ln x).
      + apply derivable_pt_lim_minus; [apply derivable_pt_lim_const | apply derivable_pt_lim_id].
      + apply derivable_pt_lim_ln. unfold minus_fct, fct_cte, id. lra.
    - apply derivable_pt_lim_scal, derivable_pt_lim_id. }
  replace (2 * x ^ 2 / (1 - x ^ 2))
    with (/ (1 + x) * (0 + 1) - / (1 - x) * (0 - 1) - 2 * 1)
    by (field; repeat split; intro; simpl in *; nra).
  exact H.
Qed.

(** |u| <= U < 1: the tail is at most 2 U^2 / (1 - U^2) |u|. *)
Theorem ln_linear : forall U u, 0 <= U < 1 -> Rabs u <= U ->
  Rabs (lin_err u) <= 2 * U ^ 2 / (1 - U ^ 2) * Rabs u.
Proof.
  intros U u HU Hu.
  assert (H0 : lin_err 0 = 0).
  { unfold lin_err. rewrite Rplus_0_r, Rminus_0_r, ln_1. ring. }
  replace (lin_err u) with (lin_err u - lin_err 0) by (rewrite H0; ring).
  replace (Rabs u) with (Rabs (u - 0)) by (f_equal; ring).
  apply (mvt_lip lin_err (fun x => 2 * x ^ 2 / (1 - x ^ 2))).
  intros x Hx.
  pose proof (Rle_abs u) as Hu1. pose proof (Rle_abs (- u)) as Hu2.
  rewrite Rabs_Ropp in Hu2.
  assert (Hxb : - U <= x <= U).
  { unfold Rmin, Rmax in Hx. destruct (Rle_dec u 0); lra. }
  assert (Hx2 : x ^ 2 <= U ^ 2) by (simpl; nra).
  assert (Hx2' : 0 <= x ^ 2) by (simpl; nra).
  assert (HU2 : U ^ 2 < 1) by (simpl; nra).
  split.
  - apply d_lin_err. lra.
  - rewrite Rabs_pos_eq.
    + unfold Rdiv. apply Rmult_le_compat; try nra.
      * apply Rlt_le, Rinv_0_lt_compat. nra.
      * apply Rinv_le_contravar; nra.
    + apply Rmult_le_pos; [nra | apply Rlt_le, Rinv_0_lt_compat; nra].
Qed.

(** The rebase as K: a bucket of half width d K puts u inside d / (2 - d). *)
Theorem bucket_u : forall gs K d, 0 < K -> 0 <= d < 2 ->
  Rabs (gs - K) <= d * K -> Rabs ((gs - K) / (gs + K)) <= d / (2 - d).
Proof.
  intros gs K d HK Hd Hb.
  assert (Hlo : (2 - d) * K <= gs + K).
  { destruct (Rcase_abs (gs - K)) as [Hn | Hp];
      [rewrite Rabs_left in Hb by lra | rewrite Rabs_right in Hb by lra]; nra. }
  assert (Hpos : 0 < gs + K) by nra.
  set (y := (gs - K) / (gs + K)).
  assert (Hy : Rabs y * (gs + K) = Rabs (gs - K)).
  { replace (gs - K) with (y * (gs + K)) by (unfold y; field; lra).
    rewrite Rabs_mult, (Rabs_pos_eq (gs + K)) by lra. reflexivity. }
  pose proof (Rabs_pos y).
  apply (Rmult_le_reg_r (2 - d)); [lra |].
  replace (d / (2 - d) * (2 - d)) with d by (field; lra).
  apply (Rmult_le_reg_r K); [lra |]. nra.
Qed.

(** gs / K is (1+u)/(1-u): the ln of the conditioned linear. *)
Theorem ln_ratio_u : forall gs K, 0 < gs -> 0 < K ->
  ln (gs / K) = ln (1 + (gs - K) / (gs + K)) - ln (1 - (gs - K) / (gs + K)).
Proof.
  intros gs K Hg HK.
  assert (E1 : 1 + (gs - K) / (gs + K) = 2 * gs / (gs + K)) by (field; lra).
  assert (E2 : 1 - (gs - K) / (gs + K) = 2 * K / (gs + K)) by (field; lra).
  assert (P1 : 0 < 2 * gs / (gs + K)) by (apply Rdiv_lt_0_compat; lra).
  assert (P2 : 0 < 2 * K / (gs + K)) by (apply Rdiv_lt_0_compat; lra).
  rewrite E1, E2.
  replace (gs / K) with (2 * gs / (gs + K) * / (2 * K / (gs + K))) by (field; lra).
  rewrite ln_mult, ln_Rinv by (try apply Rinv_0_lt_compat; lra). ring.
Qed.

(** No ln: with the bucket half width d = 2/257 (|u| <= 1/256), 2u is ln(gs/K)
    within 65536/65535 of a code of 2^23 per neper. *)
Theorem no_ln_code : forall gs K, 0 < gs -> 0 < K ->
  Rabs (gs - K) <= 2 / 257 * K ->
  8388608 * Rabs (ln (gs / K) - 2 * ((gs - K) / (gs + K))) <= 65536 / 65535.
Proof.
  intros gs K Hg HK Hb.
  pose proof (bucket_u gs K (2 / 257) HK ltac:(lra) Hb) as Hu.
  replace (2 / 257 / (2 - 2 / 257)) with (/ 256) in Hu by field.
  pose proof (ln_linear (/ 256) ((gs - K) / (gs + K)) ltac:(lra) Hu) as Hl.
  rewrite ln_ratio_u by assumption. fold (lin_err ((gs - K) / (gs + K))).
  replace (2 * (/ 256) ^ 2 / (1 - (/ 256) ^ 2)) with (2 / 65535) in Hl by field.
  pose proof (Rabs_pos (lin_err ((gs - K) / (gs + K)))).
  nra.
Qed.

(** ========================================================================= *)
(** 5. THE REBASE TABLE ON THE CLZ CLASS, MERGED INTO THE LN CF               *)
(** ========================================================================= *)

Close Scope R_scope.
Open Scope Z_scope.

(** Class j = clz32 g holds g in [2^(31-j), 2^(32-j)). Its conditioning
    rebase is the inverse constant K_j in the ln CF's first divide
    (merged_rebase); L_j = round(2^23 ln(K_j c / 2^23)) carries the word's
    base, c = ln B. These tables are for native base e (c = 1, P96 CH_R);
    another base changes L_j only. Entries j < 8 are unused (g >= 2^24). *)
Definition cls_K : list Z :=
  [
    1; 1; 1; 1; 1; 1; 1; 1; 11863283; 5931642; 2965821; 1482910; 741455;
    370728; 185364; 92682; 46341; 23170; 11585; 5793; 2896; 1448; 724; 362;
    181; 91; 45; 23; 11; 6; 3; 1].

Definition cls_L : list Z :=
  [
    0; 0; 0; 0; 0; 0; 0; 0; 2907270; -2907269; -8721809; -14536352;
    -20350892; -26165421; -31979961; -37794501; -43609041; -49423762;
    -55238302; -61052118; -66868106; -72682646; -78497186; -84311726;
    -90126266; -95894587; -101801820; -107431988; -113619416; -118704052;
    -124518592; -133734420].

Definition K_of (g : Z) : Z := nth (Z.to_nat (clz32 g)) cls_K 1.
Definition L_of (g : Z) : Z := nth (Z.to_nat (clz32 g)) cls_L 0.

(** The ln CF from u = num / den directly: the first divide is the rebase. *)
Definition ln_cf_u (d : nat) (num den : Z) : Z :=
  let u := kdiv (num * CH_R) den in
  let v := kdiv (u * u) CH_R in
  let fix lv (k : nat) (h : Z) : Z :=
    match k with
    | O => h
    | S k' => lv k' ((2 * Z.of_nat k - 1) * CH_R
                     - kdiv (Z.of_nat k * Z.of_nat k * v * CH_R) h)
    end in
  kdiv (2 * u * CH_R) (lv d ((2 * Z.of_nat d + 1) * CH_R)).

(** Difference: g >= 2 Np as P96c; below, ln x from the rebased gap and the
    smooth term from the exp CF denominator (diff_split_rb). *)
Definition cf_dif_rb (g : Z) : Z :=
  if DIF_END <=? g then 0
  else if SQ_T <=? g then ln_cf 6 (- cf_t g)
  else L_of g + ln_cf_u 3 (g - K_of g) (g + K_of g)
       - ln_cf 6 ((exp_den g - 2 * CH_R) / 2).

Definition corr_rb (same : bool) (g : Z) : Z := if same then cf_sum g else cf_dif_rb g.

(** Every class j = 8 .. 31: 10000 |g - K_j| <= 4143 K_j over the class. *)
Definition cls_ok (j : Z) : bool :=
  let k := nth (Z.to_nat j) cls_K 1 in
  (10000 * (2 ^ (32 - j) - 1 - k) <=? 4143 * k) &&
  (10000 * (k - 2 ^ (31 - j)) <=? 4143 * k) && (0 <? k).

Lemma cls_ok_all : forall j, 8 <= j <= 31 -> cls_ok j = true.
Proof.
  intros j Hj.
  assert (H : j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/
              j = 15 \/ j = 16 \/ j = 17 \/ j = 18 \/ j = 19 \/ j = 20 \/ j = 21 \/
              j = 22 \/ j = 23 \/ j = 24 \/ j = 25 \/ j = 26 \/ j = 27 \/ j = 28 \/
              j = 29 \/ j = 30 \/ j = 31) by lia.
  repeat (destruct H as [H | H]; [subst j; vm_compute; reflexivity |]).
  subst j. vm_compute. reflexivity.
Qed.

(** The rebase window: every gap under 2 Np sits within 0.4143 K of its K. *)
Theorem rb_window : forall g, 0 < g < SQ_T ->
  0 < K_of g /\ 10000 * Z.abs (g - K_of g) <= 4143 * K_of g.
Proof.
  intros g Hg. unfold SQ_T in Hg.
  assert (Hg32 : 0 < g < 2 ^ 32) by lia.
  pose proof (gap_class g Hg32) as [H1 H2].
  assert (Hj : 8 <= clz32 g <= 31).
  { split.
    - destruct (Z_lt_le_dec (clz32 g) 8) as [C | C]; [| exact C].
      assert (2 ^ 24 <= 2 ^ (31 - clz32 g)) by (apply Z.pow_le_mono_r; lia). lia.
    - destruct (Z_lt_le_dec 31 (clz32 g)) as [C | C]; [| exact C].
      assert (2 ^ (32 - clz32 g) <= 2 ^ 0) by (apply Z.pow_le_mono_r; lia).
      simpl in *. lia. }
  pose proof (cls_ok_all _ Hj) as Hok. unfold cls_ok in Hok. unfold K_of.
  apply andb_prop in Hok as [Hok Hk]. apply andb_prop in Hok as [Ha Hb].
  apply Z.leb_le in Ha, Hb. apply Z.ltb_lt in Hk.
  split; [exact Hk |].
  destruct (Z.abs_spec (g - nth (Z.to_nat (clz32 g)) cls_K 1)) as [[_ E] | [_ E]];
    rewrite E; lia.
Qed.

(** Values the Python mirror returns. *)
Theorem rb_reference :
  cf_dif_rb 1 = -133734420 /\ cf_dif_rb 1000 = -75788468 /\
  cf_dif_rb 1048576 = -17962446 /\ cf_dif_rb 8388608 = -3847646 /\
  cf_dif_rb 16777216 = -1219817 /\ cf_dif_rb 50000000 = -21660.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** 6. THE IDENTITIES BEHIND cf_dif_rb                                        *)
(** ========================================================================= *)

Open Scope R_scope.

(** ln of the gap in nepers, any base c: the rebase constant and 2-term ratio. *)
Theorem ln_gap_split : forall g K c q, 0 < g -> 0 < K -> 0 < c -> 0 < q ->
  ln (g * c / q) = ln (K * c / q)
                   + (ln (1 + (g - K) / (g + K)) - ln (1 - (g - K) / (g + K))).
Proof.
  intros g K c q Hg HK Hc Hq.
  replace (g * c / q) with (K * c / q * (g / K)) by (field; lra).
  assert (P1 : 0 < K * c / q) by (apply Rdiv_lt_0_compat; nra).
  assert (P2 : 0 < g / K) by (apply Rdiv_lt_0_compat; lra).
  rewrite ln_mult by assumption. rewrite (ln_ratio_u g K Hg HK). reflexivity.
Qed.

(** The difference: the pole as ln x, the rest smooth. *)
Theorem diff_split_rb : forall x, 0 < x ->
  corr_diff x = ln x + ln ((1 - exp (- x)) / x).
Proof.
  intros x Hx. unfold corr_diff.
  assert (He : exp (- x) < 1) by (rewrite <- exp_0; apply exp_increasing; lra).
  rewrite <- ln_mult; [| lra | apply Rdiv_lt_0_compat; lra].
  f_equal. field. lra.
Qed.

(** ========================================================================= *)
(** 7. THE REBASE BOUNDS EVERY MULTIPLY AND DIVIDE                            *)
(** ========================================================================= *)

Close Scope R_scope.
Open Scope Z_scope.

Lemma kdiv_le : forall a b c, 0 < b -> a + b / 2 <= b * c -> kdiv a b <= c.
Proof.
  intros a b c Hb H. unfold kdiv.
  replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (0 <? b) with true by (symmetry; apply Z.ltb_lt; lia).
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma kdiv_ge : forall a b c, 0 < b -> b * c <= a + b / 2 -> c <= kdiv a b.
Proof.
  intros a b c Hb H. unfold kdiv.
  replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (0 <? b) with true by (symmetry; apply Z.ltb_lt; lia).
  apply Z.div_le_lower_bound; lia.
Qed.

Lemma half : forall b, 0 < b -> 0 <= b / 2 /\ 2 * (b / 2) <= b.
Proof.
  intros b Hb. split; [apply Z.div_pos; lia |].
  pose proof (Z.mul_div_le b 2 ltac:(lia)). lia.
Qed.

(** The 3-level ln CF on u, its stages named. *)
Definition st_u (num den : Z) : Z := kdiv (num * CH_R) den.
Definition st_v (u : Z) : Z := kdiv (u * u) CH_R.
Definition st_ha (v : Z) : Z := 5 * CH_R - kdiv (9 * v * CH_R) (7 * CH_R).
Definition st_hb (v ha : Z) : Z := 3 * CH_R - kdiv (4 * v * CH_R) ha.
Definition st_hc (v hb : Z) : Z := 1 * CH_R - kdiv (1 * 1 * v * CH_R) hb.

Lemma ln_cf_u_stages : forall num den,
  ln_cf_u 3 num den =
  let u := st_u num den in let v := st_v u in
  let hc := st_hc v (st_hb v (st_ha v)) in kdiv (2 * u * CH_R) hc.
Proof. intros. reflexivity. Qed.

(** Every gap under 2 Np: each CF operand under 2^47, each partial
    denominator bounded below, the result within ln 2 * 2^23 codes. *)
Theorem rb_operands : forall g K num den u v ha hb hc, 0 < g < SQ_T ->
  K = K_of g -> num = g - K -> den = g + K ->
  u = st_u num den -> v = st_v u -> ha = st_ha v -> hb = st_hb v ha -> hc = st_hc v hb ->
  Z.abs (num * CH_R) < 2 ^ 47 /\ Z.abs u <= 2796204 /\ u * u < 2 ^ 47 /\
  0 <= v <= 932069 /\ 9 * v * CH_R < 2 ^ 47 /\
  40744665 <= ha /\ 24398236 <= hb /\ 8068142 <= hc /\
  Z.abs (2 * u * CH_R) < 2 ^ 47 /\
  Z.abs (kdiv (2 * u * CH_R) hc) <= 5814540.
Proof.
  intros g K num den u v ha hb hc Hg EK En Ed Eu Ev Ea Eb Ec.
  pose proof (rb_window g Hg) as [HK Hw]. rewrite <- EK in HK, Hw.
  assert (HKm : K <= 11863283).
  { rewrite EK. unfold K_of.
    pose proof (gap_class g ltac:(unfold SQ_T in Hg; lia)) as [H1 H2].
    assert (Hj : 8 <= clz32 g <= 31).
    { split.
      - destruct (Z_lt_le_dec (clz32 g) 8) as [C | C]; [| exact C].
        assert (2 ^ 24 <= 2 ^ (31 - clz32 g)) by (apply Z.pow_le_mono_r; lia).
        unfold SQ_T in Hg. lia.
      - destruct (Z_lt_le_dec 31 (clz32 g)) as [C | C]; [| exact C].
        assert (2 ^ (32 - clz32 g) <= 2 ^ 0) by (apply Z.pow_le_mono_r; lia).
        simpl in *. lia. }
    assert (H : forall j, 8 <= j <= 31 -> nth (Z.to_nat j) cls_K 1 <= 11863283).
    { intros j Hj'.
      assert (Hc : j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/
                   j = 15 \/ j = 16 \/ j = 17 \/ j = 18 \/ j = 19 \/ j = 20 \/ j = 21 \/
                   j = 22 \/ j = 23 \/ j = 24 \/ j = 25 \/ j = 26 \/ j = 27 \/ j = 28 \/
                   j = 29 \/ j = 30 \/ j = 31) by lia.
      repeat (destruct Hc as [Hc | Hc]; [subst j; vm_compute; discriminate |]).
      subst j. vm_compute. discriminate. }
    apply H, Hj. }
  unfold st_u, st_v, st_ha, st_hb, st_hc in *.
  change CH_R with 8388608 in *.
  assert (Hd : 0 < den /\ 3 * Z.abs num <= den /\ Z.abs num <= 4915000).
  { subst num den. destruct (Z.abs_spec (g - K)) as [[? E] | [? E]]; rewrite E in *; lia. }
  destruct Hd as [Hd0 [Hd3 HnK]].
  assert (Hu : - 2796204 <= u <= 2796204).
  { rewrite Eu. pose proof (half den Hd0) as [H0 H1].
    destruct (Z.abs_spec num) as [[? E] | [? E]]; rewrite E in Hd3;
    split; [apply kdiv_ge | apply kdiv_le | apply kdiv_ge | apply kdiv_le]; lia. }
  assert (Huu : 0 <= u * u <= 2796204 * 2796204) by nia.
  assert (Hv : 0 <= v <= 932069).
  { rewrite Ev. split; [apply kdiv_ge | apply kdiv_le]; try lia;
      change (8388608 / 2) with 4194304; lia. }
  assert (Hha : 40744665 <= ha <= 41943040).
  { rewrite Ea.
    assert (kdiv (9 * v * 8388608) (7 * 8388608) <= 1198375)
      by (apply kdiv_le; [lia | change (7 * 8388608 / 2) with 29360128; lia]).
    assert (0 <= kdiv (9 * v * 8388608) (7 * 8388608))
      by (apply kdiv_ge; [lia | change (7 * 8388608 / 2) with 29360128; lia]). lia. }
  assert (Hhb : 24398236 <= hb <= 25165824).
  { rewrite Eb. pose proof (half ha ltac:(lia)) as [H0 H1].
    assert (kdiv (4 * v * 8388608) ha <= 767588) by (apply kdiv_le; nia).
    assert (0 <= kdiv (4 * v * 8388608) ha) by (apply kdiv_ge; lia). lia. }
  assert (Hhc : 8068142 <= hc <= 8388608).
  { rewrite Ec. pose proof (half hb ltac:(lia)) as [H0 H1].
    assert (kdiv (1 * 1 * v * 8388608) hb <= 320466) by (apply kdiv_le; nia).
    assert (0 <= kdiv (1 * 1 * v * 8388608) hb) by (apply kdiv_ge; lia). lia. }
  pose proof (half hc ltac:(lia)) as [H0 H1].
  change (2 ^ 47) with 140737488355328.
  assert (A1 : Z.abs (num * 8388608) < 140737488355328).
  { rewrite Z.abs_mul. change (Z.abs 8388608) with 8388608. lia. }
  assert (A2 : Z.abs (2 * u * 8388608) < 140737488355328).
  { apply Z.abs_lt. lia. }
  assert (A3 : Z.abs (kdiv (2 * u * 8388608) hc) <= 5814540).
  { apply Z.abs_le. split; [apply kdiv_ge | apply kdiv_le]; nia. }
  assert (A4 : Z.abs u <= 2796204) by (apply Z.abs_le; lia).
  repeat split; try assumption; try lia.
Qed.
