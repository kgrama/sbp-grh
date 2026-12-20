(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P07_CsdLadder.v — the CSD rebase ladder for an arbitrary tap list.

    P19_NoBarrel.v:9, P53_CarryModels.v:8 and P75_Theorems.v:171 each carry one
    hard-coded five-tap sum, d*2 + d/16 + d/64 - d/1024 + d/4096, and prove
    additivity for it alone. The implementation does not work that way: a tap
    list is data (constants.py CSD_RTL_TREES, the shift-128 lists below and in
    P08_CsdLadderTable.v) and one evaluator walks it (constants.py eval_csd_ladder).

    This file models that evaluator. A ladder is a list of (shift, sign) pairs,
    `ladder` is the evaluator, and the theorems are stated for every tap list
    at once: exactness on aligned inputs, additivity on aligned inputs, and a
    truncation bound of one unit per right-shifted tap. The five-tap sum of the
    three older files is then one instance.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From SBP Require Import P06_ScaleNumerators.
From SBP Require Export P00E_NumberLineOps.

Import ListNotations.
Open Scope Z_scope.

(** ** The evaluator ([tap], [apply_tap], [ladder] lowered to P00E_NumberLineOps) *)

(** ** The exact scale a tap list denotes

    Taken over the common denominator 2^m: a tap (sh, sg) contributes
    sg * 2^(m - sh), so the ladder's exact scale is num m ts / 2^m. *)

Definition tap_num (m : Z) (t : tap) : Z :=
  let '(sh, sg) := t in if sg <? 0 then - (2 ^ (m - sh)) else 2 ^ (m - sh).

Fixpoint num (m : Z) (ts : list tap) : Z :=
  match ts with
  | [] => 0
  | t :: r => tap_num m t + num m r
  end.

(** A tap list is in range at m when every right shift is at most m. Left
    shifts are unconstrained: they never truncate. *)
Definition in_range (m : Z) (ts : list tap) : Prop :=
  forall sh sg, In (sh, sg) ts -> sh <= m.

Lemma ladder_zero : forall ts, ladder ts 0 = 0.
Proof.
  induction ts as [| [sh sg] r IH]; [reflexivity |].
  cbn [ladder apply_tap].
  rewrite Z.shiftl_0_l, Z.shiftr_0_l.
  destruct (sh <? 0), (sg <? 0); cbn; lia.
Qed.

(** ** Exactness on aligned inputs

    When the input is a multiple of 2^m no right shift in range loses a bit, so
    the ladder is exactly the rational scale. *)

Lemma apply_tap_exact : forall m sh sg v,
  0 <= m -> sh <= m -> (2 ^ m | v) ->
  2 ^ m * apply_tap v (sh, sg) = tap_num m (sh, sg) * v.
Proof.
  intros m sh sg v Hm Hsh [k Hk].
  cbn [apply_tap tap_num].
  destruct (sh <? 0) eqn:Esh.
  - apply Z.ltb_lt in Esh.
    rewrite Z.shiftl_mul_pow2 by lia.
    assert (Hp : 2 ^ (m - sh) = 2 ^ m * 2 ^ (- sh)).
    { rewrite <- Z.pow_add_r by lia. f_equal; try lia. }
    destruct (sg <? 0); rewrite Hp; try ring.
  - apply Z.ltb_ge in Esh.
    rewrite Z.shiftr_div_pow2 by lia.
    assert (Hdiv : v / 2 ^ sh = k * 2 ^ (m - sh)).
    { rewrite Hk.
      replace (2 ^ m) with (2 ^ (m - sh) * 2 ^ sh)
        by (rewrite <- Z.pow_add_r by lia; f_equal; try lia).
      rewrite Z.mul_assoc, Z.div_mul by (apply Z.pow_nonzero; lia).
      reflexivity. }
    assert (Hp : 2 ^ m * (k * 2 ^ (m - sh)) = 2 ^ (m - sh) * v).
    { rewrite Hk. ring. }
    destruct (sg <? 0).
    + rewrite Hdiv.
      replace (2 ^ m * - (k * 2 ^ (m - sh)))
        with (- (2 ^ m * (k * 2 ^ (m - sh)))) by ring.
      rewrite Hp. ring.
    + rewrite Hdiv, Hp. reflexivity.
Qed.

Theorem ladder_exact_on_aligned : forall ts m v,
  0 <= m -> in_range m ts -> (2 ^ m | v) ->
  2 ^ m * ladder ts v = num m ts * v.
Proof.
  intros ts m v Hm Hr Hdiv.
  induction ts as [| [sh sg] r IH].
  - cbn. ring.
  - cbn [ladder num].
    rewrite Z.mul_add_distr_l, Z.mul_add_distr_r.
    rewrite (apply_tap_exact m sh sg v Hm) by
      (first [apply (Hr sh sg); now left | exact Hdiv]).
    rewrite IH by (intros sh' sg' Hin; apply (Hr sh' sg'); now right).
    reflexivity.
Qed.

(** ** Additivity on aligned inputs

    This is P53_carry_factoring and P75's e2phi_distributive_aligned for every
    tap list at once: alignment to 2^m with all right shifts at most m. *)

Lemma apply_tap_additive : forall m sh sg a b,
  0 <= m -> sh <= m -> (2 ^ m | a) -> (2 ^ m | b) ->
  apply_tap (a + b) (sh, sg) = apply_tap a (sh, sg) + apply_tap b (sh, sg).
Proof.
  intros m sh sg a b Hm Hsh Ha Hb.
  cbn [apply_tap].
  destruct (sh <? 0) eqn:Esh.
  - apply Z.ltb_lt in Esh.
    rewrite !Z.shiftl_mul_pow2 by lia.
    destruct (sg <? 0); try ring.
  - apply Z.ltb_ge in Esh.
    rewrite !Z.shiftr_div_pow2 by lia.
    assert (Hpow : (2 ^ sh | 2 ^ m)).
    { exists (2 ^ (m - sh)).
      rewrite <- Z.pow_add_r by lia. f_equal; try lia. }
    assert (Hsa : (2 ^ sh | a)) by (apply (Z.divide_trans _ _ _ Hpow Ha)).
    assert (Hsb : (2 ^ sh | b)) by (apply (Z.divide_trans _ _ _ Hpow Hb)).
    destruct Hsa as [ka Hka]. destruct Hsb as [kb Hkb].
    rewrite Hka, Hkb, <- Z.mul_add_distr_r.
    rewrite !Z.div_mul by (apply Z.pow_nonzero; lia).
    destruct (sg <? 0); try ring.
Qed.

Theorem ladder_additive_on_aligned : forall ts m a b,
  0 <= m -> in_range m ts -> (2 ^ m | a) -> (2 ^ m | b) ->
  ladder ts (a + b) = ladder ts a + ladder ts b.
Proof.
  intros ts m a b Hm Hr Ha Hb.
  induction ts as [| [sh sg] r IH]; [reflexivity |].
  cbn [ladder].
  rewrite (apply_tap_additive m sh sg a b Hm) by
    (first [apply (Hr sh sg); now left | exact Ha | exact Hb]).
  rewrite IH by (intros sh' sg' Hin; apply (Hr sh' sg'); now right).
  lia.
Qed.

(** ** Truncation bound off the aligned grid

    Each right-shifted tap drops a remainder below one unit at the ladder's
    denominator, so the whole ladder sits within one unit per tap of the exact
    scale. Left-shifted taps contribute nothing to the bound. *)

Lemma apply_tap_error : forall m sh sg v,
  0 <= m -> sh <= m -> 0 <= v ->
  Z.abs (2 ^ m * apply_tap v (sh, sg) - tap_num m (sh, sg) * v) < 2 ^ m.
Proof.
  intros m sh sg v Hm Hsh Hv.
  assert (Hmp : 0 < 2 ^ m) by (apply Z.pow_pos_nonneg; lia).
  cbn [apply_tap tap_num].
  destruct (sh <? 0) eqn:Esh.
  - apply Z.ltb_lt in Esh.
    rewrite Z.shiftl_mul_pow2 by lia.
    assert (Hp : 2 ^ (m - sh) = 2 ^ m * 2 ^ (- sh)).
    { rewrite <- Z.pow_add_r by lia. f_equal; try lia. }
    destruct (sg <? 0); rewrite Hp;
      [replace (2 ^ m * - (v * 2 ^ (- sh)) - - (2 ^ m * 2 ^ (- sh)) * v)
         with 0 by ring
      | replace (2 ^ m * (v * 2 ^ (- sh)) - 2 ^ m * 2 ^ (- sh) * v)
         with 0 by ring]; cbn; lia.
  - apply Z.ltb_ge in Esh.
    assert (Hsp : 0 < 2 ^ sh) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.shiftr_div_pow2 by lia.
    assert (Hsplit : 2 ^ (m - sh) * 2 ^ sh = 2 ^ m)
      by (rewrite <- Z.pow_add_r by lia; f_equal; try lia).
    assert (Hmod : 0 <= v mod 2 ^ sh < 2 ^ sh) by (apply Z.mod_pos_bound; lia).
    assert (Hid : 2 ^ m * (v / 2 ^ sh)
                  = 2 ^ (m - sh) * v - 2 ^ (m - sh) * (v mod 2 ^ sh)).
    { rewrite <- Hsplit.
      rewrite (Z.div_mod v (2 ^ sh)) at 2 by lia. ring. }
    assert (Hbound : 0 <= 2 ^ (m - sh) * (v mod 2 ^ sh) < 2 ^ m).
    { split.
      - apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg | ]; lia.
      - rewrite <- Hsplit. apply Zmult_lt_compat_l;
          [apply Z.pow_pos_nonneg; lia | lia]. }
    destruct (sg <? 0).
    + replace (2 ^ m * - (v / 2 ^ sh) - - (2 ^ (m - sh)) * v)
        with (- (2 ^ m * (v / 2 ^ sh)) + 2 ^ (m - sh) * v) by ring.
      rewrite Hid. rewrite Z.abs_eq by lia. lia.
    + rewrite Hid. rewrite Z.abs_neq by lia. lia.
Qed.

Theorem ladder_truncation_bound : forall ts m v,
  0 <= m -> in_range m ts -> 0 <= v ->
  Z.abs (2 ^ m * ladder ts v - num m ts * v)
  <= Z.of_nat (length ts) * 2 ^ m.
Proof.
  intros ts m v Hm Hr Hv.
  induction ts as [| [sh sg] r IH].
  - cbn. lia.
  - cbn [ladder num length].
    rewrite Z.mul_add_distr_l, Z.mul_add_distr_r.
    pose proof (apply_tap_error m sh sg v Hm (Hr sh sg (or_introl eq_refl)) Hv)
      as He.
    pose proof (IH (fun sh' sg' Hin => Hr sh' sg' (or_intror Hin))) as Hi.
    rewrite Nat2Z.inj_succ.
    replace (2 ^ m * apply_tap v (sh, sg) + 2 ^ m * ladder r v
             - (tap_num m (sh, sg) * v + num m r * v))
      with ((2 ^ m * apply_tap v (sh, sg) - tap_num m (sh, sg) * v)
            + (2 ^ m * ladder r v - num m r * v)) by ring.
    eapply Z.le_trans; [apply Z.abs_triangle |]. lia.
Qed.

(** ** One rewriting step per tap shape *)

Lemma apply_tap_pos_right : forall v sh, 0 <= sh ->
  apply_tap v (sh, 1) = v / 2 ^ sh.
Proof.
  intros v sh Hsh. unfold apply_tap.
  rewrite (proj2 (Z.ltb_ge sh 0)) by exact Hsh.
  rewrite Z.shiftr_div_pow2 by exact Hsh. reflexivity.
Qed.

Lemma apply_tap_neg_right : forall v sh, 0 <= sh ->
  apply_tap v (sh, -1) = - (v / 2 ^ sh).
Proof.
  intros v sh Hsh. unfold apply_tap.
  rewrite (proj2 (Z.ltb_ge sh 0)) by exact Hsh.
  rewrite Z.shiftr_div_pow2 by exact Hsh. reflexivity.
Qed.

Lemma apply_tap_pos_left : forall v sh, sh < 0 ->
  apply_tap v (sh, 1) = v * 2 ^ (- sh).
Proof.
  intros v sh Hsh. unfold apply_tap.
  rewrite (proj2 (Z.ltb_lt sh 0)) by exact Hsh.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(** ** The five-tap sum of P19, P53 and P75 is one instance *)

Definition e2phi_legacy_taps : list tap :=
  [(-1, 1); (4, 1); (6, 1); (10, -1); (12, 1)].

Theorem legacy_five_tap_is_a_ladder : forall d,
  ladder e2phi_legacy_taps d
  = (d * 2) + (d / 16) + (d / 64) - (d / 1024) + (d / 4096).
Proof.
  intros d. unfold e2phi_legacy_taps, ladder.
  rewrite (apply_tap_pos_left d (-1)) by lia.
  rewrite (apply_tap_pos_right d 4) by lia.
  rewrite (apply_tap_pos_right d 6) by lia.
  rewrite (apply_tap_neg_right d 10) by lia.
  rewrite (apply_tap_pos_right d 12) by lia.
  change (2 ^ (- (-1))) with 2.
  change (2 ^ 4) with 16.
  change (2 ^ 6) with 64.
  change (2 ^ 10) with 1024.
  change (2 ^ 12) with 4096.
  lia.
Qed.

(** The matching legacy phi -> e list, which P75_Theorems.v:176 carries as a
    six-term sum and lib.rs legacy_terms as taps. *)

Definition phi2e_legacy_taps : list tap :=
  [(1, 1); (6, -1); (9, -1); (10, -1); (12, -1); (17, 1)].

Theorem legacy_six_tap_is_a_ladder : forall d,
  ladder phi2e_legacy_taps d
  = (d / 2) - (d / 64) - (d / 512) - (d / 1024) - (d / 4096) + (d / 131072).
Proof.
  intros d. unfold phi2e_legacy_taps, ladder.
  rewrite (apply_tap_pos_right d 1) by lia.
  rewrite (apply_tap_neg_right d 6) by lia.
  rewrite (apply_tap_neg_right d 9) by lia.
  rewrite (apply_tap_neg_right d 10) by lia.
  rewrite (apply_tap_neg_right d 12) by lia.
  rewrite (apply_tap_pos_right d 17) by lia.
  change (2 ^ 1) with 2.
  change (2 ^ 6) with 64.
  change (2 ^ 9) with 512.
  change (2 ^ 10) with 1024.
  change (2 ^ 12) with 4096.
  change (2 ^ 17) with 131072.
  lia.
Qed.

(** Both legacy lists are in range at 12, which is the alignment the older
    files assume (a multiple of 4096 = 2^12). *)
Theorem legacy_taps_in_range_at_12 :
  in_range 12 e2phi_legacy_taps /\ in_range 17 phi2e_legacy_taps.
Proof.
  unfold in_range, e2phi_legacy_taps, phi2e_legacy_taps.
  split; intros sh sg Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin]; [inversion Heq; lia |]);
    contradiction.
Qed.

(** ** The generated ladders, recoded at shift 128

    Each list is the signed recoding (P10_CsdRecode.v sig_scan) of its
    P06_ScaleNumerators.v t128_ numerator: floor(c * 2^128) of the exact
    ratio. The four here are ln e / ln phi, ln phi, ln silver / ln 2 and its
    reciprocal. A layout narrows the numerator to its width with
    P06 scale_at. *)

Definition csd_m : Z := SCALE_BITS.

Definition e2phi_taps : list tap :=
  [(-1, 1); (4, 1); (6, 1); (15, -1); (17, -1); (24, 1); (27, 1); (30, 1);
   (32, 1); (36, -1); (38, 1); (40, -1); (43, 1); (46, 1); (50, 1); (53, -1);
   (54, -1); (57, 1); (59, 1); (63, 1); (65, 1); (67, -1); (70, 1); (74, -1);
   (77, 1); (81, -1); (83, -1); (89, -1); (90, -1); (97, 1); (101, -1);
   (104, -1); (106, -1); (109, 1); (113, -1); (115, 1); (117, -1); (121, 1);
   (127, 1); (128, 1)].

Definition phi2e_taps : list tap :=
  [(1, 1); (6, -1); (8, -1); (10, 1); (12, -1); (17, 1); (18, 1); (20, -1);
   (23, 1); (25, 1); (26, 1); (30, -1); (32, -1); (36, 1); (38, 1); (42, 1);
   (43, 1); (45, -1); (51, 1); (53, 1); (55, -1); (58, 1); (60, 1); (63, 1);
   (64, 1); (69, -1); (76, 1); (81, 1); (88, 1); (91, 1); (93, 1); (95, 1);
   (98, 1); (99, 1); (102, -1); (103, -1); (106, 1); (108, -1); (111, 1);
   (114, -1); (121, 1); (127, 1); (128, 1)].

Definition silver_to_base2_taps : list tap :=
  [(0, 1); (2, 1); (6, 1); (7, 1); (9, -1); (14, 1); (17, 1); (22, 1);
   (25, 1); (28, -1); (30, -1); (34, 1); (37, -1); (39, -1); (41, -1);
   (43, -1); (49, -1); (51, -1); (54, 1); (57, -1); (59, -1); (61, 1);
   (64, -1); (66, -1); (69, -1); (71, 1); (74, -1); (76, -1); (78, -1);
   (81, -1); (86, 1); (89, 1); (90, 1); (92, -1); (94, 1); (96, -1); (99, 1);
   (102, 1); (104, 1); (108, 1); (110, 1); (116, -1); (122, 1); (123, 1);
   (125, -1); (128, 1)].

Definition base2_to_silver_taps : list tap :=
  [(0, 1); (2, -1); (5, 1); (8, 1); (10, 1); (12, 1); (14, 1); (19, 1);
   (22, -1); (25, 1); (26, 1); (31, -1); (33, -1); (35, 1); (38, -1);
   (40, -1); (43, 1); (46, 1); (54, -1); (59, 1); (61, 1); (64, 1); (66, -1);
   (71, 1); (73, -1); (81, 1); (83, 1); (84, 1); (87, -1); (89, -1); (97, 1);
   (99, 1); (101, 1); (104, 1); (107, -1); (108, -1); (112, 1); (116, 1);
   (120, -1); (123, -1); (128, 1)].

Theorem generated_ladders_are_in_range :
  in_range csd_m e2phi_taps /\
  in_range csd_m phi2e_taps /\
  in_range csd_m silver_to_base2_taps /\
  in_range csd_m base2_to_silver_taps.
Proof.
  unfold in_range, csd_m, SCALE_BITS.
  repeat split; intros sh sg Hin; cbn in Hin;
    repeat (destruct Hin as [Heq | Hin]; [inversion Heq; lia |]);
    contradiction.
Qed.

Theorem tap_counts :
  length e2phi_taps = 40%nat /\
  length phi2e_taps = 43%nat /\
  length silver_to_base2_taps = 46%nat /\
  length base2_to_silver_taps = 41%nat.
Proof. repeat split; reflexivity. Qed.

(** ** Each list reproduces its 2^128 numerator exactly *)

Theorem e2phi_numerator : num csd_m e2phi_taps = t128_e2phi.
Proof. vm_compute. reflexivity. Qed.

Theorem phi2e_numerator : num csd_m phi2e_taps = t128_phi2e.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_base2_numerator : num csd_m silver_to_base2_taps = t128_silver_to_base2.
Proof. vm_compute. reflexivity. Qed.

Theorem base2_to_silver_numerator : num csd_m base2_to_silver_taps = t128_base2_to_silver.
Proof. vm_compute. reflexivity. Qed.

Theorem the_denominator : 2 ^ csd_m = 340282366920938463463374607431768211456.
Proof. vm_compute. reflexivity. Qed.

(** ** The forward-and-back pairs

    The product of a pair's numerators misses 2^256 by the amounts below; a
    one-octave displacement evaluated through both ladders comes back within
    the per-tap floor of ladder_truncation_bound. *)

Theorem silver_round_trip_drift :
  num csd_m silver_to_base2_taps * num csd_m base2_to_silver_taps
  - 2 ^ (2 * csd_m) = -163670847049566995263907040959102968775.
Proof. vm_compute. reflexivity. Qed.

Theorem phi_round_trip_drift :
  num csd_m e2phi_taps * num csd_m phi2e_taps
  - 2 ^ (2 * csd_m) = -264184574208536349220365039543316362487.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_to_base2_on_one_octave :
  ladder silver_to_base2_taps (2 ^ 23) = 10666562.
Proof. vm_compute. reflexivity. Qed.

Theorem silver_round_trip_on_one_octave :
  ladder base2_to_silver_taps (ladder silver_to_base2_taps (2 ^ 23))
  = 2 ^ 23 + (-1).
Proof. vm_compute. reflexivity. Qed.

Theorem phi_round_trip_on_one_octave :
  ladder phi2e_taps (ladder e2phi_taps (2 ^ 23))
  = 2 ^ 23 + (-1).
Proof. vm_compute. reflexivity. Qed.

(** ** The guarded chain walk

    sbp_rebase.py rebase_linear: a chain is a list of tap lists; the magnitude
    is promoted by 13 guard bits (constants.py SBP_HEADROOM13), walked through
    every ladder, rounded to nearest on the way back, and the sign restored.
    build_rebase_comb is the same cascade on wires. *)

Definition csd_chain : Type := list (list tap).

Definition csd_guard : Z := 13.

Definition csd_walk (c : csd_chain) (v : Z) : Z := fold_left (fun a ts => ladder ts a) c v.

Definition csd_rebase (c : csd_chain) (d : Z) : Z :=
  let m := csd_walk c (Z.shiftl (Z.abs d) csd_guard) in
  let r := Z.shiftr (m + 2 ^ (csd_guard - 1)) csd_guard in
  if d <? 0 then - r else r.

Theorem csd_rebase_odd : forall c d, 0 < d -> csd_rebase c (- d) = - csd_rebase c d.
Proof.
  intros c d Hd. unfold csd_rebase. rewrite Z.abs_opp.
  destruct (Z.ltb_spec (- d) 0); destruct (Z.ltb_spec d 0); lia.
Qed.

Lemma csd_round_guard : forall x,
  Z.shiftr (x * 2 ^ csd_guard + 2 ^ (csd_guard - 1)) csd_guard = x.
Proof.
  intro x. rewrite Z.shiftr_div_pow2 by (unfold csd_guard; lia).
  change (2 ^ (csd_guard - 1)) with 4096. change (2 ^ csd_guard) with 8192.
  rewrite Z.div_add_l by lia. change (4096 / 8192) with 0. lia.
Qed.

(** The empty chain is the identity: promotion and rounding cancel. *)
Theorem csd_rebase_nil : forall d, csd_rebase [] d = d.
Proof.
  intro d. unfold csd_rebase, csd_walk. cbn [fold_left].
  rewrite Z.shiftl_mul_pow2 by (unfold csd_guard; lia).
  rewrite csd_round_guard. destruct (Z.ltb_spec d 0); lia.
Qed.
