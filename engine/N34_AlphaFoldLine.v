(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N34_AlphaFoldLine.v — Continuous 1D Distogram Histogram Line & Polar Torsion Lines.
 *
 *  Replaces AlphaFold's discrete 64-bin distance histogram with the continuous
 *  SBP word displacement line ([P00F_TwoReadings] / [P00G_ReadingDomains]), and
 *  models backbone/torsion angles (phi, psi, omega) on the modular polar angular
 *  line ([Z mod N]).
 *
 *  Strictly 1D N-series layer (zero [Admitted], zero custom [Axiom], zero
 *  [Parameter], zero [Conjecture], zero [vm_compute], zero [Classical]).
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith List Reals Lra Lia.
Import ListNotations.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings P00G_ReadingDomains.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONTINUOUS 1D HISTOGRAM / DISTOGRAM LINE (P00F / P00G)                 *)
(** ========================================================================= *)

Section ContinuousHistogramLine.

  Variables Q lnB : R.
  Hypothesis HQ : 0 < Q.
  Hypothesis HB : 0 < lnB.

  (** Continuous SBP-word distance reading (log/geometric) and offset reading. *)
  Definition af_dist_geo (d : R) : R := geo Q lnB d.
  Definition af_dist_off (d : R) : R := off Q lnB d.

  Lemma af_dist_geo_pos : forall d, 0 < af_dist_geo d.
  Proof.
    intros d. unfold af_dist_geo, geo. apply exp_pos.
  Qed.

  Theorem af_dist_geo_add_mul : forall da db,
    af_dist_geo (da + db) = af_dist_geo da * af_dist_geo db.
  Proof.
    intros da db. unfold af_dist_geo. exact (geo_add_is_product Q lnB HQ da db).
  Qed.

  Theorem af_dist_off_add_sum : forall da db,
    af_dist_off (da + db) = af_dist_off da + af_dist_off db.
  Proof.
    intros da db. unfold af_dist_off. exact (off_add_is_sum Q lnB HQ da db).
  Qed.

  Theorem af_dist_rebase_scale : forall c d,
    af_dist_off (c * d) = c * af_dist_off d.
  Proof.
    intros c d. unfold af_dist_off. exact (rebase_preserves_offset_reading Q lnB HQ c d).
  Qed.

  (** Continuous 1D histogram weights directly from SBP log-scores (no discrete bins). *)
  Fixpoint af_hist_sum (scores : list R) : R :=
    match scores with
    | [] => 0
    | s :: rest => exp s + af_hist_sum rest
    end.

  Lemma af_hist_sum_nonneg : forall scores, 0 <= af_hist_sum scores.
  Proof.
    induction scores as [| s rest IH]; simpl.
    - lra.
    - pose proof (exp_pos s). lra.
  Qed.

  Lemma af_hist_sum_pos : forall s rest, 0 < af_hist_sum (s :: rest).
  Proof.
    intros s rest. simpl.
    pose proof (exp_pos s).
    pose proof (af_hist_sum_nonneg rest).
    lra.
  Qed.

  Definition af_hist_shift (m : R) (scores : list R) : list R :=
    map (fun s => s - m) scores.

  Lemma af_hist_sum_shift : forall m scores,
    af_hist_sum (af_hist_shift m scores) = exp (- m) * af_hist_sum scores.
  Proof.
    intros m scores. induction scores as [| s rest IH]; simpl.
    - ring.
    - rewrite IH.
      replace (s - m) with (- m + s) by ring.
      rewrite exp_plus. ring.
  Qed.

  Definition af_hist_norm (scores : list R) : list R :=
    let Z := af_hist_sum scores in
    map (fun s => exp s / Z) scores.

  Fixpoint rlist_sum (xs : list R) : R :=
    match xs with
    | [] => 0
    | x :: rest => x + rlist_sum rest
    end.

  Lemma rlist_sum_map_div : forall c (scores : list R),
    rlist_sum (map (fun s => exp s / c) scores) = af_hist_sum scores / c.
  Proof.
    intros c scores. induction scores as [| s rest IH]; simpl.
    - unfold Rdiv. ring.
    - rewrite IH. unfold Rdiv. ring.
  Qed.

  Theorem af_hist_norm_sum_one : forall s rest,
    rlist_sum (af_hist_norm (s :: rest)) = 1.
  Proof.
    intros s rest. unfold af_hist_norm.
    rewrite rlist_sum_map_div.
    pose proof (af_hist_sum_pos s rest) as Hz.
    field. lra.
  Qed.

  (** Shifting all continuous log-scores by any rebase constant m leaves every
      normalized histogram probability unchanged. *)
  Theorem af_hist_norm_shift_invariant : forall m scores,
    af_hist_norm (af_hist_shift m scores) = af_hist_norm scores.
  Proof.
    intros m scores. unfold af_hist_norm.
    rewrite af_hist_sum_shift.
    unfold af_hist_shift. rewrite map_map.
    apply map_ext. intros s.
    pose proof (exp_pos (- m)) as Hm.
    replace (s - m) with (- m + s) by ring.
    rewrite exp_plus.
    unfold Rdiv.
    rewrite Rinv_mult.
    replace (exp (- m) * exp s * (/ exp (- m) * / af_hist_sum scores))
      with ((exp (- m) * / exp (- m)) * (exp s * / af_hist_sum scores)) by ring.
    rewrite Rinv_r by lra.
    ring.
  Qed.

  Lemma af_hist_norm_nonneg : forall scores p,
    In p (af_hist_norm scores) -> 0 <= p.
  Proof.
    intros scores p Hin. unfold af_hist_norm in Hin.
    apply in_map_iff in Hin. destruct Hin as [s [Heq Hsin]]. subst p.
    destruct scores as [| s0 rest].
    - contradiction.
    - pose proof (exp_pos s).
      pose proof (af_hist_sum_pos s0 rest).
      left. apply Rdiv_lt_0_compat; assumption.
  Qed.

End ContinuousHistogramLine.

(** ========================================================================= *)
(** 2. 1D POLAR BACKBONE & TORSION ANGLE LINES (Z mod N)                      *)
(** ========================================================================= *)

Section PolarTorsionLine.

  Local Open Scope Z_scope.

  Variable N : Z.
  Hypothesis HN : 0 < N.

  Definition af_ang_norm (a : Z) : Z := rd_ang_mod N a.
  Definition af_ang_add (a b : Z) : Z := line_add_mod 0 N a b.
  Definition af_ang_sub (a b : Z) : Z := line_sub_mod 0 N a b.
  Definition af_ang_reflect (a : Z) : Z := line_reflect_mod 0 N a.

  Lemma af_ang_in_range : forall a, 0 <= af_ang_norm a < N.
  Proof.
    intros a. unfold af_ang_norm, rd_ang_mod. apply Z.mod_pos_bound. exact HN.
  Qed.

  Theorem af_ang_add_comm : forall a b, af_ang_add a b = af_ang_add b a.
  Proof.
    intros a b. unfold af_ang_add. rewrite !line_add_mod_zero. f_equal. ring.
  Qed.

  Theorem af_ang_add_assoc : forall a b c,
    af_ang_add (af_ang_add a b) c = af_ang_add a (af_ang_add b c).
  Proof.
    intros a b c. unfold af_ang_add. rewrite !line_add_mod_zero.
    rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. f_equal. ring.
  Qed.

  Theorem af_ang_sub_cancel : forall a b,
    af_ang_norm (af_ang_sub (af_ang_add a b) b) = af_ang_norm a.
  Proof.
    intros a b. unfold af_ang_norm, af_ang_sub, af_ang_add, rd_ang_mod.
    rewrite line_sub_mod_zero, line_add_mod_zero.
    rewrite Zminus_mod_idemp_l, Z.mod_mod by lia.
    f_equal. ring.
  Qed.

  Theorem af_ang_reflect_involution : forall a,
    af_ang_reflect (af_ang_reflect a) = af_ang_norm a.
  Proof.
    intros a. unfold af_ang_reflect, af_ang_norm, rd_ang_mod.
    rewrite !line_reflect_mod_zero.
    replace (- (- a mod N)) with (0 - (- a mod N)) by ring.
    rewrite Zminus_mod_idemp_r.
    replace (0 - - a) with a by ring. reflexivity.
  Qed.

  (** Polar bond pair (rho, theta): rotating theta preserves bond length rho identically. *)
  Record PolarBond : Type := mk_polar_bond {
    pb_rho : R;
    pb_theta : Z
  }.

  Definition af_polar_rotate (delta : Z) (b : PolarBond) : PolarBond :=
    mk_polar_bond (pb_rho b) (af_ang_add (pb_theta b) delta).

  Theorem af_polar_bond_length_preserved : forall delta b,
    pb_rho (af_polar_rotate delta b) = pb_rho b.
  Proof.
    intros delta b. reflexivity.
  Qed.

  (** Backbone torsion triple (phi, psi, omega) on three modular polar angle lines. *)
  Record BackboneAngles : Type := mk_backbone_angles {
    ba_phi : Z;
    ba_psi : Z;
    ba_omega : Z
  }.

  Definition af_angles_norm (a : BackboneAngles) : BackboneAngles :=
    mk_backbone_angles (af_ang_norm (ba_phi a))
                       (af_ang_norm (ba_psi a))
                       (af_ang_norm (ba_omega a)).

  Definition af_angles_rotate (dphi dpsi domega : Z) (a : BackboneAngles) : BackboneAngles :=
    mk_backbone_angles (af_ang_add (ba_phi a) dphi)
                       (af_ang_add (ba_psi a) dpsi)
                       (af_ang_add (ba_omega a) domega).

  Theorem af_angles_rotate_cancel : forall dphi dpsi domega a,
    af_angles_norm (af_angles_rotate (- dphi) (- dpsi) (- domega)
                      (af_angles_rotate dphi dpsi domega a))
    = af_angles_norm a.
  Proof.
    intros dphi dpsi domega [p q o].
    unfold af_angles_norm, af_angles_rotate, af_ang_norm, af_ang_add, rd_ang_mod.
    cbn. rewrite !line_add_mod_zero.
    f_equal; rewrite Zplus_mod_idemp_l, Z.mod_mod by lia; f_equal; ring.
  Qed.

End PolarTorsionLine.

(** ========================================================================= *)
(** 3. PACKED SBP16 & POLAR16(8:8) WORD-LINE OPS (EXTRACTS TO PURE INT)       *)
(** ========================================================================= *)

Section SbpWordLine.

  Local Open Scope Z_scope.

  (** SBP16 (idx=4, lin=12): msb=0x8000, one=0xC000, Q=0x1000, mask=0xFFFF *)
  Definition sbp16_msb : Z := 32768.
  Definition sbp16_one : Z := 49152.
  Definition sbp16_q : Z := 4096.
  Definition sbp16_mask : Z := 65535.

  (** Polar16 (8:8): 8-bit rho centered at 128, 8-bit theta mod 256 *)
  Definition p16_r_mid : Z := 128.
  Definition p16_r_max : Z := 255.
  Definition p16_r_half : Z := 128.
  Definition p16_t_mod : Z := 256.

  (** Bounded integer rebase returning (word, beta_delta). *)
  Fixpoint rebase_up_fuel (fuel raw max_w stride beta : Z) (n : nat) : Z * Z :=
    match n with
    | O => (raw, beta)
    | S k => if max_w <? raw then rebase_up_fuel fuel (raw - stride) max_w stride (beta + 1) k
             else (raw, beta)
    end.

  Fixpoint rebase_dn_fuel (fuel raw min_w stride beta : Z) (n : nat) : Z * Z :=
    match n with
    | O => (raw, beta)
    | S k => if raw <? min_w then rebase_dn_fuel fuel (raw + stride) min_w stride (beta - 1) k
             else (raw, beta)
    end.

  Definition af_rebase_pair (raw min_w max_w stride : Z) : Z * Z :=
    let '(r1, b1) := rebase_up_fuel 0 raw max_w stride 0 16%nat in
    rebase_dn_fuel 0 r1 min_w stride b1 16%nat.

  (** SBP16 geometric ops (about sbp16_one) with automatic beta rebase. *)
  Definition af_sbp16_mul (a b : Z) : Z * Z :=
    af_rebase_pair (line_add sbp16_one a b) sbp16_msb sbp16_mask sbp16_q.

  Definition af_sbp16_div (a b : Z) : Z * Z :=
    af_rebase_pair (line_sub sbp16_one a b) sbp16_msb sbp16_mask sbp16_q.

  Definition af_sbp16_recip (a : Z) : Z * Z :=
    af_rebase_pair (line_reflect sbp16_one a) sbp16_msb sbp16_mask sbp16_q.

  Definition af_sbp16_sqrt (a : Z) : Z :=
    sbp16_one + (a - sbp16_one) / 2.

  (** SBP16 offset (sign-mirror) ops with automatic beta rebase. *)
  Definition af_sbp16_neg (a : Z) : Z :=
    (2 * sbp16_msb - 1 - a) mod 65536.

  Definition af_sbp16_add (a b : Z) : Z * Z :=
    let da := if sbp16_msb <=? a then a - sbp16_msb else - (sbp16_msb - 1 - a) in
    let db := if sbp16_msb <=? b then b - sbp16_msb else - (sbp16_msb - 1 - b) in
    let s := da + db in
    let raw := if 0 <=? s then sbp16_msb + s else (sbp16_msb - 1) + s in
    af_rebase_pair raw 0 sbp16_mask sbp16_msb.

  Definition af_sbp16_sub (a b : Z) : Z * Z :=
    af_sbp16_add a (af_sbp16_neg b).

  Definition af_word_hist_shift (m : Z) (scores : list Z) : list Z :=
    map (fun s => fst (af_sbp16_sub s m)) scores.

  Fixpoint af_word_hist_sum (scores : list Z) : Z :=
    match scores with
    | [] => sbp16_msb
    | s :: rest => fst (af_sbp16_add s (af_word_hist_sum rest))
    end.

  (** Packed Polar16 (8:8) ops: upper byte rho, lower byte theta. *)
  Definition af_p16_pack (rho theta : Z) : Z :=
    (rho mod 256) * 256 + (theta mod 256).

  Definition af_p16_rho (w : Z) : Z := (w / 256) mod 256.
  Definition af_p16_theta (w : Z) : Z := w mod 256.

  Definition af_p16_mul (a b : Z) : Z * Z :=
    let '(rr, bb) := af_rebase_pair (af_p16_rho a + af_p16_rho b - p16_r_mid)
                                    0 p16_r_max p16_r_half in
    let tt := (af_p16_theta a + af_p16_theta b) mod p16_t_mod in
    (af_p16_pack rr tt, bb).

  Definition af_p16_div (a b : Z) : Z * Z :=
    let '(rr, bb) := af_rebase_pair (af_p16_rho a - af_p16_rho b + p16_r_mid)
                                    0 p16_r_max p16_r_half in
    let tt := (af_p16_theta a - af_p16_theta b) mod p16_t_mod in
    (af_p16_pack rr tt, bb).

  Definition af_p16_conj (w : Z) : Z :=
    af_p16_pack (af_p16_rho w) ((- af_p16_theta w) mod p16_t_mod).

  Definition af_p16_rot90 (w : Z) : Z :=
    af_p16_pack (af_p16_rho w) ((af_p16_theta w + 64) mod p16_t_mod).

  Definition af_p16_sqrt (w : Z) : Z :=
    af_p16_pack (p16_r_mid + (af_p16_rho w - p16_r_mid) / 2)
                (af_p16_theta w / 2).

  Theorem af_sbp16_neg_involution : forall a,
    0 <= a < 65536 -> af_sbp16_neg (af_sbp16_neg a) = a.
  Proof.
    intros a Ha. unfold af_sbp16_neg, sbp16_msb.
    rewrite (Z.mod_small (2 * 32768 - 1 - a) 65536) by lia.
    rewrite (Z.mod_small (2 * 32768 - 1 - (2 * 32768 - 1 - a)) 65536) by lia.
    lia.
  Qed.

  Theorem af_p16_rot90_preserves_rho : forall w,
    af_p16_rho (af_p16_rot90 w) = af_p16_rho w.
  Proof.
    intros w. unfold af_p16_rot90, af_p16_pack, af_p16_theta, p16_t_mod, af_p16_rho.
    set (t := (w mod 256 + 64) mod 256).
    rewrite (Z.mod_small t 256) by (apply Z.mod_pos_bound; lia).
    rewrite Z.div_add_l by lia.
    rewrite (Z.div_small t 256) by (apply Z.mod_pos_bound; lia).
    rewrite Z.add_0_r.
    rewrite !Z.mod_mod by lia.
    reflexivity.
  Qed.

End SbpWordLine.
