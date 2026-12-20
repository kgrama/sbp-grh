(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02d_IntegerMaster.v — The Pure-Integer Master Cylinder merging
 *   [P00C_Integers] (signed integer number line across the virtual sign mirror)
 *   with [P02_MasterCylinder] ([discrete_cyl], [dc_mode], [dc_euler_step/pow],
 *   [dc_gray], [dc_qleg], [dc_div_conv]) and [P87s_KuttakaModularInversion].
 *
 *  Zero [Reals] dependency in definitions (100% pure [Z]/[nat] extractable),
 *  zero [vm_compute], zero [Admitted], zero custom [Axiom].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia List.
Import ListNotations.
From SBP Require Import P00_NumberLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps N12_QuadraticLine N13_SignedCFLine
                        N14_DivisorConvLine
                        P02_MasterCylinder.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. INTEGER MASTER CYLINDER STATE                                          *)
(** ========================================================================= *)

(** Pure-integer master state: pairs [P02_MasterCylinder.discrete_cyl]
    (`dc_W`, `dc_w`, `dc_n`, `dc_p`) with its zero-cycle [dc_mode] register. *)
Record int_master : Type := mk_int_master {
  im_cyl  : discrete_cyl;
  im_mode : dc_mode
}.

Definition im_W (m : int_master) : nat := dc_W (im_cyl m).
Definition im_w (m : int_master) : Z   := dc_w (im_cyl m).
Definition im_n (m : int_master) : nat := dc_n (im_cyl m).
Definition im_p (m : int_master) : Z   := dc_p (im_cyl m).

(** Virtual sign mirror [half = 2^(W - 1)] on the [P00C_Integers] line. *)
Definition im_half (m : int_master) : Z :=
  2 ^ (Z.of_nat (im_W m) - 1).

Definition im_valid (m : int_master) : Prop :=
  (3 <= im_W m)%nat /\
  0 <= im_w m < full (im_half m) /\
  (1 <= im_n m)%nat /\
  Z.prime (im_p m) /\ 2 < im_p m.

Lemma im_half_ge_4 : forall m,
  (3 <= im_W m)%nat -> 4 <= im_half m.
Proof.
  intros m HW. unfold im_half.
  assert (H2 : 2 <= Z.of_nat (im_W m) - 1) by lia.
  replace 4 with (2 ^ 2) by reflexivity.
  apply Z.pow_le_mono_r; lia.
Qed.

(** ========================================================================= *)
(** 2. MERGED [P00C_Integers] SIGNED INTEGER LINE OPERATIONS                  *)
(** ========================================================================= *)

(** Signed integer reading across the virtual sign mirror (never 0). *)
Definition im_signed (m : int_master) : Z :=
  signed_int (im_half m) (im_w m).

(** Lift a nonzero signed integer [k] into [int_master] at width [W]. *)
Definition im_of_signed (W : nat) (k : Z) (n : nat) (p : Z) (md : dc_mode) : int_master :=
  let h := 2 ^ (Z.of_nat W - 1) in
  mk_int_master (mk_discrete_cyl W (of_signed_int h k) n p) md.

(** Bitwise/code sign-mirror negation [sbp_neg] on [int_master]. *)
Definition im_neg (m : int_master) : int_master :=
  let c := im_cyl m in
  mk_int_master (mk_discrete_cyl (dc_W c) (sbp_neg (im_half m) (dc_w c)) (dc_n c) (dc_p c))
                (im_mode m).

Theorem im_signed_never_zero : forall m,
  im_signed m <> 0.
Proof.
  intros m. unfold im_signed. apply signed_int_never_zero.
Qed.

Theorem im_signed_roundtrip_neg : forall W k n p md,
  (3 <= W)%nat ->
  let h := 2 ^ (Z.of_nat W - 1) in
  - (h - 2) <= k <= - 1 ->
  is_finite_neg h (im_w (im_of_signed W k n p md)) /\
  im_signed (im_of_signed W k n p md) = k.
Proof.
  intros W k n p md HW h Hk.
  assert (Hh : 4 <= h).
  { unfold h. replace 4 with (2 ^ 2) by reflexivity. apply Z.pow_le_mono_r; lia. }
  unfold im_signed, im_w, im_half, im_W, im_of_signed. cbn [im_cyl dc_W dc_w].
  fold h. apply (signed_int_roundtrip_neg h k Hk).
Qed.

Theorem im_signed_roundtrip_pos : forall W k n p md,
  (3 <= W)%nat ->
  let h := 2 ^ (Z.of_nat W - 1) in
  1 <= k <= h - 2 ->
  is_finite_pos h (im_w (im_of_signed W k n p md)) /\
  im_signed (im_of_signed W k n p md) = k.
Proof.
  intros W k n p md HW h Hk.
  assert (Hh : 4 <= h).
  { unfold h. replace 4 with (2 ^ 2) by reflexivity. apply Z.pow_le_mono_r; lia. }
  unfold im_signed, im_w, im_half, im_W, im_of_signed. cbn [im_cyl dc_W dc_w].
  fold h. apply (signed_int_roundtrip_pos h k Hk).
Qed.

Theorem im_neg_signed_exact : forall m,
  (3 <= im_W m)%nat ->
  (is_finite_neg (im_half m) (im_w m) \/ is_finite_pos (im_half m) (im_w m)) ->
  im_signed (im_neg m) = - im_signed m.
Proof.
  intros m HW Hfin.
  unfold im_signed, im_neg, im_w, im_half, im_W in *. cbn [im_cyl dc_W dc_w] in *.
  apply signed_int_neg; [apply im_half_ge_4; exact HW | exact Hfin].
Qed.

Theorem im_signed_strict_mono : forall m1 m2,
  im_W m1 = im_W m2 ->
  im_w m1 < im_w m2 ->
  im_signed m1 < im_signed m2.
Proof.
  intros m1 m2 HW Hlt.
  unfold im_signed, im_half. rewrite HW.
  unfold signed_int.
  destruct (Z.ltb_spec (im_w m1) (2 ^ (Z.of_nat (im_W m2) - 1)));
    destruct (Z.ltb_spec (im_w m2) (2 ^ (Z.of_nat (im_W m2) - 1)));
    lia.
Qed.

(** ========================================================================= *)
(** 3. ZERO-CYCLE MODE SWITCHING, STEPPING, CSD & EULER/FROBENIUS ACTIONS     *)
(** ========================================================================= *)

Definition im_set_mode (m : int_master) (md : dc_mode) : int_master :=
  mk_int_master (im_cyl m) md.

Definition im_step (m : int_master) (inp : Z) : int_master :=
  let st' := dc_mode_step (mk_dc_state (im_cyl m) (im_mode m)) inp in
  mk_int_master (dcs_cyl st') (dcs_mode st').

Fixpoint im_run (m : int_master) (ds : list Z) : int_master :=
  match ds with
  | [] => m
  | inp :: rest => im_run (im_step m inp) rest
  end.

Definition im_euler_step (q : nat) (m : int_master) : int_master :=
  mk_int_master (dc_euler_step q (im_cyl m)) (im_mode m).

Definition im_euler_pow (k : nat) (m : int_master) : int_master :=
  mk_int_master (dc_euler_pow k (im_cyl m)) (im_mode m).

Definition im_gray (m : int_master) : Z := dc_gray (im_cyl m).
Definition im_qleg (m : int_master) : Z := dc_qleg (im_cyl m).
Definition im_div_conv (m : int_master) : Z := dc_div_conv (im_cyl m).

(** Zero-cycle mode switch preserves both the raw code and signed integer reading. *)
Theorem im_set_mode_preserves_signed : forall m md,
  im_w (im_set_mode m md) = im_w m /\
  im_signed (im_set_mode m md) = im_signed m.
Proof.
  intros m md. split; reflexivity.
Qed.

Theorem im_step_linear_exact : forall c inp,
  im_w (im_step (mk_int_master c (dc_mode_linear 0)) inp) = dc_w c + inp.
Proof.
  intros c inp. unfold im_step, im_w. cbn [im_cyl im_mode].
  apply dc_mode_linear_step_exact.
Qed.

Theorem im_step_log_exact : forall c one inp,
  im_w (im_step (mk_int_master c (dc_mode_log one)) inp) = dc_w c + (inp - one).
Proof.
  intros c one inp. unfold im_step, im_w, dc_mode_step, dc_mode_log.
  cbn [im_cyl im_mode dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain].
  lia.
Qed.

Theorem im_step_ring_exact : forall c q inp,
  im_w (im_step (mk_int_master c (dc_mode_ring q)) inp) = (dc_w c + inp) mod q.
Proof.
  intros c q inp. unfold im_step, im_w. cbn [im_cyl im_mode].
  apply dc_mode_ring_step_exact.
Qed.

Theorem im_step_polar_exact : forall c N inp,
  im_w (im_step (mk_int_master c (dc_mode_polar N)) inp) = (dc_w c + inp) mod N.
Proof.
  intros c N inp. unfold im_step, im_w, dc_mode_step, dc_mode_polar.
  cbn [im_cyl im_mode dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain].
  f_equal; lia.
Qed.

Theorem im_run_linear_exact : forall c ds,
  im_w (im_run (mk_int_master c (dc_mode_linear 0)) ds) = dc_w c + line_sum ds.
Proof.
  intros c ds. revert c. induction ds as [| x xs IH]; intros c; unfold line_sum in *.
  - cbn [im_run fold_right]. unfold im_w. cbn [im_cyl]. lia.
  - cbn [im_run fold_right].
    unfold im_step. cbn [im_cyl im_mode].
    unfold dc_mode_step, dc_mode_linear.
    cbn [dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain].
    change (mk_dc_mode false 0 0 1) with (dc_mode_linear 0).
    rewrite IH. cbn [dc_w]. lia.
Qed.

(** CSD rebase ladder executes directly on [int_master] in linear mode. *)
Corollary im_run_csd_exact : forall c v ts,
  im_w (im_run (mk_int_master c (dc_mode_linear 0)) (dc_csd_drives v ts)) =
  dc_w c + ladder ts v.
Proof.
  intros c v ts. rewrite im_run_linear_exact, line_sum_csd_drives. reflexivity.
Qed.

(** ========================================================================= *)
(** 4. KUTTAKA UNIMODULAR ACTION & LOCAL FROBENIUS ON [int_master]            *)
(** ========================================================================= *)

(** [N13_SignedCFLine] unimodular *kuttaka* action on a pair of integer master
    words [(w1, w2)] via [kuttaka_mat q]: exact determinant [-1] reflection. *)
Definition im_kuttaka_pair (q : Z) (m1 m2 : int_master) : Z * Z :=
  let M := kuttaka_mat q in
  (m11 M * im_w m1 + m12 M * im_w m2, m21 M * im_w m1 + m22 M * im_w m2).

Theorem im_kuttaka_pair_det : forall q,
  mat2_det (kuttaka_mat q) = - 1.
Proof.
  intros q. apply kuttaka_mat_det.
Qed.

(** Exact involution of the base *kuttaka* mirror [q = 0] swapping [(w1, w2)]. *)
Theorem im_kuttaka_0_swap : forall m1 m2,
  im_kuttaka_pair 0 m1 m2 = (im_w m2, im_w m1).
Proof.
  intros m1 m2. unfold im_kuttaka_pair, kuttaka_mat.
  cbn [m11 m12 m21 m22]. f_equal; ring.
Qed.

(** Local Frobenius-power shift on the index axis: [im_euler_pow] multiplies
    exponents cleanly ([im_euler_pow b (im_euler_pow a m) = im_euler_pow (a*b) m]). *)
Theorem im_euler_pow_compose : forall a b m,
  im_n (im_euler_pow b (im_euler_pow a m)) = im_n (im_euler_pow (a * b)%nat m).
Proof.
  intros a b m. unfold im_n, im_euler_pow, dc_euler_pow. cbn [im_cyl dc_n].
  rewrite Nat.pow_mul_r. reflexivity.
Qed.

(** Forgetful projection from continuous [master_cyl] onto [int_master]
    preserves every discrete integer axis. *)
Definition im_of_mc (m : master_cyl) (md : dc_mode) : int_master :=
  mk_int_master (dc_of_mc m) md.

Theorem im_of_mc_preserves_axes : forall m md,
  im_W (im_of_mc m md) = mc_W m /\
  im_w (im_of_mc m md) = mc_w m /\
  im_n (im_of_mc m md) = mc_n m /\
  im_p (im_of_mc m md) = mc_p m /\
  im_gray (im_of_mc m md) = mc_gray m /\
  im_qleg (im_of_mc m md) = mc_qleg m /\
  im_div_conv (im_of_mc m md) = mc_div_conv m.
Proof.
  intros m md. repeat split; reflexivity.
Qed.
