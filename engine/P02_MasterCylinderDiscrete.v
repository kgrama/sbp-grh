(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinderDiscrete.v — Pure-Integer Discrete Master Cylinder & CNN Ops

    Zero-float discrete master cylinder [discrete_cyl], projection [dc_of_mc]
    commutation laws, zero-cycle domain mode register ([dc_mode], [dc_state]),
    and CNN dense add/sub, memdrive & CSD ladders ([dc_drive], [dc_csd_drives],
    [dc_hsum], [dc_hdif_drives], [dc_hdif_run], [dc_log_mul], [dc_log_sum]).

    Zero Admitted, zero custom Axiom. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Lia List.
From SBP Require Import N04_GrayLine N07_ComplexLine N12_QuadraticLine
                        N14_DivisorConvLine P00C_Integers P00D_GrayAdder
                        P00E_NumberLineOps P02_MasterCylinderCore
                        P02_MasterCylinderCompute.

Import ListNotations.

(** ========================================================================= *)
(** 1. PURE-INTEGER DISCRETE MASTER CYLINDER (FOR ZERO-FLOAT EXTRACTION)      *)
(** ========================================================================= *)

Record discrete_cyl : Type := mk_discrete_cyl {
  dc_W : nat;
  dc_w : Z;
  dc_n : nat;
  dc_p : Z
}.

Definition dc_of_mc (m : master_cyl) : discrete_cyl :=
  mk_discrete_cyl (mc_W m) (mc_w m) (mc_n m) (mc_p m).

Definition dc_step (delta : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (dc_w d + delta)%Z (dc_n d) (dc_p d).

Definition dc_integrate (k : nat) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (line_integrate (dc_w d) k) (dc_n d) (dc_p d).

Definition dc_run (ds : list Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (dc_w d + line_sum ds)%Z (dc_n d) (dc_p d).

Definition dc_line_add (M : Z) (d : discrete_cyl) (b : Z) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (line_add M (dc_w d) b) (dc_n d) (dc_p d).

Definition dc_line_sub (M : Z) (d : discrete_cyl) (b : Z) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (line_sub M (dc_w d) b) (dc_n d) (dc_p d).

Definition dc_line_reflect (M : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (line_reflect M (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_recip (Wr Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_recip Wr Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_conj (Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_conj Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_rad (Wr Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_rad Wr Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_neg (Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_neg Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_imag (Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_imag Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_cx_rot90 (Wt : Z) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (cx_rot90 Wt (dc_w d)) (dc_n d) (dc_p d).

Definition dc_gray (d : discrete_cyl) : Z := gray_encode (dc_w d).
Definition dc_qleg (d : discrete_cyl) : Z := qleg (dc_p d) (Z.of_nat (dc_n d)).
Definition dc_div_conv (d : discrete_cyl) : Z := div_conv_qleg (dc_p d) (dc_n d).

Definition dc_euler_step (q : nat) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (dc_w d) (dc_n d * q)%nat (dc_p d).

Definition dc_euler_pow (k : nat) (d : discrete_cyl) : discrete_cyl :=
  mk_discrete_cyl (dc_W d) (dc_w d) (dc_n d ^ k)%nat (dc_p d).

Theorem dc_of_mc_commutes : forall m delta k ds M b Wr Wt q,
  dc_of_mc (mc_step delta m) = dc_step delta (dc_of_mc m) /\
  dc_of_mc (mc_integrate k m) = dc_integrate k (dc_of_mc m) /\
  dc_of_mc (mc_run ds m) = dc_run ds (dc_of_mc m) /\
  dc_of_mc (mc_line_add M m b) = dc_line_add M (dc_of_mc m) b /\
  dc_of_mc (mc_line_sub M m b) = dc_line_sub M (dc_of_mc m) b /\
  dc_of_mc (mc_line_reflect M m) = dc_line_reflect M (dc_of_mc m) /\
  dc_of_mc (mc_cx_recip Wr Wt m) = dc_cx_recip Wr Wt (dc_of_mc m) /\
  dc_of_mc (mc_cx_conj Wt m) = dc_cx_conj Wt (dc_of_mc m) /\
  dc_of_mc (mc_cx_neg Wt m) = dc_cx_neg Wt (dc_of_mc m) /\
  dc_of_mc (mc_euler_step q m) = dc_euler_step q (dc_of_mc m) /\
  dc_of_mc (mc_euler_pow k m) = dc_euler_pow k (dc_of_mc m) /\
  dc_gray (dc_of_mc m) = mc_gray m /\
  dc_qleg (dc_of_mc m) = mc_qleg m /\
  dc_div_conv (dc_of_mc m) = mc_div_conv m.
Proof.
  intros m delta k ds M b Wr Wt q.
  repeat split; reflexivity.
Qed.

(** Mode register on `discrete_cyl` (uplifted from `CNN_MemristorDomains.MemMode`):
    zero-cycle domain switch between linear, log, polar-theta, ring-mod, CSD, rebase. *)
Record dc_mode : Type := mk_dc_mode {
  dcm_wrap    : bool;
  dcm_modulus : Z;
  dcm_mirror  : Z;
  dcm_gain    : Z
}.

Definition dc_mode_linear (mirror : Z) : dc_mode := mk_dc_mode false 0%Z mirror 1%Z.
Definition dc_mode_log    (one : Z)    : dc_mode := mk_dc_mode false 0%Z one    1%Z.
Definition dc_mode_ring   (q : Z)      : dc_mode := mk_dc_mode true  q   0%Z    1%Z.
Definition dc_mode_polar  (N : Z)      : dc_mode := mk_dc_mode true  N   0%Z    1%Z.
Definition dc_mode_csd                 : dc_mode := mk_dc_mode false 0%Z 0%Z    1%Z.
Definition dc_mode_rebase (S : Z)      : dc_mode := mk_dc_mode false 0%Z 0%Z    S.

Record dc_state : Type := mk_dc_state {
  dcs_cyl  : discrete_cyl;
  dcs_mode : dc_mode
}.

Definition dc_set_mode (st : dc_state) (md : dc_mode) : dc_state :=
  mk_dc_state (dcs_cyl st) md.

Definition dc_mode_step (st : dc_state) (inp : Z) : dc_state :=
  let c := dcs_cyl st in
  let md := dcs_mode st in
  let d := (inp - dcm_mirror md)%Z in
  let raw := (dc_w c + dcm_gain md * d)%Z in
  let w' := if dcm_wrap md then (raw mod dcm_modulus md)%Z else raw in
  mk_dc_state (mk_discrete_cyl (dc_W c) w' (dc_n c) (dc_p c)) md.

Fixpoint dc_mode_run (st : dc_state) (ds : list Z) : dc_state :=
  match ds with
  | [] => st
  | inp :: rest => dc_mode_run (dc_mode_step st inp) rest
  end.

Theorem dc_set_mode_preserves_word : forall st md,
  dc_w (dcs_cyl (dc_set_mode st md)) = dc_w (dcs_cyl st).
Proof. reflexivity. Qed.

Theorem dc_mode_linear_step_exact : forall c inp,
  dc_w (dcs_cyl (dc_mode_step (mk_dc_state c (dc_mode_linear 0%Z)) inp)) =
    (dc_w c + inp)%Z.
Proof.
  intros c inp. unfold dc_mode_step, dc_mode_linear.
  cbn [dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain]. lia.
Qed.

Theorem dc_mode_ring_step_exact : forall c q inp,
  dc_w (dcs_cyl (dc_mode_step (mk_dc_state c (dc_mode_ring q)) inp)) =
    ((dc_w c + inp) mod q)%Z.
Proof.
  intros c q inp. unfold dc_mode_step, dc_mode_ring.
  cbn [dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain].
  f_equal. lia.
Qed.

(** ========================================================================= *)
(** 2. CNN DENSE ADD/SUB, MEMDRIVE & CSD LADDERS ON `discrete_cyl`            *)
(**    (Zero division, zero CF: CF stays isolated on N13 only)                *)
(** ========================================================================= *)

(** Unmodified memristor drive triple `(k, x, ds)` (`CNN_MemristorSbpOps.MemDrive`). *)
Record dc_drive : Type := mk_dc_drive {
  dcd_k  : Z;
  dcd_x  : Z;
  dcd_ds : list Z
}.

Definition dc_drive_exec (dr : dc_drive) : Z :=
  (dcd_x dr + dcd_k dr * line_sum (dcd_ds dr))%Z.

(** P07 CSD tap list as a drive stream on `discrete_cyl` (`CNN_MemristorDomains`). *)
Definition dc_csd_drives (v : Z) (ts : list tap) : list Z :=
  map (apply_tap v) ts.

Lemma line_sum_csd_drives : forall ts v,
  line_sum (dc_csd_drives v ts) = ladder ts v.
Proof.
  induction ts as [| t ts' IH]; intros v; unfold dc_csd_drives, line_sum in *;
    cbn [map fold_right ladder]; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Theorem dc_drive_csd_exact : forall init v ts,
  dc_drive_exec (mk_dc_drive 1%Z init (dc_csd_drives v ts)) =
    (init + ladder ts v)%Z.
Proof.
  intros init v ts. unfold dc_drive_exec; cbn [dcd_k dcd_x dcd_ds].
  rewrite line_sum_csd_drives. lia.
Qed.

(** CNN heterodyne log-domain sum correction (`P85s`/`P106.hsum`) using pure
    bit-shift `Z.shiftr _ 1` (zero division, zero CF). *)
Definition dc_hsum (c2 abs_s g : Z) : Z :=
  if (abs_s <=? g)%Z then 0%Z else Z.max 0%Z (Z.shiftr (c2 - g + 1) 1).

(** CNN heterodyne gap-doubling difference drives (`P85d`/`CNN_MemristorAddSub.hdif_drives`)
    using pure bit-shift `Z.shiftl _ 1` (zero division, zero CF). *)
Fixpoint dc_hdif_drives (c2 abs_s : Z) (fuel : nat) (x : Z) : list Z :=
  match fuel with
  | O => []
  | S f =>
      if (x <? abs_s)%Z
      then (- dc_hsum c2 abs_s x)%Z :: dc_hdif_drives c2 abs_s f (Z.shiftl x 1)
      else []
  end.

(** Run heterodyne difference drives on `dc_state` in `dc_mode_linear 0`
    (zero-cycle mode switch + dense drive accumulation). *)
Definition dc_hdif_run (c2 abs_s abs_d : Z) (fuel : nat) (st : dc_state) (g : Z) : dc_state :=
  let st_lin := dc_set_mode st (dc_mode_linear 0%Z) in
  if ((abs_d <=? g) || (g <=? 0))%Z%bool then st_lin
  else dc_mode_run st_lin (dc_hdif_drives c2 abs_s fuel g).

(** 64-bit (L = 48 frac bits) log-domain 1-add multiply + dense heterodyne sum/diff. *)
Definition dc_log_mul (one : Z) (st : dc_state) (b : Z) : dc_state :=
  dc_mode_step (dc_set_mode st (dc_mode_log one)) b.

Definition dc_log_sum (c2 abs_s : Z) (st : dc_state) (b : Z) : dc_state :=
  let a := dc_w (dcs_cyl st) in
  let dom := Z.max a b in
  let g := Z.abs (a - b) in
  let st_dom := mk_dc_state (mk_discrete_cyl (dc_W (dcs_cyl st)) dom (dc_n (dcs_cyl st)) (dc_p (dcs_cyl st)))
                            (dc_mode_linear 0%Z) in
  dc_mode_step st_dom (dc_hsum c2 abs_s g).

Theorem dc_hsum_nonneg : forall c2 abs_s g, (0 <= dc_hsum c2 abs_s g)%Z.
Proof.
  intros c2 abs_s g. unfold dc_hsum. destruct (abs_s <=? g)%Z; lia.
Qed.

Theorem dc_hsum_absorbed : forall c2 abs_s g,
  (abs_s <= g)%Z -> dc_hsum c2 abs_s g = 0%Z.
Proof.
  intros c2 abs_s g H. unfold dc_hsum.
  destruct (Z.leb_spec abs_s g); [reflexivity | lia].
Qed.

Lemma dc_mode_run_linear_exact : forall c ds,
  dc_w (dcs_cyl (dc_mode_run (mk_dc_state c (dc_mode_linear 0%Z)) ds)) =
    (dc_w c + line_sum ds)%Z.
Proof.
  intros c ds. revert c.
  induction ds as [| d ds IH]; intros c.
  - cbn [dc_mode_run dcs_cyl]. unfold line_sum; cbn [fold_right]. lia.
  - cbn [dc_mode_run].
    replace (dc_mode_step (mk_dc_state c (dc_mode_linear 0%Z)) d)
      with (mk_dc_state (mk_discrete_cyl (dc_W c) (dc_w c + d)%Z (dc_n c) (dc_p c)) (dc_mode_linear 0%Z)).
    + rewrite IH. cbn [dc_w]. unfold line_sum; cbn [fold_right]. lia.
    + unfold dc_mode_step, dc_mode_linear.
      cbn [dcs_cyl dcs_mode dc_w dcm_wrap dcm_modulus dcm_mirror dcm_gain].
      f_equal. f_equal. lia.
Qed.

Theorem dc_hdif_run_exact : forall c2 abs_s abs_d fuel st g,
  (0 < g)%Z -> (g < abs_d)%Z ->
  dc_w (dcs_cyl (dc_hdif_run c2 abs_s abs_d fuel st g)) =
    (dc_w (dcs_cyl st) + line_sum (dc_hdif_drives c2 abs_s fuel g))%Z.
Proof.
  intros c2 abs_s abs_d fuel [c md] g Hg0 Hgd.
  unfold dc_hdif_run, dc_set_mode; cbn [dcs_cyl].
  destruct (Z.leb_spec abs_d g); [lia |].
  destruct (Z.leb_spec g 0); [lia |].
  cbn [orb]. apply dc_mode_run_linear_exact.
Qed.
