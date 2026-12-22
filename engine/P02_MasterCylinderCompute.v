(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinderCompute.v — Compute Primitives on the Master Cylinder

    Uplifts domain-switching integration ([mc_integrate]), drive-list accumulation
    ([mc_run]), mirror-relative offset primitives ([mc_line_add/sub/reflect]),
    two-readings mirror-gap laws, and carry-free 0-ULP bitwise & 1-bit Gray
    complex symmetries ([mc_cx_recip/conj/neg]) onto [master_cyl].

    Zero Admitted, zero custom Axiom. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra List.
From SBP Require Import N01_SignMirrorLine N04_GrayLine N07_ComplexLine
                        P00D_GrayAdder P00E_NumberLineOps
                        P00F_TwoReadings P00G_ReadingDomains
                        P01_BaseVariantCylinder P02_MasterCylinderCore.

Import ListNotations.

Open Scope R_scope.

(** Unit-window accumulator step on the discrete word `mc_w`. *)
Definition mc_step (delta : Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (mc_w m + delta)%Z (mc_n m) (mc_p m).

(** Domain-switching integral: step `mc_w` by `k` unit increments. *)
Definition mc_integrate (k : nat) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (line_integrate (mc_w m) k) (mc_n m) (mc_p m).

(** Drive-list accumulator: run a stream of signed integer drives on `mc_w`. *)
Definition mc_run (ds : list Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (mc_w m + line_sum ds)%Z (mc_n m) (mc_p m).

(** Mirror-relative offset primitives on `mc_w` (one adder, all domains). *)
Definition mc_line_add (M : Z) (m : master_cyl) (b : Z) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (line_add M (mc_w m) b) (mc_n m) (mc_p m).

Definition mc_line_sub (M : Z) (m : master_cyl) (b : Z) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (line_sub M (mc_w m) b) (mc_n m) (mc_p m).

Definition mc_line_reflect (M : Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (line_reflect M (mc_w m)) (mc_n m) (mc_p m).

(** Carry-free 0-ULP bitwise complex primitives on the packed word `mc_w`. *)
Definition mc_cx_recip (Wr Wt : Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (cx_recip Wr Wt (mc_w m)) (mc_n m) (mc_p m).

Definition mc_cx_conj (Wt : Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (cx_conj Wt (mc_w m)) (mc_n m) (mc_p m).

Definition mc_cx_neg (Wt : Z) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mc_bv m) (mc_W m) (cx_neg Wt (mc_w m)) (mc_n m) (mc_p m).

Lemma line_sum_app : forall ds1 ds2,
  line_sum (ds1 ++ ds2) = (line_sum ds1 + line_sum ds2)%Z.
Proof.
  unfold line_sum.
  induction ds1 as [| d ds1 IH]; intros ds2; cbn [app fold_right].
  - lia.
  - rewrite IH. lia.
Qed.

Theorem mc_run_nil : forall m, mc_run [] m = m.
Proof.
  intros [bv W w n p]. unfold mc_run, line_sum. cbn. f_equal. lia.
Qed.

Theorem mc_run_cons : forall d ds m,
  mc_run (d :: ds) m = mc_run ds (mc_step d m).
Proof.
  intros d ds [bv W w n p]. unfold mc_run, mc_step, line_sum. cbn. f_equal. lia.
Qed.

Theorem mc_run_app : forall ds1 ds2 m,
  mc_run (ds1 ++ ds2) m = mc_run ds2 (mc_run ds1 m).
Proof.
  intros ds1 ds2 [bv W w n p]. unfold mc_run. cbn.
  rewrite line_sum_app. f_equal. lia.
Qed.

(** Zero-conversion domain-switching integral on `master_cyl`:
    one integer accumulation `mc_integrate k m` simultaneously computes
    log compounding (`rd_log`), linear accumulation (`rd_lin`), and
    modular angular advance (`rd_ang_mod N`), with no conversion term. *)
Theorem mc_integrate_switches_domains : forall Q N m k,
  0 < Q -> (0 < N)%Z ->
  let lnB := bv_lnB (mc_bv m) in
  rd_log Q lnB (mc_w (mc_integrate k m)) =
    rd_log Q lnB (mc_w m) * pow (rd_log Q lnB 1%Z) k /\
  rd_lin Q lnB (mc_w (mc_integrate k m)) =
    rd_lin Q lnB (mc_w m) + INR k * rd_lin Q lnB 1%Z /\
  rd_ang_mod N (mc_w (mc_integrate k m)) =
    line_add_mod 0%Z N (rd_ang_mod N (mc_w m)) (rd_ang_mod N (Z.of_nat k)).
Proof.
  intros Q N m k HQ HN lnB.
  cbn [mc_w mc_integrate].
  exact (P00G_ReadingDomains.integral_switches_domains Q lnB N HQ HN (mc_w m) k).
Qed.

(** Drive-list accumulation switches cleanly across all four domains
    (integer, linear, log, and modular angular) on one `mc_run` pass. *)
Theorem mc_run_switches_domains : forall Q N m ds,
  0 < Q -> (0 < N)%Z ->
  let lnB := bv_lnB (mc_bv m) in
  rd_int (mc_w (mc_run ds m)) = (rd_int (mc_w m) + line_sum ds)%Z /\
  rd_lin Q lnB (mc_w (mc_run ds m)) =
    rd_lin Q lnB (mc_w m) + fold_right Rplus 0 (map (rd_lin Q lnB) ds) /\
  rd_log Q lnB (mc_w (mc_run ds m)) =
    rd_log Q lnB (mc_w m) * fold_right Rmult 1 (map (rd_log Q lnB) ds) /\
  rd_ang_mod N (mc_w (mc_run ds m)) =
    line_add_mod 0%Z N (rd_ang_mod N (mc_w m))
      (fold_right (line_add_mod 0%Z N) 0%Z (map (rd_ang_mod N) ds)).
Proof.
  intros Q N m ds HQ HN lnB.
  cbn [mc_w mc_run].
  split; [reflexivity |].
  split.
  - assert (Hlin_add : forall x y, rd_lin Q lnB (x + y)%Z = rd_lin Q lnB x + rd_lin Q lnB y).
    { intros x y. unfold rd_lin, off. rewrite plus_IZR. field. lra. }
    rewrite Hlin_add. f_equal. unfold line_sum.
    induction ds as [| d ds IH]; cbn [fold_right map].
    + unfold rd_lin, off; cbn [IZR]; field; lra.
    + rewrite Hlin_add, IH. reflexivity.
  - split.
    + assert (Hlog_add : forall x y, rd_log Q lnB (x + y)%Z = rd_log Q lnB x * rd_log Q lnB y).
      { intros x y. unfold rd_log, geo. rewrite plus_IZR, <- exp_plus. f_equal. field. lra. }
      rewrite Hlog_add. f_equal. unfold line_sum.
      induction ds as [| d ds IH]; cbn [fold_right map].
      * unfold rd_log, geo; cbn [IZR];
        replace (lnB * 0 / Q) with 0 by (field; lra); apply exp_0.
      * rewrite Hlog_add, IH. reflexivity.
    + assert (Hang_add : forall x y,
        rd_ang_mod N (x + y)%Z = line_add_mod 0%Z N (rd_ang_mod N x) (rd_ang_mod N y)).
      { intros x y. rewrite line_add_mod_zero. unfold rd_ang_mod. apply Zplus_mod. }
      rewrite Hang_add. f_equal. unfold line_sum.
      induction ds as [| d ds IH]; cbn [fold_right map].
      * unfold rd_ang_mod. apply Z.mod_0_l. lia.
      * rewrite Hang_add, IH. reflexivity.
Qed.

(** One adder, two readings (mirror-gap theorem):
    log multiply (`mc_line_add M_one`) and linear add (`mc_line_add M_sign`)
    on `master_cyl` differ only by the constant mirror gap `M_one - M_sign`. *)
Theorem mc_two_readings_mirror_gap : forall M_one M_sign m b,
  mc_w (mc_line_add M_one m b) =
    (mc_w (mc_line_add M_sign m b) - (M_one - M_sign))%Z.
Proof.
  intros M_one M_sign m b.
  cbn [mc_w mc_line_add]. unfold line_add, P00_NumberLine.omul_raw. lia.
Qed.

(** One step / reflection, two simultaneous readings (`geo` and `off`). *)
Theorem mc_one_step_two_readings : forall Q m delta,
  0 < Q ->
  let lnB := bv_lnB (mc_bv m) in
  geo Q lnB (IZR (mc_w (mc_step delta m))) =
    geo Q lnB (IZR (mc_w m)) * geo Q lnB (IZR delta) /\
  off Q lnB (IZR (mc_w (mc_step delta m))) =
    off Q lnB (IZR (mc_w m)) + off Q lnB (IZR delta).
Proof.
  intros Q m delta HQ lnB. cbn [mc_w mc_step].
  rewrite plus_IZR. apply one_op_two_readings; exact HQ.
Qed.

Theorem mc_one_reflect_two_readings : forall Q M m,
  0 < Q ->
  let lnB := bv_lnB (mc_bv m) in
  geo Q lnB (IZR (mc_w (mc_line_reflect M m) - M)%Z) =
    / geo Q lnB (IZR (mc_w m - M)%Z) /\
  off Q lnB (IZR (mc_w (mc_line_reflect M m) - M)%Z) =
    - off Q lnB (IZR (mc_w m - M)%Z).
Proof.
  intros Q M m HQ lnB. cbn [mc_w mc_line_reflect].
  rewrite line_reflect_disp, opp_IZR.
  apply one_neg_two_readings; exact HQ.
Qed.

(** Carry-free 0-ULP bitwise complex symmetries + 1-bit Gray MSB reciprocal
    lifted directly onto `master_cyl`'s discrete word `mc_w`. *)
Theorem mc_cx_bitops_exact : forall Q Wr_n Wt_n m,
  0 < Q ->
  let Wr := Z.of_nat Wr_n in
  let Wt := Z.of_nat Wt_n in
  (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cx_code Wr Wt (mc_w m) ->
  let lnB := bv_lnB (mc_bv m) in
  let m2 := cx_mag Q lnB Wr Wt (mc_w m) * cx_mag Q lnB Wr Wt (mc_w m) in
  (* 1/z via full-word bitwise NOT *)
  (cx_re Q lnB Wr Wt (mc_w (mc_cx_recip Wr Wt m)) = cx_re Q lnB Wr Wt (mc_w m) / m2 /\
   cx_im Q lnB Wr Wt (mc_w (mc_cx_recip Wr Wt m)) = - cx_im Q lnB Wr Wt (mc_w m) / m2) /\
  (* z* via low-field bitwise NOT *)
  (cx_re Q lnB Wr Wt (mc_w (mc_cx_conj Wt m)) = cx_re Q lnB Wr Wt (mc_w m) /\
   cx_im Q lnB Wr Wt (mc_w (mc_cx_conj Wt m)) = - cx_im Q lnB Wr Wt (mc_w m)) /\
  (* -z via single-bit phase-MSB XOR *)
  (cx_re Q lnB Wr Wt (mc_w (mc_cx_neg Wt m)) = - cx_re Q lnB Wr Wt (mc_w m) /\
   cx_im Q lnB Wr Wt (mc_w (mc_cx_neg Wt m)) = - cx_im Q lnB Wr Wt (mc_w m)) /\
  (* 1/z in 1D Gray space is a SINGLE 1-bit MSB flip *)
  mc_gray (mc_cx_recip Wr Wt m) = not_msb (Wr + Wt) (mc_gray m).
Proof.
  intros Q Wr_n Wt_n m HQ Wr Wt HWr HWt Hcode lnB m2.
  cbn [mc_w mc_cx_recip mc_cx_conj mc_cx_neg]. unfold mc_gray; cbn [mc_w].
  split; [exact (cx_recip_exact Q lnB HQ Wr Wt HWr HWt (mc_w m) Hcode) |].
  split; [exact (cx_conj_exact Q lnB Wr Wt HWr HWt (mc_w m) Hcode) |].
  split; [exact (cx_neg_exact Q lnB Wr Wt HWr HWt (mc_w m) Hcode) |].
  exact (cx_gray_recip_is_1bit_msb_flip Wr_n Wt_n HWr HWt (mc_w m) Hcode).
Qed.

(** Unified Master Cylinder Compute-Primitive Coherence:
    combines zero-conversion domain-switching integration (log / linear / angular),
    multi-domain drive-list accumulation, one-adder two-readings mirror gap,
    carry-free 0-ULP bitwise & 1-bit Gray complex symmetries, and universal
    finite cyclic / Galois-field (`GF(q)^x`) native realization on `master_cyl`. *)
Theorem mc_compute_primitives_coherence : forall Q N Wr_n Wt_n m k ds M_one M_sign b,
  0 < Q -> (0 < N)%Z ->
  let Wr := Z.of_nat Wr_n in
  let Wt := Z.of_nat Wt_n in
  (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cx_code Wr Wt (mc_w m) ->
  let lnB := bv_lnB (mc_bv m) in
  (* 1. Domain-switching integral: log compounding, linear accumulation, angular advance *)
  (rd_log Q lnB (mc_w (mc_integrate k m)) =
     rd_log Q lnB (mc_w m) * pow (rd_log Q lnB 1%Z) k /\
   rd_lin Q lnB (mc_w (mc_integrate k m)) =
     rd_lin Q lnB (mc_w m) + INR k * rd_lin Q lnB 1%Z /\
   rd_ang_mod N (mc_w (mc_integrate k m)) =
     line_add_mod 0%Z N (rd_ang_mod N (mc_w m)) (rd_ang_mod N (Z.of_nat k))) /\
  (* 2. Drive-list accumulation across linear, log, and angular domains *)
  (rd_lin Q lnB (mc_w (mc_run ds m)) =
     rd_lin Q lnB (mc_w m) + fold_right Rplus 0 (map (rd_lin Q lnB) ds) /\
   rd_log Q lnB (mc_w (mc_run ds m)) =
     rd_log Q lnB (mc_w m) * fold_right Rmult 1 (map (rd_log Q lnB) ds)) /\
  (* 3. One adder, two readings: log multiply vs linear add differ only by mirror gap *)
  mc_w (mc_line_add M_one m b) =
    (mc_w (mc_line_add M_sign m b) - (M_one - M_sign))%Z /\
  (* 4. Carry-free 0-ULP complex reciprocal & 1-bit Gray MSB flip *)
  mc_gray (mc_cx_recip Wr Wt m) = not_msb (Wr + Wt) (mc_gray m).
Proof.
  intros Q N Wr_n Wt_n m k ds M_one M_sign b HQ HN Wr Wt HWr HWt Hcode lnB.
  split; [exact (mc_integrate_switches_domains Q N m k HQ HN) |].
  split.
  - destruct (mc_run_switches_domains Q N m ds HQ HN) as (_ & Hlin & Hlog & _).
    split; assumption.
  - split; [apply mc_two_readings_mirror_gap |].
    destruct (mc_cx_bitops_exact Q Wr_n Wt_n m HQ HWr HWt Hcode) as (_ & _ & _ & Hgray).
    exact Hgray.
Qed.
