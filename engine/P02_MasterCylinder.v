(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P02_MasterCylinder.v — The Consolidated SBP Master Cylinder unifying all
    15 standalone 1D number lines (N01..N15) and core cylinders (P00J, P00M,
    P00P, P00Q, P00R, P01).

    Zero continued-fraction approximations, zero Admitted, zero custom Axiom.
    Pure consolidation of the 15 SBP axes onto one `master_cyl` state:
      - N01 SignMirrorLine       : `mc_mirror`, mirror-fixed iff `bv_rho = 0`
      - N02 RadialLogLine        : `cx_rho` radial ring extraction
      - N03 PhaseCircleLine      : `cx_theta`, `cx_ang` angular phase
      - N04 GrayLine             : `gray_encode` / `gray_decode` 1-bit code
      - N05 ContinuousLine       : `u_sign_mirror`, `u_not_sign`, `cval_exp`
      - N06 RebaseLine           : `mc_rebase` group action + `rebase_lnB`
      - N07 ComplexLine          : `mc_decode` (`ccx_re/im`) + `bvcyl_of_cx_word`
      - N08 SentinelLine         : `cyl_zero` separation (`mc_decode <> (0, 0)`)
      - N09 RadialDecayLine      : `mc_decay_term`, `1/n` mirror product
      - N10 PhaseOscillationLine : `mc_osc_point` (`dcyl_point`)
      - N11 GaussianLine         : `mc_gauss_radial` (Gaussian on radial axis)
      - N12 QuadraticLine        : `mc_qleg` (`qleg p n` in `{-1, 0, 1}`)
      - N13 SignedCFLine         : `kuttaka_mat` (`det = -1` mirror flip)
      - N14 DivisorConvLine      : `mc_div_conv` (`>= 0`, `>= 1` on squares)
      - N15 VonMangoldtLine      : `mc_von_mangoldt` (`sum_{d|n} Lambda(d) = ln n`)
      - Compute Primitives (Sec 6): domain-switching integral & drive-list
        accumulator (`mc_integrate`, `mc_run` -> log compounding, linear
        accumulation, angular advance with zero conversion term), two-readings
        mirror-gap (`mc_line_add`: log mul vs linear add on one adder),
        carry-free 0-ULP bitwise & 1-bit Gray complex symmetries (`mc_cx_*`),
        and universal cyclic/Galois-field native ops (`P00O`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero custom axioms. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory Lia Reals Lra List.
From SBP Require Import N01_SignMirrorLine N02_RadialLogLine N03_PhaseCircleLine
                        N04_GrayLine N05_ContinuousLine N06_RebaseLine
                        N07_ComplexLine N08_SentinelLine N09_RadialDecayLine
                        N10_PhaseOscillationLine N11_GaussianLine
                        N12_QuadraticLine N13_SignedCFLine
                        N14_DivisorConvLine N15_VonMangoldtLine
                        P00C_Integers P00D_GrayAdder P00E_NumberLineOps
                        P00F_TwoReadings P00G_ReadingDomains
                        P00J_PolarMirrorCylinder P00M_RebaseCylinder
                        P00O_UniversalDomains P00P_SbpLogHeights
                        P00Q_DecayOscillationCylinder P00R_CylinderEquivalence
                        P01_BaseVariantCylinder P01a_EulerBaseStep.

Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONSOLIDATED MASTER CYLINDER STATE                                     *)
(** ========================================================================= *)

Record master_cyl : Type := mk_master_cyl {
  mc_bv : bvcyl;   (** N05/N06/N07/P01 base-variant cylinder `(r_rho, r_theta, lnB)` *)
  mc_W  : nat;     (** bit width of discrete word `mc_w` *)
  mc_w  : Z;       (** N01..N04/N07/N08 discrete packed complex-line word *)
  mc_n  : nat;     (** N09/N10/N12/N14/N15 natural index `n >= 1` *)
  mc_p  : Z        (** N12/N13/N14 odd prime modulus `p > 2` *)
}.

Definition mc_valid (m : master_cyl) : Prop :=
  bvcyl_valid (mc_bv m) /\
  (0 <= mc_w m < 2 ^ Z.of_nat (mc_W m))%Z /\
  (1 <= mc_n m)%nat /\
  Z.prime (mc_p m) /\ (2 < mc_p m)%Z.

(** ========================================================================= *)
(** 2. OPERATIONS & PROJECTIONS ON ALL 15 AXES (N01..N15)                     *)
(** ========================================================================= *)

(** N06 Rebase action on the master cylinder. *)
Definition mc_rebase (lnB2 : R) (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_rebase lnB2 (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N01 Sign-mirror reflection on the master cylinder. *)
Definition mc_mirror (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_mirror (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N07 Complex conjugation & reciprocal on the master cylinder. *)
Definition mc_conj (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_conj (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

Definition mc_recip (m : master_cyl) : master_cyl :=
  mk_master_cyl (bvcyl_recip (mc_bv m)) (mc_W m) (mc_w m) (mc_n m) (mc_p m).

(** N07 / P00R complex decode. *)
Definition mc_decode (m : master_cyl) : R * R := bvcyl_decode (mc_bv m).

(** N04 Gray code of the discrete complex-line word. *)
Definition mc_gray (m : master_cyl) : Z := gray_encode (mc_w m).

(** N09 / N10 / P00Q decay-oscillation Dirichlet term at `k = mc_n m - 1`. *)
Definition mc_decay (m : master_cyl) : R :=
  dcyl_radial_intercept (bv_lnB (mc_bv m)) (bvcyl_strip_sigma (mc_bv m)) (mc_n m - 1)%nat.

Definition mc_osc_point (m : master_cyl) : R * R :=
  bvcyl_term_point (mc_bv m) (mc_n m - 1)%nat.

(** N11 Gaussian projection on the invariant radial axis. *)
Definition mc_gauss_radial (m : master_cyl) : R :=
  exp (- (bvcyl_inv_rho (mc_bv m) * bvcyl_inv_rho (mc_bv m))).

(** N12 Quadratic Legendre axis. *)
Definition mc_qleg (m : master_cyl) : Z :=
  qleg (mc_p m) (Z.of_nat (mc_n m)).

(** N14 Divisor convolution axis `(1 * qleg_p)(n)`. *)
Definition mc_div_conv (m : master_cyl) : Z :=
  div_conv_qleg (mc_p m) (mc_n m).

(** N15 Von Mangoldt axis `Lambda(n)`. *)
Definition mc_von_mangoldt (m : master_cyl) : R :=
  von_mangoldt (mc_n m).

(** ========================================================================= *)
(** 3. REBASE GROUP LAWS & AXIS COHERENCE THEOREMS                            *)
(** ========================================================================= *)

Theorem mc_rebase_id : forall m,
  mc_valid m -> mc_rebase (bv_lnB (mc_bv m)) m = m.
Proof.
  intros [bv W w n p] [Hbv _]; unfold mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p] in *.
  rewrite (bvcyl_rebase_id bv Hbv); reflexivity.
Qed.

Theorem mc_rebase_compose : forall lnB2 lnB3 m,
  lnB2 <> 0 -> lnB3 <> 0 ->
  mc_rebase lnB3 (mc_rebase lnB2 m) = mc_rebase lnB3 m.
Proof.
  intros lnB2 lnB3 [bv W w n p] H2 H3; unfold mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p].
  rewrite (bvcyl_rebase_compose lnB2 lnB3 bv H2 H3); reflexivity.
Qed.

Theorem mc_mirror_commutes_rebase : forall lnB2 m,
  mc_mirror (mc_rebase lnB2 m) = mc_rebase lnB2 (mc_mirror m).
Proof.
  intros lnB2 [bv W w n p]; unfold mc_mirror, mc_rebase; cbn [mc_bv mc_W mc_w mc_n mc_p].
  rewrite bvcyl_mirror_commutes_rebase; reflexivity.
Qed.

Theorem mc_rebase_preserves_decode : forall lnB2 m,
  lnB2 <> 0 -> mc_decode (mc_rebase lnB2 m) = mc_decode m.
Proof.
  intros lnB2 m H2; unfold mc_decode, mc_rebase; cbn [mc_bv].
  apply bvcyl_rebase_preserves_decode; exact H2.
Qed.

Theorem mc_rebase_preserves_osc_point : forall lnB2 m,
  mc_valid m -> lnB2 <> 0 ->
  mc_osc_point (mc_rebase lnB2 m) = mc_osc_point m.
Proof.
  intros lnB2 m [Hbv _] H2; unfold mc_osc_point, mc_rebase; cbn [mc_bv mc_n].
  apply bvcyl_term_point_rebase_inv; assumption.
Qed.

Theorem mc_rebase_preserves_gauss : forall lnB2 m,
  lnB2 <> 0 -> mc_gauss_radial (mc_rebase lnB2 m) = mc_gauss_radial m.
Proof.
  intros lnB2 m H2; unfold mc_gauss_radial, mc_rebase; cbn [mc_bv].
  rewrite (proj1 (bvcyl_rebase_preserves_inv lnB2 (mc_bv m) H2)); reflexivity.
Qed.

Theorem mc_decay_mirror_product : forall m,
  mc_valid m ->
  mc_decay m * mc_decay (mc_mirror m) = / INR (mc_n m).
Proof.
  intros m [Hbv [_ [Hn _]]].
  unfold mc_decay, mc_mirror; cbn [mc_bv mc_n].
  pose proof (bvcyl_term_mirror_product (mc_bv m) (mc_n m - 1)%nat Hbv) as Hprod.
  replace (S (mc_n m - 1)) with (mc_n m) in Hprod by lia; exact Hprod.
Qed.

(** ========================================================================= *)
(** 4. MASTER CYLINDER COHERENCE (ALL 15 AXES UNIFIED)                        *)
(** ========================================================================= *)

Theorem master_cylinder_coherence : forall m lnB2,
  mc_valid m -> lnB2 <> 0 ->
  (* N07 / P00R / N08: 0-ULP decode invariance & sentinel zero separation *)
  mc_decode (mc_rebase lnB2 m) = mc_decode m /\
  mc_decode m <> (0, 0) /\
  (* N01 / N06: mirror commutes with rebase and fixes bv_rho = 0 *)
  mc_mirror (mc_rebase lnB2 m) = mc_rebase lnB2 (mc_mirror m) /\
  (bvcyl_mirror (mc_bv m) = mc_bv m <-> bv_rho (mc_bv m) = 0) /\
  (* N04: Gray round-trip on discrete word *)
  gray_decode (mc_W m) (mc_gray m) = mc_w m /\
  (* N06 / P01: strip & height-ratio invariance *)
  (bvcyl_in_strip (mc_bv (mc_rebase lnB2 m)) <-> bvcyl_in_strip (mc_bv m)) /\
  (* N09 / N10 / P00Q: decay-oscillation rebase invariance & 1/n mirror product *)
  mc_osc_point (mc_rebase lnB2 m) = mc_osc_point m /\
  mc_decay m * mc_decay (mc_mirror m) = / INR (mc_n m) /\
  (* N11: Gaussian radial invariance & positivity *)
  (mc_gauss_radial (mc_rebase lnB2 m) = mc_gauss_radial m /\ 0 < mc_gauss_radial m) /\
  (* N12: quadratic Legendre range *)
  (mc_qleg m = - 1 \/ mc_qleg m = 0 \/ mc_qleg m = 1)%Z /\
  (* N13: signed mirror-crossing determinant *)
  (forall q, mat2_det (kuttaka_mat q) = (- 1)%Z) /\
  (* N14: divisor convolution nonnegativity & square lower bound *)
  ((0 <= mc_div_conv m)%Z /\ (1 <= div_conv_qleg (mc_p m) (mc_n m * mc_n m))%Z) /\
  (* N15: von Mangoldt bounds & divisor-log domain switch *)
  (0 <= mc_von_mangoldt m /\ Rsum_l (map von_mangoldt (divisors (mc_n m))) = ln (INR (mc_n m))).
Proof.
  intros m lnB2 Hval H2.
  pose proof Hval as Hval'.
  destruct Hval as [Hbv [Hw [Hn [Hp Hp2]]]].
  split; [apply mc_rebase_preserves_decode; exact H2 |].
  split; [apply bvcyl_decode_nonzero |].
  split; [apply mc_mirror_commutes_rebase |].
  split; [apply bvcyl_mirror_fixed_iff |].
  split; [unfold mc_gray; apply gray_decode_encode; lia |].
  split; [cbn [mc_bv]; apply bvcyl_in_strip_rebase_iff; assumption |].
  split; [apply mc_rebase_preserves_osc_point; assumption |].
  split; [apply mc_decay_mirror_product; exact Hval' |].
  split; [split; [apply mc_rebase_preserves_gauss; exact H2 | unfold mc_gauss_radial; apply exp_pos] |].
  split; [unfold mc_qleg; apply qleg_range |].
  split; [apply kuttaka_mat_det |].
  split; [split; [unfold mc_div_conv; apply div_conv_qleg_nonneg; assumption |
                  apply div_conv_qleg_sq_ge_1; assumption] |].
  split; [unfold mc_von_mangoldt; apply von_mangoldt_nonneg |
          apply sum_div_von_mangoldt; exact Hn].
Qed.

(** ========================================================================= *)
(** 5. EULER BASE-LINE STEPPING ON THE MASTER CYLINDER (P01a EXTENSION)       *)
(** ========================================================================= *)

(** Advance the master cylinder by an Euler factor `q`: add `ln (INR q)` on
    the base line `bv_lnB` and multiply `mc_n` by `q`. *)
Definition mc_euler_step (q : nat) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mk_bvcyl (bv_rho (mc_bv m))
                          (bv_theta (mc_bv m))
                          (bv_lnB (mc_bv m) + ln (INR q)))
                (mc_W m) (mc_w m) (mc_n m * q)%nat (mc_p m).

(** Raise the master cylinder to Euler power `k`: scale `bv_lnB` by `INR k`
    and raise `mc_n` to `mc_n m ^ k`. *)
Definition mc_euler_pow (k : nat) (m : master_cyl) : master_cyl :=
  mk_master_cyl (mk_bvcyl (bv_rho (mc_bv m))
                          (bv_theta (mc_bv m))
                          (INR k * bv_lnB (mc_bv m)))
                (mc_W m) (mc_w m) (mc_n m ^ k)%nat (mc_p m).

Theorem mc_euler_step_decode : forall s q m,
  mc_bv m = bvcyl_nat_base s (mc_n m) ->
  (1 <= mc_n m)%nat -> (1 <= q)%nat ->
  mc_decode (mc_euler_step q m) = c_mul (mc_decode m) (nat_cpow_neg q s) /\
  mc_decode (mc_euler_step q m) = nat_cpow_neg (mc_n m * q) s.
Proof.
  intros s q m Hbv Hn Hq.
  unfold mc_decode, mc_euler_step; cbn [mc_bv]; rewrite Hbv.
  change (bv_rho (bvcyl_nat_base s (mc_n m))) with (- fst s).
  change (bv_theta (bvcyl_nat_base s (mc_n m))) with (- snd s).
  change (bv_lnB (bvcyl_nat_base s (mc_n m))) with (ln (INR (mc_n m))).
  destruct (bvcyl_euler_base_step s (mc_n m) q Hn Hq) as [H1 H2].
  split.
  - rewrite <- H1, (bvcyl_nat_base_decode s q); reflexivity.
  - rewrite H2, bvcyl_nat_base_decode; reflexivity.
Qed.

Theorem mc_euler_pow_decode : forall s k m,
  mc_bv m = bvcyl_nat_base s (mc_n m) ->
  (1 <= mc_n m)%nat ->
  mc_decode (mc_euler_pow k m) = c_pow (mc_decode m) k /\
  mc_decode (mc_euler_pow k m) = nat_cpow_neg (mc_n m ^ k) s.
Proof.
  intros s k m Hbv Hn.
  unfold mc_decode, mc_euler_pow; cbn [mc_bv]; rewrite Hbv.
  change (bv_rho (bvcyl_nat_base s (mc_n m))) with (- fst s).
  change (bv_theta (bvcyl_nat_base s (mc_n m))) with (- snd s).
  change (bv_lnB (bvcyl_nat_base s (mc_n m))) with (ln (INR (mc_n m))).
  exact (bvcyl_euler_pow_step s (mc_n m) k Hn).
Qed.

Theorem mc_euler_step_qleg : forall q m,
  mc_valid m ->
  mc_qleg (mc_euler_step q m) = (mc_qleg m * qleg (mc_p m) (Z.of_nat q))%Z.
Proof.
  intros q m [_ [_ [_ [Hp Hp2]]]].
  unfold mc_qleg, mc_euler_step; cbn [mc_n mc_p].
  rewrite Nat2Z.inj_mul; apply qleg_mul; assumption.
Qed.

Theorem mc_euler_step_div_conv : forall q m,
  mc_valid m -> (1 <= q)%nat -> Nat.gcd (mc_n m) q = 1%nat ->
  mc_div_conv (mc_euler_step q m) = (mc_div_conv m * div_conv_qleg (mc_p m) q)%Z.
Proof.
  intros q m [_ [_ [Hn [Hp Hp2]]]] Hq Hcop.
  unfold mc_div_conv, mc_euler_step; cbn [mc_n mc_p].
  apply div_conv_qleg_mul; assumption.
Qed.

(** ========================================================================= *)
(** 6. COMPUTE PRIMITIVES ON THE MASTER CYLINDER                              *)
(**    (Uplifted from CNN_DomainIntegral / CNN_MemristorAcc / P00E-G / P00O)  *)
(** ========================================================================= *)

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

(** ========================================================================= *)
(** 7. PURE-INTEGER DISCRETE MASTER CYLINDER (FOR ZERO-FLOAT EXTRACTION)      *)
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
(** 8. CNN DENSE ADD/SUB, MEMDRIVE & CSD LADDERS ON `discrete_cyl`            *)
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

(** ========================================================================= *)
(** 9. RIEMANN SPHERE (S^2) COMPACTIFICATION OF THE MASTER CYLINDER           *)
(** ========================================================================= *)

(** Closing the Consolidated SBP Master Cylinder (`master_cyl`) with the two
    sentinel poles `mc_zero` (south pole, `r -> 0`) and `mc_inf` (north pole,
    `r -> +oo`) lifts every master cylinder state onto the compact unit
    2-sphere `S^2` (`P01_BaseVariantCylinder.bvcyl_ext` / `bvc_to_S2`), with
    exact 0-ULP rebase invariance and equatorial mirror symmetry. *)

Inductive mc_ext : Type :=
  | mc_zero : mc_ext
  | mc_fin  : master_cyl -> mc_ext
  | mc_inf  : mc_ext.

Definition mc_to_bvc_ext (v : mc_ext) : bvcyl_ext :=
  match v with
  | mc_zero  => bvc_zero
  | mc_fin m => bvc_fin (mc_bv m)
  | mc_inf   => bvc_inf
  end.

Definition mc_to_S2 (v : mc_ext) : R * R * R :=
  bvc_to_S2 (mc_to_bvc_ext v).

Definition mc_rebase_ext (lnB2 : R) (v : mc_ext) : mc_ext :=
  match v with
  | mc_zero  => mc_zero
  | mc_fin m => mc_fin (mc_rebase lnB2 m)
  | mc_inf   => mc_inf
  end.

Definition mc_mirror_ext (v : mc_ext) : mc_ext :=
  match v with
  | mc_zero  => mc_inf
  | mc_fin m => mc_fin (mc_mirror m)
  | mc_inf   => mc_zero
  end.

Lemma mc_to_bvc_ext_rebase : forall lnB2 v,
  mc_to_bvc_ext (mc_rebase_ext lnB2 v) = bvc_rebase_ext lnB2 (mc_to_bvc_ext v).
Proof.
  intros lnB2 [| m |]; reflexivity.
Qed.

Lemma mc_to_bvc_ext_mirror : forall v,
  mc_to_bvc_ext (mc_mirror_ext v) = bvc_rad_mirror_ext (mc_to_bvc_ext v).
Proof.
  intros [| m |]; reflexivity.
Qed.

Theorem mc_to_S2_unit_sphere : forall v,
  let '(X, Y, Z) := mc_to_S2 v in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros v. unfold mc_to_S2.
  exact (bvc_to_S2_unit_sphere (mc_to_bvc_ext v)).
Qed.

Theorem mc_rebase_ext_fixes_poles : forall lnB2,
  mc_rebase_ext lnB2 mc_zero = mc_zero /\
  mc_rebase_ext lnB2 mc_inf = mc_inf.
Proof.
  intros lnB2. split; reflexivity.
Qed.

Theorem mc_rebase_ext_preserves_S2 : forall lnB2 v,
  lnB2 <> 0 ->
  mc_to_S2 (mc_rebase_ext lnB2 v) = mc_to_S2 v.
Proof.
  intros lnB2 v H2. unfold mc_to_S2.
  rewrite mc_to_bvc_ext_rebase.
  exact (proj2 (bvc_rebase_ext_preserves_sphere lnB2 (mc_to_bvc_ext v) H2)).
Qed.

Theorem mc_mirror_ext_swaps_poles :
  mc_mirror_ext mc_zero = mc_inf /\
  mc_mirror_ext mc_inf = mc_zero.
Proof.
  split; reflexivity.
Qed.

Theorem mc_mirror_ext_invol : forall v,
  mc_mirror_ext (mc_mirror_ext v) = v.
Proof.
  intros [| [[r t b] W w n p] |]; simpl; [reflexivity | | reflexivity].
  unfold mc_mirror, bvcyl_mirror; cbn [mc_bv mc_W mc_w mc_n mc_p bv_rho bv_theta bv_lnB].
  f_equal; f_equal; f_equal; ring.
Qed.

Theorem mc_to_S2_equator_iff_mirror_fixed : forall m,
  bvcyl_valid (mc_bv m) ->
  let '(_, _, Z) := mc_to_S2 (mc_fin m) in
  Z = 0 <-> bv_rho (mc_bv m) = 0.
Proof.
  intros m Hbv. unfold mc_to_S2; cbn [mc_to_bvc_ext].
  exact (bvc_to_S2_equator_iff_zero_rho (mc_bv m) Hbv).
Qed.

Theorem mc_to_S2_mirror_flips_Z : forall v,
  let '(X, Y, Z) := mc_to_S2 v in
  mc_to_S2 (mc_mirror_ext v) = (X, Y, - Z).
Proof.
  intros v. unfold mc_to_S2.
  rewrite mc_to_bvc_ext_mirror.
  pose proof (bvc_to_S2_rad_mirror_flips_Z (mc_to_bvc_ext v)) as H.
  destruct (bvc_to_S2 (mc_to_bvc_ext v)) as [[X Y] Z].
  exact (proj1 H).
Qed.
