(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00G_ReadingDomains.v — the number line represents a domain; P00E ops are its native ops.

    A reading takes a displacement d from the mirror to an element of a domain
    group (G, op, e, inv) and is additive: rd (x + y) = op (rd x) (rd y).
    From additivity alone (`offset_ops_are_native`), at every position p of the
    line, the canonical primitives of P00E_NumberLineOps are native:
      mirror M             -> identity e
      line_add M p q       -> op
      line_sub M p q       -> op with inv
      line_reflect M p     -> inv
      line_scale M n p     -> n-fold op
    And stepping along the line via `line_integrate p k` shifts cleanly across
    every domain (`integral_in_domain`, `integral_switches_domains`).

    Domains (Gray stays orthogonal in P00C / P00D):
      integer (Z, +, 0, -)            rd_int:             exact integer read (CNN op-amp & memristor;
                                                          Gray-coded integrals preserve accuracy & precision)
      log     (R>0, *, 1, /)          rd_log (P00F geo):  multiply / divide / reciprocal / power
      linear  (R, +, 0, -)            rd_lin (P00F off):  sum / difference / negation / scale
      angular (Z mod N, +, 0, -)      rd_ang_mod N:       line_add_mod 0 N / line_reflect_mod 0 N
    Polar is two parallel integer lines: the rho line read as log about M
    (`line_add_mod M N` / `line_sub_mod M N`) and the theta line read as angular
    (`line_add_mod 0 N` / `line_sub_mod 0 N` / `line_reflect_mod 0 N`).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Reals Lra ZArith Lia List.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings.

(** ========================================================================= *)
(** 1. THE GENERAL DOMAIN THEOREM                                             *)
(** ========================================================================= *)

Section Domain.

  Variable G : Type.
  Variable C : G -> Prop.
  Variables (op : G -> G -> G) (e : G) (inv : G -> G).
  Variable rd : Z -> G.

  Hypothesis rd_C : forall d, C (rd d).
  Hypothesis e_C : C e.
  Hypothesis inv_C : forall a, C a -> C (inv a).
  Hypothesis assoc : forall a b c, C a -> C b -> C c -> op (op a b) c = op a (op b c).
  Hypothesis id_l : forall a, C a -> op e a = a.
  Hypothesis id_r : forall a, C a -> op a e = a.
  Hypothesis inv_l : forall a, C a -> op (inv a) a = e.
  Hypothesis inv_r : forall a, C a -> op a (inv a) = e.
  Hypothesis rd_add : forall x y, rd (x + y)%Z = op (rd x) (rd y).

  Lemma cancel_l : forall a b c, C a -> C b -> C c -> op a b = op a c -> b = c.
  Proof.
    intros a b c Ha Hb Hc H.
    rewrite <- (id_l b Hb), <- (id_l c Hc), <- (inv_l a Ha).
    rewrite !assoc by auto. rewrite H. reflexivity.
  Qed.

  Theorem rd_zero : rd 0%Z = e.
  Proof.
    apply (cancel_l (rd 0%Z)); auto.
    rewrite <- rd_add, id_r by auto. reflexivity.
  Qed.

  Theorem rd_neg : forall x, rd (- x)%Z = inv (rd x).
  Proof.
    intros x. apply (cancel_l (rd x)); auto.
    rewrite <- rd_add, inv_r by auto.
    replace (x + - x)%Z with 0%Z by lia. apply rd_zero.
  Qed.

  Theorem rd_sub : forall x y, rd (x - y)%Z = op (rd x) (inv (rd y)).
  Proof.
    intros x y. rewrite <- rd_neg, <- rd_add. reflexivity.
  Qed.

  Fixpoint npow (n : nat) (a : G) : G :=
    match n with O => e | S k => op a (npow k a) end.

  Theorem rd_scale : forall n x, rd (Z.of_nat n * x)%Z = npow n (rd x).
  Proof.
    induction n as [| n IH]; intros x.
    - cbn [npow]. rewrite Z.mul_0_l. apply rd_zero.
    - cbn [npow]. rewrite <- IH, <- rd_add. f_equal. lia.
  Qed.

  (** The number line: position p reads as the displacement p - M. *)
  Definition rpos (M p : Z) : G := rd (p - M)%Z.

  Definition native_ops : Prop :=
    forall M p q n,
      rpos M M = e /\
      rpos M (line_add M p q) = op (rpos M p) (rpos M q) /\
      rpos M (line_sub M p q) = op (rpos M p) (inv (rpos M q)) /\
      rpos M (line_reflect M p) = inv (rpos M p) /\
      rpos M (line_scale M n p) = npow n (rpos M p).

  Theorem offset_ops_are_native : native_ops.
  Proof.
    intros M p q n. unfold rpos. repeat split.
    - replace (M - M)%Z with 0%Z by lia. apply rd_zero.
    - rewrite line_add_disp, rd_add. reflexivity.
    - rewrite line_sub_disp, rd_sub. reflexivity.
    - rewrite line_reflect_disp, rd_neg. reflexivity.
    - rewrite line_scale_disp, rd_scale. reflexivity.
  Qed.

  (** Stepping along the line by k unit increments composes k unit steps in the domain. *)
  Theorem integral_in_domain : forall p k,
    rd (line_integrate p k) = op (rd p) (npow k (rd 1%Z)).
  Proof.
    intros p k. unfold line_integrate.
    rewrite rd_add, <- rd_scale, Z.mul_1_r. reflexivity.
  Qed.

  (** A drive list sums on the line and composes in the domain. *)
  Theorem drives_in_domain : forall ds,
    rd (line_sum ds) = fold_right op e (map rd ds).
  Proof.
    unfold line_sum.
    induction ds as [| d ds IH]; [exact rd_zero |].
    cbn [fold_right map]. rewrite rd_add, IH. reflexivity.
  Qed.

End Domain.

(** ========================================================================= *)
(** 2. INTEGER, LOG, AND LINEAR DOMAINS                                       *)
(** ========================================================================= *)

(** The integer read of the number line (P00C_Integers): the exact (Z, +, 0, -)
    domain on which the CNN op-amp and memristor operate. *)
Definition rd_int (d : Z) : Z := d.

Theorem int_offsets_native :
  native_ops Z Z.add 0%Z Z.opp rd_int.
Proof.
  apply (offset_ops_are_native Z (fun _ => True)); try (intros; exact I);
    intros; unfold rd_int; lia.
Qed.

Theorem int_integral_exact : forall p k,
  rd_int (line_integrate p k) = (rd_int p + Z.of_nat k)%Z.
Proof. intros p k. reflexivity. Qed.

Section LogLinear.

  Variables Q lnB : R.
  Hypothesis HQ : (0 < Q)%R.

  Definition rd_log (d : Z) : R := geo Q lnB (IZR d).
  Definition rd_lin (d : Z) : R := off Q lnB (IZR d).

  Theorem log_offsets_native :
    native_ops R Rmult 1%R Rinv rd_log.
  Proof.
    apply (offset_ops_are_native R (fun a => (0 < a)%R)).
    - intros d. unfold rd_log, geo. apply exp_pos.
    - lra.
    - intros a Ha. apply Rinv_0_lt_compat. exact Ha.
    - intros a b c _ _ _. ring.
    - intros a _. ring.
    - intros a _. ring.
    - intros a Ha. field. lra.
    - intros a Ha. field. lra.
    - intros x y. unfold rd_log, geo. rewrite plus_IZR, <- exp_plus. f_equal. field. lra.
  Qed.

  Theorem linear_offsets_native :
    native_ops R Rplus 0%R Ropp rd_lin.
  Proof.
    apply (offset_ops_are_native R (fun _ => True)); try (intros; exact I).
    - intros a b c _ _ _. ring.
    - intros a _. ring.
    - intros a _. ring.
    - intros a _. ring.
    - intros a _. ring.
    - intros x y. unfold rd_lin, off. rewrite plus_IZR. field. lra.
  Qed.

End LogLinear.

(** ========================================================================= *)
(** 3. ANGULAR AND POLAR DOMAINS (NUMBER-LINE OPS AT M = 0 AND M = MIRROR)    *)
(** ========================================================================= *)

Definition rd_ang_mod (N d : Z) : Z := (d mod N)%Z.

Theorem angular_offsets_native : forall N, (0 < N)%Z ->
  native_ops Z (line_add_mod 0 N) 0%Z (line_reflect_mod 0 N) (rd_ang_mod N).
Proof.
  intros N HN.
  apply (offset_ops_are_native Z (fun a => (0 <= a < N)%Z));
    unfold rd_ang_mod.
  - intros d. apply Z.mod_pos_bound. exact HN.
  - lia.
  - intros a _. rewrite line_reflect_mod_zero. apply Z.mod_pos_bound. exact HN.
  - intros a b c _ _ _. rewrite !line_add_mod_zero.
    rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. f_equal. ring.
  - intros a Ha. rewrite line_add_mod_zero, Z.add_0_l. apply Z.mod_small. exact Ha.
  - intros a Ha. rewrite line_add_mod_zero, Z.add_0_r. apply Z.mod_small. exact Ha.
  - intros a _. rewrite line_add_mod_zero, line_reflect_mod_zero, Zplus_mod_idemp_l.
    replace (- a + a)%Z with 0%Z by ring. apply Z.mod_0_l. lia.
  - intros a _. rewrite line_add_mod_zero, line_reflect_mod_zero, Zplus_mod_idemp_r.
    replace (a + - a)%Z with 0%Z by ring. apply Z.mod_0_l. lia.
  - intros x y. rewrite line_add_mod_zero. apply Zplus_mod.
Qed.

(** Canonical 16-bit angular reading directly on the P00_NumberLine W=16 line. *)
Definition rd_ang (d : Z) : Z := rd_ang_mod (P00_NumberLine.full P00_NumberLine.H16) d.

Lemma full_H16_pos : (0 < P00_NumberLine.full P00_NumberLine.H16)%Z.
Proof. vm_compute. reflexivity. Qed.

Theorem polar_offsets_native :
  native_ops Z (line_add_mod 0 (P00_NumberLine.full P00_NumberLine.H16)) 0%Z
    (line_reflect_mod 0 (P00_NumberLine.full P00_NumberLine.H16)) rd_ang.
Proof. exact (angular_offsets_native (P00_NumberLine.full P00_NumberLine.H16) full_H16_pos). Qed.

(** The rho line: `line_add_mod M N` / `line_sub_mod M N` read in the log domain. *)
Theorem polar_rho_line_mod : forall Q lnB M N, (0 < Q)%R -> forall r1 r2,
  (0 <= line_add M r1 r2 < N)%Z ->
  rd_log Q lnB (line_add_mod M N r1 r2 - M) =
  (rd_log Q lnB (r1 - M) * rd_log Q lnB (r2 - M))%R.
Proof.
  intros Q lnB M N HQ r1 r2 H. unfold line_add_mod. rewrite Z.mod_small by exact H.
  unfold rd_log. rewrite line_add_disp, plus_IZR, geo_add_is_product by exact HQ. reflexivity.
Qed.

Theorem polar_rho_line_div_mod : forall Q lnB M N, (0 < Q)%R -> forall r1 r2,
  (0 <= line_sub M r1 r2 < N)%Z ->
  rd_log Q lnB (line_sub_mod M N r1 r2 - M) =
  (rd_log Q lnB (r1 - M) / rd_log Q lnB (r2 - M))%R.
Proof.
  intros Q lnB M N HQ r1 r2 H. unfold line_sub_mod. rewrite Z.mod_small by exact H.
  unfold rd_log. rewrite line_sub_disp, minus_IZR, geo_sub_is_quotient by exact HQ. reflexivity.
Qed.

(** ========================================================================= *)
(** 4. ONE LINE, THREE READINGS & THE INTEGRAL DOMAIN SWITCH                  *)
(** ========================================================================= *)

Theorem number_line_domains : forall Q lnB N, (0 < Q)%R -> (0 < N)%Z ->
  native_ops R Rmult 1%R Rinv (rd_log Q lnB) /\
  native_ops R Rplus 0%R Ropp (rd_lin Q lnB) /\
  native_ops Z (line_add_mod 0 N) 0%Z (line_reflect_mod 0 N) (rd_ang_mod N).
Proof.
  intros Q lnB N HQ HN. split; [| split].
  - exact (log_offsets_native Q lnB HQ).
  - exact (linear_offsets_native Q lnB HQ).
  - exact (angular_offsets_native N HN).
Qed.

(** One line integral, three domains: stepping p -> p + k on the integer line
    shifts cleanly between multiplicative compounding (log), linear accumulation
    (linear), and modular angular advance (polar/angular), with no conversion term. *)
Theorem integral_switches_domains : forall Q lnB N, (0 < Q)%R -> (0 < N)%Z ->
  forall p k,
    rd_log Q lnB (line_integrate p k) =
      (rd_log Q lnB p * pow (rd_log Q lnB 1) k)%R /\
    rd_lin Q lnB (line_integrate p k) =
      (rd_lin Q lnB p + INR k * rd_lin Q lnB 1)%R /\
    rd_ang_mod N (line_integrate p k) =
      line_add_mod 0 N (rd_ang_mod N p) (rd_ang_mod N (Z.of_nat k)).
Proof.
  intros Q lnB N HQ HN p k. unfold line_integrate.
  assert (Hlog : forall x y, rd_log Q lnB (x + y) = (rd_log Q lnB x * rd_log Q lnB y)%R).
  { intros x y. unfold rd_log, geo. rewrite plus_IZR, <- exp_plus. f_equal. field. lra. }
  assert (Hlin : forall x y, rd_lin Q lnB (x + y) = (rd_lin Q lnB x + rd_lin Q lnB y)%R).
  { intros x y. unfold rd_lin, off. rewrite plus_IZR. field. lra. }
  split; [| split].
  - rewrite Hlog. f_equal. induction k as [| k IH].
    + change (Z.of_nat 0) with 0%Z. cbn [pow]. unfold rd_log, geo.
      replace (lnB * IZR 0 / Q)%R with 0%R by (cbn [IZR]; field; lra). apply exp_0.
    + rewrite Nat2Z.inj_succ, <- Z.add_1_r, Hlog, IH. cbn [pow]. apply Rmult_comm.
  - rewrite Hlin. f_equal. induction k as [| k IH].
    + change (Z.of_nat 0) with 0%Z. cbn [INR]. unfold rd_lin, off. cbn [IZR]. field. lra.
    + rewrite Nat2Z.inj_succ, <- Z.add_1_r, Hlin, IH, S_INR. ring.
  - rewrite line_add_mod_zero. unfold rd_ang_mod. apply Zplus_mod.
Qed.

(** ========================================================================= *)
(** 5. CROSS-DOMAIN OPS: POSSIBLE ON THE LINE, DEFECT EXACT AND BOUNDED       *)
(** ========================================================================= *)

Section Cross.

  Variables Q lnB : R.
  Hypothesis HQ : (0 < Q)%R.
  Hypothesis HB : (0 < lnB)%R.

  Theorem cross_log_sum_defect : forall x y,
    let u := (rd_log Q lnB x - 1)%R in let v := (rd_log Q lnB y - 1)%R in
    ((rd_log Q lnB (x + y) - 1) - (u + v))%R = (u * v)%R.
  Proof.
    intros x y u v. unfold u, v, rd_log.
    rewrite plus_IZR, geo_add_is_product by assumption. ring.
  Qed.

  Theorem cross_log_sum_bounded : forall x y,
    let u := (rd_log Q lnB x - 1)%R in let v := (rd_log Q lnB y - 1)%R in
    (Rabs u <= sqrt (eps Q lnB))%R -> (Rabs v <= sqrt (eps Q lnB))%R ->
    (Rabs ((rd_log Q lnB (x + y) - 1) - (u + v)) <= eps Q lnB)%R.
  Proof.
    intros x y u v Hu Hv. rewrite cross_log_sum_defect.
    apply second_order_under_ulp; assumption.
  Qed.

  Theorem cross_log_diff_bounded : forall x y,
    let u := (rd_log Q lnB x - 1)%R in let v := (rd_log Q lnB y - 1)%R in
    (Rabs u <= sqrt (eps Q lnB))%R -> (Rabs v <= sqrt (eps Q lnB))%R ->
    (Rabs v <= 1 / 2)%R ->
    (Rabs ((rd_log Q lnB (x - y) - 1) - (u - v)) <= 4 * eps Q lnB)%R.
  Proof.
    intros x y u v Hu Hv Hh.
    assert (Hd : ((rd_log Q lnB (x - y) - 1) - (u - v))%R = (- (v * (u - v)) / (1 + v))%R).
    { unfold u, v, rd_log. rewrite minus_IZR, geo_sub_is_quotient by assumption.
      assert (Hb : (0 < geo Q lnB (IZR y))%R) by (unfold geo; apply exp_pos).
      set (a := geo Q lnB (IZR x)). set (b := geo Q lnB (IZR y)).
      replace (1 + (b - 1))%R with b by ring. field. apply Rgt_not_eq. exact Hb. }
    rewrite Hd. apply diff_second_order_under_ulp; assumption.
  Qed.

End Cross.

Theorem cross_ang_sum_defect_mod : forall N, (0 < N)%Z -> forall x y,
  let s := (rd_ang_mod N x + rd_ang_mod N y)%Z in
  rd_ang_mod N (x + y) = (s - (if s <? N then 0 else N))%Z /\
  (0 <= s - rd_ang_mod N (x + y) <= N)%Z.
Proof.
  intros N HN x y s.
  assert (Hs : rd_ang_mod N (x + y) = (s mod N)%Z) by (unfold rd_ang_mod, s; apply Zplus_mod).
  pose proof (Z.mod_pos_bound x N HN).
  pose proof (Z.mod_pos_bound y N HN).
  assert (0 <= s < 2 * N)%Z by (unfold s, rd_ang_mod; lia).
  rewrite Hs. destruct (Z.ltb_spec s N).
  - rewrite Z.mod_small by lia. lia.
  - assert (Hm : (s mod N = s - N)%Z).
    { replace s with ((s - N) + 1 * N)%Z at 1 by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    rewrite Hm. lia.
Qed.

(** ========================================================================= *)
(** 6. LOG x POLAR: THE VECTOR-SCALAR OP (GENERAL MODULUS N > 0)              *)
(** ========================================================================= *)

Section VectorScalarMod.

  Variables Q lnB : R.
  Variable N : Z.
  Hypothesis HQ : (0 < Q)%R.
  Hypothesis HB : (0 < lnB)%R.
  Hypothesis HN : (0 < N)%Z.

  Definition ang_of (t : Z) : R := (2 * PI * IZR (rd_ang_mod N t) / IZR N)%R.
  Definition vx_of (r t : Z) : R := (geo Q lnB (IZR r) * cos (ang_of t))%R.
  Definition vy_of (r t : Z) : R := (geo Q lnB (IZR r) * sin (ang_of t))%R.

  Theorem scalar_vector_mod : forall s r t,
    vx_of (r + s) t = (geo Q lnB (IZR s) * vx_of r t)%R /\
    vy_of (r + s) t = (geo Q lnB (IZR s) * vy_of r t)%R.
  Proof.
    intros s r t. unfold vx_of, vy_of. rewrite plus_IZR, geo_add_is_product by assumption.
    split; ring.
  Qed.

  Lemma ang_add_mod : forall t1 t2,
    cos (ang_of (t1 + t2)) = cos (ang_of t1 + ang_of t2) /\
    sin (ang_of (t1 + t2)) = sin (ang_of t1 + ang_of t2).
  Proof.
    intros t1 t2.
    assert (HNr : (0 < IZR N)%R) by (apply IZR_lt; exact HN).
    destruct (cross_ang_sum_defect_mod N HN t1 t2) as [Hs _].
    unfold ang_of. rewrite Hs.
    destruct (Z.ltb (rd_ang_mod N t1 + rd_ang_mod N t2) N).
    - rewrite Z.sub_0_r, plus_IZR.
      replace (2 * PI * (IZR (rd_ang_mod N t1) + IZR (rd_ang_mod N t2)) / IZR N)%R
        with (2 * PI * IZR (rd_ang_mod N t1) / IZR N
              + 2 * PI * IZR (rd_ang_mod N t2) / IZR N)%R by (field; lra).
      split; reflexivity.
    - rewrite minus_IZR, plus_IZR.
      set (a := (2 * PI * IZR (rd_ang_mod N t1) / IZR N
                 + 2 * PI * IZR (rd_ang_mod N t2) / IZR N)%R).
      replace (2 * PI * (IZR (rd_ang_mod N t1) + IZR (rd_ang_mod N t2) - IZR N) / IZR N)%R
        with (a - 2 * PI)%R by (unfold a; field; lra).
      pose proof (cos_period (a - 2 * PI) 1) as Hc.
      pose proof (sin_period (a - 2 * PI) 1) as Hs1.
      cbn [INR] in Hc, Hs1.
      replace (a - 2 * PI + 2 * 1 * PI)%R with a in Hc, Hs1 by ring.
      split; symmetry; assumption.
  Qed.

  Theorem vector_vector_mod : forall r1 t1 r2 t2,
    vx_of (r1 + r2) (t1 + t2) = (vx_of r1 t1 * vx_of r2 t2 - vy_of r1 t1 * vy_of r2 t2)%R /\
    vy_of (r1 + r2) (t1 + t2) = (vx_of r1 t1 * vy_of r2 t2 + vy_of r1 t1 * vx_of r2 t2)%R.
  Proof.
    intros r1 t1 r2 t2. destruct (ang_add_mod t1 t2) as [Hc Hs].
    unfold vx_of, vy_of. rewrite plus_IZR, geo_add_is_product by assumption.
    rewrite Hc, Hs, cos_plus, sin_plus. split; ring.
  Qed.

  Lemma ang_of_mod : forall t, ang_of (t mod N) = ang_of t.
  Proof. intros t. unfold ang_of, rd_ang_mod. rewrite Z.mod_mod by lia. reflexivity. Qed.

  Theorem vector_vector_codes_mod : forall t1 t2,
    rd_ang_mod N (t1 + t2) = line_add_mod 0 N (rd_ang_mod N t1) (rd_ang_mod N t2).
  Proof. intros t1 t2. rewrite line_add_mod_zero. unfold rd_ang_mod. apply Zplus_mod. Qed.

End VectorScalarMod.

(** 16-bit polar shorthands directly on the P00_NumberLine W=16 line. *)
Definition ang (t : Z) : R := ang_of (P00_NumberLine.full P00_NumberLine.H16) t.
Definition vx (Q lnB : R) (r t : Z) : R := vx_of Q lnB (P00_NumberLine.full P00_NumberLine.H16) r t.
Definition vy (Q lnB : R) (r t : Z) : R := vy_of Q lnB (P00_NumberLine.full P00_NumberLine.H16) r t.

Theorem scalar_vector : forall Q lnB, (0 < Q)%R -> (0 < lnB)%R -> forall s r t,
  vx Q lnB (r + s) t = (geo Q lnB (IZR s) * vx Q lnB r t)%R /\
  vy Q lnB (r + s) t = (geo Q lnB (IZR s) * vy Q lnB r t)%R.
Proof. intros Q lnB HQ HB. exact (scalar_vector_mod Q lnB (P00_NumberLine.full P00_NumberLine.H16) HQ). Qed.

Theorem vector_vector : forall Q lnB, (0 < Q)%R -> (0 < lnB)%R -> forall r1 t1 r2 t2,
  vx Q lnB (r1 + r2) (t1 + t2) =
    (vx Q lnB r1 t1 * vx Q lnB r2 t2 - vy Q lnB r1 t1 * vy Q lnB r2 t2)%R /\
  vy Q lnB (r1 + r2) (t1 + t2) =
    (vx Q lnB r1 t1 * vy Q lnB r2 t2 + vy Q lnB r1 t1 * vx Q lnB r2 t2)%R.
Proof. intros Q lnB HQ HB. exact (vector_vector_mod Q lnB (P00_NumberLine.full P00_NumberLine.H16) HQ full_H16_pos). Qed.
