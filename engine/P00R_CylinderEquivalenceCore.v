(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R_CylinderEquivalenceCore.v — Core Universal SBP Cylinder Equivalence,
    Rebased Cylinder Transport, Discrete Structure Equivalence, and Complex
    Exponents (Sections 1-3, 5 of `P00R_CylinderEquivalence`).

    Verified with Coq / Rocq Prover 9.1.1. Zero admits, zero axioms. *)

From Stdlib Require Import ZArith Lia Reals Lra.
From SBP Require Import N05_ContinuousLine N07_ComplexLine
                        P00J_PolarMirrorCylinder P00M_RebaseCylinder
                        P00O_UniversalDomains P00Q_DecayOscillationCylinder.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. CONTINUOUS POLAR CYLINDER VALUE (`cyl_val`) & EXACT EQUALITY IFF       *)
(** ========================================================================= *)

Inductive cyl_val : Type :=
  | cyl_zero   : cyl_val
  | cyl_finite : R -> R -> cyl_val.

Definition cyl_decode (v : cyl_val) : R * R :=
  match v with
  | cyl_zero => (0, 0)
  | cyl_finite rho theta => (ccx_re 0 1 rho theta, ccx_im 0 1 rho theta)
  end.

Definition cyl_mul (u v : cyl_val) : cyl_val :=
  match u, v with
  | cyl_zero, _ => cyl_zero
  | _, cyl_zero => cyl_zero
  | cyl_finite r1 t1, cyl_finite r2 t2 => cyl_finite (cline_add 0 r1 r2) (t1 + t2)
  end.

Definition cyl_equiv (u v : cyl_val) : Prop :=
  match u, v with
  | cyl_zero, cyl_zero => True
  | cyl_finite r1 t1, cyl_finite r2 t2 =>
      r1 = r2 /\ cos t1 = cos t2 /\ sin t1 = sin t2
  | _, _ => False
  end.

Lemma cyl_equiv_refl : forall u, cyl_equiv u u.
Proof. intros [| r t]; simpl; repeat split; reflexivity. Qed.

Lemma cyl_equiv_sym : forall u v, cyl_equiv u v -> cyl_equiv v u.
Proof. intros [| r1 t1] [| r2 t2] H; simpl in *; try exact H; destruct H as [Hr [Hc Hs]]; repeat split; symmetry; assumption. Qed.

Lemma cyl_equiv_trans : forall u v w, cyl_equiv u v -> cyl_equiv v w -> cyl_equiv u w.
Proof.
  intros [| r1 t1] [| r2 t2] [| r3 t3] H1 H2; simpl in *; try contradiction; try exact I.
  destruct H1 as [Hr1 [Hc1 Hs1]], H2 as [Hr2 [Hc2 Hs2]].
  repeat split; etransitivity; eassumption.
Qed.

Lemma ccx_0_1_eval : forall rho theta,
  ccx_re 0 1 rho theta = exp rho * cos theta /\
  ccx_im 0 1 rho theta = exp rho * sin theta.
Proof.
  intros rho theta. unfold ccx_re, ccx_im, cval_exp.
  replace ((rho - 0) / 1) with rho by field. split; reflexivity.
Qed.

Lemma ccx_0_1_norm2 : forall rho theta,
  ccx_re 0 1 rho theta * ccx_re 0 1 rho theta +
  ccx_im 0 1 rho theta * ccx_im 0 1 rho theta = exp rho * exp rho.
Proof.
  intros rho theta. destruct (ccx_0_1_eval rho theta) as [Hr Hi]. rewrite Hr, Hi.
  pose proof (sin2_cos2 theta) as Hsc. unfold Rsqr in Hsc.
  replace (exp rho * cos theta * (exp rho * cos theta) +
           exp rho * sin theta * (exp rho * sin theta))
    with (exp rho * exp rho * (sin theta * sin theta + cos theta * cos theta)) by ring.
  rewrite Hsc. ring.
Qed.

(** Foundational Cylinder Equality Iff:
    two continuous cylinder points decode to the same point IF AND ONLY IF
    their cylinders are equivalent (`cyl_equiv`). *)
Theorem cyl_equiv_iff_decode_eq : forall u v,
  cyl_equiv u v <-> cyl_decode u = cyl_decode v.
Proof.
  intros [| r1 t1] [| r2 t2]; simpl.
  - split; intros _; [reflexivity | exact I].
  - split; [intros [] | intros Heq].
    assert (Hn : ccx_re 0 1 r2 t2 * ccx_re 0 1 r2 t2 + ccx_im 0 1 r2 t2 * ccx_im 0 1 r2 t2 = 0).
    { pose proof (f_equal fst Heq) as H1; pose proof (f_equal snd Heq) as H2; cbn [fst snd] in H1, H2.
      rewrite <- H1, <- H2; ring. }
    rewrite ccx_0_1_norm2 in Hn. pose proof (exp_pos r2). nra.
  - split; [intros [] | intros Heq].
    assert (Hn : ccx_re 0 1 r1 t1 * ccx_re 0 1 r1 t1 + ccx_im 0 1 r1 t1 * ccx_im 0 1 r1 t1 = 0).
    { pose proof (f_equal fst Heq) as H1; pose proof (f_equal snd Heq) as H2; cbn [fst snd] in H1, H2.
      rewrite H1, H2; ring. }
    rewrite ccx_0_1_norm2 in Hn. pose proof (exp_pos r1). nra.
  - split.
    + intros [Hr [Hc Hs]]. subst r2.
      destruct (ccx_0_1_eval r1 t1) as [Hre1 Him1].
      destruct (ccx_0_1_eval r1 t2) as [Hre2 Him2].
      rewrite Hre1, Him1, Hre2, Him2, Hc, Hs. reflexivity.
    + intros Heq.
      pose proof (f_equal fst Heq) as Hre; pose proof (f_equal snd Heq) as Him; cbn [fst snd] in Hre, Him.
      assert (He2 : exp r1 * exp r1 = exp r2 * exp r2).
      { rewrite <- (ccx_0_1_norm2 r1 t1), <- (ccx_0_1_norm2 r2 t2), Hre, Him. reflexivity. }
      assert (He : exp r1 = exp r2) by (pose proof (exp_pos r1); pose proof (exp_pos r2); nra).
      assert (Hr : r1 = r2) by (rewrite <- (ln_exp r1), <- (ln_exp r2), He; reflexivity).
      subst r2.
      destruct (ccx_0_1_eval r1 t1) as [Hre1 Him1].
      destruct (ccx_0_1_eval r1 t2) as [Hre2 Him2].
      rewrite Hre1, Hre2 in Hre; rewrite Him1, Him2 in Him.
      pose proof (exp_pos r1) as Hp.
      split; [reflexivity | split; nra].
Qed.

(** Else Unequal: non-equivalent cylinders ALWAYS decode to unequal points. QED. *)
Corollary cyl_not_equiv_iff_decode_neq : forall u v,
  ~ cyl_equiv u v <-> cyl_decode u <> cyl_decode v.
Proof.
  intros u v. rewrite cyl_equiv_iff_decode_eq. reflexivity.
Qed.

Corollary cyl_zero_neq_finite : forall r t,
  cyl_decode cyl_zero <> cyl_decode (cyl_finite r t).
Proof.
  intros r t. apply (proj1 (cyl_not_equiv_iff_decode_neq cyl_zero (cyl_finite r t))).
  intros [].
Qed.

Corollary cyl_diff_rad_neq : forall r1 t1 r2 t2,
  r1 <> r2 -> cyl_decode (cyl_finite r1 t1) <> cyl_decode (cyl_finite r2 t2).
Proof.
  intros r1 t1 r2 t2 Hne. apply (proj1 (cyl_not_equiv_iff_decode_neq _ _)).
  intros [Hr _]; exact (Hne Hr).
Qed.

Corollary cyl_diff_phase_neq : forall r1 t1 r2 t2,
  (cos t1 <> cos t2 \/ sin t1 <> sin t2) ->
  cyl_decode (cyl_finite r1 t1) <> cyl_decode (cyl_finite r2 t2).
Proof.
  intros r1 t1 r2 t2 [Hc | Hs]; apply (proj1 (cyl_not_equiv_iff_decode_neq _ _));
    intros [_ [H1 H2]]; [exact (Hc H1) | exact (Hs H2)].
Qed.

(** ========================================================================= *)
(** 2. REBASED CYLINDER TRANSPORT EQUIVALENCE (`P00M_RebaseCylinder`)         *)
(** ========================================================================= *)

Record rcyl_cont : Type := mk_rcyl_cont {
  rc_val  : cyl_val;
  rc_lnB  : R;
  rc_lnB_pos : 0 < rc_lnB
}.

Definition rcyl_to_e (p : rcyl_cont) : cyl_val :=
  match rc_val p with
  | cyl_zero => cyl_zero
  | cyl_finite rho theta => cyl_finite (rc_lnB p * rho) theta
  end.

Definition rcyl_transport (p : rcyl_cont) (lnB' : R) (H' : 0 < lnB') : rcyl_cont :=
  mk_rcyl_cont
    (match rc_val p with
     | cyl_zero => cyl_zero
     | cyl_finite rho theta => cyl_finite ((rc_lnB p / lnB') * rho) theta
     end)
    lnB' H'.

Theorem rcyl_transport_preserves_cyl : forall p lnB' H',
  cyl_equiv (rcyl_to_e (rcyl_transport p lnB' H')) (rcyl_to_e p).
Proof.
  intros [[| rho theta] lnB HlnB] lnB' H'; simpl; [exact I |].
  split; [field; lra | split; reflexivity].
Qed.

Theorem rcyl_equiv_iff_decode_eq : forall p q,
  cyl_equiv (rcyl_to_e p) (rcyl_to_e q) <->
  cyl_decode (rcyl_to_e p) = cyl_decode (rcyl_to_e q).
Proof.
  intros p q. apply cyl_equiv_iff_decode_eq.
Qed.

(** ========================================================================= *)
(** 3. DISCRETE PACKED CYLINDER (`P00J`) & UNIVERSAL STRUCTURE EQUIVALENCE    *)
(** ========================================================================= *)

Theorem pack_polar_eq_iff : forall (Wr Wt : Z) p1 p2,
  (3 <= Wr)%Z -> (2 <= Wt)%Z ->
  is_cyl_code Wr Wt p1 -> is_cyl_code Wr Wt p2 ->
  (pack_polar Wt p1 = pack_polar Wt p2 <-> p1 = p2).
Proof.
  intros Wr Wt p1 p2 HWr HWt Hp1 Hp2. split; [intros Heq | intros ->; reflexivity].
  destruct (unpack_pack_polar Wr Wt HWr HWt p1 Hp1) as [_ Hu1].
  destruct (unpack_pack_polar Wr Wt HWr HWt p2 Hp2) as [_ Hu2].
  rewrite <- Hu1, <- Hu2, Heq. reflexivity.
Qed.

(** Any domain `D` equipped with a faithful cylinder chart `enc : D -> cyl_val`:
    two points are equal iff their cylinders are equivalent, else unequal. *)
Theorem domain_eq_iff_cyl_equiv : forall (D : Type) (enc : D -> cyl_val),
  (forall x y, x = y <-> cyl_equiv (enc x) (enc y)) ->
  forall x y, (x = y <-> cyl_decode (enc x) = cyl_decode (enc y)) /\
              (x <> y <-> ~ cyl_equiv (enc x) (enc y)).
Proof.
  intros D enc Hfaith x y.
  split; [rewrite <- cyl_equiv_iff_decode_eq; apply Hfaith | rewrite Hfaith; reflexivity].
Qed.

(** Two indexed structures `S1, S2 : I -> D` over a faithful cylinder domain
    are pointwise equivalent iff their cylinders are pointwise equivalent,
    else unequal. *)
Theorem struct_equiv_iff_cyl_equiv : forall (I D : Type) (enc : D -> cyl_val),
  (forall x y, x = y <-> cyl_equiv (enc x) (enc y)) ->
  forall (S1 S2 : I -> D),
    ((forall i, S1 i = S2 i) <-> (forall i, cyl_equiv (enc (S1 i)) (enc (S2 i)))) /\
    ((exists i, ~ cyl_equiv (enc (S1 i)) (enc (S2 i))) -> S1 <> S2).
Proof.
  intros I D enc Hfaith S1 S2. split.
  - split; intros H i; [apply (proj1 (Hfaith _ _)) | apply (proj2 (Hfaith _ _))]; apply H.
  - intros [i Hne] Heq. apply Hne. rewrite Heq. apply cyl_equiv_refl.
Qed.

(** ========================================================================= *)
(** 5. COMPLEX ALGEBRA & COMPLEX EXPONENTS n^(-s) ON THE UNIVERSAL CYLINDER   *)
(** ========================================================================= *)

Definition C : Type := (R * R)%type.

Definition c_zero : C := (0, 0).
Definition c_one  : C := (1, 0).

Definition c_add (z w : C) : C := (fst z + fst w, snd z + snd w).
Definition c_sub (z w : C) : C := (fst z - fst w, snd z - snd w).
Definition c_mul (z w : C) : C :=
  (fst z * fst w - snd z * snd w, fst z * snd w + snd z * fst w).
Definition c_conj (z : C) : C := (fst z, - snd z).
Definition c_norm2 (z : C) : R := fst z * fst z + snd z * snd z.
Definition c_abs   (z : C) : R := sqrt (c_norm2 z).
Definition c_inv   (z : C) : C := (fst z / c_norm2 z, - snd z / c_norm2 z).

Fixpoint c_pow (z : C) (k : nat) : C :=
  match k with
  | O => c_one
  | S m => c_mul z (c_pow z m)
  end.

Lemma c_norm2_nonneg : forall z, 0 <= c_norm2 z.
Proof. intros [a b]. unfold c_norm2; simpl. nra. Qed.

Lemma c_abs_nonneg : forall z, 0 <= c_abs z.
Proof. intros z. unfold c_abs. apply sqrt_pos. Qed.

Lemma c_norm2_mul : forall z w, c_norm2 (c_mul z w) = c_norm2 z * c_norm2 w.
Proof. intros [a b] [c d]. unfold c_norm2, c_mul; simpl. ring. Qed.

Lemma c_abs_mul : forall z w, c_abs (c_mul z w) = c_abs z * c_abs w.
Proof.
  intros z w. unfold c_abs. rewrite c_norm2_mul.
  apply sqrt_mult; apply c_norm2_nonneg.
Qed.

Lemma c_abs_pow : forall z k, c_abs (c_pow z k) = pow (c_abs z) k.
Proof.
  intros z. induction k as [| k IH]; cbn [c_pow pow].
  - unfold c_abs, c_norm2, c_one; simpl.
    replace (1 * 1 + 0 * 0) with 1 by ring. apply sqrt_1.
  - rewrite c_abs_mul, IH. reflexivity.
Qed.

Lemma c_abs_components : forall z,
  Rabs (fst z) <= c_abs z /\ Rabs (snd z) <= c_abs z /\
  c_abs z <= Rabs (fst z) + Rabs (snd z).
Proof.
  intros [a b]. unfold c_abs, c_norm2; simpl.
  assert (Ha2 : Rabs a * Rabs a = a * a) by (rewrite <- Rabs_mult, Rabs_pos_eq; nra).
  assert (Hb2 : Rabs b * Rabs b = b * b) by (rewrite <- Rabs_mult, Rabs_pos_eq; nra).
  repeat split.
  - rewrite <- (sqrt_square (Rabs a)) by apply Rabs_pos. apply sqrt_le_1_alt. nra.
  - rewrite <- (sqrt_square (Rabs b)) by apply Rabs_pos. apply sqrt_le_1_alt. nra.
  - rewrite <- (sqrt_square (Rabs a + Rabs b)) by (pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra).
    apply sqrt_le_1_alt. pose proof (Rabs_pos a). pose proof (Rabs_pos b). nra.
Qed.

Lemma c_abs_triang : forall z w, c_abs (c_add z w) <= c_abs z + c_abs w.
Proof.
  intros [a b] [c d]. unfold c_abs, c_norm2, c_add; simpl.
  assert (Hpos1 : 0 <= a * a + b * b) by nra.
  assert (Hpos2 : 0 <= c * c + d * d) by nra.
  assert (Hs1 : 0 <= sqrt (a * a + b * b)) by apply sqrt_pos.
  assert (Hs2 : 0 <= sqrt (c * c + d * d)) by apply sqrt_pos.
  rewrite <- (sqrt_square (sqrt (a * a + b * b) + sqrt (c * c + d * d))) by lra.
  apply sqrt_le_1_alt.
  replace ((sqrt (a * a + b * b) + sqrt (c * c + d * d)) *
           (sqrt (a * a + b * b) + sqrt (c * c + d * d)))
    with (sqrt (a * a + b * b) * sqrt (a * a + b * b) +
          sqrt (c * c + d * d) * sqrt (c * c + d * d) +
          2 * (sqrt (a * a + b * b) * sqrt (c * c + d * d))) by ring.
  rewrite !sqrt_sqrt by assumption.
  assert (Hcs : a * c + b * d <= sqrt (a * a + b * b) * sqrt (c * c + d * d)).
  { destruct (Rle_lt_dec (a * c + b * d) 0) as [Hle | Hgt].
    - nra.
    - rewrite <- sqrt_mult by assumption.
      rewrite <- (sqrt_square (a * c + b * d)) by lra.
      apply sqrt_le_1_alt.
      assert (Hlag : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
                     (a * d - b * c) * (a * d - b * c)) by ring.
      assert (Hsq : 0 <= (a * d - b * c) * (a * d - b * c)) by (apply Rle_0_sqr). lra. }
  assert (Hexp : (a + c) * (a + c) + (b + d) * (b + d) =
                 (a * a + b * b) + (c * c + d * d) + 2 * (a * c + b * d)) by ring.
  lra.
Qed.

Lemma c_mul_inv_r : forall z, z <> c_zero -> c_mul z (c_inv z) = c_one.
Proof.
  intros [a b] Hnz.
  assert (Hn : a * a + b * b <> 0).
  { intros H0. apply Hnz. unfold c_zero. f_equal; nra. }
  unfold c_mul, c_inv, c_norm2, c_one; simpl. f_equal; field; exact Hn.
Qed.

Lemma c_abs_inv_norm : forall z,
  z <> c_zero -> c_abs (c_inv z) = / c_abs z.
Proof.
  intros z Hnz.
  assert (Hz_pos : 0 < c_abs z).
  { destruct z as [x y]. unfold c_abs, c_norm2, c_zero in *; cbn [fst snd].
    apply sqrt_lt_R0.
    destruct (Req_dec x 0), (Req_dec y 0);
      [exfalso; apply Hnz; subst; reflexivity | nra | nra | nra]. }
  apply (Rmult_eq_reg_l (c_abs z)); [| lra].
  rewrite <- c_abs_mul, c_mul_inv_r, Rinv_r by (assumption || lra).
  unfold c_abs, c_norm2, c_one; cbn [fst snd].
  replace (1 * 1 + 0 * 0) with 1 by ring; apply sqrt_1.
Qed.

Lemma c_abs_rev_triang_diff : forall a b,
  c_abs a - c_abs b <= c_abs (c_sub a b).
Proof.
  intros a b.
  assert (Ha : a = c_add (c_sub a b) b).
  { destruct a as [a1 a2], b as [b1 b2]; unfold c_add, c_sub; cbn [fst snd]; f_equal; ring. }
  pose proof (c_abs_triang (c_sub a b) b) as Ht.
  rewrite <- Ha in Ht; lra.
Qed.

Lemma c_abs_sub_triang : forall a b,
  c_abs (c_sub a b) <= c_abs a + c_abs b.
Proof.
  intros a b.
  replace (c_sub a b) with (c_add a (- fst b, - snd b))
    by (destruct a, b; unfold c_sub, c_add; cbn [fst snd]; f_equal; ring).
  eapply Rle_trans; [apply c_abs_triang |].
  replace (c_abs (- fst b, - snd b)) with (c_abs b)
    by (destruct b; unfold c_abs, c_norm2; cbn [fst snd]; f_equal; ring).
  lra.
Qed.

Lemma c_abs_le_re_im : forall z,
  c_abs z <= Rabs (fst z) + Rabs (snd z).
Proof.
  intro z. exact (proj2 (proj2 (c_abs_components z))).
Qed.

Definition c_exp_cyl (rho theta : R) : C :=
  cyl_decode (cyl_finite rho theta).

Theorem c_exp_cyl_add : forall r1 t1 r2 t2,
  c_exp_cyl (cline_add 0 r1 r2) (t1 + t2) =
    c_mul (c_exp_cyl r1 t1) (c_exp_cyl r2 t2).
Proof.
  intros r1 t1 r2 t2.
  destruct (ccx_mul_div_recip_continuous 0 1 ltac:(lra) r1 t1 r2 t2) as [Hre [Him _]].
  unfold c_exp_cyl, c_mul; simpl. rewrite Hre, Him. reflexivity.
Qed.

Theorem c_exp_cyl_abs : forall rho theta,
  c_abs (c_exp_cyl rho theta) = exp rho.
Proof.
  intros rho theta.
  unfold c_abs, c_norm2, c_exp_cyl, cyl_decode; cbn [fst snd].
  rewrite ccx_0_1_norm2, sqrt_square by (left; apply exp_pos). reflexivity.
Qed.

Theorem c_exp_cyl_nonzero : forall rho theta,
  c_exp_cyl rho theta <> c_zero.
Proof.
  intros rho theta Heq.
  exact (cyl_zero_neq_finite rho theta (eq_sym Heq)).
Qed.

Definition nat_cpow_neg (n : nat) (s : C) : C :=
  c_exp_cyl (- fst s * ln (INR n)) (- snd s * ln (INR n)).

Theorem nat_cpow_neg_one : forall s,
  nat_cpow_neg 1%nat s = c_one.
Proof.
  intros [sg t]. unfold nat_cpow_neg, c_exp_cyl, cyl_decode, ccx_re, ccx_im, c_one; simpl.
  rewrite ln_1.
  replace (cval_exp 0 1 (- sg * 0)) with (exp 0) by (unfold cval_exp; f_equal; field).
  replace (- t * 0) with 0 by ring.
  rewrite exp_0, cos_0, sin_0. f_equal; ring.
Qed.

Theorem nat_cpow_neg_mul : forall m n s,
  (1 <= m)%nat -> (1 <= n)%nat ->
  nat_cpow_neg (m * n)%nat s = c_mul (nat_cpow_neg m s) (nat_cpow_neg n s).
Proof.
  intros m n [sg t] Hm Hn.
  assert (HmR : 0 < INR m) by (apply lt_0_INR; lia).
  assert (HnR : 0 < INR n) by (apply lt_0_INR; lia).
  unfold nat_cpow_neg; simpl.
  rewrite mult_INR, ln_mult by assumption.
  replace (- sg * (ln (INR m) + ln (INR n)))
    with (cline_add 0 (- sg * ln (INR m)) (- sg * ln (INR n)))
    by (unfold cline_add; ring).
  replace (- t * (ln (INR m) + ln (INR n)))
    with (- t * ln (INR m) + - t * ln (INR n)) by ring.
  apply c_exp_cyl_add.
Qed.
