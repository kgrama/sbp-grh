(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00R_CylinderEquivalence.v — Universal SBP Cylinder Equivalence & Equality
    Principle (P00 core cylinder layer).

    Two points or structures are equivalent / equal IF AND ONLY IF their SBP
    cylinders are equivalent / the same — else unequal.

    Built directly on `N05_ContinuousLine`, `N07_ComplexLine`,
    `P00J_PolarMirrorCylinder`, `P00M_RebaseCylinder`, `P00O_UniversalDomains`,
    and `P00Q_DecayOscillationCylinder`:
      1. Continuous Polar Cylinder Value (`cyl_val := cyl_zero | cyl_finite rho theta`)
         with `cyl_decode`, `cyl_mul`, and exact equivalence `cyl_equiv`:
           - `cyl_equiv_iff_decode_eq`:      `cyl_equiv u v <-> cyl_decode u = cyl_decode v`
           - `cyl_not_equiv_iff_decode_neq`: `~ cyl_equiv u v <-> cyl_decode u <> cyl_decode v`
           - Immediate separation: `cyl_zero_neq_finite`, `cyl_diff_rad_neq`,
             `cyl_diff_phase_neq`.
      2. Rebased Cylinder Transport Equivalence (`rcyl_cont`, matching `P00M`):
           - `rcyl_cont_equiv_iff_decode_eq`: two rebased cylinder points
             `(r1, t1, lnB1)` and `(r2, t2, lnB2)` decode identically iff
             `lnB1 * r1 = lnB2 * r2` and same phase on `S^1`, else unequal.
      3. Discrete Packed Cylinder (`P00J`) & Universal Structure Equivalence:
           - `pack_polar_eq_iff`: `pack_polar Wt p1 = pack_polar Wt p2 <-> p1 = p2`.
           - `struct_equiv_iff_cyl_equiv`: two indexed structures over any
             faithful cylinder domain are pointwise equal iff their cylinder
             projections are pointwise `cyl_equiv`, else unequal.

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

(** ========================================================================= *)
(** 6. MIRROR INTERCEPTS AS EXPLICIT BOUNDS ON THE UNIVERSAL CYLINDER         *)
(** ========================================================================= *)

(** 6.1 Unit-circle radial mirror (`rho |-> - rho`, intercept `rho = 0`, `|z| = 1`) *)

Definition cyl_rad_mirror (v : cyl_val) : cyl_val :=
  match v with
  | cyl_zero => cyl_zero
  | cyl_finite rho theta => cyl_finite (- rho) theta
  end.

Lemma cyl_rad_mirror_invol : forall v,
  cyl_rad_mirror (cyl_rad_mirror v) = v.
Proof.
  intros [| rho theta]; simpl; [reflexivity | f_equal; ring].
Qed.

Lemma cyl_rad_mirror_preserves_equiv : forall u v,
  cyl_equiv u v <-> cyl_equiv (cyl_rad_mirror u) (cyl_rad_mirror v).
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; try tauto.
  split; intros [Hr [Hc Hs]]; repeat split; lra || exact Hc || exact Hs.
Qed.

Lemma cyl_rad_mirror_preserves_abs_rho : forall rho,
  Rabs (- rho) = Rabs rho.
Proof.
  intros rho. apply Rabs_Ropp.
Qed.

Lemma cyl_finite_abs : forall rho theta,
  c_abs (cyl_decode (cyl_finite rho theta)) = exp rho.
Proof.
  intros rho theta. exact (c_exp_cyl_abs rho theta).
Qed.

Lemma cyl_rad_mirror_abs : forall rho theta,
  c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) =
    / c_abs (cyl_decode (cyl_finite rho theta)) /\
  c_abs (cyl_decode (cyl_finite rho theta)) *
    c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) = 1.
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs, exp_Ropp.
  split; [reflexivity | field; pose proof (exp_pos rho); lra].
Qed.

(** Radial mirror reverses sub-unit (`rho < 0`, `|z| < 1`) and super-unit
    (`0 < rho`, `1 < |z|`) across the unit-circle intercept `rho = 0`. *)
Theorem cyl_rad_mirror_unit_circle_reverses : forall rho theta,
  (rho < 0 <-> c_abs (cyl_decode (cyl_finite rho theta)) < 1) /\
  (0 < rho <-> 1 < c_abs (cyl_decode (cyl_finite rho theta))) /\
  (rho < 0 <-> 1 < c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta)))) /\
  (0 < rho <-> c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) < 1).
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs.
  repeat split.
  - intros H. rewrite <- exp_0. apply exp_increasing. exact H.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv. exact H.
  - intros H. rewrite <- exp_0. apply exp_increasing. exact H.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv. exact H.
  - intros H. rewrite <- exp_0. apply exp_increasing. lra.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv in H. lra.
  - intros H. rewrite <- exp_0. apply exp_increasing. lra.
  - intros H. rewrite <- exp_0 in H. apply exp_lt_inv in H. lra.
Qed.

(** Radial mirror fixes a finite point up to `cyl_equiv` iff `rho = 0` (`|z| = 1`). *)
Theorem cyl_rad_mirror_fixed_iff_unit_circle : forall rho theta,
  (cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) (cyl_finite rho theta) <-> rho = 0) /\
  (c_abs (cyl_decode (cyl_finite rho theta)) = 1 <-> rho = 0).
Proof.
  intros rho theta. cbn [cyl_rad_mirror cyl_equiv]. rewrite cyl_finite_abs. split.
  - split; [intros [Hr _]; lra | intros ->; repeat split; lra || reflexivity].
  - split.
    + intros He. rewrite <- (ln_exp rho), He, ln_1. reflexivity.
    + intros ->. exact exp_0.
Qed.

(** Explicit two-sided modulus bounds around the unit-circle intercept `rho = 0`:
    `exp (- |rho|) <= |z| <= exp (|rho|)` and identically for its radial mirror. *)
Theorem cyl_rad_intercept_modulus_bounds : forall rho theta,
  exp (- Rabs rho) <= c_abs (cyl_decode (cyl_finite rho theta)) /\
  c_abs (cyl_decode (cyl_finite rho theta)) <= exp (Rabs rho) /\
  exp (- Rabs rho) <= c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) /\
  c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) <= exp (Rabs rho) /\
  exp (- Rabs rho) <= 1 /\
  1 <= exp (Rabs rho).
Proof.
  intros rho theta. cbn [cyl_rad_mirror]. rewrite !cyl_finite_abs.
  assert (Hexp_le : forall x y, x <= y -> exp x <= exp y).
  { intros x y [Hlt | ->]; [left; apply exp_increasing; exact Hlt | lra]. }
  assert (Habs : - Rabs rho <= rho /\ rho <= Rabs rho).
  { unfold Rabs. destruct (Rcase_abs rho); lra. }
  assert (Hpos : 0 <= Rabs rho) by apply Rabs_pos.
  repeat split; try (rewrite <- exp_0); apply Hexp_le; lra.
Qed.

(** 6.2 Real-axis phase mirror (`theta |-> - theta`, intercept `sin theta = 0`) *)

Definition cyl_phase_mirror (v : cyl_val) : cyl_val :=
  match v with
  | cyl_zero => cyl_zero
  | cyl_finite rho theta => cyl_finite rho (- theta)
  end.

Lemma cyl_phase_mirror_invol : forall v,
  cyl_phase_mirror (cyl_phase_mirror v) = v.
Proof.
  intros [| rho theta]; simpl; [reflexivity | f_equal; ring].
Qed.

Lemma cyl_phase_mirror_preserves_equiv : forall u v,
  cyl_equiv u v <-> cyl_equiv (cyl_phase_mirror u) (cyl_phase_mirror v).
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; try tauto.
  rewrite !cos_neg, !sin_neg.
  split; intros [Hr [Hc Hs]]; repeat split; lra || exact Hc.
Qed.

Theorem cyl_phase_mirror_decode_conj : forall v,
  cyl_decode (cyl_phase_mirror v) = c_conj (cyl_decode v).
Proof.
  intros [| rho theta]; simpl.
  - unfold c_conj; simpl. f_equal; ring.
  - destruct (ccx_0_1_eval rho (- theta)) as [Hre1 Him1].
    destruct (ccx_0_1_eval rho theta) as [Hre2 Him2].
    unfold c_conj; simpl. rewrite Hre1, Him1, Hre2, Him2, cos_neg, sin_neg.
    f_equal; ring.
Qed.

Theorem cyl_phase_mirror_preserves_abs : forall v,
  c_abs (cyl_decode (cyl_phase_mirror v)) = c_abs (cyl_decode v).
Proof.
  intros v. rewrite cyl_phase_mirror_decode_conj.
  destruct (cyl_decode v) as [a b].
  unfold c_abs, c_norm2, c_conj; simpl. f_equal; ring.
Qed.

Theorem cyl_phase_mirror_negates_im : forall v,
  snd (cyl_decode (cyl_phase_mirror v)) = - snd (cyl_decode v) /\
  fst (cyl_decode (cyl_phase_mirror v)) = fst (cyl_decode v).
Proof.
  intros v. rewrite cyl_phase_mirror_decode_conj.
  unfold c_conj; simpl. split; reflexivity.
Qed.

(** Phase mirror fixes a finite point up to `cyl_equiv` iff `sin theta = 0`
    (the real-axis intercept `theta = 0` mod `PI`, equivalently `Im(z) = 0`). *)
Theorem cyl_phase_mirror_fixed_iff_real_axis : forall rho theta,
  (cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) (cyl_finite rho theta) <->
     sin theta = 0) /\
  (snd (cyl_decode (cyl_finite rho theta)) = 0 <-> sin theta = 0).
Proof.
  intros rho theta. simpl. rewrite cos_neg, sin_neg.
  destruct (ccx_0_1_eval rho theta) as [_ Him]. rewrite Him.
  pose proof (exp_pos rho) as Hpos.
  split.
  - split; [intros [_ [_ Hs]]; lra | intros Hs; repeat split; lra || reflexivity].
  - split; [intros H; nra | intros ->; ring].
Qed.

Theorem cyl_phase_intercept_im_bounds : forall rho theta,
  - exp rho <= snd (cyl_decode (cyl_finite rho theta)) /\
  snd (cyl_decode (cyl_finite rho theta)) <= exp rho.
Proof.
  intros rho theta.
  pose proof (c_abs_components (cyl_decode (cyl_finite rho theta))) as [_ [Him _]].
  rewrite cyl_finite_abs in Him.
  unfold Rabs in Him. destruct (Rcase_abs (snd (cyl_decode (cyl_finite rho theta)))); lra.
Qed.

(** 6.3 Sentinel separation bound (`cyl_zero` strictly separated from finite points) *)

Lemma cyl_zero_abs :
  c_abs (cyl_decode cyl_zero) = 0.
Proof.
  unfold c_abs, c_norm2, cyl_decode; simpl.
  replace (0 * 0 + 0 * 0) with 0 by ring. exact sqrt_0.
Qed.

Theorem cyl_sentinel_separation_bound : forall rho theta,
  0 < exp rho /\
  c_abs (cyl_decode (cyl_finite rho theta)) = exp rho /\
  c_abs (cyl_decode cyl_zero) < c_abs (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta.
  rewrite cyl_zero_abs, cyl_finite_abs.
  pose proof (exp_pos rho). repeat split; assumption || reflexivity.
Qed.

Theorem cyl_mirrors_preserve_sentinel_separation : forall rho theta,
  cyl_rad_mirror cyl_zero = cyl_zero /\
  cyl_phase_mirror cyl_zero = cyl_zero /\
  0 < c_abs (cyl_decode (cyl_rad_mirror (cyl_finite rho theta))) /\
  0 < c_abs (cyl_decode (cyl_phase_mirror (cyl_finite rho theta))) /\
  ~ cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) cyl_zero /\
  ~ cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) cyl_zero.
Proof.
  intros rho theta. cbn [cyl_rad_mirror cyl_phase_mirror cyl_equiv]. rewrite !cyl_finite_abs.
  pose proof (exp_pos (- rho)). pose proof (exp_pos rho).
  repeat split; try assumption; intros [].
Qed.

(** 6.4 Rebased cylinder (`rcyl_cont`) intercept invariance & mirror distinctness *)

Definition rcyl_cont_equiv (p q : rcyl_cont) : Prop :=
  cyl_equiv (rcyl_to_e p) (rcyl_to_e q).

Theorem rcyl_cont_unit_intercept_invariant : forall p q r1 t1 r2 t2,
  rc_val p = cyl_finite r1 t1 ->
  rc_val q = cyl_finite r2 t2 ->
  rcyl_cont_equiv p q ->
  (rc_lnB p * r1 = 0 <-> rc_lnB q * r2 = 0) /\
  (r1 = 0 <-> r2 = 0) /\
  (c_abs (cyl_decode (rcyl_to_e p)) = 1 <-> rc_lnB p * r1 = 0).
Proof.
  intros [vp lnBp HlnBp] [vq lnBq HlnBq] r1 t1 r2 t2 Hp Hq Heq.
  unfold rcyl_cont_equiv, rcyl_to_e in *; simpl in *.
  rewrite Hp, Hq in *. simpl in Heq. destruct Heq as [Hr _].
  repeat split.
  - intros H. lra.
  - intros H. lra.
  - intros ->. nra.
  - intros ->. nra.
  - intros Habs. rewrite cyl_finite_abs in Habs.
    rewrite <- (ln_exp (lnBp * r1)), Habs, ln_1. reflexivity.
  - intros H0. rewrite cyl_finite_abs, H0. exact exp_0.
Qed.

Theorem rcyl_transport_preserves_intercepts : forall p r t lnB' H',
  rc_val p = cyl_finite r t ->
  (rc_lnB (rcyl_transport p lnB' H') * ((rc_lnB p / lnB') * r) = 0 <->
     rc_lnB p * r = 0) /\
  c_abs (cyl_decode (rcyl_to_e (rcyl_transport p lnB' H'))) =
    c_abs (cyl_decode (rcyl_to_e p)).
Proof.
  intros [vp lnBp HlnBp] r t lnB' H' Hp.
  unfold rcyl_transport, rcyl_to_e; simpl in *. rewrite Hp.
  rewrite !cyl_finite_abs.
  assert (Hmul : lnB' * (lnBp / lnB' * r) = lnBp * r) by (field; lra).
  split; [rewrite Hmul; reflexivity | rewrite Hmul; reflexivity].
Qed.

Lemma cyl_mirrors_commute : forall v,
  cyl_rad_mirror (cyl_phase_mirror v) = cyl_phase_mirror (cyl_rad_mirror v).
Proof.
  intros [| rho theta]; simpl; reflexivity.
Qed.

Theorem cyl_mirrors_compose_inv : forall rho theta,
  cyl_decode (cyl_rad_mirror (cyl_phase_mirror (cyl_finite rho theta))) =
    c_inv (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta. simpl.
  unfold c_inv, c_norm2; simpl.
  rewrite ccx_0_1_norm2.
  destruct (ccx_0_1_eval (- rho) (- theta)) as [Hre1 Him1].
  destruct (ccx_0_1_eval rho theta) as [Hre2 Him2].
  rewrite Hre1, Him1, Hre2, Him2, cos_neg, sin_neg, exp_Ropp.
  pose proof (exp_pos rho) as Hpos.
  f_equal; field; lra.
Qed.

(** Radial mirror (`rho |-> -rho`) and phase mirror (`theta |-> -theta`) act on
    orthogonal coordinates with distinct fixed loci (`rho = 0` vs `sin theta = 0`),
    intersecting exactly at the real unit-circle intercepts (`rho = 0 /\ sin theta = 0`). *)
Theorem cyl_mirrors_orthogonal_distinct_loci :
  (exists v, cyl_equiv (cyl_rad_mirror v) v /\ ~ cyl_equiv (cyl_phase_mirror v) v) /\
  (exists v, cyl_equiv (cyl_phase_mirror v) v /\ ~ cyl_equiv (cyl_rad_mirror v) v) /\
  (forall rho theta,
     (cyl_equiv (cyl_rad_mirror (cyl_finite rho theta)) (cyl_finite rho theta) /\
      cyl_equiv (cyl_phase_mirror (cyl_finite rho theta)) (cyl_finite rho theta)) <->
     (rho = 0 /\ sin theta = 0)).
Proof.
  split; [| split].
  - exists (cyl_finite 0 (PI / 2)). split.
    + apply (proj2 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle 0 (PI / 2)))). reflexivity.
    + intros Hfix. apply (proj1 (proj1 (cyl_phase_mirror_fixed_iff_real_axis 0 (PI / 2)))) in Hfix.
      rewrite sin_PI2 in Hfix. lra.
  - exists (cyl_finite 1 0). split.
    + apply (proj2 (proj1 (cyl_phase_mirror_fixed_iff_real_axis 1 0))). exact sin_0.
    + intros Hfix. apply (proj1 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle 1 0))) in Hfix.
      lra.
  - intros r t. split.
    + intros [Hrad Hph]. split.
      * apply (proj1 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle r t))). exact Hrad.
      * apply (proj1 (proj1 (cyl_phase_mirror_fixed_iff_real_axis r t))). exact Hph.
    + intros [Hr Hs]. split.
      * apply (proj2 (proj1 (cyl_rad_mirror_fixed_iff_unit_circle r t))). exact Hr.
      * apply (proj2 (proj1 (cyl_phase_mirror_fixed_iff_real_axis r t))). exact Hs.
Qed.

(** ========================================================================= *)
(** 7. SENTINEL COMPACTIFICATION TO THE RIEMANN SPHERE (`S^2`)                *)
(** ========================================================================= *)

(** Closing the open polar cylinder `L_rho x S^1_theta` with the two sentinel
    poles `cs_zero` (south pole, `r -> 0`) and `cs_inf` (north pole, `r -> +oo`)
    yields the exact one-point/two-sentinel compactification isomorphic to the
    unit 2-sphere `S^2` under stereographic projection. *)

Inductive cyl_sphere_val : Type :=
  | cs_zero   : cyl_sphere_val
  | cs_finite : R -> R -> cyl_sphere_val
  | cs_inf    : cyl_sphere_val.

Definition cyl_to_sphere (v : cyl_val) : cyl_sphere_val :=
  match v with
  | cyl_zero => cs_zero
  | cyl_finite rho theta => cs_finite rho theta
  end.

Definition cs_equiv (u v : cyl_sphere_val) : Prop :=
  match u, v with
  | cs_zero, cs_zero => True
  | cs_inf, cs_inf => True
  | cs_finite r1 t1, cs_finite r2 t2 =>
      r1 = r2 /\ cos t1 = cos t2 /\ sin t1 = sin t2
  | _, _ => False
  end.

Lemma cs_equiv_refl : forall u, cs_equiv u u.
Proof. intros [| r t |]; simpl; repeat split; reflexivity. Qed.

Lemma cs_equiv_sym : forall u v, cs_equiv u v -> cs_equiv v u.
Proof.
  intros [| r1 t1 |] [| r2 t2 |] H; simpl in *; try exact H;
    destruct H as [Hr [Hc Hs]]; repeat split; symmetry; assumption.
Qed.

Lemma cs_equiv_trans : forall u v w,
  cs_equiv u v -> cs_equiv v w -> cs_equiv u w.
Proof.
  intros [| r1 t1 |] [| r2 t2 |] [| r3 t3 |] H1 H2;
    simpl in *; try contradiction; try exact I.
  destruct H1 as [Hr1 [Hc1 Hs1]], H2 as [Hr2 [Hc2 Hs2]].
  repeat split; etransitivity; eassumption.
Qed.

Lemma cyl_to_sphere_equiv_iff : forall u v,
  cs_equiv (cyl_to_sphere u) (cyl_to_sphere v) <-> cyl_equiv u v.
Proof.
  intros [| r1 t1] [| r2 t2]; simpl; tauto.
Qed.

(** Exact Möbius inversion (`z |-> 1/z`), radial mirror (`rho |-> -rho`),
    and complex conjugation (`theta |-> -theta`) on the compactified sphere. *)

Definition cs_recip (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_inf
  | cs_inf => cs_zero
  | cs_finite rho theta => cs_finite (- rho) (- theta)
  end.

Definition cs_rad_mirror (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_inf
  | cs_inf => cs_zero
  | cs_finite rho theta => cs_finite (- rho) theta
  end.

Definition cs_conj (v : cyl_sphere_val) : cyl_sphere_val :=
  match v with
  | cs_zero => cs_zero
  | cs_inf => cs_inf
  | cs_finite rho theta => cs_finite rho (- theta)
  end.

Theorem cs_recip_invol : forall v, cs_recip (cs_recip v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite !Ropp_involutive. reflexivity.
Qed.

Theorem cs_rad_mirror_invol : forall v, cs_rad_mirror (cs_rad_mirror v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite Ropp_involutive. reflexivity.
Qed.

Theorem cs_conj_invol : forall v, cs_conj (cs_conj v) = v.
Proof.
  intros [| rho theta |]; simpl; [reflexivity | | reflexivity].
  rewrite Ropp_involutive. reflexivity.
Qed.

Theorem cs_recip_swaps_poles :
  cs_recip cs_zero = cs_inf /\ cs_recip cs_inf = cs_zero.
Proof. split; reflexivity. Qed.

Theorem cs_recip_eq_c_inv : forall rho theta,
  cs_recip (cs_finite rho theta) = cs_finite (- rho) (- theta) /\
  cyl_decode (cyl_finite (- rho) (- theta)) =
    c_inv (cyl_decode (cyl_finite rho theta)).
Proof.
  intros rho theta. split; [reflexivity |].
  exact (cyl_mirrors_compose_inv rho theta).
Qed.

(** Exact stereographic projection from the compactified SBP cylinder onto
    the unit 2-sphere `S^2 subset R^3`. *)

Definition cs_to_S2 (v : cyl_sphere_val) : R * R * R :=
  match v with
  | cs_zero => (0, 0, -1)
  | cs_inf  => (0, 0, 1)
  | cs_finite rho theta =>
      let '(x, y) := cyl_decode (cyl_finite rho theta) in
      let r2 := exp (2 * rho) in
      (2 * x / (r2 + 1), 2 * y / (r2 + 1), (r2 - 1) / (r2 + 1))
  end.

Lemma exp_2_rho : forall rho, exp (2 * rho) = exp rho * exp rho.
Proof.
  intros rho. replace (2 * rho) with (rho + rho) by ring.
  exact (exp_plus rho rho).
Qed.

Theorem cs_to_S2_unit_sphere : forall v,
  let '(X, Y, Z) := cs_to_S2 v in
  X * X + Y * Y + Z * Z = 1.
Proof.
  intros [| rho theta |]; simpl; [ring | | ring].
  pose proof (exp_pos (2 * rho)) as Hpos.
  pose proof (ccx_0_1_norm2 rho theta) as Hn2.
  rewrite <- exp_2_rho in Hn2.
  set (x := ccx_re 0 1 rho theta) in *.
  set (y := ccx_im 0 1 rho theta) in *.
  set (r2 := exp (2 * rho)) in *.
  replace (2 * x / (r2 + 1) * (2 * x / (r2 + 1)) +
           2 * y / (r2 + 1) * (2 * y / (r2 + 1)) +
           (r2 - 1) / (r2 + 1) * ((r2 - 1) / (r2 + 1)))
    with ((4 * (x * x + y * y) + (r2 - 1) * (r2 - 1)) / ((r2 + 1) * (r2 + 1)))
    by (field; lra).
  rewrite Hn2. field; lra.
Qed.

Theorem cs_to_S2_equator_iff_unit_circle : forall rho theta,
  let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in
  Z = 0 <-> rho = 0.
Proof.
  intros rho theta. simpl.
  pose proof (exp_pos (2 * rho)) as Hpos.
  split.
  - intros HZ.
    assert (Hnum : exp (2 * rho) - 1 = 0).
    { apply (Rmult_eq_reg_r (/ (exp (2 * rho) + 1))); [| apply Rinv_neq_0_compat; lra].
      unfold Rdiv in HZ. lra. }
    assert (He1 : exp (2 * rho) = 1) by lra.
    assert (H2r : 2 * rho = 0).
    { rewrite <- (ln_exp (2 * rho)), He1, ln_1. reflexivity. }
    lra.
  - intros ->. replace (2 * 0) with 0 by ring. rewrite exp_0. field.
Qed.

Theorem cs_to_S2_hemisphere_bounds :
  (forall v, let '(_, _, Z) := cs_to_S2 v in -1 <= Z <= 1) /\
  (let '(_, _, Z) := cs_to_S2 cs_zero in Z = -1) /\
  (let '(_, _, Z) := cs_to_S2 cs_inf in Z = 1) /\
  (forall rho theta, rho < 0 ->
     let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in -1 < Z < 0) /\
  (forall rho theta, 0 < rho ->
     let '(_, _, Z) := cs_to_S2 (cs_finite rho theta) in 0 < Z < 1).
Proof.
  split; [| split; [| split; [| split]]].
  - intros [| rho theta |]; simpl; try lra.
    pose proof (exp_pos (2 * rho)) as Hpos.
    split.
    + unfold Rdiv. apply (Rmult_le_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_le_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
  - reflexivity.
  - reflexivity.
  - intros rho theta Hlt. simpl.
    pose proof (exp_pos (2 * rho)) as Hpos.
    assert (Hlt1 : exp (2 * rho) < 1).
    { rewrite <- exp_0. apply exp_increasing. lra. }
    split.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
  - intros rho theta Hgt. simpl.
    pose proof (exp_pos (2 * rho)) as Hpos.
    assert (Hgt1 : 1 < exp (2 * rho)).
    { rewrite <- exp_0. apply exp_increasing. lra. }
    split.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
    + unfold Rdiv. apply (Rmult_lt_reg_r (exp (2 * rho) + 1)); [lra |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r; lra.
Qed.

Theorem cs_to_S2_rad_mirror_flips_Z : forall v,
  let '(X, Y, Z) := cs_to_S2 v in
  cs_to_S2 (cs_rad_mirror v) = (X, Y, - Z) /\
  cs_to_S2 (cs_recip v) = (X, - Y, - Z).
Proof.
  intros [| rho theta |]; simpl.
  - split; (apply f_equal2; [apply f_equal2 |]); ring.
  - destruct (ccx_0_1_eval rho theta) as [Hre1 Him1].
    destruct (ccx_0_1_eval (- rho) theta) as [Hre2 Him2].
    destruct (ccx_0_1_eval (- rho) (- theta)) as [Hre3 Him3].
    rewrite Hre1, Him1, Hre2, Him2, Hre3, Him3.
    rewrite cos_neg, sin_neg.
    rewrite !exp_2_rho, exp_Ropp.
    pose proof (exp_pos rho) as Hpos.
    pose proof (Rinv_0_lt_compat (exp rho) Hpos) as Hinv.
    split; (apply f_equal2; [apply f_equal2 |]); field; repeat split; nra.
  - split; (apply f_equal2; [apply f_equal2 |]); ring.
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




