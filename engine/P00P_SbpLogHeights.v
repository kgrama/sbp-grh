(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00P_SbpLogHeights.v — SBP Log-Magnitude Bounds & Adelic Height Calculus
    (mirroring the log-bound / tropical-sum / adelic-height engine on top of
    N05_ContinuousLine, N06_RebaseLine, N08_SentinelLine, and P00O_UniversalDomains).

    Formalizes:
      1. SBP Log-Bound Calculus (`sbp_log_bound u F l`, Section 1):
         - Upper bound `|F| <= cval_exp 0 1 l` (`u = true`) and lower bound
           `cval_exp 0 1 l <= F` (`u = false`).
         - Strict sentinel exclusion: any lower-bounded `F` has `0 < F`.
         - Linear log comparison (`sbp_log_bound_le`, `sbp_log_bound_lt`).
         - Products add exponents (`cline_add 0`), quotients subtract (`cline_sub 0`),
           reciprocals reflect (`cline_reflect 0`), powers scale (`cline_scale 0`),
           and sums take the **tropical maximum + 1** (`Rmax l1 l2 + 1`, using
           `2 <= exp 1` from `exp_ineq1_le`)!
         - Rebase homogeneity (`sbp_log_bound_rebase`) via `N06_RebaseLine.calpha`.

      2. SBP Adelic Height Calculus (`sbp_height_le`, Section 2):
         - Multiplier `H <> 0` (off the `0` sentinel), Archimedean log-bound
           `alpha`, and $\ell$-adic rebased place bounds `h p * ln (base p)`.
         - Monotonicity (`sbp_height_mono`), additivity in products
           (`sbp_height_mul`), scaling under powers (`sbp_height_pow`), and
           the **Product Formula Nonnegativity Theorem** (`sbp_height_nonneg_of_one`:
           the constant family `1` has height `0 <= c`).

      3. Prime-Factorization Log-Product Formula (Section 3):
         - Proves that for any prime-power factorization `N = prod_i p_i^{e_i}`,
           the Archimedean log `ln N` cancels the sum of rebased $p$-adic
           log-valuations `sum_i (- e_i * ln p_i)` identically (`= 0`).

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia Reals Lra Bool List.
From SBP Require Import P00_NumberLine P00E_NumberLineOps P00F_TwoReadings
                        N05_ContinuousLine N06_RebaseLine N08_SentinelLine
                        P00N_CompositeHyperplane P00O_UniversalDomains.

Import ListNotations.
Open Scope R_scope.

(** ========================================================================= *)
(** 1. SBP LOG-BOUND CALCULUS (PRODUCTS ADD, SUMS TAKE TROPICAL MAX + 1)      *)
(** ========================================================================= *)

Definition sbp_log_bound (u : bool) (F l : R) : Prop :=
  if u then Rabs F <= cval_exp 0 1 l else cval_exp 0 1 l <= F.

Lemma cval_exp_0_1 : forall l, cval_exp 0 1 l = exp l.
Proof.
  intros l. unfold cval_exp. f_equal. field.
Qed.

Lemma two_le_exp_1 : 2 <= exp 1.
Proof.
  pose proof (exp_ineq1_le 1) as H. lra.
Qed.

(** Strict sentinel separation: any lower-bounded quantity is strictly positive (off 0). *)
Theorem sbp_log_bound_pos : forall F l,
  sbp_log_bound false F l -> 0 < F.
Proof.
  intros F l H. unfold sbp_log_bound in H. rewrite cval_exp_0_1 in H.
  pose proof (exp_pos l). lra.
Qed.

(** Linear log-space comparison: upper exponent <= lower exponent => F <= G! *)
Theorem sbp_log_bound_le : forall F G lF lG,
  sbp_log_bound true F lF -> sbp_log_bound false G lG ->
  lF <= lG -> F <= G.
Proof.
  intros F G lF lG HF HG Hle.
  unfold sbp_log_bound in HF, HG. rewrite !cval_exp_0_1 in HF, HG.
  assert (Hexp : exp lF <= exp lG).
  { destruct Hle as [Hlt | ->]; [left; apply exp_increasing; exact Hlt | right; reflexivity]. }
  pose proof (Rle_abs F). lra.
Qed.

Theorem sbp_log_bound_lt : forall F G lF lG,
  sbp_log_bound true F lF -> sbp_log_bound false G lG ->
  lF < lG -> F < G.
Proof.
  intros F G lF lG HF HG Hlt.
  unfold sbp_log_bound in HF, HG. rewrite !cval_exp_0_1 in HF, HG.
  assert (Hexp : exp lF < exp lG) by (apply exp_increasing; exact Hlt).
  pose proof (Rle_abs F). lra.
Qed.

(** Products add exponents (`cline_add 0 l1 l2 = l1 + l2`)! *)
Theorem sbp_log_bound_mul : forall u F1 F2 l1 l2,
  sbp_log_bound u F1 l1 -> sbp_log_bound u F2 l2 ->
  sbp_log_bound u (F1 * F2) (cline_add 0 l1 l2).
Proof.
  intros [|] F1 F2 l1 l2 H1 H2; unfold sbp_log_bound, cline_add in *;
  rewrite !cval_exp_0_1 in *; replace (l1 + l2 - 0) with (l1 + l2) by ring;
  rewrite exp_plus.
  - rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; assumption.
  - apply Rmult_le_compat; try (left; apply exp_pos); assumption.
Qed.

(** Reciprocals reflect exponents (`cline_reflect 0 l = -l`)! *)
Theorem sbp_log_bound_inv : forall F l,
  0 < F ->
  (sbp_log_bound false F l -> sbp_log_bound true (/ F) (cline_reflect 0 l)) /\
  (sbp_log_bound true F l -> sbp_log_bound false (/ F) (cline_reflect 0 l)).
Proof.
  intros F l HF. unfold sbp_log_bound, cline_reflect.
  rewrite !cval_exp_0_1. replace (2 * 0 - l) with (- l) by ring.
  rewrite exp_Ropp. split; intros H.
  - rewrite Rabs_pos_eq by (left; apply Rinv_0_lt_compat; exact HF).
    apply Rinv_le_contravar; [apply exp_pos | exact H].
  - rewrite Rabs_pos_eq in H by lra.
    apply Rinv_le_contravar; [exact HF | exact H].
Qed.

(** Powers scale exponents (`cline_scale 0 (INR n) l`)! *)
Theorem sbp_log_bound_pow : forall u n F l,
  sbp_log_bound u F l ->
  sbp_log_bound u (pow F n) (cline_scale 0 (INR n) l).
Proof.
  intros u n F l HF. induction n as [| k IH].
  - cbn [pow INR]. unfold sbp_log_bound, cline_scale.
    rewrite cval_exp_0_1. replace (0 + 0 * (l - 0)) with 0 by ring.
    rewrite exp_0. destruct u; [rewrite Rabs_pos_eq; lra | lra].
  - cbn [pow].
    replace (cline_scale 0 (INR (S k)) l)
      with (cline_add 0 l (cline_scale 0 (INR k) l))
      by (unfold cline_scale, cline_add; rewrite S_INR; ring).
    apply sbp_log_bound_mul; [exact HF | exact IH].
Qed.

(** Tropical Sum Rule: upper bound on `F1 + F2` is `Rmax l1 l2 + 1`! *)
Theorem sbp_log_bound_add_upper : forall F1 F2 l1 l2,
  sbp_log_bound true F1 l1 -> sbp_log_bound true F2 l2 ->
  sbp_log_bound true (F1 + F2) (Rmax l1 l2 + 1).
Proof.
  intros F1 F2 l1 l2 H1 H2.
  unfold sbp_log_bound in *. rewrite !cval_exp_0_1 in *.
  rewrite exp_plus.
  pose proof two_le_exp_1 as He2.
  assert (Hm1 : exp l1 <= exp (Rmax l1 l2)).
  { destruct (Rmax_l l1 l2) as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite <- Heq; right; reflexivity]. }
  assert (Hm2 : exp l2 <= exp (Rmax l1 l2)).
  { destruct (Rmax_r l1 l2) as [Hlt | Heq];
      [left; apply exp_increasing; exact Hlt | rewrite <- Heq; right; reflexivity]. }
  pose proof (Rabs_triang F1 F2) as Htr.
  pose proof (exp_pos (Rmax l1 l2)) as Hpos.
  nra.
Qed.

(** Rebase Homogeneity on Log Bounds (`N06_RebaseLine.calpha`): *)
Theorem sbp_log_bound_rebase : forall Qb lnBb Mb beta F l,
  0 < Qb ->
  sbp_log_bound true F l ->
  Rabs F <= exp (calpha Qb lnBb Mb beta * (l / calpha Qb lnBb Mb beta)).
Proof.
  intros Qb lnBb Mb beta F l HQb HF.
  pose proof (calpha_pos Qb lnBb Mb beta) as Ha.
  unfold sbp_log_bound in HF. rewrite cval_exp_0_1 in HF.
  replace (calpha Qb lnBb Mb beta * (l / calpha Qb lnBb Mb beta)) with l by (field; lra).
  exact HF.
Qed.

(** ========================================================================= *)
(** 2. SBP ADELIC HEIGHT CALCULUS & PRODUCT FORMULA (`nonneg_of_one`)         *)
(** ========================================================================= *)

Fixpoint Rsum (xs : list R) : R :=
  match xs with
  | nil => 0
  | x :: rest => x + Rsum rest
  end.

Lemma Rsum_map_add : forall (A : Type) (f g : A -> R) (xs : list A),
  Rsum (map (fun x => f x + g x) xs) = Rsum (map f xs) + Rsum (map g xs).
Proof.
  intros A f g. induction xs as [| x xs IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_map_scale : forall (A : Type) (c : R) (f : A -> R) (xs : list A),
  Rsum (map (fun x => c * f x) xs) = c * Rsum (map f xs).
Proof.
  intros A c f. induction xs as [| x xs IH]; simpl; [ring | rewrite IH; ring].
Qed.

Lemma Rsum_map_le : forall (A : Type) (f g : A -> R) (xs : list A),
  (forall x, In x xs -> f x <= g x) ->
  Rsum (map f xs) <= Rsum (map g xs).
Proof.
  intros A f g. induction xs as [| x xs IH]; intros H; simpl; [lra |].
  assert (Hx : f x <= g x) by (apply H; left; reflexivity).
  assert (Hxs : Rsum (map f xs) <= Rsum (map g xs))
    by (apply IH; intros y Hy; apply H; right; exact Hy).
  lra.
Qed.

Section AdelicHeights.

  (** Abstract global field / place-family structure:
        - `Place`: finite non-Archimedean places `p` with prime base `pbase p > 1`
        - `Val`: ambient value ring/field (e.g. `C` or `Q`) with `0`, `1`, `*`
        - `arch_norm`: Archimedean norm (multiplicative, `0 < arch_norm H` for `H <> 0`)
        - `pnorm p`: `p`-adic norm at place `p` (multiplicative, nonnegative). *)
  Variable Place : Type.
  Variable pbase : Place -> R.
  Hypothesis Hpbase : forall p, 1 < pbase p.

  Variable arch_norm : R -> R.
  Variable pnorm : Place -> R -> R.

  Hypothesis Harch_pos : forall H, H <> 0 -> 0 < arch_norm H.
  Hypothesis Harch_one : arch_norm 1 = 1.
  Hypothesis Harch_mul : forall a b, arch_norm (a * b) = arch_norm a * arch_norm b.
  Hypothesis Hpnorm_nonneg : forall p x, 0 <= pnorm p x.
  Hypothesis Hpnorm_one : forall p, pnorm p 1 = 1.
  Hypothesis Hpnorm_mul : forall p a b, pnorm p (a * b) = pnorm p a * pnorm p b.

  (** SBP Adelic Height `sbp_height_le c y`:
      There exist a nonzero multiplier `H <> 0` (off the `0` sentinel!),
      an Archimedean log bound `alpha`, and non-negative place exponents `h p >= 0`
      such that:
        1. `arch_norm H <= cval_exp 0 1 alpha`
        2. `pnorm p (H * y p) <= cval_exp 0 1 (h p * ln (pbase p))` (rebased by `ln (pbase p)`)
        3. For every finite list of places `T`, `alpha + sum_{p in T} h p * ln (pbase p) <= c`. *)
  Definition sbp_height_le (c : R) (y : Place -> R) : Prop :=
    exists (H : R) (alpha : R) (h : Place -> R),
      H <> 0 /\
      (forall p, 0 <= h p) /\
      arch_norm H <= cval_exp 0 1 alpha /\
      (forall p, pnorm p (H * y p) <= cval_exp 0 1 (h p * ln (pbase p))) /\
      (forall T : list Place, alpha + Rsum (map (fun p => h p * ln (pbase p)) T) <= c).

  (** 1. Monotonicity of heights. *)
  Theorem sbp_height_mono : forall c c' y y',
    sbp_height_le c y -> c <= c' ->
    (forall p, pnorm p (y' p) <= pnorm p (y p)) ->
    sbp_height_le c' y'.
  Proof.
    intros c c' y y' (H & alpha & h & Hnz & Hh0 & Ha & Hp & Hsum) Hcc Hle.
    exists H, alpha, h. repeat split; try assumption.
    - intros p. rewrite Hpnorm_mul.
      apply Rle_trans with (pnorm p H * pnorm p (y p)).
      + apply Rmult_le_compat_l; [apply Hpnorm_nonneg | apply Hle].
      + rewrite <- Hpnorm_mul. apply Hp.
    - intros T. specialize (Hsum T). lra.
  Qed.

  (** 2. Heights add in products (`cline_add 0 c1 c2 = c1 + c2`)! *)
  Theorem sbp_height_mul : forall c1 c2 y1 y2,
    sbp_height_le c1 y1 -> sbp_height_le c2 y2 ->
    sbp_height_le (cline_add 0 c1 c2) (fun p => y1 p * y2 p).
  Proof.
    intros c1 c2 y1 y2
      (H1 & a1 & h1 & Hnz1 & Hh1 & Ha1 & Hp1 & Hs1)
      (H2 & a2 & h2 & Hnz2 & Hh2 & Ha2 & Hp2 & Hs2).
    exists (H1 * H2), (a1 + a2), (fun p => h1 p + h2 p).
    repeat split.
    - apply Rmult_integral_contrapositive_currified; assumption.
    - intros p. pose proof (Hh1 p). pose proof (Hh2 p). lra.
    - rewrite Harch_mul, !cval_exp_0_1 in *. rewrite exp_plus.
      apply Rmult_le_compat; try (left; apply Harch_pos; assumption); assumption.
    - intros p.
      specialize (Hp1 p). specialize (Hp2 p). rewrite !cval_exp_0_1 in Hp1, Hp2.
      replace (H1 * H2 * (y1 p * y2 p)) with ((H1 * y1 p) * (H2 * y2 p)) by ring.
      rewrite Hpnorm_mul, !cval_exp_0_1.
      replace ((h1 p + h2 p) * ln (pbase p))
        with (h1 p * ln (pbase p) + h2 p * ln (pbase p)) by ring.
      rewrite exp_plus.
      apply Rmult_le_compat; try apply Hpnorm_nonneg; assumption.
    - intros T. unfold cline_add.
      replace (map (fun p => (h1 p + h2 p) * ln (pbase p)) T)
        with (map (fun p => h1 p * ln (pbase p) + h2 p * ln (pbase p)) T)
        by (apply map_ext; intro p; ring).
      rewrite Rsum_map_add.
      specialize (Hs1 T). specialize (Hs2 T). lra.
  Qed.

  (** 3. Constant family `1` has height `0` (via `H = 1`, `alpha = 0`, `h = 0`). *)
  Theorem sbp_height_one : sbp_height_le 0 (fun _ => 1).
  Proof.
    exists 1, 0, (fun _ => 0). repeat split; try lra.
    - intros p. lra.
    - rewrite Harch_one, cval_exp_0_1, exp_0. lra.
    - intros p. rewrite Rmult_1_r, Hpnorm_one, cval_exp_0_1.
      replace (0 * ln (pbase p)) with 0 by ring. rewrite exp_0. lra.
    - intros T.
      assert (Hz : Rsum (map (fun p => 0 * ln (pbase p)) T) = 0).
      { induction T as [| x xs IH]; simpl; [reflexivity | rewrite IH; ring]. }
      rewrite Hz. lra.
  Qed.

  (** 4. Heights scale under powers (`cline_scale 0 (INR n) c`)! *)
  Theorem sbp_height_pow : forall n c y,
    sbp_height_le c y ->
    sbp_height_le (cline_scale 0 (INR n) c) (fun p => pow (y p) n).
  Proof.
    induction n as [| k IH]; intros c y Hy.
    - cbn [pow INR]. unfold cline_scale.
      replace (0 + 0 * (c - 0)) with 0 by ring. exact sbp_height_one.
    - cbn [pow].
      replace (cline_scale 0 (INR (S k)) c)
        with (cline_add 0 c (cline_scale 0 (INR k) c))
        by (unfold cline_scale, cline_add; rewrite S_INR; ring).
      apply sbp_height_mul; [exact Hy | apply IH; exact Hy].
  Qed.

  (** 5. PRODUCT FORMULA NONNEGATIVITY (`nonneg_of_one`):
         If every nonzero `H <> 0` satisfies the global log-product formula on
         some finite support `T` (`ln (arch_norm H) + sum_{p in T} ln (pnorm p H) = 0`,
         with `0 < pnorm p H`), then any height bound `c` for the constant
         family `1` MUST satisfy `0 <= c`! *)
  Theorem sbp_height_nonneg_of_one :
    (forall H, H <> 0 ->
       exists T : list Place,
         (forall p, In p T -> 0 < pnorm p H) /\
         ln (arch_norm H) + Rsum (map (fun p => ln (pnorm p H)) T) = 0) ->
    forall c, sbp_height_le c (fun _ => 1) -> 0 <= c.
  Proof.
    intros Hprod c (H & alpha & h & Hnz & Hh0 & Ha & Hp & Hsum).
    destruct (Hprod H Hnz) as [T [Hpos Hpf]].
    rewrite cval_exp_0_1 in Ha.
    assert (Hla : ln (arch_norm H) <= alpha).
    { rewrite <- (ln_exp alpha).
      destruct Ha as [Hlt | ->]; [left; apply ln_increasing; [apply Harch_pos; exact Hnz | exact Hlt] | right; reflexivity]. }
    assert (Hlp : Rsum (map (fun p => ln (pnorm p H)) T) <=
                  Rsum (map (fun p => h p * ln (pbase p)) T)).
    { apply Rsum_map_le. intros p Hin.
      specialize (Hp p). rewrite Rmult_1_r, cval_exp_0_1 in Hp.
      rewrite <- (ln_exp (h p * ln (pbase p))).
      destruct Hp as [Hlt | ->];
        [left; apply ln_increasing; [apply Hpos; exact Hin | exact Hlt] | right; reflexivity]. }
    specialize (Hsum T). lra.
  Qed.

End AdelicHeights.

(** ========================================================================= *)
(** 3. PRIME-FACTORIZATION LOG-PRODUCT FORMULA (ARCHIMEDEAN + p-ADIC CANCEL)  *)
(** ========================================================================= *)

Fixpoint prod_prime_powers (fs : list (nat * nat)) : R :=
  match fs with
  | nil => 1
  | (p, e) :: rest => pow (INR p) e * prod_prime_powers rest
  end.

Lemma pow_pos_R : forall x n, 0 < x -> 0 < pow x n.
Proof.
  intros x n Hx. induction n as [| k IH]; cbn [pow]; [lra | nra].
Qed.

Lemma ln_pow_R : forall x n, 0 < x -> ln (pow x n) = INR n * ln x.
Proof.
  intros x n Hx. induction n as [| k IH]; cbn [pow].
  - cbn [INR]. rewrite ln_1. ring.
  - rewrite ln_mult by (try exact Hx; apply pow_pos_R; exact Hx).
    rewrite IH, S_INR. ring.
Qed.

(** Exact Log-Product Formula for any factored integer `N = prod (p_i ^ e_i)`:
    `ln N + sum_i (- e_i * ln p_i) = 0`!
    The Archimedean log-magnitude cancels the sum of rebased p-adic valuations
    identically. *)
Theorem sbp_factorization_log_product_formula : forall fs,
  (forall p e, In (p, e) fs -> 0 < INR p) ->
  ln (prod_prime_powers fs) +
    Rsum (map (fun pe => - INR (snd pe) * ln (INR (fst pe))) fs) = 0.
Proof.
  induction fs as [| [p e] rest IH]; intros Hpos.
  - simpl. rewrite ln_1. ring.
  - assert (Hp : 0 < INR p) by (apply (Hpos p e); left; reflexivity).
    assert (Hrest : forall p0 e0, In (p0, e0) rest -> 0 < INR p0)
      by (intros p0 e0 Hin; apply (Hpos p0 e0); right; exact Hin).
    assert (Hpr_pos : 0 < prod_prime_powers rest).
    { clear IH Hpos Hp. induction rest as [| [q f] rs IHr]; simpl; [lra |].
      apply Rmult_lt_0_compat.
      - apply pow_pos_R, (Hrest q f); left; reflexivity.
      - apply IHr; intros p0 e0 Hin; apply (Hrest p0 e0); right; exact Hin. }
    simpl.
    rewrite ln_mult by (try apply pow_pos_R; assumption).
    rewrite ln_pow_R by exact Hp.
    specialize (IH Hrest). lra.
Qed.
