(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * N31_ShtukaLine.v — Pure Shtuka Number Line: Filtered Integer-Matrix
 *   Subspaces, Concrete mod-p Reduction, Frobenius Compatibility & Rank-2
 *   Minor Dimension Theorems.
 *
 *  Built strictly on [Stdlib] + [N12], [N13], [N13a], [N16], [N17a] (ZERO [P*]
 *  imports):
 *    1. Integer matrices, mod-[p] reduction, coefficient-wise Frobenius [p]-th
 *       power, concrete [F_p]-image enumeration & real dimension-like size
 *       ([mat_fp_im_dim]), prefix filtration monotonicity, and concrete
 *       Frobenius compatibility ([mat_frob_preserves_im_dim]).
 *    2. Rank-2 [mat2] exactness, Hadamard bound, and full-dimension theorems
 *       when minors are coprime to [p].
 *
 *  Companion entropy & rational filtered-system cost bound: [N31a_ShtukaEntropyLine].
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [vm_compute],
 *  zero [Classical]. Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import Arith PeanoNat ZArith Znumtheory List Lia Reals Lra Bool.
From SBP Require Import N12_QuadraticLine N13_SignedCFLine N13a_KuttakaSolverLine
                        N15_VonMangoldtLine N16_RadicalLine N17_SiegelPigeonholeLine
                        N17a_LatticeCovolumeLine.
Import ListNotations.

Open Scope R_scope.

(** ========================================================================= *)
(** 1. MATRICES, MOD-p REDUCTION, FROBENIUS p-TH POWER & F_p-IMAGE DIMENSION  *)
(** ========================================================================= *)

Definition vecZ : Type := list Z.
Definition matZ : Type := list vecZ.

Definition vec_red (p : Z) (v : vecZ) : vecZ := map (fun x => (x mod p)%Z) v.
Definition mat_red (p : Z) (M : matZ) : matZ := map (vec_red p) M.
Definition frob_coeff (p a : Z) : Z := Zpow_mod a (Z.to_nat p) p.
Definition vec_frob_pow (p : Z) (v : vecZ) : vecZ := map (frob_coeff p) v.
Definition mat_frob_pow (p : Z) (M : matZ) : matZ := map (vec_frob_pow p) M.

Theorem frob_coeff_eq_mod : forall p a : Z,
  Z.prime p -> frob_coeff p a = (a mod p)%Z.
Proof.
  intros p a Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold frob_coeff. rewrite Zpow_mod_eq_pow, Z2Nat.id by lia.
  apply fermat_pow_p; exact Hp.
Qed.

Theorem mat_frob_pow_red_eq : forall p M,
  Z.prime p -> mat_frob_pow p (mat_red p M) = mat_red p M.
Proof.
  intros p M Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold mat_frob_pow, mat_red, vec_frob_pow, vec_red.
  rewrite map_map. apply map_ext; intro row.
  rewrite map_map. apply map_ext; intro x.
  rewrite frob_coeff_eq_mod by exact Hp. apply Z.mod_mod; lia.
Qed.

Definition vec_zero (n : nat) : vecZ := repeat 0%Z n.

Fixpoint vec_add_mod (p : Z) (u v : vecZ) : vecZ :=
  match u, v with
  | a :: us, b :: vs => ((a + b) mod p)%Z :: vec_add_mod p us vs
  | _, _ => []
  end.

Definition vec_scale_mod (p s : Z) (u : vecZ) : vecZ :=
  map (fun a => ((s * a) mod p)%Z) u.

Fixpoint mat_span_eval (p : Z) (n : nat) (M : matZ) (c : vecZ) : vecZ :=
  match M, c with
  | row :: Ms, s :: cs => vec_add_mod p (vec_scale_mod p s row) (mat_span_eval p n Ms cs)
  | _, _ => vec_zero n
  end.

Lemma vec_frob_pow_zero : forall p n,
  (0 < p)%Z -> Z.prime p -> vec_frob_pow p (vec_zero n) = vec_zero n.
Proof.
  intros p n Hp Hpr. unfold vec_frob_pow, vec_zero.
  induction n as [| n' IH]; simpl; [reflexivity |].
  rewrite frob_coeff_eq_mod, Z.mod_0_l by (try exact Hpr; lia).
  f_equal; exact IH.
Qed.

Lemma vec_frob_pow_add_mod : forall p u v,
  Z.prime p ->
  vec_frob_pow p (vec_add_mod p u v) = vec_add_mod p (vec_frob_pow p u) (vec_frob_pow p v).
Proof.
  intros p u v Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  revert v; induction u as [| a us IH]; intros [| b vs]; simpl; [reflexivity.. |].
  rewrite !frob_coeff_eq_mod by exact Hp.
  rewrite Z.mod_mod, Z.add_mod by lia.
  f_equal; apply IH.
Qed.

Lemma vec_frob_pow_scale_mod : forall p s u,
  Z.prime p ->
  vec_frob_pow p (vec_scale_mod p s u) = vec_scale_mod p (frob_coeff p s) (vec_frob_pow p u).
Proof.
  intros p s u Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold vec_frob_pow, vec_scale_mod; rewrite !map_map; apply map_ext; intro a.
  rewrite !frob_coeff_eq_mod by exact Hp.
  rewrite Z.mod_mod, Z.mul_mod by lia; reflexivity.
Qed.

Theorem mat_span_eval_frob_equivariant : forall p n M c,
  Z.prime p ->
  vec_frob_pow p (mat_span_eval p n M c) =
  mat_span_eval p n (mat_frob_pow p M) (vec_frob_pow p c).
Proof.
  intros p n M c Hp. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  revert c; induction M as [| row Ms IH]; intros [| s cs]; simpl;
    try (apply vec_frob_pow_zero; [lia | exact Hp]).
  rewrite vec_frob_pow_add_mod, vec_frob_pow_scale_mod, IH by exact Hp; reflexivity.
Qed.

Fixpoint fp_box (p : Z) (r : nat) : list vecZ :=
  match r with
  | O => [[]]
  | S r' => flat_map (fun x => map (fun tl => Z.of_nat x :: tl) (fp_box p r'))
                     (seq 0 (Z.to_nat p))
  end.

Lemma flat_map_const_length : forall {A B : Type} (g : A -> list B) (xs : list A) (L : nat),
  (forall x, In x xs -> length (g x) = L) ->
  length (flat_map g xs) = (length xs * L)%nat.
Proof.
  intros A B g xs L Hlen. induction xs as [| x xs' IH]; simpl; [lia |].
  rewrite length_app, (Hlen x ltac:(left; reflexivity)), IH;
    [ring | intros y Hy; apply Hlen; right; exact Hy].
Qed.

Lemma fp_box_length : forall p r,
  (0 < p)%Z -> length (fp_box p r) = ((Z.to_nat p) ^ r)%nat.
Proof.
  intros p r Hp. induction r as [| r' IH]; simpl; [lia |].
  rewrite (flat_map_const_length _ _ (length (fp_box p r'))).
  - rewrite length_seq, IH; reflexivity.
  - intros x _; rewrite length_map; reflexivity.
Qed.

Lemma fp_box_In_iff : forall p r c,
  (0 < p)%Z ->
  (In c (fp_box p r) <-> (length c = r /\ Forall (fun x => (0 <= x < p)%Z) c)).
Proof.
  intros p r c Hp; revert c; induction r as [| r' IH]; intro c; simpl.
  - split.
    + intros [<- | []]; split; [reflexivity | constructor].
    + intros [Hlen _]; destruct c; [left; reflexivity | discriminate].
  - rewrite in_flat_map; split.
    + intros [x [Hx Hin]]. apply in_seq in Hx.
      apply in_map_iff in Hin as [tl [<- Htl]].
      apply IH in Htl as [Hlt Hfa]; split; [simpl; lia | constructor; [lia | exact Hfa]].
    + intros [Hlen Hfa]; destruct c as [| x tl]; [discriminate |].
      inversion Hfa as [| ? ? Hx Htl]; subst.
      exists (Z.to_nat x); split; [apply in_seq; lia |].
      apply in_map_iff; exists tl; split; [rewrite Z2Nat.id by lia; reflexivity |].
      apply IH; split; [simpl in Hlen; lia | exact Htl].
Qed.

Lemma NoDup_flat_map_disj : forall {A B : Type} (g : A -> list B) (xs : list A),
  NoDup xs ->
  (forall x, In x xs -> NoDup (g x)) ->
  (forall x y z, In x xs -> In y xs -> In z (g x) -> In z (g y) -> x = y) ->
  NoDup (flat_map g xs).
Proof.
  intros A B g xs Hnd Hnodup Hdisj. induction xs as [| x xs' IH]; simpl; [constructor |].
  inversion Hnd as [| ? ? Hnin Hnd']; subst.
  apply NoDup_app; [apply Hnodup; left; reflexivity | |].
  - apply IH; [exact Hnd' | intros y Hy; apply Hnodup; right; exact Hy |].
    intros y1 y2 z Hy1 Hy2; apply Hdisj; right; assumption.
  - intros z Hz1 Hz2. apply in_flat_map in Hz2 as [y [Hy Hzy]].
    pose proof (Hdisj x y z ltac:(left; reflexivity) ltac:(right; exact Hy) Hz1 Hzy) as ->.
    contradiction.
Qed.

Lemma fp_box_NoDup : forall p r,
  NoDup (fp_box p r).
Proof.
  intros p r; induction r as [| r' IH]; simpl.
  - constructor; [intros [] | constructor].
  - apply NoDup_flat_map_disj; [apply seq_NoDup | |].
    + intros x _; apply NoDup_map_on; [exact IH | intros t1 t2 _ _ Heq; inversion Heq; reflexivity].
    + intros x y z _ _ H1 H2.
      apply in_map_iff in H1 as [t1 [E1 _]]; apply in_map_iff in H2 as [t2 [E2 _]].
      rewrite <- E1 in E2; inversion E2; lia.
Qed.

Fixpoint mem_vecZ (v : vecZ) (l : list vecZ) : bool :=
  match l with
  | [] => false
  | w :: tl => if list_eq_dec Z.eq_dec v w then true else mem_vecZ v tl
  end.

Lemma mem_vecZ_true_iff : forall v l, mem_vecZ v l = true <-> In v l.
Proof.
  intros v l; induction l as [| w tl IH]; simpl; [split; [discriminate | intros []] |].
  destruct (list_eq_dec Z.eq_dec v w) as [-> | Hne]; [split; [left; reflexivity | auto] |].
  rewrite IH; split; [right; assumption | intros [-> | Hin]; [contradiction | exact Hin]].
Qed.

Fixpoint nodup_vecZ (l : list vecZ) : list vecZ :=
  match l with
  | [] => []
  | v :: tl => if mem_vecZ v tl then nodup_vecZ tl else v :: nodup_vecZ tl
  end.

Lemma nodup_vecZ_In : forall v l, In v (nodup_vecZ l) <-> In v l.
Proof.
  intros v l; induction l as [| w tl IH]; simpl; [reflexivity |].
  destruct (mem_vecZ w tl) eqn:Hm; simpl; rewrite IH.
  - apply mem_vecZ_true_iff in Hm; split; [right; assumption | intros [-> | Hin]; assumption].
  - reflexivity.
Qed.

Lemma nodup_vecZ_NoDup : forall l, NoDup (nodup_vecZ l).
Proof.
  induction l as [| w tl IH]; simpl; [constructor |].
  destruct (mem_vecZ w tl) eqn:Hm; [exact IH |].
  constructor; [rewrite nodup_vecZ_In; intro Hin; apply mem_vecZ_true_iff in Hin; congruence | exact IH].
Qed.

Lemma nodup_vecZ_length_le : forall l, (length (nodup_vecZ l) <= length l)%nat.
Proof.
  induction l as [| w tl IH]; simpl; [lia |].
  destruct (mem_vecZ w tl); simpl; lia.
Qed.

Lemma nodup_vecZ_nonempty : forall l, l <> [] -> (1 <= length (nodup_vecZ l))%nat.
Proof.
  intros [| v tl] Hne; [contradiction |].
  assert (Hin : In v (nodup_vecZ (v :: tl))) by (rewrite nodup_vecZ_In; left; reflexivity).
  destruct (nodup_vecZ (v :: tl)) as [| ? ?]; [inversion Hin | simpl; lia].
Qed.

Lemma nodup_vecZ_map_inj : forall {A : Type} (f : A -> vecZ) (l : list A),
  NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  length (nodup_vecZ (map f l)) = length l.
Proof.
  intros A f l Hnd Hinj; pose proof (NoDup_map_on f l Hnd Hinj) as Hndm.
  rewrite <- (length_map f l); revert Hndm; generalize (map f l) as m; intros m Hndm'; clear Hnd Hinj.
  induction m as [| v tl IH]; simpl; [reflexivity |].
  inversion Hndm' as [| ? ? Hnin Hnd']; subst.
  destruct (mem_vecZ v tl) eqn:Hm; [apply mem_vecZ_true_iff in Hm; contradiction |].
  simpl; f_equal; exact (IH Hnd').
Qed.

Definition mat_fp_image (p : Z) (n : nat) (M : matZ) : list vecZ :=
  nodup_vecZ (map (mat_span_eval p n M) (fp_box p (length M))).

Definition mat_fp_image_size (p : Z) (n : nat) (M : matZ) : nat :=
  length (mat_fp_image p n M).

Definition mat_fp_im_dim (p : Z) (n : nat) (M : matZ) : R :=
  ln (INR (mat_fp_image_size p n M)) / ln (INR (Z.to_nat p)).

Lemma ln_prime_pos : forall p : Z, Z.prime p -> 0 < ln (INR (Z.to_nat p)).
Proof.
  intros p Hp; pose proof (Z.prime_ge_2 p Hp); rewrite <- ln_1; apply ln_increasing;
    [lra | replace 1 with (INR 1) by reflexivity; apply lt_INR; lia].
Qed.

Theorem mat_fp_im_dim_bounds : forall p n M,
  Z.prime p ->
  0 <= mat_fp_im_dim p n M <= INR (length M).
Proof.
  intros p n M Hp; pose proof (Z.prime_ge_2 p Hp) as Hp2; pose proof (ln_prime_pos p Hp) as Hlnp.
  unfold mat_fp_im_dim, mat_fp_image_size, mat_fp_image.
  assert (HpR : 2 <= INR (Z.to_nat p))
    by (replace 2 with (INR 2) by (cbn [INR]; ring); apply le_INR; lia).
  assert (Hlen1 : (1 <= length (nodup_vecZ (map (mat_span_eval p n M) (fp_box p (length M)))))%nat).
  { apply nodup_vecZ_nonempty; destruct (fp_box p (length M)) eqn:Eb.
    - pose proof (fp_box_length p (length M) ltac:(lia)); rewrite Eb in H; simpl in H;
        pose proof (Nat.pow_nonzero (Z.to_nat p) (length M) ltac:(lia)); lia.
    - discriminate. }
  assert (Hlen2 : (length (nodup_vecZ (map (mat_span_eval p n M) (fp_box p (length M))))
                   <= Z.to_nat p ^ length M)%nat).
  { eapply Nat.le_trans; [apply nodup_vecZ_length_le |].
    rewrite length_map, fp_box_length by lia; lia. }
  split.
  - unfold Rdiv; apply Rmult_le_pos; [| left; apply Rinv_0_lt_compat; exact Hlnp].
    rewrite <- ln_1; apply ln_le_compat; [lra | replace 1 with (INR 1) by reflexivity; apply le_INR; exact Hlen1].
  - apply (Rmult_le_reg_r (ln (INR (Z.to_nat p)))); [exact Hlnp |].
    unfold Rdiv; rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
    assert (Hln_pow : INR (length M) * ln (INR (Z.to_nat p)) = ln (INR (Z.to_nat p ^ length M))).
    { rewrite pow_INR; clear - HpR; induction (length M) as [| k IH];
        [cbn [pow INR]; rewrite ln_1; ring |
         replace (INR (Z.to_nat p) ^ S k) with (INR (Z.to_nat p) * INR (Z.to_nat p) ^ k) by reflexivity;
         rewrite S_INR, ln_mult, <- IH; [ring | lra | apply pow_lt; lra]]. }
    rewrite Hln_pow; apply ln_le_compat; [apply lt_0_INR; lia | apply le_INR; exact Hlen2].
Qed.

Lemma mat_span_eval_zero_coeffs : forall p n M,
  (0 < p)%Z -> Forall (fun row => length row = n) M ->
  mat_span_eval p n M (repeat 0%Z (length M)) = vec_zero n.
Proof.
  intros p n M Hp Hfa. induction Hfa as [| row Ms Hrow HMs IH]; simpl; [reflexivity |].
  rewrite IH; clear HMs IH; revert n Hrow; induction row as [| a tl IH]; intros [| n'] Hrow;
    simpl in *; try discriminate; [reflexivity |].
  rewrite !Z.mod_0_l by lia.
  cbn [vec_zero repeat]; f_equal; change (repeat 0%Z n') with (vec_zero n'); exact (IH n' ltac:(lia)).
Qed.

Lemma mat_span_eval_pad_zero : forall p n M1 M2 c1,
  (0 < p)%Z -> length c1 = length M1 ->
  Forall (fun row => length row = n) M2 ->
  mat_span_eval p n (M1 ++ M2) (c1 ++ repeat 0%Z (length M2)) = mat_span_eval p n M1 c1.
Proof.
  intros p n M1 M2 c1 Hp Hlen HM2. revert c1 Hlen.
  induction M1 as [| row M1' IH]; intros [| s c1'] Hlen; simpl in *; try discriminate.
  - apply mat_span_eval_zero_coeffs; assumption.
  - rewrite (IH c1' ltac:(lia)); reflexivity.
Qed.

Theorem mat_fp_im_dim_prefix_mono : forall p n M r1 r2,
  Z.prime p ->
  Forall (fun row => length row = n) M ->
  (r1 <= r2 <= length M)%nat ->
  mat_fp_im_dim p n (mat_red p (firstn r1 M)) <=
  mat_fp_im_dim p n (mat_red p (firstn r2 M)).
Proof.
  intros p n M r1 r2 Hp Hfa Hr; pose proof (Z.prime_ge_2 p Hp) as Hp2; pose proof (ln_prime_pos p Hp) as Hlnp.
  unfold mat_fp_im_dim, mat_fp_image_size, mat_fp_image.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hlnp |].
  assert (Hlen1 : length (mat_red p (firstn r1 M)) = r1) by (unfold mat_red; rewrite length_map, length_firstn; lia).
  assert (Hlen2 : length (mat_red p (firstn r2 M)) = r2) by (unfold mat_red; rewrite length_map, length_firstn; lia).
  assert (Hsplit : mat_red p (firstn r2 M) =
                   mat_red p (firstn r1 M) ++ mat_red p (firstn (r2 - r1) (skipn r1 M))).
  { unfold mat_red; rewrite <- map_app; f_equal.
    replace r2 with (r1 + (r2 - r1))%nat at 1 by lia.
    rewrite <- (firstn_skipn r1 M) at 1.
    rewrite firstn_app, length_firstn; replace (Nat.min r1 (length M)) with r1 by lia;
      replace (r1 + (r2 - r1) - r1)%nat with (r2 - r1)%nat by lia;
      rewrite firstn_all2 by (rewrite length_firstn; lia); reflexivity. }
  assert (Hfa_tail : Forall (fun row => length row = n) (mat_red p (firstn (r2 - r1) (skipn r1 M)))).
  { unfold mat_red; rewrite Forall_map, Forall_forall; intros row Hin.
    assert (H1 : forall k (xs : matZ) z, In z (firstn k xs) -> In z xs)
      by (induction k; intros [| y ys] z Hz; simpl in *; try contradiction; auto; destruct Hz; [left; exact H | right; eauto]).
    assert (H2 : forall k (xs : matZ) z, In z (skipn k xs) -> In z xs)
      by (induction k; intros [| y ys] z Hz; simpl in *; try contradiction; auto; right; eauto).
    unfold vec_red; rewrite length_map; exact (proj1 (Forall_forall _ M) Hfa _ (H2 _ _ _ (H1 _ _ _ Hin))). }
  assert (Hsub : incl (nodup_vecZ (map (mat_span_eval p n (mat_red p (firstn r1 M)))
                                      (fp_box p (length (mat_red p (firstn r1 M))))))
                      (nodup_vecZ (map (mat_span_eval p n (mat_red p (firstn r2 M)))
                                      (fp_box p (length (mat_red p (firstn r2 M))))))).
  { intros v Hv. rewrite nodup_vecZ_In in Hv |- *; apply in_map_iff in Hv as [c [<- Hc]].
    rewrite Hlen1 in Hc; apply (fp_box_In_iff p r1 c ltac:(lia)) in Hc as [Hlc Hfac].
    set (tl := mat_red p (firstn (r2 - r1) (skipn r1 M)));
      assert (Hlt : length tl = (r2 - r1)%nat)
        by (unfold tl, mat_red; rewrite length_map, length_firstn, length_skipn; lia).
    apply in_map_iff; exists (c ++ repeat 0%Z (length tl)); split.
    - rewrite Hsplit; apply mat_span_eval_pad_zero; [lia | unfold mat_red; rewrite length_map, length_firstn; lia | exact Hfa_tail].
    - rewrite Hlen2; apply (fp_box_In_iff p r2 _ ltac:(lia)); split.
      + rewrite length_app, repeat_length; lia.
      + apply Forall_app; split; [exact Hfac | clear - Hp2; induction (length tl); constructor; [lia | assumption]]. }
  assert (Hne : (1 <= length (nodup_vecZ (map (mat_span_eval p n (mat_red p (firstn r1 M)))
                                              (fp_box p (length (mat_red p (firstn r1 M)))))))%nat).
  { apply nodup_vecZ_nonempty; rewrite Hlen1; destruct (fp_box p r1) eqn:Eb;
      [pose proof (fp_box_length p r1 ltac:(lia)); rewrite Eb in H; simpl in H;
       pose proof (Nat.pow_nonzero (Z.to_nat p) r1 ltac:(lia)); lia | discriminate]. }
  apply ln_le_compat; [apply lt_0_INR; lia |].
  apply le_INR, NoDup_incl_length; [apply nodup_vecZ_NoDup | exact Hsub].
Qed.

Theorem mat_frob_preserves_im_dim : forall p n M,
  Z.prime p ->
  mat_frob_pow p (mat_red p M) = mat_red p M /\
  mat_fp_image p n (mat_frob_pow p (mat_red p M)) = mat_fp_image p n (mat_red p M) /\
  mat_fp_image_size p n (mat_frob_pow p (mat_red p M)) = mat_fp_image_size p n (mat_red p M) /\
  mat_fp_im_dim p n (mat_frob_pow p (mat_red p M)) = mat_fp_im_dim p n (mat_red p M).
Proof.
  intros p n M Hp.
  pose proof (mat_frob_pow_red_eq p M Hp) as Heq.
  rewrite Heq; repeat split; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. RANK-2 MATRICES: HADAMARD BOUND, FULL-IMAGE DIMENSION & DIVISIBILITY   *)
(** ========================================================================= *)

Definition mat2_to_matZ (A : mat2) : matZ :=
  [[m11 A; m12 A]; [m21 A; m22 A]].

Definition mat2_frob_norm_sq (A : mat2) : Z :=
  (m11 A * m11 A + m12 A * m12 A + m21 A * m21 A + m22 A * m22 A)%Z.

Theorem mat2_hadamard_det_bound : forall A : mat2,
  (2 * Z.abs (mat2_det A) <= mat2_frob_norm_sq A)%Z.
Proof.
  intros [a b c d]; unfold mat2_det, mat2_frob_norm_sq; cbn [m11 m12 m21 m22];
    assert (Hsq : forall z : Z, (0 <= z * z)%Z) by nia;
    destruct (Z.abs_spec (a * d - b * c)) as [[_ ->] | [_ ->]];
    [pose proof (Hsq (a - d)%Z); pose proof (Hsq (b + c)%Z) | pose proof (Hsq (a + d)%Z); pose proof (Hsq (b - c)%Z)]; lia.
Qed.

Lemma fp_mod_diff_mul_zero : forall p s1 s2 a : Z,
  Z.prime p -> (0 <= s1 < p)%Z -> (0 <= s2 < p)%Z -> (a mod p <> 0)%Z ->
  (((s1 - s2) * a) mod p = 0)%Z -> s1 = s2.
Proof.
  intros p s1 s2 a Hp Hs1 Hs2 Ha Heq. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  apply Z.mod_divide in Heq; [| lia].
  destruct (proj1 (Z.divide_prime_mul (s1 - s2) a p Hp) Heq) as [[k Hk] | Ha_div];
    [destruct (Z.eq_dec k 0) as [-> | Hknz]; [lia | rewrite Hk in *; assert (p <= Z.abs (k * p))%Z by (rewrite Z.abs_mul; nia); lia]
    | apply Z.mod_divide in Ha_div; lia].
Qed.

Theorem mat2_row1_coprime_im_dim : forall p A,
  Z.prime p ->
  ((m11 A mod p <> 0)%Z \/ (m12 A mod p <> 0)%Z) ->
  mat_fp_image_size p 2 (mat_red p (firstn 1 (mat2_to_matZ A))) = Z.to_nat p /\
  mat_fp_im_dim p 2 (mat_red p (firstn 1 (mat2_to_matZ A))) = 1.
Proof.
  intros p [a b c d] Hp Hne. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold mat2_to_matZ; cbn [firstn m11 m12] in *.
  assert (Hsz : mat_fp_image_size p 2 (mat_red p [[a; b]]) = Z.to_nat p).
  { unfold mat_fp_image_size, mat_fp_image. cbn [length].
    rewrite nodup_vecZ_map_inj.
    - rewrite fp_box_length, Nat.pow_1_r by lia; reflexivity.
    - apply fp_box_NoDup.
    - intros x y Hx Hy Heq.
      apply (fp_box_In_iff p 1 x ltac:(lia)) in Hx as [Hxlen Hxfa].
      apply (fp_box_In_iff p 1 y ltac:(lia)) in Hy as [Hylen Hyfa].
      destruct x as [| s1 []], y as [| s2 []]; simpl in Hxlen, Hylen; try discriminate.
      inversion Hxfa as [| ? ? Hs1 _]; subst; inversion Hyfa as [| ? ? Hs2 _]; subst.
      cbn [mat_red vec_red map mat_span_eval vec_scale_mod vec_add_mod vec_zero repeat] in Heq.
      inversion Heq as [[E1 E2]]; clear Heq.
      rewrite !Z.add_0_r, !Z.mod_mod, !Z.mul_mod_idemp_r in E1, E2 by lia.
      destruct Hne as [Ha | Hb];
        [rewrite (fp_mod_diff_mul_zero p s1 s2 a Hp Hs1 Hs2 Ha
                    ltac:(rewrite Z.mul_sub_distr_r, Zminus_mod, E1, Z.sub_diag, Z.mod_0_l by lia; reflexivity))
        | rewrite (fp_mod_diff_mul_zero p s1 s2 b Hp Hs1 Hs2 Hb
                    ltac:(rewrite Z.mul_sub_distr_r, Zminus_mod, E2, Z.sub_diag, Z.mod_0_l by lia; reflexivity))];
        reflexivity. }
  split; [exact Hsz |].
  pose proof (ln_prime_pos p Hp) as Hln.
  transitivity (ln (INR (Z.to_nat p)) / ln (INR (Z.to_nat p)));
    [unfold mat_fp_im_dim; do 3 f_equal; exact Hsz | field; lra].
Qed.

Theorem mat2_det_coprime_full_im_dim : forall p A,
  Z.prime p ->
  (mat2_det A mod p <> 0)%Z ->
  mat_fp_image_size p 2 (mat_red p (mat2_to_matZ A)) = (Z.to_nat p ^ 2)%nat /\
  mat_fp_im_dim p 2 (mat_red p (mat2_to_matZ A)) = 2.
Proof.
  intros p [a b c d] Hp Hdet. pose proof (Z.prime_ge_2 p Hp) as Hp2.
  unfold mat2_det in Hdet; cbn [m11 m12 m21 m22] in Hdet.
  assert (Hsz : mat_fp_image_size p 2 (mat_red p (mat2_to_matZ (mk_mat2 a b c d))) = (Z.to_nat p ^ 2)%nat).
  { unfold mat_fp_image_size, mat_fp_image, mat2_to_matZ; cbn [length m11 m12 m21 m22].
    rewrite nodup_vecZ_map_inj.
    - rewrite fp_box_length by lia; reflexivity.
    - apply fp_box_NoDup.
    - intros x y Hx Hy Heq.
      apply (fp_box_In_iff p 2 x ltac:(lia)) in Hx as [Hxlen Hxfa].
      apply (fp_box_In_iff p 2 y ltac:(lia)) in Hy as [Hylen Hyfa].
      destruct x as [| s1 [| t1 []]], y as [| s2 [| t2 []]]; simpl in Hxlen, Hylen; try discriminate.
      inversion Hxfa as [| ? ? Hs1 Htx]; subst; inversion Htx as [| ? ? Ht1 _]; subst.
      inversion Hyfa as [| ? ? Hs2 Hty]; subst; inversion Hty as [| ? ? Ht2 _]; subst.
      cbn [mat_red vec_red map mat_span_eval vec_scale_mod vec_add_mod vec_zero repeat] in Heq.
      inversion Heq as [[E1 E2]]; clear Heq.
      rewrite !Z.add_0_r, !Z.mod_mod, !Z.mul_mod_idemp_r, <- !Z.add_mod in E1, E2 by lia.
      assert (K1 : (((s1 - s2) * a + (t1 - t2) * c) mod p = 0)%Z)
        by (replace ((s1 - s2) * a + (t1 - t2) * c)%Z with ((s1 * a + t1 * c) - (s2 * a + t2 * c))%Z by ring;
            rewrite Zminus_mod, E1, Z.sub_diag, Z.mod_0_l by lia; reflexivity).
      assert (K2 : (((s1 - s2) * b + (t1 - t2) * d) mod p = 0)%Z)
        by (replace ((s1 - s2) * b + (t1 - t2) * d)%Z with ((s1 * b + t1 * d) - (s2 * b + t2 * d))%Z by ring;
            rewrite Zminus_mod, E2, Z.sub_diag, Z.mod_0_l by lia; reflexivity).
      assert (Es : (((s1 - s2) * (a * d - b * c)) mod p = 0)%Z)
        by (replace ((s1 - s2) * (a * d - b * c))%Z
              with (d * ((s1 - s2) * a + (t1 - t2) * c) - c * ((s1 - s2) * b + (t1 - t2) * d))%Z by ring;
            rewrite Zminus_mod, (Z.mul_mod d), K1, (Z.mul_mod c), K2, !Z.mul_0_r, !Z.mod_0_l by lia; reflexivity).
      assert (Et : (((t1 - t2) * (a * d - b * c)) mod p = 0)%Z)
        by (replace ((t1 - t2) * (a * d - b * c))%Z
              with (a * ((s1 - s2) * b + (t1 - t2) * d) - b * ((s1 - s2) * a + (t1 - t2) * c))%Z by ring;
            rewrite Zminus_mod, (Z.mul_mod a), K2, (Z.mul_mod b), K1, !Z.mul_0_r, !Z.mod_0_l by lia; reflexivity).
      rewrite (fp_mod_diff_mul_zero p s1 s2 (a * d - b * c) Hp Hs1 Hs2 Hdet Es).
      rewrite (fp_mod_diff_mul_zero p t1 t2 (a * d - b * c) Hp Ht1 Ht2 Hdet Et); reflexivity. }
  split; [exact Hsz |].
  pose proof (ln_prime_pos p Hp) as Hln.
  transitivity (ln (INR (Z.to_nat p ^ 2)%nat) / ln (INR (Z.to_nat p)));
    [unfold mat_fp_im_dim; do 3 f_equal; exact Hsz |
     cbn [Nat.pow]; rewrite Nat.mul_1_r, mult_INR, ln_mult; [field; lra | apply lt_0_INR; lia | apply lt_0_INR; lia]].
Qed.
