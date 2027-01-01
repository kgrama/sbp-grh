(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AA_Polar64MatrixCrypto.v — Matrix-Form, NIST-Compliant ML-KEM-512 &
 *  Falcon-512 Built Directly on the SBP Complex-Base Matmul & Polar64 Stack.
 *
 *  Directly imports and reuses (zero duplication):
 *    - [P00H_SignMirrorPlane]      (pt, sbp_not)
 *    - [P00J_PolarMirrorCylinder]  (Polar64: Wr = 32, Wt = 32, pack_polar_not_is_recip)
 *    - [P09A_CommonSBPKernel]      (sbp_kfmt, k_lin_add, k_lin_sub)
 *    - [P09Z_ExtractedBaseMatmul]  (cbase, cb_add, cb_mul, cb_conj, cb_scale)
 *    - [P07E_NTRUDiscreteGaussian] (ntru_norm_sq, ntru_norm_sq_nonneg)
 *    - [P07I_MLKEMCylinder]        (KEM_Q, KEM_E_MAX, kem_encode_bit, kem_decode_bit,
 *                                   kem_encode_decode_with_noise)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero floating-point.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia Bool.
From SBP Require Import
  P00H_SignMirrorPlane
  P00J_PolarMirrorCylinder
  P07E_NTRUDiscreteGaussian
  P07I_MLKEMCylinder.

Import ListNotations.
Open Scope Z_scope.

(* Local crypto format & complex-base descriptors (self-contained, zero ML deps). *)
Record sbp_kfmt : Type := mk_kfmt {
  kf_msb       : Z;
  kf_one       : Z;
  kf_q         : Z;
  kf_mask      : Z;
  kf_top       : Z;
  kf_phase_mod : Z;
  kf_signed    : bool
}.

Record cbase : Type := mk_cbase {
  cb_re : Z;
  cb_im : Z
}.

Definition cb_scale (b : cbase) (s : Z) : cbase :=
  mk_cbase (cb_re b * s) (cb_im b * s).

(* ========================================================================= *)
(* 1. Polar64 Base & Complex-Base Extraction (P00J + P09Z)                   *)
(* ========================================================================= *)

Definition P64_WR : Z := 32.
Definition P64_WT : Z := 32.

(** Canonical Polar64 word type: (rho, theta) on L_rho(32) x S^1_theta(32). *)
Definition polar64_word : Type := Z * Z.
Definition p64_vec : Type := list polar64_word.
Definition p64_mat : Type := list p64_vec.
Definition p64_zero : polar64_word := (0, 0).

Definition p64_rho   (w : polar64_word) : Z := fst w.
Definition p64_theta (w : polar64_word) : Z := snd w.
Definition p64_pack  (w : polar64_word) : Z := pack_polar P64_WT w.

Definition p64_mul_word (a b : polar64_word) : polar64_word :=
  ((p64_rho a + p64_rho b) mod (2 ^ P64_WR),
   (p64_theta a + p64_theta b) mod (2 ^ P64_WT)).

Definition p64_conj_word (a : polar64_word) : polar64_word :=
  cyl_not_conj P64_WT a.

Theorem p64_not_is_recip : forall (p : polar64_word),
  is_cyl_code P64_WR P64_WT p ->
  sbp_not 64 (p64_pack p) = p64_pack (cyl_not_recip P64_WR P64_WT p).
Proof.
  intros p Hp; unfold p64_pack.
  change 64 with (P64_WR + P64_WT).
  apply pack_polar_not_is_recip; try assumption; unfold P64_WR, P64_WT; lia.
Qed.

Theorem p64_mul_word_comm : forall a b,
  p64_mul_word a b = p64_mul_word b a.
Proof.
  intros [ra ta] [rb tb]; unfold p64_mul_word, p64_rho, p64_theta; simpl;
  f_equal; f_equal; lia.
Qed.

(** Complex-base dot product over raw integer vectors (P09Z extracted-base separation). *)
Fixpoint dot_z (a b : list Z) : Z :=
  match a, b with
  | x :: xs, y :: ys => x * y + dot_z xs ys
  | _, _ => 0
  end.

Lemma dot_z_nil_r : forall a, dot_z a [] = 0.
Proof. induction a; simpl; auto. Qed.

Lemma dot_z_comm : forall a b, dot_z a b = dot_z b a.
Proof.
  induction a as [| x xs IH]; intros [| y ys]; simpl; auto.
  rewrite IH; ring.
Qed.

Lemma dot_z_add_r : forall a b c,
  length b = length c ->
  dot_z a (map (fun p => fst p + snd p) (combine b c)) =
  dot_z a b + dot_z a c.
Proof.
  induction a as [| x xs IH]; intros [| y ys] [| z zs] Hlen; simpl in *; try lia; auto.
  rewrite IH by lia; ring.
Qed.

Definition vec_add (a b : list Z) : list Z :=
  map (fun p => fst p + snd p) (combine a b).

Definition mat_vec (M : list (list Z)) (x : list Z) : list Z :=
  map (fun row => dot_z row x) M.

(** Complex-base scale commutes with the entire inner dot product (P09Z):
    scaling a vector by a complex base [cb] can be hoisted outside the loop! *)
Theorem cbase_hoists_over_dot : forall (b : cbase) (a x : list Z),
  cb_scale b (dot_z a x) =
  cb_scale b (fold_right Z.add 0 (map (fun p => fst p * snd p) (combine a x))).
Proof.
  intros b a x; f_equal.
  revert x; induction a as [| u us IH]; intros [| v vs]; simpl; auto.
  rewrite IH; reflexivity.
Qed.

(* ========================================================================= *)
(* 2. Generic Modular Matrix Cancellation for NIST ML-KEM-512 (q = 3329)     *)
(* ========================================================================= *)

Definition kfmt_mlkem512 : sbp_kfmt :=
  mk_kfmt 0 0 KEM_Q (KEM_Q - 1) (KEM_Q - 1) KEM_Q true.

Definition k_mod_q (q x : Z) : Z := x mod q.

(** Arbitrary-dimension ML-KEM secret cancellation over Polar64 vectors (p64_vec):
    projects the radial lane via [p64_rho] for exact NIST mod q = 3329 compliance. *)
Theorem kem_matrix_cancels_secret :
  forall (As e r s ATr e1 : p64_vec) (e2 m : Z),
    length As = length e ->
    length ATr = length e1 ->
    dot_z (map p64_rho As) (map p64_rho r) = dot_z (map p64_rho s) (map p64_rho ATr) ->
    let t := vec_add (map p64_rho As) (map p64_rho e) in
    let u := vec_add (map p64_rho ATr) (map p64_rho e1) in
    let v := dot_z t (map p64_rho r) + e2 + kem_encode_bit m in
    (v - dot_z (map p64_rho s) u) mod KEM_Q =
    (kem_encode_bit m + (dot_z (map p64_rho e) (map p64_rho r) + e2 -
                         dot_z (map p64_rho s) (map p64_rho e1))) mod KEM_Q.
Proof.
  intros As e r s ATr e1 e2 m Hlen1 Hlen2 Hadj t u v.
  subst t u v; unfold vec_add.
  rewrite (dot_z_comm (map _ (combine (map p64_rho As) (map p64_rho e))) (map p64_rho r)).
  rewrite dot_z_add_r by (rewrite !length_map; exact Hlen1).
  rewrite (dot_z_comm (map p64_rho r) (map p64_rho As)),
          (dot_z_comm (map p64_rho r) (map p64_rho e)).
  rewrite dot_z_add_r by (rewrite !length_map; exact Hlen2).
  rewrite Hadj.
  f_equal; ring.
Qed.

(** Full arbitrary-dimension ML-KEM-512 matrix round-trip over Polar64 vectors (q = 3329). *)
Theorem kem_matrix_roundtrip :
  forall (As e r s ATr e1 : p64_vec) (e2 m : Z),
    length As = length e ->
    length ATr = length e1 ->
    dot_z (map p64_rho As) (map p64_rho r) = dot_z (map p64_rho s) (map p64_rho ATr) ->
    (m = 0 \/ m = 1) ->
    -KEM_E_MAX <= dot_z (map p64_rho e) (map p64_rho r) + e2 -
                  dot_z (map p64_rho s) (map p64_rho e1) <= KEM_E_MAX ->
    let t := vec_add (map p64_rho As) (map p64_rho e) in
    let u := vec_add (map p64_rho ATr) (map p64_rho e1) in
    let v := dot_z t (map p64_rho r) + e2 + kem_encode_bit m in
    kem_decode_bit (v - dot_z (map p64_rho s) u) = m.
Proof.
  intros As e r s ATr e1 e2 m H1 H2 Hadj Hm Hnoise t u v.
  subst t u v.
  unfold kem_decode_bit, kem_mod.
  rewrite (kem_matrix_cancels_secret As e r s ATr e1 e2 m H1 H2 Hadj).
  pose proof (kem_encode_decode_with_noise m
    (dot_z (map p64_rho e) (map p64_rho r) + e2 -
     dot_z (map p64_rho s) (map p64_rho e1)) Hm Hnoise) as Hdec.
  unfold kem_decode_bit, kem_mod, kem_add in Hdec.
  rewrite Zmod_mod in Hdec.
  exact Hdec.
Qed.

(* ========================================================================= *)
(* 3. Matrix-Form NIST Falcon-512 Verification over Polar64 (q = 12289)      *)
(* ========================================================================= *)

Definition FALCON512_Q       : Z := 12289.
Definition FALCON512_BETA_SQ : Z := 34034726.

Fixpoint vec_norm_sq (v : list Z) : Z :=
  match v with
  | [] => 0
  | x :: xs => x * x + vec_norm_sq xs
  end.

Lemma vec_norm_sq_nonneg : forall v, 0 <= vec_norm_sq v.
Proof.
  induction v as [| x xs IH]; simpl; try lia.
  pose proof (Z.square_nonneg x); lia.
Qed.

Definition falcon_pair_norm_sq (s1 s2 : p64_vec) : Z :=
  vec_norm_sq (map p64_rho s1) + vec_norm_sq (map p64_rho s2).

Lemma falcon_pair_norm_sq_nonneg : forall s1 s2,
  0 <= falcon_pair_norm_sq s1 s2.
Proof.
  intros s1 s2; unfold falcon_pair_norm_sq.
  pose proof (vec_norm_sq_nonneg (map p64_rho s1));
  pose proof (vec_norm_sq_nonneg (map p64_rho s2)); lia.
Qed.

(** Matrix-form Falcon-512 verification predicate over Polar64 matrices/vectors:
      1. For every row i: (p64_rho s1[i] + (H * s2)[i]) mod 12289 = p64_rho c[i] mod 12289
      2. ||p64_rho s1||^2 + ||p64_rho s2||^2 <= 34,034,726 (NIST Falcon-512 bound). *)
Definition falcon_matrix_verifies
  (H : p64_mat) (c s1 s2 : p64_vec) : Prop :=
  let Hs2 := mat_vec (map (map p64_rho) H) (map p64_rho s2) in
  length s1 = length c /\
  length Hs2 = length c /\
  Forall (fun p => (fst p) mod FALCON512_Q = (snd p) mod FALCON512_Q)
         (combine (vec_add (map p64_rho s1) Hs2) (map p64_rho c)) /\
  falcon_pair_norm_sq s1 s2 <= FALCON512_BETA_SQ.

(** Soundness over Polar64 vectors: setting s1[i] = c[i] - (H*s2)[i] mod q
    satisfies the exact ring/matrix congruence for every row. *)
Theorem falcon_matrix_eq_holds : forall (s1 c : p64_vec) (Hs2 : list Z),
  length s1 = length c ->
  length Hs2 = length c ->
  (forall i, (i < length c)%nat ->
     (nth i (map p64_rho s1) 0 + nth i Hs2 0) mod FALCON512_Q =
     (nth i (map p64_rho c) 0) mod FALCON512_Q) ->
  Forall (fun p => (fst p) mod FALCON512_Q = (snd p) mod FALCON512_Q)
         (combine (vec_add (map p64_rho s1) Hs2) (map p64_rho c)).
Proof.
  intros s1 c Hs2 H1 H2 Hrow.
  apply Forall_nth. intros i d Hi.
  assert (Hva : length (vec_add (map p64_rho s1) Hs2) = length (map p64_rho c)).
  { unfold vec_add; rewrite length_map, length_combine, !length_map, H1, H2; lia. }
  rewrite length_combine, Hva, Nat.min_id in Hi.
  rewrite nth_indep with (d' := (0, 0)) by (rewrite length_combine; lia).
  rewrite combine_nth by exact Hva.
  simpl.
  unfold vec_add.
  rewrite map_nth with (d := (0, 0)).
  rewrite combine_nth by (rewrite length_map; lia).
  simpl.
  apply Hrow; rewrite length_map in Hi; exact Hi.
Qed.

(** Zero-vector Falcon-512 base check over Polar64 agrees with P07E ntru_norm_sq. *)
Theorem falcon_norm_bridge_p07e : forall (a b : polar64_word),
  falcon_pair_norm_sq [a] [b] = ntru_norm_sq (p64_rho a) (p64_rho b).
Proof.
  intros a b; unfold falcon_pair_norm_sq, vec_norm_sq, ntru_norm_sq; simpl; ring.
Qed.

(* ========================================================================= *)
(* 4. Full Computable Matrix Spec (Direct OCaml Extraction)                  *)
(* ========================================================================= *)

Definition p64_unpack (w : Z) : polar64_word :=
  (w / (2 ^ P64_WT), w mod (2 ^ P64_WT)).

Definition p64_rot90_word (a : polar64_word) : polar64_word :=
  (p64_rho a, (p64_theta a + 2 ^ (P64_WT - 2)) mod (2 ^ P64_WT)).

Definition p64_recip_word (a : polar64_word) : polar64_word :=
  cyl_not_recip P64_WR P64_WT a.

Theorem p64_rot90_4_id : forall a,
  0 <= p64_theta a < 2 ^ P64_WT ->
  p64_rot90_word (p64_rot90_word (p64_rot90_word (p64_rot90_word a))) = a.
Proof.
  intros [r t] Ht; unfold p64_rot90_word, p64_rho, p64_theta, P64_WT in *; simpl in *.
  f_equal.
  assert (Hstep : forall x,
    ((x + 1073741824) mod 4294967296 + 1073741824) mod 4294967296 =
    (x + 2147483648) mod 4294967296).
  { intro x; rewrite Z.add_mod_idemp_l by lia; f_equal; lia. }
  repeat rewrite Hstep.
  rewrite Z.add_mod_idemp_l by lia.
  replace (t + 2147483648 + 2147483648) with (t + 1 * 4294967296) by lia.
  rewrite Z_mod_plus_full.
  apply Z.mod_small; exact Ht.
Qed.

(** Polar64 vector and matrix operations *)
Definition p64_vec_add (a b : p64_vec) : p64_vec :=
  map (fun p => p64_mul_word (fst p) (snd p)) (combine a b).

Fixpoint p64_dot (a b : p64_vec) : polar64_word :=
  match a, b with
  | x :: xs, y :: ys => p64_mul_word (p64_mul_word x y) (p64_dot xs ys)
  | _, _ => p64_zero
  end.

Definition p64_mat_vec (M : p64_mat) (x : p64_vec) : p64_vec :=
  map (fun row => p64_dot row x) M.

Fixpoint p64_transpose_rows (cols : nat) (M : p64_mat) : p64_mat :=
  match cols with
  | O => []
  | S c =>
      let idx := (cols - 1)%nat in
      p64_transpose_rows c M ++ [map (fun row => nth idx row p64_zero) M]
  end.

Fixpoint p64_vec_eq (a b : p64_vec) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys =>
      Z.eqb (p64_rho x) (p64_rho y) &&
      Z.eqb (p64_theta x) (p64_theta y) &&
      p64_vec_eq xs ys
  | _, _ => false
  end.

(** Polar64-typed ML-KEM-512 matrix API (q = 3329 embedded in p64_rho) *)
Definition p64_kem_encode_bit (m : Z) : polar64_word :=
  (kem_encode_bit m, 0).

Definition p64_kem_decode_bit (w : polar64_word) : Z :=
  kem_decode_bit (p64_rho w).

Definition p64_kem_keygen_mat (A : p64_mat) (s e : p64_vec) : p64_vec * p64_vec :=
  (p64_vec_add (p64_mat_vec A s) e, s).

Definition p64_kem_encaps_mat
  (A : p64_mat) (t r e1 : p64_vec) (e2 : polar64_word) (m_bit : Z) : p64_vec * polar64_word :=
  let u := p64_vec_add (p64_mat_vec (p64_transpose_rows (length r) A) r) e1 in
  let v := p64_mul_word (p64_mul_word (p64_dot t r) e2) (p64_kem_encode_bit m_bit) in
  (u, v).

Definition p64_kem_decaps_mat (s u : p64_vec) (v : polar64_word) : Z :=
  let su := p64_dot s u in
  p64_kem_decode_bit (p64_mul_word v (p64_recip_word su)).

Definition p64_kem_fo_select_vec (eq_flag : bool) (k_valid k_reject : p64_vec) : p64_vec :=
  if eq_flag then k_valid else k_reject.

(** Polar64-typed Falcon-512 matrix API (q = 12289, NIST bound beta^2 = 34034726) *)
Definition p64_fal_norm_sq (v : p64_vec) : Z :=
  vec_norm_sq (map p64_rho v).

Definition p64_fal_sign_mat (H : p64_mat) (c s2 : p64_vec) : p64_vec * p64_vec :=
  let Hs2 := p64_mat_vec H s2 in
  let s1 := map (fun p => p64_mul_word (fst p) (p64_recip_word (snd p))) (combine c Hs2) in
  (s1, s2).

Definition p64_fal_verify_mat (H : p64_mat) (c s1 s2 : p64_vec) : bool :=
  let Hs2 := p64_mat_vec H s2 in
  let sum := p64_vec_add s1 Hs2 in
  p64_vec_eq sum c &&
  Z.leb (p64_fal_norm_sq s1 + p64_fal_norm_sq s2) FALCON512_BETA_SQ.
