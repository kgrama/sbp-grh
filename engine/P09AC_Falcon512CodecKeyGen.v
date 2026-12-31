(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AC_Falcon512CodecKeyGen.v — NIST Falcon-512 KeyGen Arithmetic,
 *  Negacyclic NTT (q = 12289, psi = 49), 14-Bit Public-Key Wire Codec (897 B),
 *  and Golomb-Rice Signature Wire Codec (header 0x39 + 40-byte salt + 666 B).
 *
 *  Directly imports and reuses:
 *    - [P07E_NTRUDiscreteGaussian] (ntru_norm_sq, ntru_basis_det_eq_q)
 *    - [P09AA_Polar64MatrixCrypto] (FALCON512_Q, FALCON512_BETA_SQ)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero floating-point.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia Bool.
From SBP Require Import
  P07E_NTRUDiscreteGaussian
  P09AA_Polar64MatrixCrypto.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Field Arithmetic mod q = 12289 & Primitive 1024th Root psi = 49        *)
(* ========================================================================= *)

Definition FQ : Z := FALCON512_Q. (* 12289 *)
Definition FALCON_PSI_512     : Z := 49.
Definition FALCON_PSI_INV_512 : Z := 1254.
Definition FALCON_INV_512     : Z := 12265.

Definition fq_norm (x : Z) : Z := x mod FQ.
Definition fq_add (a b : Z) : Z := (a + b) mod FQ.
Definition fq_sub (a b : Z) : Z := (a - b) mod FQ.
Definition fq_mul (a b : Z) : Z := (a * b) mod FQ.

Fixpoint fq_pow_pos (base : Z) (exp : positive) : Z :=
  match exp with
  | xH => fq_norm base
  | xO e =>
      let h := fq_pow_pos base e in
      fq_mul h h
  | xI e =>
      let h := fq_pow_pos base e in
      fq_mul base (fq_mul h h)
  end.

Definition fq_pow (base exp : Z) : Z :=
  match exp with
  | Z0 => 1
  | Zpos p => fq_pow_pos (fq_norm base) p
  | Zneg _ => 0
  end.

Definition fq_inv (a : Z) : Z :=
  if Z.eqb (fq_norm a) 0 then 0 else fq_pow a (FQ - 2).

Theorem falcon_psi_512_root :
  fq_pow FALCON_PSI_512 512 = FQ - 1 /\
  fq_pow FALCON_PSI_512 1024 = 1 /\
  fq_mul FALCON_PSI_512 FALCON_PSI_INV_512 = 1 /\
  fq_mul 512 FALCON_INV_512 = 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem fq_inv_examples :
  fq_mul 3 (fq_inv 3) = 1 /\
  fq_mul 49 (fq_inv 49) = 1 /\
  fq_mul 12288 (fq_inv 12288) = 1 /\
  fq_mul 7916 (fq_inv 7916) = 1.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 2. Negacyclic Ring Z_12289[x]/(x^n + 1) & Public Key h = g * f^-1         *)
(* ========================================================================= *)

Definition poly_add_q (a b : list Z) : list Z :=
  map (fun p => fq_add (fst p) (snd p)) (combine a b).

Definition poly_sub_q (a b : list Z) : list Z :=
  map (fun p => fq_sub (fst p) (snd p)) (combine a b).

Definition ntt_eval_point (p : list Z) (omega : Z) : Z :=
  fst (fold_left
    (fun acc coeff => (fq_add (fst acc) (fq_mul coeff (snd acc)), fq_mul (snd acc) omega))
    p (0, 1)).

Definition ntt_eval_all (n : nat) (psi : Z) (p : list Z) : list Z :=
  map (fun j => ntt_eval_point p (fq_pow psi (2 * Z.of_nat j + 1))) (seq 0 n).

Definition ntt_inv_all (n : nat) (psi_inv inv_n : Z) (phat : list Z) : list Z :=
  map (fun i =>
         let s := fold_left
           (fun acc kp =>
              let k := fst kp in
              let v := snd kp in
              fq_add acc (fq_mul v (fq_pow psi_inv ((2 * Z.of_nat k + 1) * Z.of_nat i))))
           (combine (seq 0 n) phat) 0 in
         fq_mul inv_n s)
      (seq 0 n).

Definition ntru_compute_pk_ntt (n : nat) (psi psi_inv inv_n : Z) (f g : list Z)
  : option (list Z) :=
  let fh := ntt_eval_all n psi f in
  let gh := ntt_eval_all n psi g in
  if existsb (Z.eqb 0) fh then None
  else
    let hh := map (fun p => fq_mul (snd p) (fq_inv (fst p))) (combine fh gh) in
    Some (ntt_inv_all n psi_inv inv_n hh).

Fixpoint list_eq_z (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => Z.eqb x y && list_eq_z xs ys
  | _, _ => false
  end.

Definition ntru_check_pk_rel (n : nat) (psi : Z) (f g h : list Z) : bool :=
  let fh := ntt_eval_all n psi f in
  let gh := ntt_eval_all n psi g in
  let hh := ntt_eval_all n psi h in
  let lhs := map (fun p => fq_mul (fst p) (snd p)) (combine fh hh) in
  list_eq_z lhs gh.

Definition ntru_check_basis_ntt (n : nat) (psi : Z) (f g F G : list Z) : bool :=
  let fh := ntt_eval_all n psi f in
  let gh := ntt_eval_all n psi g in
  let Fh := ntt_eval_all n psi F in
  let Gh := ntt_eval_all n psi G in
  let det := map (fun p => fq_sub (fq_mul (fst (fst p)) (snd (fst p)))
                                  (fq_mul (fst (snd p)) (snd (snd p))))
                 (combine (combine fh Gh) (combine gh Fh)) in
  forallb (Z.eqb 0) det.

Definition psi_4 : Z := 7143.
Definition psi_inv_4 : Z := 8246.
Definition inv_4 : Z := fq_inv 4.

Theorem ntru_pk_keygen_n4_roundtrip :
  let f := [1; 2; 0; 1] in
  let g := [0; 1; 3; 0] in
  match ntru_compute_pk_ntt 4 psi_4 psi_inv_4 inv_4 f g with
  | Some h => ntru_check_pk_rel 4 psi_4 f g h = true
  | None => False
  end.
Proof. vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 3. NIST Falcon-512 14-Bit Public-Key Wire Codec (1 + 896 = 897 bytes)     *)
(* ========================================================================= *)

Definition FALCON512_PK_HDR  : Z := 0x09. (* 0x00 + log2(512) *)
Definition FALCON512_PK_SIZE : nat := 897%nat.

Definition pack4_14 (a b c d : Z) : list Z :=
  let x := ((a mod 16384) * 4398046511104) +
           ((b mod 16384) * 268435456) +
           ((c mod 16384) * 16384) +
           (d mod 16384) in
  [ (x / 281474976710656) mod 256;
    (x / 1099511627776) mod 256;
    (x / 4294967296) mod 256;
    (x / 16777216) mod 256;
    (x / 65536) mod 256;
    (x / 256) mod 256;
    x mod 256 ].

Definition unpack4_14 (bs : list Z) : list Z :=
  match bs with
  | [b0; b1; b2; b3; b4; b5; b6] =>
      let x := ((((((b0 * 256 + b1) * 256 + b2) * 256 + b3) * 256 + b4) * 256 + b5) * 256 + b6) in
      [ (x / 4398046511104) mod 16384;
        (x / 268435456) mod 16384;
        (x / 16384) mod 16384;
        x mod 16384 ]
  | _ => []
  end.

Fixpoint pack_14_list (coeffs : list Z) : list Z :=
  match coeffs with
  | a :: b :: c :: d :: rest => pack4_14 a b c d ++ pack_14_list rest
  | _ => []
  end.

Fixpoint unpack_14_list (bs : list Z) : list Z :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest =>
      unpack4_14 [b0; b1; b2; b3; b4; b5; b6] ++ unpack_14_list rest
  | _ => []
  end.

Definition falcon_pk_encode (h : list Z) : list Z :=
  FALCON512_PK_HDR :: pack_14_list h.

Definition falcon_pk_decode (bs : list Z) : option (list Z) :=
  match bs with
  | hdr :: body =>
      if Z.eqb hdr FALCON512_PK_HDR
      then Some (unpack_14_list body)
      else None
  | [] => None
  end.

Theorem pack4_14_roundtrip : forall a b c d,
  0 <= a < 16384 -> 0 <= b < 16384 -> 0 <= c < 16384 -> 0 <= d < 16384 ->
  unpack4_14 (pack4_14 a b c d) = [a; b; c; d].
Proof.
  intros a b c d Ha Hb Hc Hd.
  unfold pack4_14, unpack4_14.
  repeat rewrite (Z.mod_small a 16384) by exact Ha.
  repeat rewrite (Z.mod_small b 16384) by exact Hb.
  repeat rewrite (Z.mod_small c 16384) by exact Hc.
  repeat rewrite (Z.mod_small d 16384) by exact Hd.
  set (x := a * 4398046511104 + b * 268435456 + c * 16384 + d).
  assert (Hre : ((((((x / 281474976710656 mod 256 * 256 + x / 1099511627776 mod 256) * 256
    + x / 4294967296 mod 256) * 256 + x / 16777216 mod 256) * 256
    + x / 65536 mod 256) * 256 + x / 256 mod 256) * 256 + x mod 256) = x).
  { assert (Hx : 0 <= x < 72057594037927936) by (subst x; lia).
    assert (Hstep : forall q, (q / 256) * 256 + q mod 256 = q).
    { intro q. rewrite Z.mul_comm. symmetry. apply Z.div_mod. lia. }
    rewrite (Z.mod_small (x / 281474976710656) 256)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    change 281474976710656 with (1099511627776 * 256).
    rewrite <- Z.div_div by lia.
    rewrite Hstep.
    change 1099511627776 with (4294967296 * 256).
    rewrite <- Z.div_div by lia.
    rewrite Hstep.
    change 4294967296 with (16777216 * 256).
    rewrite <- Z.div_div by lia.
    rewrite Hstep.
    change 16777216 with (65536 * 256).
    rewrite <- Z.div_div by lia.
    rewrite Hstep.
    change 65536 with (256 * 256).
    rewrite <- Z.div_div by lia.
    rewrite Hstep.
    rewrite Hstep.
    reflexivity. }
  rewrite Hre.
  subst x.
  assert (Hdiv : forall u v m, m > 0 -> 0 <= v < m -> (u * m + v) / m = u).
  { intros u v m Hm Hv. rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  repeat f_equal.
  - replace (a * 4398046511104 + b * 268435456 + c * 16384 + d)
      with (a * 4398046511104 + (b * 268435456 + c * 16384 + d)) by lia.
    rewrite Hdiv by lia. apply Z.mod_small; exact Ha.
  - replace (a * 4398046511104 + b * 268435456 + c * 16384 + d)
      with ((a * 16384 + b) * 268435456 + (c * 16384 + d)) by lia.
    rewrite Hdiv by lia.
    rewrite Z.add_comm, Z.mod_add by lia. apply Z.mod_small; exact Hb.
  - replace (a * 4398046511104 + b * 268435456 + c * 16384 + d)
      with ((a * 268435456 + b * 16384 + c) * 16384 + d) by lia.
    rewrite Hdiv by lia.
    replace (a * 268435456 + b * 16384 + c)
      with (c + (a * 16384 + b) * 16384) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; exact Hc.
  - replace (a * 4398046511104 + b * 268435456 + c * 16384 + d)
      with (d + (a * 268435456 + b * 16384 + c) * 16384) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; exact Hd.
Qed.

Theorem falcon_pk_encode_len_512 : forall h,
  length h = 512%nat ->
  length (falcon_pk_encode h) = FALCON512_PK_SIZE.
Proof.
  intros h Hlen.
  unfold falcon_pk_encode, FALCON512_PK_SIZE.
  simpl. f_equal.
  assert (H4 : forall n xs, length xs = (4 * n)%nat -> length (pack_14_list xs) = (7 * n)%nat).
  { induction n as [| n' IH]; intros xs Hxs.
    - destruct xs; simpl in *; [reflexivity | lia].
    - destruct xs as [| a [| b [| c [| d rest]]]]; simpl in Hxs; try lia.
      simpl. rewrite IH by lia. lia. }
  apply (H4 128%nat h). lia.
Qed.

(* ========================================================================= *)
(* 4. NIST Falcon-512 Golomb-Rice Signature Wire Codec (hdr 0x39 + 40B salt) *)
(* ========================================================================= *)

Definition FALCON512_SIG_HDR  : Z := 0x39. (* 0x30 + log2(512) *)
Definition FALCON512_SIG_SIZE : nat := 666%nat.

Definition bool_to_bit (b : bool) : nat := if b then 1%nat else 0%nat.

Fixpoint low7_bits (v : Z) (i : nat) : list bool :=
  match i with
  | O => []
  | S k => Z.testbit v (Z.of_nat k) :: low7_bits v k
  end.

Definition gr_encode_coeff (s : Z) : list bool :=
  let sign := Z.ltb s 0 in
  let mag  := Z.abs s in
  let low  := mag mod 128 in
  let high := Z.to_nat (mag / 128) in
  sign :: low7_bits low 7 ++ repeat false high ++ [true].

Fixpoint bits_to_z (bs : list bool) (acc : Z) : Z :=
  match bs with
  | [] => acc
  | b :: rest => bits_to_z rest (acc * 2 + (if b then 1 else 0))
  end.

Fixpoint read_unary_zeros (bs : list bool) (acc : nat) : option (nat * list bool) :=
  match bs with
  | [] => None
  | true :: rest => Some (acc, rest)
  | false :: rest => read_unary_zeros rest (S acc)
  end.

Definition gr_decode_coeff (bs : list bool) : option (Z * list bool) :=
  match bs with
  | sign :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      let low := bits_to_z [b6; b5; b4; b3; b2; b1; b0] 0 in
      match read_unary_zeros rest 0%nat with
      | None => None
      | Some (high, rest') =>
          let mag := Z.of_nat high * 128 + low in
          if sign && Z.eqb mag 0 then None
          else Some ((if sign then -mag else mag), rest')
      end
  | _ => None
  end.

Fixpoint bits_to_bytes (bs : list bool) : list Z :=
  match bs with
  | [] => []
  | b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      bits_to_z [b7; b6; b5; b4; b3; b2; b1; b0] 0 :: bits_to_bytes rest
  | rem =>
      let padded := rem ++ repeat false (8 - length rem)%nat in
      [bits_to_z padded 0]
  end.

Definition gr_encode_vec (s2 : list Z) : list bool :=
  flat_map gr_encode_coeff s2.

Definition falcon_sig_encode_raw (salt : list Z) (s2 : list Z) : list Z :=
  FALCON512_SIG_HDR :: salt ++ bits_to_bytes (gr_encode_vec s2).

Theorem gr_coeff_kat_roundtrip :
  let samples := [0; 1; -1; 127; -127; 128; -128; 255; -512; 1234; -2047] in
  forallb (fun s =>
    match gr_decode_coeff (gr_encode_coeff s) with
    | Some (s', []) => Z.eqb s s'
    | _ => false
    end) samples = true.
Proof. vm_compute; reflexivity. Qed.

Theorem gr_rejects_neg_zero :
  gr_decode_coeff [true; false; false; false; false; false; false; false; true] = None.
Proof. reflexivity. Qed.

Theorem falcon_h2p_sig_hdr_exact :
  FALCON512_PK_HDR = 9 /\ FALCON512_SIG_HDR = 57 /\ FALCON512_SIG_SIZE = 666%nat.
Proof. repeat split; reflexivity. Qed.
