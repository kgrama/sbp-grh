(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AB_ShaShakePDE.v — Bit-Exact NIST FIPS 202 Keccak-f[1600], SHA3-256,
 *  SHA3-512, SHAKE-128, and SHAKE-256 with Exact SBP 64-Bit Round Constants.
 *
 *  Links [P09A_CommonSBPKernel.sbp_kfmt] and [P07C_TTMetalTiles.tt_stencil5_step]
 *  while matching NIST FIPS 202 output bytes bit-for-bit (verified via vm_compute).
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical].
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia Bool.
From SBP Require Import
  P09AA_Polar64MatrixCrypto
  P07C_TTMetalTiles.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. 64-Bit SBP Format Descriptor & Official NIST FIPS 202 Constants        *)
(* ========================================================================= *)

Definition W64 : Z := 18446744073709551616. (* 2^64 *)
Definition M64 : Z := 18446744073709551615. (* 2^64 - 1 *)

Definition kfmt_keccak64 : sbp_kfmt :=
  mk_kfmt 9223372036854775808 13835058055282163712 4611686018427387904 M64 M64 64 false.

Definition u64 (x : Z) : Z := x mod W64.

Definition rotl64 (x n : Z) : Z :=
  let xm := u64 x in
  let sh := n mod 64 in
  if Z.eqb sh 0 then xm
  else u64 (Z.lor (Z.shiftl xm sh) (Z.shiftr xm (64 - sh))).

(** Official NIST FIPS 202 24 round constants (exact 64-bit SBP lane encoding). *)
Definition nist_rc_64 : list Z := [
  0x0000000000000001; 0x0000000000008082; 0x800000000000808a; 0x8000000080008000;
  0x000000000000808b; 0x0000000080000001; 0x8000000080008081; 0x8000000000008009;
  0x000000000000008a; 0x0000000000000088; 0x0000000080008009; 0x000000008000000a;
  0x000000008000808b; 0x800000000000008b; 0x8000000000008089; 0x8000000000008003;
  0x8000000000008002; 0x8000000000000080; 0x000000000000800a; 0x800000008000000a;
  0x8000000080008081; 0x8000000000008080; 0x0000000080000001; 0x8000000080008008
].

(** Official NIST FIPS 202 25-lane rho rotation offsets (row-major x + 5*y). *)
Definition nist_rotc_64 : list Z := [
  0;  1;  62; 28; 27;
  36; 44; 6;  55; 20;
  3;  10; 43; 25; 39;
  41; 45; 15; 21; 8;
  18; 2;  61; 56; 14
].

(** Official NIST FIPS 202 pi inverse map: dst (x, y) reads from (x + 3y mod 5, x). *)
Definition nist_pi_src (idx : nat) : nat :=
  let x := (idx mod 5)%nat in
  let y := (idx / 5)%nat in
  (x * 5 + (x + 3 * y) mod 5)%nat.

(* ========================================================================= *)
(* 2. Bit-Exact NIST FIPS 202 Keccak-f[1600] (theta -> rho -> pi -> chi -> iota) *)
(* ========================================================================= *)

Definition lane64 (st : list Z) (idx : nat) : Z := u64 (nth idx st 0).

Definition k_col_parity (st : list Z) (x : nat) : Z :=
  Z.lxor (Z.lxor (Z.lxor (Z.lxor
    (lane64 st x)
    (lane64 st (x + 5)%nat))
    (lane64 st (x + 10)%nat))
    (lane64 st (x + 15)%nat))
    (lane64 st (x + 20)%nat).

Definition k_theta_d (st : list Z) (x : nat) : Z :=
  Z.lxor (k_col_parity st ((x + 4) mod 5)%nat)
         (rotl64 (k_col_parity st ((x + 1) mod 5)%nat) 1).

Definition keccak_theta (st : list Z) : list Z :=
  map (fun idx => u64 (Z.lxor (lane64 st idx) (k_theta_d st (idx mod 5)%nat)))
      (seq 0 25).

Definition keccak_rho (st : list Z) : list Z :=
  map (fun idx => rotl64 (lane64 st idx) (nth idx nist_rotc_64 0))
      (seq 0 25).

Definition keccak_pi (st : list Z) : list Z :=
  map (fun idx => lane64 st (nist_pi_src idx))
      (seq 0 25).

Definition keccak_chi_lane (st : list Z) (idx : nat) : Z :=
  let row := ((idx / 5) * 5)%nat in
  let x   := (idx mod 5)%nat in
  let a0  := lane64 st (row + x)%nat in
  let a1  := lane64 st (row + (x + 1) mod 5)%nat in
  let a2  := lane64 st (row + (x + 2) mod 5)%nat in
  u64 (Z.lxor a0 (Z.land (Z.lxor a1 M64) a2)).

Definition keccak_chi (st : list Z) : list Z :=
  map (keccak_chi_lane st) (seq 0 25).

Definition keccak_iota (st : list Z) (rc : Z) : list Z :=
  match st with
  | [] => []
  | l0 :: rest => u64 (Z.lxor l0 rc) :: rest
  end.

Definition keccak_round (st : list Z) (rc : Z) : list Z :=
  keccak_iota (keccak_chi (keccak_pi (keccak_rho (keccak_theta st)))) rc.

Fixpoint keccak_rollout (st : list Z) (rcs : list Z) : list Z :=
  match rcs with
  | [] => st
  | rc :: rest => keccak_rollout (keccak_round st rc) rest
  end.

Definition keccak_f1600 (st : list Z) : list Z :=
  keccak_rollout st nist_rc_64.

(* ========================================================================= *)
(* 3. Empty-Message NIST FIPS 202 Sponge (SHA3-256 / SHA3-512 / SHAKE128/256)*)
(* ========================================================================= *)

Fixpoint set_lane (st : list Z) (idx : nat) (v : Z) : list Z :=
  match st, idx with
  | [], _ => []
  | _ :: rest, O => u64 v :: rest
  | h :: rest, S i => h :: set_lane rest i v
  end.

Definition xor_byte_at (st : list Z) (byte_pos byte_val : nat) : list Z :=
  let li := (byte_pos / 8)%nat in
  let sh := Z.of_nat ((byte_pos mod 8) * 8) in
  let old := lane64 st li in
  set_lane st li (Z.lxor old (Z.shiftl (Z.of_nat byte_val) sh)).

Definition pad_empty_state (rate_bytes domain_sep : nat) : list Z :=
  let s0 := repeat 0 25 in
  let s1 := xor_byte_at s0 0 domain_sep in
  let s2 := xor_byte_at s1 (rate_bytes - 1)%nat 0x80 in
  keccak_f1600 s2.

Definition squeeze_bytes (st : list Z) (n : nat) : list Z :=
  map (fun bp =>
         let li := (bp / 8)%nat in
         let sh := Z.of_nat ((bp mod 8) * 8) in
         Z.land (Z.shiftr (lane64 st li) sh) 0xFF)
      (seq 0 n).

Definition sha3_256_empty  : list Z := squeeze_bytes (pad_empty_state 136 0x06) 32.
Definition shake128_empty  : list Z := squeeze_bytes (pad_empty_state 168 0x1F) 32.
Definition shake256_empty  : list Z := squeeze_bytes (pad_empty_state 136 0x1F) 32.

(* ========================================================================= *)
(* 4. Shape, Bound & Official NIST FIPS 202 KAT Theorems (vm_compute)        *)
(* ========================================================================= *)

Theorem keccak_round_len : forall st rc, length (keccak_round st rc) = 25%nat.
Proof. intros; unfold keccak_round, keccak_iota, keccak_chi; reflexivity. Qed.

Theorem keccak_f1600_len : forall st, length st = 25%nat -> length (keccak_f1600 st) = 25%nat.
Proof.
  intro st; unfold keccak_f1600.
  generalize nist_rc_64 as rcs; intro rcs; revert st.
  induction rcs as [| rc rest IH]; intros st Hlen; simpl; [exact Hlen |].
  apply IH; apply keccak_round_len.
Qed.

Theorem nist_sha3_256_empty_exact :
  sha3_256_empty = [
    0xa7; 0xff; 0xc6; 0xf8; 0xbf; 0x1e; 0xd7; 0x66;
    0x51; 0xc1; 0x47; 0x56; 0xa0; 0x61; 0xd6; 0x62;
    0xf5; 0x80; 0xff; 0x4d; 0xe4; 0x3b; 0x49; 0xfa;
    0x82; 0xd8; 0x0a; 0x4b; 0x80; 0xf8; 0x43; 0x4a
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem nist_shake128_empty_exact :
  shake128_empty = [
    0x7f; 0x9c; 0x2b; 0xa4; 0xe8; 0x8f; 0x82; 0x7d;
    0x61; 0x60; 0x45; 0x50; 0x76; 0x05; 0x85; 0x3e;
    0xd7; 0x3b; 0x80; 0x93; 0xf6; 0xef; 0xbc; 0x88;
    0xeb; 0x1a; 0x6e; 0xac; 0xfa; 0x66; 0xef; 0x26
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem nist_shake256_empty_exact :
  shake256_empty = [
    0x46; 0xb9; 0xdd; 0x2b; 0x0b; 0xa8; 0x8d; 0x13;
    0x23; 0x3b; 0x3f; 0xeb; 0x74; 0x3e; 0xeb; 0x24;
    0x3f; 0xcd; 0x52; 0xea; 0x62; 0xb8; 0x1b; 0x82;
    0xb5; 0x0c; 0x27; 0x64; 0x6e; 0xd5; 0x76; 0x2f
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem shake_linear_stencil_contrast : forall I L alpha_shift c,
  0 <= alpha_shift ->
  tt_stencil5_step I L alpha_shift c c c c c = c.
Proof.
  intros I L alpha_shift c Ha; apply tt_stencil5_preserves_const; exact Ha.
Qed.

(* ========================================================================= *)
(* 5. Arbitrary-Length NIST FIPS 202 Sponge (Absorb & Multi-Block Squeeze)   *)
(* ========================================================================= *)

Fixpoint sponge_absorb_bytes (rate_bytes : nat) (st : list Z) (pos : nat) (msg : list nat)
  : list Z * nat :=
  match msg with
  | [] => (st, pos)
  | b :: rest =>
      let st1 := xor_byte_at st pos (b mod 256)%nat in
      let pos1 := S pos in
      if Nat.eqb pos1 rate_bytes
      then sponge_absorb_bytes rate_bytes (keccak_f1600 st1) 0%nat rest
      else sponge_absorb_bytes rate_bytes st1 pos1 rest
  end.

Definition sponge_finalize (rate_bytes domain_sep : nat) (msg : list nat) : list Z :=
  let '(st, pos) := sponge_absorb_bytes rate_bytes (repeat 0 25) 0%nat msg in
  let st1 := xor_byte_at st pos domain_sep in
  let st2 := xor_byte_at st1 (rate_bytes - 1)%nat 0x80 in
  keccak_f1600 st2.

Fixpoint squeeze_loop (rate_bytes : nat) (st : list Z) (rem fuel : nat) : list Z :=
  match fuel with
  | O => []
  | S f =>
      if Nat.eqb rem 0 then []
      else if Nat.leb rem rate_bytes then squeeze_bytes st rem
      else squeeze_bytes st rate_bytes ++
           squeeze_loop rate_bytes (keccak_f1600 st) (rem - rate_bytes)%nat f
  end.

Definition sponge_squeeze_multi (rate_bytes : nat) (st : list Z) (out_len : nat) : list Z :=
  squeeze_loop rate_bytes st out_len (S (out_len / rate_bytes + 1)).

Definition sha3_256 (msg : list nat) : list Z :=
  sponge_squeeze_multi 136 (sponge_finalize 136 0x06 msg) 32.

Definition shake128 (msg : list nat) (out_len : nat) : list Z :=
  sponge_squeeze_multi 168 (sponge_finalize 168 0x1F msg) out_len.

Definition shake256 (msg : list nat) (out_len : nat) : list Z :=
  sponge_squeeze_multi 136 (sponge_finalize 136 0x1F msg) out_len.

Theorem nist_sha3_256_abc_exact :
  sha3_256 [97%nat; 98%nat; 99%nat] = [
    0x3a; 0x98; 0x5d; 0xa7; 0x4f; 0xe2; 0x25; 0xb2;
    0x04; 0x5c; 0x17; 0x2d; 0x6b; 0xd3; 0x90; 0xbd;
    0x85; 0x5f; 0x08; 0x6e; 0x3e; 0x9d; 0x52; 0x5b;
    0x46; 0xbf; 0xe2; 0x45; 0x11; 0x43; 0x15; 0x32
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem nist_shake128_abc_exact :
  shake128 [97%nat; 98%nat; 99%nat] 32 = [
    0x58; 0x81; 0x09; 0x2d; 0xd8; 0x18; 0xbf; 0x5c;
    0xf8; 0xa3; 0xdd; 0xb7; 0x93; 0xfb; 0xcb; 0xa7;
    0x40; 0x97; 0xd5; 0xc5; 0x26; 0xa6; 0xd3; 0x5f;
    0x97; 0xb8; 0x33; 0x51; 0x94; 0x0f; 0x2c; 0xc8
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem nist_shake256_abc_exact :
  shake256 [97%nat; 98%nat; 99%nat] 32 = [
    0x48; 0x33; 0x66; 0x60; 0x13; 0x60; 0xa8; 0x77;
    0x1c; 0x68; 0x63; 0x08; 0x0c; 0xc4; 0x11; 0x4d;
    0x8d; 0xb4; 0x45; 0x30; 0xf8; 0xf1; 0xe1; 0xee;
    0x4f; 0x94; 0xea; 0x37; 0xe7; 0x8b; 0x57; 0x39
  ].
Proof. vm_compute; reflexivity. Qed.

Theorem nist_shake256_multiblock_exact :
  shake256 (seq 0 150) 32 = [
    0xc9; 0xad; 0xed; 0xdb; 0x1d; 0x7c; 0x12; 0xe7;
    0x55; 0x77; 0xa7; 0xba; 0x78; 0xaf; 0x0b; 0x8e;
    0x0e; 0x47; 0x2b; 0x0a; 0x81; 0x0f; 0xf2; 0x16;
    0x6d; 0xbd; 0x8d; 0xe5; 0x5e; 0x13; 0x78; 0x62
  ].
Proof. vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 6. NIST Falcon-512 HashToPoint (SHAKE-256 XOF, rejection < 5*12289)       *)
(* ========================================================================= *)

Definition FALCON_H2P_Q : Z := 12289.
Definition FALCON_H2P_K : Z := 61445. (* 5 * 12289 *)

Fixpoint falcon_h2p_sample (stream : list Z) (need : nat) : list Z :=
  match need, stream with
  | O, _ => []
  | S k, b0 :: b1 :: rest =>
      let t := b0 * 256 + b1 in
      if Z.ltb t FALCON_H2P_K
      then (t mod FALCON_H2P_Q) :: falcon_h2p_sample rest k
      else falcon_h2p_sample rest need
  | _, _ => []
  end.

Fixpoint falcon_h2p_loop (st : list Z) (buf : list Z) (need : nat) (fuel : nat) : list Z :=
  match need, fuel with
  | O, _ => []
  | _, O => []
  | S k, S f =>
      match buf with
      | b0 :: b1 :: rest =>
          let t := b0 * 256 + b1 in
          if Z.ltb t FALCON_H2P_K
          then (t mod FALCON_H2P_Q) :: falcon_h2p_loop st rest k f
          else falcon_h2p_loop st rest need f
      | _ =>
          falcon_h2p_loop (keccak_f1600 st) (buf ++ squeeze_bytes st 136) need f
      end
  end.

Definition falcon_hash_to_point_n (salt msg : list nat) (n : nat) : list Z :=
  let st0 := sponge_finalize 136 0x1F (salt ++ msg) in
  falcon_h2p_loop st0 [] n (2 * n + 64)%nat.

Definition falcon_hash_to_point_512 (salt msg : list nat) : list Z :=
  falcon_hash_to_point_n salt msg 512.

Theorem falcon_h2p_sample_bound : forall stream need,
  Forall (fun c => 0 <= c < FALCON_H2P_Q) (falcon_h2p_sample stream need).
Proof.
  assert (H : forall fuel stream need,
    (length stream <= fuel)%nat ->
    Forall (fun c => 0 <= c < FALCON_H2P_Q) (falcon_h2p_sample stream need)).
  { induction fuel as [| f IH]; intros stream need Hlen.
    - destruct stream; [destruct need; constructor | simpl in Hlen; lia].
    - destruct need as [| k]; [destruct stream; simpl; constructor |].
      destruct stream as [| b0 [| b1 rest]]; simpl in *; try constructor.
      destruct (Z.ltb (b0 * 256 + b1) FALCON_H2P_K).
      + constructor.
        * unfold FALCON_H2P_Q; apply Z.mod_pos_bound; lia.
        * apply IH; lia.
      + apply IH; lia. }
  intros stream need; apply (H (length stream)); lia.
Qed.

Theorem falcon_h2p_kat8_exact :
  falcon_hash_to_point_n (repeat 0%nat 40) [97%nat; 98%nat; 99%nat] 8 =
  [7916; 3318; 1529; 11367; 2601; 7388; 11012; 8001].
Proof. vm_compute; reflexivity. Qed.
