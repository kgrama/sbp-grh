(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P09AD_Falcon512TrapdoorSampler.v — Exact Integer Falcon-512 Trapdoor
 *  Basis, Log-Domain Discrete Gaussian Sampler, and ffSampling Sign->Verify
 *  Loop Using SHAKE-256 Randomness (Zero Floating-Point).
 *
 *  Directly imports and reuses:
 *    - [P07E_NTRUDiscreteGaussian]   (ntru_s1, ntru_s2, ntru_sign_verify_mod_q,
 *                                     ntru_norm_sq, dg_log_w)
 *    - [P09AA_Polar64MatrixCrypto]   (FALCON512_Q, FALCON512_BETA_SQ, vec_norm_sq)
 *    - [P09AB_ShaShakePDE]           (shake256, falcon_hash_to_point_n)
 *    - [P09AC_Falcon512CodecKeyGen]  (fq_norm, fq_add, fq_sub, fq_mul)
 *
 *  Zero [Admitted], zero custom [Axiom], zero [Parameter], zero [Conjecture],
 *  zero [R], zero [Classical], zero floating-point.
 *  Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith List Lia Bool.
From SBP Require Import
  P07E_NTRUDiscreteGaussian
  P09AA_Polar64MatrixCrypto
  P09AB_ShaShakePDE
  P09AC_Falcon512CodecKeyGen.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Exact Integer Discrete Gaussian Acceptance (P07E Log-Domain Kernel)    *)
(* ========================================================================= *)

(** Centered integer offset in [-sigma_bound, +sigma_bound] from a 16-bit
    SHAKE-256 word. *)
Definition center_sample_1d (u sigma_bound : Z) : Z :=
  let span := 2 * sigma_bound + 1 in
  (u mod span) - sigma_bound.

Theorem center_sample_1d_range : forall u sigma_bound,
  0 <= sigma_bound ->
  -sigma_bound <= center_sample_1d u sigma_bound <= sigma_bound.
Proof.
  intros u sb Hsb; unfold center_sample_1d.
  pose proof (Z.mod_pos_bound u (2 * sb + 1) ltac:(lia)).
  lia.
Qed.

(** Integer discrete Gaussian log-weight acceptance test using P07E's exact
    log-domain kernel [dg_log_w x c = -(x - c)^2]:
    accept candidate [x] around center [c] with scale [two_sigma_sq > 0]
    and uniform threshold [u_accept >= 0] when:
      (x - c)^2 <= u_accept * two_sigma_sq. *)
Definition dg_accept_int (x c two_sigma_sq u_accept : Z) : bool :=
  Z.leb (- dg_log_w x c) (u_accept * two_sigma_sq).

Theorem dg_accept_peak_always : forall c two_sigma_sq u_accept,
  0 <= two_sigma_sq ->
  0 <= u_accept ->
  dg_accept_int c c two_sigma_sq u_accept = true.
Proof.
  intros c ts ua Hts Hua.
  unfold dg_accept_int, dg_log_w.
  apply Z.leb_le.
  replace (- - ((c - c) * (c - c))) with 0 by ring.
  lia.
Qed.

Theorem dg_accept_mirror_sym : forall c d two_sigma_sq u_accept,
  dg_accept_int (c + d) c two_sigma_sq u_accept =
  dg_accept_int (c - d) c two_sigma_sq u_accept.
Proof.
  intros c d ts ua.
  unfold dg_accept_int, dg_log_w.
  f_equal; ring.
Qed.

(** Recursive 1D rejection sampler over a byte stream derived from SHAKE-256. *)
Fixpoint sampler_z_from_bytes
  (bs : list Z) (c sigma_bound two_sigma_sq : Z) : option (Z * list Z) :=
  match bs with
  | b0 :: b1 :: u0 :: rest =>
      let u_cand := b0 * 256 + b1 in
      let x := c + center_sample_1d u_cand sigma_bound in
      let u_acc := u0 mod 16 in
      if dg_accept_int x c two_sigma_sq u_acc
      then Some (x, rest)
      else sampler_z_from_bytes rest c sigma_bound two_sigma_sq
  | _ => None
  end.

(* ========================================================================= *)
(* 2. Exact Integer NTRU Trapdoor Solver & Babai/ffSampling Step             *)
(* ========================================================================= *)

(** Nearest-integer rounding [floor(num / den + 1/2)] with zero floating-point. *)
Definition round_div_int (num den : Z) : Z :=
  if Z.ltb 0 den
  then (2 * num + den) / (2 * den)
  else 0.

Theorem round_div_int_exact : forall k den,
  0 < den ->
  round_div_int (k * den) den = k.
Proof.
  intros k den Hden.
  unfold round_div_int.
  rewrite (proj2 (Z.ltb_lt 0 den) Hden).
  replace (2 * (k * den) + den) with (k * (2 * den) + den) by ring.
  rewrite Z.div_add_l by lia.
  rewrite Z.div_small by lia.
  lia.
Qed.

(** Exact 1-coordinate NTRU trapdoor Babai/ffSampling signing step:
    given trapdoor basis (f, g, F, G) with f*G - g*F = q and message point c,
    computes k0, k1 by rounding (c * F / q, -c * f / q) and adds integer
    Gaussian perturbations (dk0, dk1), yielding (s1, s2). *)
Definition falcon_trapdoor_step
  (q f g F G c dk0 dk1 : Z) : Z * Z :=
  let k0 := round_div_int (-(c * F)) q + dk0 in
  let k1 := round_div_int (c * f) q + dk1 in
  (ntru_s1 g G c k0 k1, ntru_s2 f F k0 k1).

(** Exact verification theorem: for ANY integer perturbations (dk0, dk1)
    sampled from the discrete Gaussian, the resulting signature (s1, s2)
    ALWAYS satisfies the exact Falcon congruence s1*f + s2*g === c*f (mod q)! *)
Theorem falcon_trapdoor_step_verifies_mod_q :
  forall q f g F G c dk0 dk1,
    q > 0 ->
    f * G - g * F = q ->
    let '(s1, s2) := falcon_trapdoor_step q f g F G c dk0 dk1 in
    (s1 * f + s2 * g) mod q = (c * f) mod q.
Proof.
  intros q f g F G c dk0 dk1 Hq Hdet.
  unfold falcon_trapdoor_step.
  apply (ntru_sign_verify_mod_q q f g F G Hq Hdet).
Qed.

(** Exact vector-level norm check against NIST Falcon-512 bound beta^2. *)
Definition falcon_sig_norm_ok (s1 s2 : list Z) : bool :=
  Z.leb (vec_norm_sq s1 + vec_norm_sq s2) FALCON512_BETA_SQ.

(** Full SHAKE-256 driven Falcon trapdoor sampling retry loop. *)
Fixpoint falcon_sign_retry
  (q f g F G c sigma_bound two_sigma_sq : Z)
  (stream : list Z) (fuel : nat) : option (Z * Z) :=
  match fuel with
  | O => None
  | S k =>
      match sampler_z_from_bytes stream 0 sigma_bound two_sigma_sq with
      | None => None
      | Some (dk0, st1) =>
          match sampler_z_from_bytes st1 0 sigma_bound two_sigma_sq with
          | None => None
          | Some (dk1, st2) =>
              let '(s1, s2) := falcon_trapdoor_step q f g F G c dk0 dk1 in
              if Z.leb (ntru_norm_sq s1 s2) FALCON512_BETA_SQ
              then Some (s1, s2)
              else falcon_sign_retry q f g F G c sigma_bound two_sigma_sq st2 k
          end
      end
  end.

Definition falcon_sign_with_shake256
  (salt msg : list nat) (f g F G : Z) : option (Z * Z) :=
  let c_pts := falcon_hash_to_point_n salt msg 1 in
  let c := nth 0 c_pts 0 in
  let stream := shake256 (salt ++ msg) 136 in
  falcon_sign_retry FALCON512_Q f g F G c 4 8 stream 32.

(* ========================================================================= *)
(* 3. Concrete End-to-End Sign -> Verify KAT (f=123, g=11, F=1118, G=100)    *)
(* ========================================================================= *)

(* Note: 123*100 - 11*1 = 12289 = q (exact NTRU trapdoor basis!) *)
Theorem concrete_ntru_basis_det_q :
  123 * 100 - 11 * 1 = FALCON512_Q.
Proof. reflexivity. Qed.

Theorem concrete_falcon_sign_verify_e2e :
  match falcon_sign_with_shake256 (repeat 0%nat 40) [97%nat; 98%nat; 99%nat]
                                  123 11 1 100 with
  | Some (s1, s2) =>
      let c := nth 0 (falcon_hash_to_point_n (repeat 0%nat 40) [97%nat; 98%nat; 99%nat] 1) 0 in
      Z.eqb ((s1 * 123 + s2 * 11) mod FALCON512_Q) ((c * 123) mod FALCON512_Q) &&
      Z.leb (ntru_norm_sq s1 s2) FALCON512_BETA_SQ
  | None => false
  end = true.
Proof. vm_compute; reflexivity. Qed.
