(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(** * P00E_NumberLineOps.v — canonical number-line primitives for all SBP domains.

    Every SBP operation across log, linear, polar, and heterodyne arithmetic
    collapses onto one set of number-line operations about a mirror M (and
    optional wrap modulus N):

      line_add M p q         = p + q - M                  (P00_NumberLine.omul_raw)
      line_sub M p q         = p - q + M                  (offset difference)
      line_reflect M p       = 2 * M - p                  (reflection / ONEG)
      line_scale M n p       = n * p - (n - 1) * M        (n-fold offset op)
      line_remap M f p       = M + f (p - M)              (offset remap / rebase)
      line_integrate p k     = p + k                      (domain-shifting integral)
      line_sum ds            = fold_right Z.add 0 ds      (drive list sum)

    Modular wrapped forms on a ring of size N:
      line_add_mod M N p q   = (line_add M p q) mod N
      line_sub_mod M N p q   = (line_sub M p q) mod N
      line_reflect_mod M N p = (line_reflect M p) mod N

    Angular / phase ops are simply M = 0 (`line_add_mod 0 N`, `line_sub_mod 0 N`,
    `line_reflect_mod 0 N`); polar rho ops are `line_add_mod M N` / `line_sub_mod M N`.

    Multi-lane / heterodyne compositions:
      het_prod Ma Mb a1 b1 a2 b2 = (line_add Ma a1 a2, line_add Mb b1 b2)
      het_sum M remap a b        = line_add M a (line_remap M remap b)

    Gray encoding (P00C_Integers, P00D_GrayAdder) stays orthogonal.

    Verified with Coq / Rocq Prover 9.1.1. *)

From Stdlib Require Import ZArith Lia List.
From SBP Require Import P00_NumberLine.

Open Scope Z_scope.

(** ========================================================================= *)
(** 1. CORE NUMBER-LINE PRIMITIVES                                            *)
(** ========================================================================= *)

Definition line_add (M p q : Z) : Z := P00_NumberLine.omul_raw M p q.
Definition line_sub (M p q : Z) : Z := p - q + M.
Definition line_reflect (M p : Z) : Z := 2 * M - p.
Definition line_scale (M : Z) (n : nat) (p : Z) : Z :=
  Z.of_nat n * p - (Z.of_nat n - 1) * M.
Definition line_remap (M : Z) (f : Z -> Z) (p : Z) : Z := M + f (p - M).
Definition line_integrate (p : Z) (k : nat) : Z := p + Z.of_nat k.
Definition line_sum (ds : list Z) : Z := fold_right Z.add 0 ds.

(** Modular wrapped forms (angular/theta is M = 0; polar rho is M = mirror). *)
Definition line_add_mod (M N p q : Z) : Z := (line_add M p q) mod N.
Definition line_sub_mod (M N p q : Z) : Z := (line_sub M p q) mod N.
Definition line_reflect_mod (M N p : Z) : Z := (line_reflect M p) mod N.

(** Heterodyne compositions: product = two offset adds; sum = remap + add. *)
Definition het_prod (Ma Mb a1 b1 a2 b2 : Z) : Z * Z :=
  (line_add Ma a1 a2, line_add Mb b1 b2).

Definition het_sum (M : Z) (remap : Z -> Z) (a b : Z) : Z :=
  line_add M a (line_remap M remap b).

(** ========================================================================= *)
(** 2. UNIVERSAL ALGEBRAIC LAWS (PROVED ONCE FOR ALL DOMAINS)                 *)
(** ========================================================================= *)

Theorem line_add_disp : forall M p q,
  line_add M p q - M = (p - M) + (q - M).
Proof. intros. unfold line_add, P00_NumberLine.omul_raw. ring. Qed.

Theorem line_sub_disp : forall M p q,
  line_sub M p q - M = (p - M) - (q - M).
Proof. intros. unfold line_sub. ring. Qed.

Theorem line_reflect_disp : forall M p,
  line_reflect M p - M = - (p - M).
Proof. intros. unfold line_reflect. ring. Qed.

Theorem line_scale_disp : forall M n p,
  line_scale M n p - M = Z.of_nat n * (p - M).
Proof. intros. unfold line_scale. ring. Qed.

Theorem line_remap_disp : forall M f p,
  line_remap M f p - M = f (p - M).
Proof. intros. unfold line_remap. ring. Qed.

Theorem line_add_comm : forall M p q, line_add M p q = line_add M q p.
Proof. intros. unfold line_add, P00_NumberLine.omul_raw. ring. Qed.

Theorem line_add_assoc : forall M p q r,
  line_add M (line_add M p q) r = line_add M p (line_add M q r).
Proof. intros. unfold line_add, P00_NumberLine.omul_raw. ring. Qed.

Theorem line_add_id_r : forall M p, line_add M p M = p.
Proof. intros. unfold line_add, P00_NumberLine.omul_raw. ring. Qed.

Theorem line_add_id_l : forall M p, line_add M M p = p.
Proof. intros. unfold line_add, P00_NumberLine.omul_raw. ring. Qed.

Theorem line_sub_self : forall M p, line_sub M p p = M.
Proof. intros. unfold line_sub. ring. Qed.

Theorem line_add_sub_cancel : forall M p q, line_sub M (line_add M p q) q = p.
Proof. intros. unfold line_add, P00_NumberLine.omul_raw, line_sub. ring. Qed.

Theorem line_reflect_involutive : forall M p, line_reflect M (line_reflect M p) = p.
Proof. intros. unfold line_reflect. ring. Qed.

Theorem line_sub_is_add_reflect : forall M p q,
  line_sub M p q = line_add M p (line_reflect M q).
Proof. intros. unfold line_sub, line_add, P00_NumberLine.omul_raw, line_reflect. ring. Qed.

Theorem line_add_mod_zero : forall N p q,
  line_add_mod 0 N p q = (p + q) mod N.
Proof. intros. unfold line_add_mod, line_add, P00_NumberLine.omul_raw. f_equal. ring. Qed.

Theorem line_sub_mod_zero : forall N p q,
  line_sub_mod 0 N p q = (p - q) mod N.
Proof. intros. unfold line_sub_mod, line_sub. f_equal. ring. Qed.

Theorem line_reflect_mod_zero : forall N p,
  line_reflect_mod 0 N p = (- p) mod N.
Proof. intros. unfold line_reflect_mod, line_reflect. f_equal. Qed.

Theorem het_sum_disp : forall M remap a b,
  het_sum M remap a b - M = (a - M) + remap (b - M).
Proof. intros. unfold het_sum, line_add, P00_NumberLine.omul_raw, line_remap. ring. Qed.

(** Canonical CSD tap-list evaluator lowered from P07_CsdLadder so P02/P02d
    and P07 share one number-line tap primitive without higher-P imports. *)
Definition tap : Type := (Z * Z)%type.

Definition apply_tap (v : Z) (t : tap) : Z :=
  let '(sh, sg) := t in
  let term := if sh <? 0 then Z.shiftl v (- sh) else Z.shiftr v sh in
  if sg <? 0 then - term else term.

Fixpoint ladder (ts : list tap) (v : Z) : Z :=
  match ts with
  | nil => 0
  | cons t r => apply_tap v t + ladder r v
  end.

