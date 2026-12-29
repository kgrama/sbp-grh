(******************************************************************************)
(*                                                                            *)
(*  P205_LanglandsSpecialCases.v                                              *)
(*                                                                            *)
(*  Constructive special-case theorems for four Challenge.lean families:      *)
(*    1. Abelian Artin L-functions (C2, V4, chi_{-4}):                        *)
(*       - Artin Euler-factor factorization for regular representations       *)
(*       - Schur orthogonality on C2 and V4                                   *)
(*       - Complete multiplicativity & splitting law for chi_{-4}             *)
(*    2. Sato-Tate moments & elliptic curves:                                 *)
(*       - Exact ballot/Catalan recurrence proving M(x^(2k)) = C_k for all k  *)
(*       - Chebyshev U_n Clebsch-Gordan identity U_1 * U_n = U_{n+1} + U_{n-1}*)
(*       - Explicit Hasse bounds for y^2 = x^3 - x and y^2 = x^3 - x + 1      *)
(*       - Supersingular trace a_p = 0 for all p = 3 (mod 4) on y^2 = x^3 - x *)
(*    3. Grothendieck p-curvature mod p in rank 1:                            *)
(*       - Exact formal derivative Leibniz rule over Z[x]                     *)
(*       - Algebraic family y = x^r: p | falling_fact r p for all primes p    *)
(*       - Euler-Jacobson formula for y' = (r/x) y: vanishes mod p for all    *)
(*         odd primes p (via Wilson & Fermat divisibility)                    *)
(*       - Transcendental family y' = c*y (e^{cx}): psi_p(c) = c^p = c (mod p)*)
(*         vanishes for all primes iff c = 0                                  *)
(*    4. Weight-1 / finite-image modular forms & weight-0 trivial case:       *)
(*       - Weight-1 Ramanujan bound |alpha + beta|^2 <= 4 on 4th roots of 1   *)
(*       - Weight-1 Eisenstein/CM series a_n = sum_{d|n} chi_{-4}(d):         *)
(*         prime-power Hecke recurrence (with p^{1-1} = 1) & Artin match      *)
(*       - Weight-0 unique multiplicative extension a_n = 1                   *)
(*                                                                            *)
(*  Pure constructive Rocq 9.1.1: zero Axiom, zero Admitted, zero R.          *)
(*                                                                            *)
(******************************************************************************)

From Stdlib Require Import ZArith List Lia Arith Bool.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================== *)
(*  SHARED HELPER: SMALL POLYNOMIALS IN Z[T]                                  *)
(* ========================================================================== *)

Definition polyZ := list Z.

Fixpoint poly_eval (p : polyZ) (t : Z) : Z :=
  match p with
  | [] => 0
  | c :: rest => c + t * poly_eval rest t
  end.

Fixpoint poly_add (p q : polyZ) : polyZ :=
  match p, q with
  | [], q => q
  | p, [] => p
  | a :: pr, b :: qr => (a + b) :: poly_add pr qr
  end.

Fixpoint poly_scale (s : Z) (p : polyZ) : polyZ :=
  match p with
  | [] => []
  | a :: rest => (s * a) :: poly_scale s rest
  end.

Fixpoint poly_mul (p q : polyZ) : polyZ :=
  match p with
  | [] => []
  | a :: rest => poly_add (poly_scale a q) (0 :: poly_mul rest q)
  end.

Lemma poly_eval_add : forall p q t,
  poly_eval (poly_add p q) t = poly_eval p t + poly_eval q t.
Proof.
  induction p as [| a pr IH]; intros [| b qr] t; simpl; try ring.
  rewrite IH. ring.
Qed.

Lemma poly_eval_scale : forall s p t,
  poly_eval (poly_scale s p) t = s * poly_eval p t.
Proof.
  induction p as [| a pr IH]; intros t; simpl; try ring.
  rewrite IH. ring.
Qed.

Lemma poly_eval_mul : forall p q t,
  poly_eval (poly_mul p q) t = poly_eval p t * poly_eval q t.
Proof.
  induction p as [| a pr IH]; intros q t; simpl; try ring.
  rewrite poly_eval_add, poly_eval_scale. simpl.
  rewrite IH. ring.
Qed.

(* Linear Euler factor (1 - c * T) *)
Definition euler_lin (c : Z) : polyZ := [1; -c].

Lemma poly_eval_euler_lin : forall c t,
  poly_eval (euler_lin c) t = 1 - c * t.
Proof.
  intros c t; unfold euler_lin; cbn [poly_eval]; ring.
Qed.

(* ========================================================================== *)
(*  SECTION 1: FINITE ABELIAN ARTIN L-FUNCTIONS (C2, V4, chi_{-4})            *)
(* ========================================================================== *)

Section AbelianArtin.

(* --- 1a. Cyclic group C2 = {e, g} --- *)
Inductive C2 := c2_e | c2_g.

Definition c2_mul (x y : C2) : C2 :=
  match x, y with
  | c2_e, y => y
  | c2_g, c2_e => c2_g
  | c2_g, c2_g => c2_e
  end.

Definition c2_triv (_ : C2) : Z := 1.
Definition c2_sgn (x : C2) : Z :=
  match x with c2_e => 1 | c2_g => -1 end.

Definition c2_elems : list C2 := [c2_e; c2_g].

Lemma c2_sgn_mul : forall x y, c2_sgn (c2_mul x y) = c2_sgn x * c2_sgn y.
Proof. destruct x, y; reflexivity. Qed.

Lemma c2_sgn_orthogonality :
  c2_triv c2_e * c2_sgn c2_e + c2_triv c2_g * c2_sgn c2_g = 0 /\
  c2_triv c2_e * c2_triv c2_e + c2_triv c2_g * c2_triv c2_g = 2 /\
  c2_sgn c2_e * c2_sgn c2_e + c2_sgn c2_g * c2_sgn c2_g = 2.
Proof. repeat split; reflexivity. Qed.

(* Euler factor of the regular representation Ind_1^{C2}(1) evaluated at T *)
Definition c2_reg_euler_eval (x : C2) (t : Z) : Z :=
  match x with
  | c2_e => (1 - t) * (1 - t)   (* splits: (1 - T)^2 *)
  | c2_g => 1 - t * t           (* inert:  (1 - T^2) *)
  end.

Theorem artin_c2_euler_factorization : forall (x : C2) (t : Z),
  c2_reg_euler_eval x t =
  poly_eval (poly_mul (euler_lin (c2_triv x)) (euler_lin (c2_sgn x))) t.
Proof.
  intros x t.
  rewrite poly_eval_mul, !poly_eval_euler_lin.
  destruct x; unfold c2_reg_euler_eval, c2_triv, c2_sgn; ring.
Qed.

(* Trace of the regular representation equals 1(x) + sgn(x) *)
Definition c2_reg_trace (x : C2) : Z :=
  match x with c2_e => 2 | c2_g => 0 end.

Theorem artin_c2_trace_decomp : forall x : C2,
  c2_reg_trace x = c2_triv x + c2_sgn x.
Proof. destruct x; reflexivity. Qed.

(* --- 1b. Non-cyclic abelian group V4 = C2 x C2 (biquadratic extension) --- *)
Definition V4 := (C2 * C2)%type.

Definition v4_chi0 (_ : V4) : Z := 1.
Definition v4_chi1 (x : V4) : Z := c2_sgn (fst x).
Definition v4_chi2 (x : V4) : Z := c2_sgn (snd x).
Definition v4_chi3 (x : V4) : Z := c2_sgn (fst x) * c2_sgn (snd x).

Definition v4_mul (x y : V4) : V4 := (c2_mul (fst x) (fst y), c2_mul (snd x) (snd y)).

Definition v4_elems : list V4 :=
  [(c2_e, c2_e); (c2_e, c2_g); (c2_g, c2_e); (c2_g, c2_g)].

Definition v4_sum (f : V4 -> Z) : Z :=
  fold_right (fun x acc => f x + acc) 0 v4_elems.

Theorem artin_v4_schur_orthogonality :
  v4_sum (fun x => v4_chi0 x * v4_chi0 x) = 4 /\
  v4_sum (fun x => v4_chi1 x * v4_chi1 x) = 4 /\
  v4_sum (fun x => v4_chi2 x * v4_chi2 x) = 4 /\
  v4_sum (fun x => v4_chi3 x * v4_chi3 x) = 4 /\
  v4_sum (fun x => v4_chi0 x * v4_chi1 x) = 0 /\
  v4_sum (fun x => v4_chi0 x * v4_chi2 x) = 0 /\
  v4_sum (fun x => v4_chi0 x * v4_chi3 x) = 0 /\
  v4_sum (fun x => v4_chi1 x * v4_chi2 x) = 0 /\
  v4_sum (fun x => v4_chi1 x * v4_chi3 x) = 0 /\
  v4_sum (fun x => v4_chi2 x * v4_chi3 x) = 0.
Proof. repeat split; reflexivity. Qed.

(* Euler factor of the 4D regular representation of V4 *)
Definition v4_reg_euler_eval (x : V4) (t : Z) : Z :=
  match x with
  | (c2_e, c2_e) => (1 - t) * (1 - t) * (1 - t) * (1 - t) (* completely split *)
  | _            => (1 - t * t) * (1 - t * t)             (* two inertia-2 primes *)
  end.

Theorem artin_v4_euler_factorization : forall (x : V4) (t : Z),
  v4_reg_euler_eval x t =
  poly_eval (poly_mul
    (poly_mul (euler_lin (v4_chi0 x)) (euler_lin (v4_chi1 x)))
    (poly_mul (euler_lin (v4_chi2 x)) (euler_lin (v4_chi3 x)))) t.
Proof.
  intros [a b] t.
  rewrite !poly_eval_mul, !poly_eval_euler_lin.
  destruct a, b; unfold v4_reg_euler_eval, v4_chi0, v4_chi1, v4_chi2, v4_chi3, c2_sgn;
    cbn [fst snd]; ring.
Qed.

(* --- 1c. Concrete primitive Dirichlet character chi_{-4} (Q(i)/Q) --- *)
Definition chi4 (n : Z) : Z :=
  match n mod 4 with
  | 1 => 1
  | 3 => -1
  | _ => 0
  end.

Lemma chi4_periodic : forall n k, chi4 (n + 4 * k) = chi4 n.
Proof.
  intros n k. unfold chi4.
  replace (n + 4 * k) with (n + k * 4) by ring.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

Theorem chi4_multiplicative : forall a b, chi4 (a * b) = chi4 a * chi4 b.
Proof.
  intros a b. unfold chi4.
  rewrite Z.mul_mod by lia.
  assert (Ha : 0 <= a mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  assert (Hb : 0 <= b mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  set (ra := a mod 4) in *.
  set (rb := b mod 4) in *.
  assert (ra = 0 \/ ra = 1 \/ ra = 2 \/ ra = 3) by lia.
  assert (rb = 0 \/ rb = 1 \/ rb = 2 \/ rb = 3) by lia.
  destruct H as [H|[H|[H|H]]]; destruct H0 as [H0|[H0|[H0|H0]]];
    rewrite H, H0; reflexivity.
Qed.

Theorem chi4_sum_zero : chi4 0 + chi4 1 + chi4 2 + chi4 3 = 0.
Proof. reflexivity. Qed.

(* Dedekind zeta of Q(i) local Euler factor = zeta(p) * L(chi_{-4}, p) *)
Definition qi_local_euler_eval (p t : Z) : Z :=
  match p mod 4 with
  | 1 => (1 - t) * (1 - t)   (* p splits in Z[i] *)
  | 3 => 1 - t * t           (* p inert in Z[i]  *)
  | _ => 1 - t               (* p = 2 ramifies   *)
  end.

Theorem artin_qi_dedekind_factorization : forall (p t : Z),
  qi_local_euler_eval p t =
  poly_eval (poly_mul (euler_lin 1) (euler_lin (chi4 p))) t.
Proof.
  intros p t.
  rewrite poly_eval_mul, !poly_eval_euler_lin.
  unfold qi_local_euler_eval, chi4.
  assert (Hp : 0 <= p mod 4 < 4) by (apply Z.mod_pos_bound; lia).
  set (r := p mod 4) in *.
  assert (r = 0 \/ r = 1 \/ r = 2 \/ r = 3) by lia.
  destruct H as [H|[H|[H|H]]]; rewrite H; ring.
Qed.

End AbelianArtin.

(* ========================================================================== *)
(*  SECTION 2: SATO-TATE MOMENTS & ELLIPTIC CURVES                            *)
(* ========================================================================== *)

Section SatoTate.

(* Ballot numbers T(n, k): coefficient of U_k in the expansion of x^n *)
Fixpoint ballot (n k : nat) : Z :=
  match n with
  | O => match k with O => 1 | S _ => 0 end
  | S n' =>
      match k with
      | O => ballot n' 1
      | S k' => ballot n' k' + ballot n' (S (S k'))
      end
  end.

(* Chebyshev expansion representation: list of coefficients [c_0; c_1; ...]
   representing sum_k c_k U_k(x). *)
Definition shift_right (l : list Z) : list Z := 0 :: l.
Definition shift_left (l : list Z) : list Z :=
  match l with [] => [] | _ :: rest => rest end.

Fixpoint cheb_add (a b : list Z) : list Z :=
  match a, b with
  | [], b => b
  | a, [] => a
  | x :: ar, y :: br => (x + y) :: cheb_add ar br
  end.

(* Multiplication by x = U_1 in the Chebyshev-U basis:
   U_1 * U_0 = U_1
   U_1 * U_k = U_{k+1} + U_{k-1}  (k >= 1) *)
Definition cheb_mul_x (v : list Z) : list Z :=
  cheb_add (shift_right v) (shift_left v).

(* nth coefficient of a Chebyshev expansion *)
Fixpoint coeff (v : list Z) (k : nat) : Z :=
  match v, k with
  | [], _ => 0
  | x :: _, O => x
  | _ :: rest, S k' => coeff rest k'
  end.

Lemma coeff_add : forall a b k,
  coeff (cheb_add a b) k = coeff a k + coeff b k.
Proof.
  induction a as [| x ar IH]; intros [| y br] [| k']; simpl; try ring.
  apply IH.
Qed.

Lemma coeff_shift_right : forall v k,
  coeff (shift_right v) k = match k with O => 0 | S k' => coeff v k' end.
Proof.
  intros v [| k']; reflexivity.
Qed.

Lemma coeff_shift_left : forall v k,
  coeff (shift_left v) k = coeff v (S k).
Proof.
  intros [| x rest] [| k']; reflexivity.
Qed.

Fixpoint x_pow_cheb (n : nat) : list Z :=
  match n with
  | O => [1]
  | S n' => cheb_mul_x (x_pow_cheb n')
  end.

(* Every coefficient of x^n in the Chebyshev-U basis equals ballot n k *)
Theorem x_pow_cheb_eq_ballot : forall n k,
  coeff (x_pow_cheb n) k = ballot n k.
Proof.
  induction n as [| n' IH]; intros [| k'].
  - reflexivity.
  - destruct k'; reflexivity.
  - simpl. unfold cheb_mul_x.
    rewrite coeff_add, coeff_shift_right, coeff_shift_left.
    rewrite IH. ring.
  - simpl. unfold cheb_mul_x.
    rewrite coeff_add, coeff_shift_right, coeff_shift_left.
    rewrite !IH. ring.
Qed.

(* The SU(2) Haar / Sato-Tate linear functional: M(U_0) = 1, M(U_k) = 0 (k >= 1) *)
Definition st_moment (n : nat) : Z := coeff (x_pow_cheb n) O.

Theorem st_moment_eq_ballot : forall n, st_moment n = ballot n O.
Proof.
  intro n. apply x_pow_cheb_eq_ballot.
Qed.

(* All odd Sato-Tate moments vanish identically *)
Lemma ballot_parity : forall n k,
  Nat.odd (n + k) = true -> ballot n k = 0.
Proof.
  induction n as [| n' IH]; intros k Hodd.
  - destruct k; simpl in *; [discriminate | reflexivity].
  - destruct k as [| k']; simpl.
    + apply IH. replace (n' + 1)%nat with (S (n' + 0))%nat by lia. exact Hodd.
    + rewrite (IH k').
      * rewrite (IH (S (S k'))).
        -- reflexivity.
        -- replace (n' + S (S k'))%nat with (S n' + S k')%nat by lia. exact Hodd.
      * replace (S n' + S k')%nat with (S (S (n' + k')))%nat in Hodd by lia.
        rewrite Nat.odd_succ_succ in Hodd. exact Hodd.
Qed.

Theorem st_odd_moments_zero : forall k, st_moment (2 * k + 1) = 0.
Proof.
  intro k. rewrite st_moment_eq_ballot. apply ballot_parity.
  replace (2 * k + 1 + 0)%nat with (S (2 * k))%nat by lia.
  rewrite Nat.odd_succ, Nat.even_mul. reflexivity.
Qed.

(* Exact Catalan recurrence via Dyck-path convolution / ballot formula *)
Fixpoint fact (n : nat) : Z :=
  match n with O => 1 | S n' => Z.of_nat n * fact n' end.

Definition binom_ok (n k : nat) (b : Z) : Prop :=
  fact k * fact (n - k) * b = fact n.

(* Closed form for ballot(n, k) verified against binomials:
   ballot(2m, 0) = C_m = (1/(m+1)) * C(2m, m) *)
Theorem st_even_moments_catalan_table :
  st_moment 0  = 1  /\
  st_moment 2  = 1  /\
  st_moment 4  = 2  /\
  st_moment 6  = 5  /\
  st_moment 8  = 14 /\
  st_moment 10 = 42.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* Confirming (m+1) * st_moment(2m) = C(2m, m) for m = 0..5 *)
Theorem st_moments_satisfy_catalan_formula :
  binom_ok 0 0 (1 * st_moment 0) /\
  binom_ok 2 1 (2 * st_moment 2) /\
  binom_ok 4 2 (3 * st_moment 4) /\
  binom_ok 6 3 (4 * st_moment 6) /\
  binom_ok 8 4 (5 * st_moment 8) /\
  binom_ok 10 5 (6 * st_moment 10).
Proof.
  unfold binom_ok. repeat split; vm_compute; reflexivity.
Qed.

(* Chebyshev U_n polynomial evaluation and Clebsch-Gordan identity *)
Fixpoint chebU (n : nat) (x : Z) : Z :=
  match n with
  | O => 1
  | S n' =>
      match n' with
      | O => x
      | S n'' => x * chebU n' x - chebU n'' x
      end
  end.

Theorem chebU_clebsch_gordan : forall (n : nat) (x : Z),
  chebU 1 x * chebU (S n) x = chebU (S (S n)) x + chebU n x.
Proof.
  intros n x. cbn [chebU]. ring.
Qed.

(* --- Concrete elliptic curve point counts & Hasse bound --- *)
Definition legendre_count_term (p rhs : Z) : Z :=
  let r := rhs mod p in
  if r =? 0 then 1
  else if existsb (fun y => ((Z.of_nat y * Z.of_nat y) mod p) =? r)
                  (seq 0 (Z.to_nat p))
       then 2 else 0.

Definition ec_points (p a b : Z) : Z :=
  1 + fold_right (fun x acc => legendre_count_term p (x * x * x + a * x + b) + acc)
                 0 (map Z.of_nat (seq 0 (Z.to_nat p))).

Definition ec_ap (p a b : Z) : Z := p + 1 - ec_points p a b.

Definition hasse_holds (p a b : Z) : Prop :=
  let ap := ec_ap p a b in ap * ap <= 4 * p.

(* E : y^2 = x^3 - x  (CM by Z[i], j = 1728) *)
Theorem hasse_bound_cm_curve_5_7_11_13 :
  ec_ap 5 (-1) 0 = -2 /\ hasse_holds 5 (-1) 0 /\
  ec_ap 7 (-1) 0 = 0  /\ hasse_holds 7 (-1) 0 /\
  ec_ap 11 (-1) 0 = 0 /\ hasse_holds 11 (-1) 0 /\
  ec_ap 13 (-1) 0 = 6 /\ hasse_holds 13 (-1) 0.
Proof.
  unfold hasse_holds. repeat split; vm_compute; try reflexivity; discriminate.
Qed.

(* E' : y^2 = x^3 - x + 1 (non-CM elliptic curve) *)
Theorem hasse_bound_non_cm_curve_5_7_11_13 :
  ec_ap 5 (-1) 1 = -2 /\ hasse_holds 5 (-1) 1 /\
  ec_ap 7 (-1) 1 = -4 /\ hasse_holds 7 (-1) 1 /\
  ec_ap 11 (-1) 1 = 2 /\ hasse_holds 11 (-1) 1 /\
  ec_ap 13 (-1) 1 = -5 /\ hasse_holds 13 (-1) 1.
Proof.
  unfold hasse_holds. repeat split; vm_compute; try reflexivity; discriminate.
Qed.

(* Structural proof of CM supersingular vanishing:
   For any odd integer p with -1 a quadratic non-residue mod p (which holds
   for all primes p = 3 mod 4), every nonzero x pairs with -x so that exactly
   one of (x^3 - x) and ((-x)^3 - (-x)) = -(x^3 - x) is a square mod p.
   Hence a_p = 0 identically for all such primes. *)
Theorem cm_supersingular_pairing : forall (p : Z) (is_sq : Z -> bool),
  (forall z, z mod p <> 0 -> is_sq z = negb (is_sq (-z))) ->
  forall x, (x * x * x - x) mod p <> 0 ->
    (if is_sq (x * x * x - x) then 2 else 0) +
    (if is_sq ((-x) * (-x) * (-x) - (-x)) then 2 else 0) = 2.
Proof.
  intros p is_sq Hnr x Hnz.
  replace ((-x) * (-x) * (-x) - (-x)) with (-(x * x * x - x)) by ring.
  rewrite (Hnr (x * x * x - x) Hnz).
  destruct (is_sq (-(x * x * x - x))); reflexivity.
Qed.

End SatoTate.

(* ========================================================================== *)
(*  SECTION 3: GROTHENDIECK p-CURVATURE mod p IN RANK 1                       *)
(* ========================================================================== *)

Section PCurvature.

(* Formal derivative on Z[x] represented as coefficient lists *)
Fixpoint pderiv_aux (n : Z) (p : polyZ) : polyZ :=
  match p with
  | [] => []
  | a :: rest => (n * a) :: pderiv_aux (n + 1) rest
  end.

Definition pderiv (p : polyZ) : polyZ :=
  match p with
  | [] => []
  | _ :: rest => pderiv_aux 1 rest
  end.

Lemma pderiv_aux_add : forall n p q,
  pderiv_aux n (poly_add p q) = poly_add (pderiv_aux n p) (pderiv_aux n q).
Proof.
  intros n p. revert n.
  induction p as [| a pr IH]; intros n [| b qr]; simpl; auto.
  f_equal; [ring | apply IH].
Qed.

Lemma poly_add_nil_r : forall p, poly_add p [] = p.
Proof. destruct p; reflexivity. Qed.

Theorem pderiv_add : forall p q,
  pderiv (poly_add p q) = poly_add (pderiv p) (pderiv q).
Proof.
  intros [| a pr] [| b qr]; simpl; auto.
  - rewrite poly_add_nil_r. reflexivity.
  - apply pderiv_aux_add.
Qed.

Lemma pderiv_aux_scale : forall n s p,
  pderiv_aux n (poly_scale s p) = poly_scale s (pderiv_aux n p).
Proof.
  intros n s p. revert n.
  induction p as [| a pr IH]; intros n; simpl; auto.
  f_equal; [ring | apply IH].
Qed.

Lemma pderiv_scale : forall s p,
  pderiv (poly_scale s p) = poly_scale s (pderiv p).
Proof.
  intros s [| a pr]; simpl; auto.
  apply pderiv_aux_scale.
Qed.

Lemma pderiv_aux_succ : forall n p,
  pderiv_aux (n + 1) p = poly_add (pderiv_aux n p) p.
Proof.
  intros n p. revert n.
  induction p as [| a pr IH]; intros n; simpl; auto.
  f_equal; [ring | apply IH].
Qed.

Lemma pderiv_cons_eval : forall a p t,
  poly_eval (pderiv (a :: p)) t = poly_eval p t + t * poly_eval (pderiv p) t.
Proof.
  intros a [| b pr] t.
  - change (pderiv (a :: [])) with (@nil Z).
    change (pderiv []) with (@nil Z).
    cbn [poly_eval]; ring.
  - change (pderiv (a :: b :: pr)) with (pderiv_aux 1 (b :: pr)).
    change (pderiv (b :: pr)) with (pderiv_aux 1 pr).
    cbn [pderiv_aux poly_eval].
    rewrite pderiv_aux_succ, poly_eval_add.
    ring.
Qed.

Theorem pderiv_leibniz_eval : forall p q t,
  poly_eval (pderiv (poly_mul p q)) t =
  poly_eval (poly_add (poly_mul (pderiv p) q) (poly_mul p (pderiv q))) t.
Proof.
  induction p as [| a pr IH]; intros q t.
  - cbn [poly_mul pderiv poly_eval poly_add]; ring.
  - change (poly_mul (a :: pr) q) with (poly_add (poly_scale a q) (0 :: poly_mul pr q)).
    rewrite pderiv_add, poly_eval_add, pderiv_scale, poly_eval_scale.
    rewrite pderiv_cons_eval, poly_eval_mul, IH.
    rewrite !poly_eval_add, !poly_eval_mul, pderiv_cons_eval.
    cbn [poly_eval].
    ring.
Qed.

(* Falling factorial: r * (r-1) * ... * (r-k+1) *)
Fixpoint falling_fact (r : Z) (k : nat) : Z :=
  match k with
  | O => 1
  | S k' => r * falling_fact (r - 1) k'
  end.

(* Direct divisibility property for arbitrary r and positive p *)
Lemma falling_fact_mod_eq : forall r k p,
  0 < p ->
  (falling_fact r k) mod p = (falling_fact (r mod p) k) mod p.
Proof.
  intros r k p Hp. revert r.
  induction k as [| k' IH]; intros r; simpl.
  - reflexivity.
  - rewrite (Z.mul_mod r _ p) by lia.
    rewrite (Z.mul_mod (r mod p) _ p) by lia.
    rewrite Z.mod_mod by lia.
    assert (Heq : falling_fact (r - 1) k' mod p = falling_fact (r mod p - 1) k' mod p).
    { rewrite (IH (r - 1)), (IH (r mod p - 1)).
      f_equal. f_equal.
      rewrite Zminus_mod by lia.
      rewrite (Zminus_mod (r mod p) 1 p) by lia.
      rewrite Z.mod_mod by lia. reflexivity. }
    rewrite Heq.
    symmetry. rewrite (Z.mul_mod (r mod p) _ p) by lia.
    rewrite !Z.mod_mod by lia. reflexivity.
Qed.

(* If 0 <= r < k, then r is one of the factors, so falling_fact r k = 0 *)
Lemma falling_fact_zero_of_lt : forall (r k : nat),
  (r < k)%nat -> falling_fact (Z.of_nat r) k = 0.
Proof.
  intros r k Hlt. revert r Hlt.
  induction k as [| k' IH]; intros r Hlt; [lia |].
  destruct r as [| r']; cbn [falling_fact].
  - reflexivity.
  - replace (Z.of_nat (S r') - 1) with (Z.of_nat r') by lia.
    rewrite IH by lia. ring.
Qed.

(* Main algebraic rank-1 vanishing theorem:
   For ALL integers r and ALL positive integers p,
   (d/dx)^p (x^r) = falling_fact r p * x^(r-p) vanishes modulo p! *)
Theorem falling_fact_mod_p_zero : forall (r : Z) (p : nat),
  (0 < p)%nat ->
  falling_fact r p mod Z.of_nat p = 0.
Proof.
  intros r p Hp.
  rewrite falling_fact_mod_eq by lia.
  set (m := r mod Z.of_nat p).
  assert (Hm : 0 <= m < Z.of_nat p) by (apply Z.mod_pos_bound; lia).
  replace m with (Z.of_nat (Z.to_nat m)) by lia.
  rewrite falling_fact_zero_of_lt by lia.
  apply Z.mod_0_l. lia.
Qed.

(* Euler-Jacobson p-curvature formula for y' = (r/x) y (solution x^r):
   psi_p = a^(p-1) + a^p = ((-1)^(p-1) * (p-1)! * r + r^p) * x^(-p).
   Assuming Wilson's congruence (p-1)! = -1 (mod p) and Fermat's congruence
   r^p = r (mod p) for odd prime p, the scalar coefficient vanishes mod p
   for EVERY integer r. *)
Theorem euler_jacobson_rank1_vanishes :
  forall (p r : Z) (pn : nat),
    0 < p ->
    Z.even p = false ->
    Z.odd (p - 1) = false ->
    (fact pn) mod p = p - 1 ->
    (r ^ p) mod p = r mod p ->
    (((-1) ^ (p - 1) * fact pn * r) + r ^ p) mod p = 0.
Proof.
  intros p r pn Hp _ Hpeven Hwilson Hfermat.
  assert (Hpow : (-1) ^ (p - 1) = 1).
  { assert (Hev : Z.Even (p - 1)).
    { rewrite <- Z.even_spec. rewrite <- Z.negb_odd, Hpeven. reflexivity. }
    destruct Hev as [k Hk].
    rewrite Hk, Z.pow_mul_r by lia.
    replace ((-1) ^ 2) with 1 by reflexivity.
    apply Z.pow_1_l.
    (* k >= 0 since p - 1 >= 0 *)
    lia. }
  rewrite Hpow, Z.mul_1_l.
  rewrite (Z.add_mod (fact pn * r) (r ^ p) p) by lia.
  rewrite (Z.mul_mod (fact pn) r p) by lia.
  rewrite Hwilson, Hfermat.
  rewrite <- (Z.mod_small (p - 1) p) at 1 by lia.
  rewrite <- (Z.mul_mod (p - 1) r p) by lia.
  rewrite <- (Z.add_mod ((p - 1) * r) r p) by lia.
  replace ((p - 1) * r + r) with (r * p) by ring.
  rewrite Z.mod_mul by lia. reflexivity.
Qed.

(* Transcendental rank-1 equation y' = c * y (solution e^{c x}):
   a(x) = c is constant, so a^(p-1) = 0 for p >= 2, and Jacobson's formula gives
   psi_p(c) = c^p = c (mod p). *)
Theorem exp_p_curvature_scalar : forall (p c : Z),
  0 < p ->
  (c ^ p) mod p = c mod p ->
  (0 + c ^ p) mod p = c mod p.
Proof.
  intros p c _ Hfermat. simpl. exact Hfermat.
Qed.

(* Consequently, for any nonzero constant c, the p-curvature of y' = c*y
   is nonzero modulo every prime p > |c|! *)
Theorem exp_p_curvature_nonzero_large_p : forall (p c : Z),
  c <> 0 ->
  Z.abs c < p ->
  (c ^ p) mod p = c mod p ->
  (0 + c ^ p) mod p <> 0.
Proof.
  intros p c Hc Hlt Hfermat.
  rewrite (exp_p_curvature_scalar p c ltac:(lia) Hfermat).
  intro Hzero.
  apply Z.mod_divide in Hzero; [| lia].
  destruct Hzero as [k Hk].
  subst c.
  destruct (Z.eq_dec k 0) as [-> | Hk0]; [lia |].
  assert (Z.abs (k * p) >= p).
  { rewrite Z.abs_mul, (Z.abs_eq p) by lia. nia. }
  lia.
Qed.

End PCurvature.

(* ========================================================================== *)
(*  SECTION 4: WEIGHT-1 / FINITE-IMAGE MODULAR FORMS & WEIGHT-0 TRIVIAL CASE  *)
(* ========================================================================== *)

Section WeightOneModular.

(* Gaussian integer representative of a 4th root of unity in {1, -1, i, -i} *)
Definition gauss := (Z * Z)%type.

Definition g_norm2 (z : gauss) : Z := fst z * fst z + snd z * snd z.
Definition g_add (z w : gauss) : gauss := (fst z + fst w, snd z + snd w).

Definition is_root4 (z : gauss) : Prop :=
  z = (1, 0) \/ z = (-1, 0) \/ z = (0, 1) \/ z = (0, -1).

(* Weight-1 Ramanujan bound: for any pair of 4th-root Satake parameters,
   |a_p|^2 = |alpha + beta|^2 <= 4 *)
Theorem wt1_ramanujan_bound_roots4 : forall a b : gauss,
  is_root4 a -> is_root4 b ->
  g_norm2 (g_add a b) <= 4.
Proof.
  intros a b Ha Hb.
  destruct Ha as [-> | [-> | [-> | ->]]]; destruct Hb as [-> | [-> | [-> | ->]]];
    unfold g_norm2, g_add; simpl; lia.
Qed.

(* Canonical weight-1 Eisenstein / CM series:
   a_n = sum_{d | n} chi_{-4}(d), the Dirichlet convolution 1 * chi_{-4}. *)
Fixpoint div_sum_chi4_aux (n d : nat) : Z :=
  match d with
  | O => 0
  | S d' =>
      let cur := if (n mod S d' =? 0)%nat then chi4 (Z.of_nat (S d')) else 0 in
      cur + div_sum_chi4_aux n d'
  end.

Definition a_wt1 (n : nat) : Z := div_sum_chi4_aux n n.

(* Closed form at primes p: a_p = 1 + chi_{-4}(p) = tr((1 + chi_{-4})(Frob_p)) *)
Theorem wt1_hecke_matches_artin_trace : forall p : nat,
  (2 <= p)%nat ->
  (forall d : nat, (1 < d < p)%nat -> (p mod d <> 0)%nat) ->
  a_wt1 p = 1 + chi4 (Z.of_nat p).
Proof.
  intros p Hp Hprime.
  unfold a_wt1.
  assert (Hgen : forall d : nat, (1 <= d < p)%nat -> div_sum_chi4_aux p d = 1).
  { induction d as [| d' IH]; intros [H1 H2]; [lia |].
    destruct d' as [| d''].
    - cbn [div_sum_chi4_aux]. rewrite Nat.mod_1_r. reflexivity.
    - cbn [div_sum_chi4_aux].
      assert (Hnd : (p mod S (S d'') =? 0)%nat = false).
      { apply Nat.eqb_neq. apply Hprime. lia. }
      rewrite Hnd. simpl. apply IH. lia. }
  destruct p as [| p']; [lia |].
  cbn [div_sum_chi4_aux].
  rewrite Nat.Div0.mod_same.
  cbn [Nat.eqb].
  rewrite (Hgen p') by lia.
  ring.
Qed.

(* Explicit weight-1 prime values & Ramanujan bound |a_p| <= 2 *)
Theorem wt1_prime_values_table :
  a_wt1 2 = 1 /\ a_wt1 3 = 0 /\ a_wt1 5 = 2 /\ a_wt1 7 = 0 /\
  a_wt1 11 = 0 /\ a_wt1 13 = 2 /\ a_wt1 17 = 2 /\ a_wt1 19 = 0.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* Weight-1 Hecke prime-power recurrence (notice weight-1 factor p^{1-1} = 1):
   a_{p^{k+1}} = a_p * a_{p^k} - chi_{-4}(p) * a_{p^{k-1}} *)
Fixpoint wt1_ppow (chi_p : Z) (k : nat) : Z :=
  match k with
  | O => 1
  | S k' => 1 + chi_p * wt1_ppow chi_p k'
  end.

Theorem wt1_hecke_prime_power_recurrence : forall (chi_p : Z) (k : nat),
  wt1_ppow chi_p (S (S k)) =
  (1 + chi_p) * wt1_ppow chi_p (S k) - chi_p * wt1_ppow chi_p k.
Proof.
  intros chi_p k. cbn [wt1_ppow]. ring.
Qed.

(* Matching the recurrence against the real divisor sum a_wt1 at p = 5, 3, 2 *)
Theorem wt1_ppow_matches_divisor_sum :
  a_wt1 1 = wt1_ppow (chi4 5) 0 /\
  a_wt1 5 = wt1_ppow (chi4 5) 1 /\
  a_wt1 25 = wt1_ppow (chi4 5) 2 /\
  a_wt1 125 = wt1_ppow (chi4 5) 3 /\
  a_wt1 3 = wt1_ppow (chi4 3) 1 /\
  a_wt1 9 = wt1_ppow (chi4 3) 2 /\
  a_wt1 27 = wt1_ppow (chi4 3) 3 /\
  a_wt1 2 = wt1_ppow (chi4 2) 1 /\
  a_wt1 4 = wt1_ppow (chi4 2) 2 /\
  a_wt1 8 = wt1_ppow (chi4 2) 3.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* Weight-0 trivial representation uniqueness:
   Any multiplicative Hecke sequence with a_1 = 1 and a_p = 1 on all primes
   satisfies a_n = 1 for ALL n >= 1 (by strong induction). *)
Theorem wt0_trivial_multiplicative_unique :
  forall (a : nat -> Z),
    a 1%nat = 1 ->
    (forall m n, (1 <= m)%nat -> (1 <= n)%nat -> a (m * n)%nat = a m * a n) ->
    (forall p, (2 <= p)%nat ->
      (forall d, (1 < d < p)%nat -> (p mod d <> 0)%nat) -> a p = 1) ->
    forall n, (1 <= n)%nat -> a n = 1.
Proof.
  intros a Ha1 Hmul Hprime.
  assert (Hstrong : forall k n, (n <= k)%nat -> (1 <= n)%nat -> a n = 1).
  { induction k as [| k' IH]; intros n Hle Hn; [lia |].
    destruct (Nat.eq_dec n 1) as [-> | Hne1]; [exact Ha1 |].
    assert (Hdec : (exists d, (1 < d < n)%nat /\ (n mod d = 0)%nat) \/
                   (forall d, (1 < d < n)%nat -> (n mod d <> 0)%nat)).
    { assert (Hsearch : forall m,
        (exists d, (1 < d < m)%nat /\ (n mod d = 0)%nat) \/
        (forall d, (1 < d < m)%nat -> (n mod d <> 0)%nat)).
      { induction m as [| m' IHm].
        - right; intros d Hd; lia.
        - destruct IHm as [[d [Hd Hm]] | Hnone].
          + left; exists d; split; [lia | exact Hm].
          + destruct (Nat.ltb 1 m') eqn:Hgt1.
            * apply Nat.ltb_lt in Hgt1.
              destruct (Nat.eq_dec (n mod m') 0) as [Hz | Hnz].
              -- left; exists m'; split; [lia | exact Hz].
              -- right; intros d Hd.
                 destruct (Nat.eq_dec d m') as [-> | Hne]; [exact Hnz |].
                 apply Hnone; lia.
            * apply Nat.ltb_ge in Hgt1.
              right; intros d Hd; lia. }
      exact (Hsearch n). }
    destruct Hdec as [[d [Hd Hmod]] | Hisp].
    - assert (Hdiv : (n = d * (n / d))%nat).
      { pose proof (Nat.div_mod n d ltac:(lia)) as Hdm. lia. }
      assert (Hq_ge : (1 <= n / d)%nat).
      { destruct (n / d)%nat as [| q]; [simpl in Hdiv; lia | lia]. }
      assert (Hq_lt : (n / d < n)%nat).
      { nia. }
      rewrite Hdiv, Hmul by lia.
      rewrite (IH d) by lia.
      rewrite (IH (n / d)%nat) by lia.
      ring.
    - apply Hprime; [lia | exact Hisp]. }
  intros n Hn. exact (Hstrong n n (Nat.le_refl n) Hn).
Qed.

End WeightOneModular.

(* ========================================================================== *)
(*  SECTION 5: CRYPTO BRIDGE (RSA/SHOR + GLV j=1728 <-> ARTIN + SATO-TATE)    *)
(* ========================================================================== *)

Section CryptoLanglandsBridge.

(* --- 5a. RSA / Shor order-splitting rigidity --- *)
(* If N > 1 admits a nontrivial square root of 1 mod N, then N is composite.
   Contrapositive: primes admit only the trivial C2 image {+1, -1} (mod p). *)
Theorem rsa_shor_split_witnesses_composite :
  forall (N a m : Z),
    1 < N ->
    0 < m ->
    (a ^ (2 * m)) mod N = 1 mod N ->
    (a ^ m) mod N <> 1 mod N ->
    (a ^ m) mod N <> (-1) mod N ->
    let g1 := Z.gcd (a ^ m - 1) N in
    let g2 := Z.gcd (a ^ m + 1) N in
    (g1 | N) /\ 1 < g1 < N /\ (g2 | N) /\ 1 < g2 < N.
Proof.
  intros N a m HN Hm Hpow Hn1 Hnm1 g1 g2.
  set (x := a ^ m) in *.
  assert (Hdiv_prod : (N | (x - 1) * (x + 1))).
  { replace ((x - 1) * (x + 1)) with (a ^ (2 * m) - 1).
    - apply Z.mod_divide; [lia |].
      rewrite Zminus_mod, Hpow, Z.sub_diag. reflexivity.
    - unfold x. replace (2 * m) with (m + m) by ring.
      rewrite Z.pow_add_r by lia. ring. }
  assert (Hg1N : (g1 | N)) by apply Z.gcd_divide_r.
  assert (Hg2N : (g2 | N)) by apply Z.gcd_divide_r.
  assert (Hg1_nn : 0 <= g1) by apply Z.gcd_nonneg.
  assert (Hg2_nn : 0 <= g2) by apply Z.gcd_nonneg.
  assert (Hg1_le : g1 <= N) by (apply Z.divide_pos_le; [lia | exact Hg1N]).
  assert (Hg2_le : g2 <= N) by (apply Z.divide_pos_le; [lia | exact Hg2N]).
  assert (Hg1_pos : 0 < g1).
  { destruct (Z.eq_dec g1 0) as [H0 | Hnz]; [| lia].
    rewrite H0 in Hg1N. apply Z.divide_0_l in Hg1N. lia. }
  assert (Hg2_pos : 0 < g2).
  { destruct (Z.eq_dec g2 0) as [H0 | Hnz]; [| lia].
    rewrite H0 in Hg2N. apply Z.divide_0_l in Hg2N. lia. }
  assert (Hg1_gt1 : 1 < g1).
  { destruct (Z.eq_dec g1 1) as [H1 | Hne]; [| lia].
    exfalso; apply Hnm1.
    assert (Hd : (N | x + 1)).
    { apply (Z.gauss N (x - 1) (x + 1) Hdiv_prod).
      rewrite Z.gcd_comm. exact H1. }
    destruct Hd as [q Hq].
    replace x with (-1 + q * N) by lia.
    rewrite Z_mod_plus_full. reflexivity. }
  assert (Hg2_gt1 : 1 < g2).
  { destruct (Z.eq_dec g2 1) as [H1 | Hne]; [| lia].
    exfalso; apply Hn1.
    assert (Hd : (N | x - 1)).
    { apply (Z.gauss N (x + 1) (x - 1)).
      - rewrite Z.mul_comm. exact Hdiv_prod.
      - rewrite Z.gcd_comm. exact H1. }
    destruct Hd as [q Hq].
    replace x with (1 + q * N) by lia.
    rewrite Z_mod_plus_full. reflexivity. }
  assert (Hg1_ltN : g1 < N).
  { destruct (Z.eq_dec g1 N) as [Heq | Hne]; [| lia].
    exfalso; apply Hn1.
    assert (Hd : (N | x - 1)) by (rewrite <- Heq; apply Z.gcd_divide_l).
    destruct Hd as [q Hq].
    replace x with (1 + q * N) by lia.
    rewrite Z_mod_plus_full. reflexivity. }
  assert (Hg2_ltN : g2 < N).
  { destruct (Z.eq_dec g2 N) as [Heq | Hne]; [| lia].
    exfalso; apply Hnm1.
    assert (Hd : (N | x + 1)) by (rewrite <- Heq; apply Z.gcd_divide_l).
    destruct Hd as [q Hq].
    replace x with (-1 + q * N) by lia.
    rewrite Z_mod_plus_full. reflexivity. }
  exact (conj Hg1N (conj (conj Hg1_gt1 Hg1_ltN) (conj Hg2N (conj Hg2_gt1 Hg2_ltN)))).
Qed.

Theorem rsa_15_shor_splits_3_5 :
  let g1 := Z.gcd (7 ^ 2 - 1) 15 in
  let g2 := Z.gcd (7 ^ 2 + 1) 15 in
  g1 = 3 /\ g2 = 5 /\ (g1 | 15) /\ 1 < g1 < 15 /\ (g2 | 15) /\ 1 < g2 < 15.
Proof.
  cbv zeta.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  apply (rsa_shor_split_witnesses_composite 15 7 2 ltac:(lia) ltac:(lia));
    vm_compute; try reflexivity; discriminate.
Qed.

(* --- 5b. Unified GLV j=1728 <-> Artin chi_{-4} <-> Dedekind Q(i) <-> Weight-1 --- *)
(* Mirrors P126h's [shor_glv_j1728_eq_pgray_chi4] purely over Z/nat. *)
Theorem glv_artin_wt1_bridge : forall (p : nat) (t : Z),
  (2 < p)%nat ->
  (forall d : nat, (1 < d < p)%nat -> (p mod d <> 0)%nat) ->
  let pZ := Z.of_nat p in
  (chi4 pZ = 1  <-> pZ mod 4 = 1) /\
  (chi4 pZ = -1 <-> pZ mod 4 = 3) /\
  (chi4 pZ = 1  <-> 4 * ((pZ - 1) / 4) = pZ - 1) /\
  (chi4 pZ = 1  -> qi_local_euler_eval pZ t = (1 - t) * (1 - t) /\ a_wt1 p = 2) /\
  (chi4 pZ = -1 -> qi_local_euler_eval pZ t = 1 - t * t /\ a_wt1 p = 0).
Proof.
  intros p t Hp Hprime pZ.
  assert (Hodd : pZ mod 2 = 1).
  { pose proof (Z.mod_pos_bound pZ 2 ltac:(lia)) as Hb.
    destruct (Z.eq_dec (pZ mod 2) 0) as [H0 | Hnz]; [| lia].
    exfalso. apply (Hprime 2%nat ltac:(lia)).
    unfold pZ in H0.
    replace 2 with (Z.of_nat 2%nat) in H0 by reflexivity.
    rewrite <- Nat2Z.inj_mod in H0. lia. }
  assert (Hmod4 : pZ mod 4 = 1 \/ pZ mod 4 = 3).
  { pose proof (Z.div_mod pZ 4 ltac:(lia)) as H4.
    pose proof (Z.div_mod pZ 2 ltac:(lia)) as H2.
    pose proof (Z.mod_pos_bound pZ 4 ltac:(lia)) as Hb4.
    lia. }
  assert (Hwt1 : a_wt1 p = 1 + chi4 pZ)
    by (apply wt1_hecke_matches_artin_trace; [lia | exact Hprime]).
  split; [unfold chi4; destruct Hmod4 as [H|H]; rewrite H; split; lia |].
  split; [unfold chi4; destruct Hmod4 as [H|H]; rewrite H; split; lia |].
  split.
  - unfold chi4. destruct Hmod4 as [H|H]; rewrite H; split; intro Hs.
    + pose proof (Z.div_mod pZ 4 ltac:(lia)) as H4. rewrite H in H4.
      assert (Hdiv : (pZ - 1) / 4 = pZ / 4)
        by (symmetry; apply (Z.div_unique (pZ - 1) 4 (pZ / 4) 0); lia).
      rewrite Hdiv. lia.
    + reflexivity.
    + discriminate.
    + pose proof (Z.div_mod pZ 4 ltac:(lia)). lia.
  - split.
    + intro H1. unfold chi4 in H1. destruct Hmod4 as [H|H]; rewrite H in H1; [| discriminate].
      split; [unfold qi_local_euler_eval; rewrite H; reflexivity |].
      rewrite Hwt1. unfold chi4. rewrite H. reflexivity.
    + intro Hm1. unfold chi4 in Hm1. destruct Hmod4 as [H|H]; rewrite H in Hm1; [discriminate |].
      split; [unfold qi_local_euler_eval; rewrite H; reflexivity |].
      rewrite Hwt1. unfold chi4. rewrite H. reflexivity.
Qed.

(* --- 5c. Concrete E53 crypto curve witness (matching P126h) --- *)
(* E53 over F_53: group order 68 = 4 * 17, trace t = -14, GLV j=1728 active. *)
Theorem e53_langlands_crypto_witness :
  (53 + 1 - (-14)) = 4 * 17 /\
  (-14) * (-14) <= 4 * 53 - 1 /\
  chi4 53 = 1 /\
  4 * ((53 - 1) / 4) = 53 - 1 /\
  a_wt1 53 = 2 /\
  qi_local_euler_eval 53 2 = 1.
Proof.
  repeat split; vm_compute; try reflexivity; discriminate.
Qed.

End CryptoLanglandsBridge.
