(* Auto-extracted from Rocq/Coq SBP modules: P116q_MatrixMultOpenProblems, P116n_MatrixMultiplication *)
(* Standalone runnable OCaml test script: ocamlopt -o run 66-matrix-mult-3x3-rank.ml && ./run *)


type __ = Obj.t
let __ = let rec f _ = Obj.repr f in Obj.repr f

type comparison =
| Eq
| Lt
| Gt

type 'a sig0 = 'a
  (* singleton inductive, whose constructor was exist *)

module Coq__1 = struct
 (** val add : int -> int -> int **)

 let rec add = (+)
end
include Coq__1

module Nat =
 struct
  (** val add : int -> int -> int **)

  let rec add n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> m)
      (fun p -> Stdlib.Int.succ (add p m))
      n

  (** val mul : int -> int -> int **)

  let rec mul n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 0)
      (fun p -> add m (mul p m))
      n

  (** val pow : int -> int -> int **)

  let rec pow n m =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> Stdlib.Int.succ 0)
      (fun m0 -> mul n (pow n m0))
      m
 end

module Pos =
 struct
  (** val succ : int -> int **)

  let rec succ x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> (fun p->2*p) (succ p))
      (fun p -> (fun p->1+2*p) p)
      (fun _ -> (fun p->2*p) 1)
      x

  (** val add : int -> int -> int **)

  let rec add x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->2*p) (add_carry p q0))
        (fun q0 -> (fun p->1+2*p) (add p q0))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (add p q0))
        (fun q0 -> (fun p->2*p) (add p q0))
        (fun _ -> (fun p->1+2*p) p)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->2*p) (succ q0))
        (fun q0 -> (fun p->1+2*p) q0)
        (fun _ -> (fun p->2*p) 1)
        y)
      x

  (** val add_carry : int -> int -> int **)

  and add_carry x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (add_carry p q0))
        (fun q0 -> (fun p->2*p) (add_carry p q0))
        (fun _ -> (fun p->1+2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->2*p) (add_carry p q0))
        (fun q0 -> (fun p->1+2*p) (add p q0))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (succ q0))
        (fun q0 -> (fun p->2*p) (succ q0))
        (fun _ -> (fun p->1+2*p) 1)
        y)
      x

  (** val pred_double : int -> int **)

  let rec pred_double x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> (fun p->1+2*p) ((fun p->2*p) p))
      (fun p -> (fun p->1+2*p) (pred_double p))
      (fun _ -> 1)
      x

  type mask =
  | IsNul
  | IsPos of int
  | IsNeg

  (** val mul : int -> int -> int **)

  let rec mul x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> add y ((fun p->2*p) (mul p y)))
      (fun p -> (fun p->2*p) (mul p y))
      (fun _ -> y)
      x

  (** val compare_cont : comparison -> int -> int -> comparison **)

  let rec compare_cont r x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> compare_cont r p q0)
        (fun q0 -> compare_cont Gt p q0)
        (fun _ -> Gt)
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> compare_cont Lt p q0)
        (fun q0 -> compare_cont r p q0)
        (fun _ -> Gt)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> Lt)
        (fun _ -> Lt)
        (fun _ -> r)
        y)
      x

  (** val compare : int -> int -> comparison **)

  let compare =
    compare_cont Eq

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> op a (iter_op op p0 (op a a)))
      (fun p0 -> iter_op op p0 (op a a))
      (fun _ -> a)
      p

  (** val to_nat : int -> int **)

  let to_nat x =
    iter_op Coq__1.add x (Stdlib.Int.succ 0)

  (** val of_succ_nat : int -> int **)

  let rec of_succ_nat n =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 1)
      (fun x -> succ (of_succ_nat x))
      n
 end

module Coq_Pos =
 struct
  (** val succ : int -> int **)

  let rec succ = Stdlib.Int.succ

  (** val add : int -> int -> int **)

  let rec add = (+)

  (** val add_carry : int -> int -> int **)

  and add_carry x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (add_carry p q0))
        (fun q0 -> (fun p->2*p) (add_carry p q0))
        (fun _ -> (fun p->1+2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->2*p) (add_carry p q0))
        (fun q0 -> (fun p->1+2*p) (add p q0))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (succ q0))
        (fun q0 -> (fun p->2*p) (succ q0))
        (fun _ -> (fun p->1+2*p) 1)
        y)
      x

  (** val pred_double : int -> int **)

  let rec pred_double x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> (fun p->1+2*p) ((fun p->2*p) p))
      (fun p -> (fun p->1+2*p) (pred_double p))
      (fun _ -> 1)
      x

  type mask = Pos.mask =
  | IsNul
  | IsPos of int
  | IsNeg

  (** val succ_double_mask : mask -> mask **)

  let succ_double_mask = function
  | IsNul -> IsPos 1
  | IsPos p -> IsPos ((fun p->1+2*p) p)
  | IsNeg -> IsNeg

  (** val double_mask : mask -> mask **)

  let double_mask = function
  | IsPos p -> IsPos ((fun p->2*p) p)
  | x0 -> x0

  (** val double_pred_mask : int -> mask **)

  let double_pred_mask x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> IsPos ((fun p->2*p) ((fun p->2*p) p)))
      (fun p -> IsPos ((fun p->2*p) (pred_double p)))
      (fun _ -> IsNul)
      x

  (** val sub_mask : int -> int -> mask **)

  let rec sub_mask x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> double_mask (sub_mask p q0))
        (fun q0 -> succ_double_mask (sub_mask p q0))
        (fun _ -> IsPos ((fun p->2*p) p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> succ_double_mask (sub_mask_carry p q0))
        (fun q0 -> double_mask (sub_mask p q0))
        (fun _ -> IsPos (pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> IsNeg)
        (fun _ -> IsNeg)
        (fun _ -> IsNul)
        y)
      x

  (** val sub_mask_carry : int -> int -> mask **)

  and sub_mask_carry x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> succ_double_mask (sub_mask_carry p q0))
        (fun q0 -> double_mask (sub_mask p q0))
        (fun _ -> IsPos (pred_double p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> double_mask (sub_mask_carry p q0))
        (fun q0 -> succ_double_mask (sub_mask_carry p q0))
        (fun _ -> double_pred_mask p)
        y)
      (fun _ -> IsNeg)
      x

  (** val sub : int -> int -> int **)

  let sub = fun n m -> Stdlib.max 1 (n-m)

  (** val mul : int -> int -> int **)

  let rec mul = ( * )

  (** val compare_cont : comparison -> int -> int -> comparison **)

  let rec compare_cont = fun c x y -> if x=y then c else if x<y then Lt else Gt

  (** val compare : int -> int -> comparison **)

  let compare = fun x y -> if x=y then Eq else if x<y then Lt else Gt

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> op a (iter_op op p0 (op a a)))
      (fun p0 -> iter_op op p0 (op a a))
      (fun _ -> a)
      p

  (** val to_nat : int -> int **)

  let to_nat x =
    iter_op Coq__1.add x (Stdlib.Int.succ 0)

  (** val size_nat : int -> int **)

  let rec size_nat p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> Stdlib.Int.succ (size_nat p0))
      (fun p0 -> Stdlib.Int.succ (size_nat p0))
      (fun _ -> Stdlib.Int.succ 0)
      p

  (** val ggcdn : int -> int -> int -> int * (int * int) **)

  let rec ggcdn n a b =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> (1, (a, b)))
      (fun n0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun a' ->
        (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
          (fun b' ->
          match compare a' b' with
          | Eq -> (a, (1, 1))
          | Lt ->
            let (g, p) = ggcdn n0 (sub b' a') a in
            let (ba, aa) = p in (g, (aa, (add aa ((fun p->2*p) ba))))
          | Gt ->
            let (g, p) = ggcdn n0 (sub a' b') b in
            let (ab, bb) = p in (g, ((add bb ((fun p->2*p) ab)), bb)))
          (fun b0 ->
          let (g, p) = ggcdn n0 a b0 in
          let (aa, bb) = p in (g, (aa, ((fun p->2*p) bb))))
          (fun _ -> (1, (a, 1)))
          b)
        (fun a0 ->
        (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
          (fun _ ->
          let (g, p) = ggcdn n0 a0 b in
          let (aa, bb) = p in (g, (((fun p->2*p) aa), bb)))
          (fun b0 ->
          let (g, p) = ggcdn n0 a0 b0 in (((fun p->2*p) g), p))
          (fun _ -> (1, (a, 1)))
          b)
        (fun _ -> (1, (1, b)))
        a)
      n

  (** val ggcd : int -> int -> int * (int * int) **)

  let ggcd a b =
    ggcdn (Coq__1.add (size_nat a) (size_nat b)) a b

  (** val of_nat : int -> int **)

  let rec of_nat n =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 1)
      (fun x ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> 1)
        (fun _ -> succ (of_nat x))
        x)
      n
 end

module Z =
 struct
  (** val double : int -> int **)

  let double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p -> ((fun p->2*p) p))
      (fun p -> (~-) ((fun p->2*p) p))
      x

  (** val succ_double : int -> int **)

  let succ_double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 1)
      (fun p -> ((fun p->1+2*p) p))
      (fun p -> (~-) (Pos.pred_double p))
      x

  (** val pred_double : int -> int **)

  let pred_double x =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> (~-) 1)
      (fun p -> (Pos.pred_double p))
      (fun p -> (~-) ((fun p->1+2*p) p))
      x

  (** val pos_sub : int -> int -> int **)

  let rec pos_sub x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> double (pos_sub p q0))
        (fun q0 -> succ_double (pos_sub p q0))
        (fun _ -> ((fun p->2*p) p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> pred_double (pos_sub p q0))
        (fun q0 -> double (pos_sub p q0))
        (fun _ -> (Pos.pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (~-) ((fun p->2*p) q0))
        (fun q0 -> (~-) (Pos.pred_double q0))
        (fun _ -> 0)
        y)
      x

  (** val add : int -> int -> int **)

  let add = (+)

  (** val opp : int -> int **)

  let opp = (~-)

  (** val sub : int -> int -> int **)

  let sub = (-)

  (** val mul : int -> int -> int **)

  let mul = ( * )

  (** val compare : int -> int -> comparison **)

  let compare = fun x y -> if x=y then Eq else if x<y then Lt else Gt

  (** val max : int -> int -> int **)

  let max = Stdlib.max

  (** val to_nat : int -> int **)

  let to_nat z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p -> Pos.to_nat p)
      (fun _ -> 0)
      z0

  (** val of_nat : int -> int **)

  let of_nat n =
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> 0)
      (fun n0 -> (Pos.of_succ_nat n0))
      n

  (** val to_pos : int -> int **)

  let to_pos z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 1)
      (fun p -> p)
      (fun _ -> 1)
      z0

  (** val sgn : int -> int **)

  let sgn z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun _ -> 1)
      (fun _ -> (~-) 1)
      z0

  (** val abs : int -> int **)

  let abs = Stdlib.Int.abs

  (** val ggcd : int -> int -> int * (int * int) **)

  let ggcd a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> ((abs b), (0, (sgn b))))
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> ((abs a), ((sgn a), 0)))
        (fun b0 ->
        let (g, p) = Coq_Pos.ggcd a0 b0 in let (aa, bb) = p in (g, (aa, bb)))
        (fun b0 ->
        let (g, p) = Coq_Pos.ggcd a0 b0 in
        let (aa, bb) = p in (g, (aa, ((~-) bb))))
        b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> ((abs a), ((sgn a), 0)))
        (fun b0 ->
        let (g, p) = Coq_Pos.ggcd a0 b0 in
        let (aa, bb) = p in (g, (((~-) aa), bb)))
        (fun b0 ->
        let (g, p) = Coq_Pos.ggcd a0 b0 in
        let (aa, bb) = p in (g, (((~-) aa), ((~-) bb))))
        b)
      a
 end

type q = { qnum : int; qden : int }

type cReal = { seq : (int -> q); scale : int }

type dReal = (q -> bool)

module type RbaseSymbolsSig =
 sig
  type coq_R

  val coq_Rabst : cReal -> coq_R

  val coq_Rrepr : coq_R -> cReal

  val coq_R0 : coq_R

  val coq_R1 : coq_R

  val coq_Rplus : coq_R -> coq_R -> coq_R

  val coq_Rmult : coq_R -> coq_R -> coq_R

  val coq_Ropp : coq_R -> coq_R
 end

module RbaseSymbolsImpl =
 struct
  type coq_R = float

  (** val coq_Rabst : cReal -> dReal **)

  let coq_Rabst = (fun _ -> 0.0)

  (** val coq_Rrepr : dReal -> cReal **)

  let coq_Rrepr = (fun _ -> assert false)

  (** val coq_Rquot1 : __ **)

  let coq_Rquot1 =
    __

  (** val coq_Rquot2 : __ **)

  let coq_Rquot2 =
    __

  (** val coq_R0 : coq_R **)

  let coq_R0 = 0.0

  (** val coq_R1 : coq_R **)

  let coq_R1 = 1.0

  (** val coq_Rplus : coq_R -> coq_R -> coq_R **)

  let coq_Rplus = ( +. )

  (** val coq_Rmult : coq_R -> coq_R -> coq_R **)

  let coq_Rmult = ( *. )

  (** val coq_Ropp : coq_R -> coq_R **)

  let coq_Ropp = ( ~-. )

  type coq_Rlt = __

  (** val coq_R0_def : __ **)

  let coq_R0_def =
    __

  (** val coq_R1_def : __ **)

  let coq_R1_def =
    __

  (** val coq_Rplus_def : __ **)

  let coq_Rplus_def =
    __

  (** val coq_Rmult_def : __ **)

  let coq_Rmult_def =
    __

  (** val coq_Ropp_def : __ **)

  let coq_Ropp_def =
    __

  (** val coq_Rlt_def : __ **)

  let coq_Rlt_def =
    __
 end

(** val iZR : int -> RbaseSymbolsImpl.coq_R **)

let iZR = Float.of_int

(** val sum_fin :
    int -> (int -> RbaseSymbolsImpl.coq_R) -> RbaseSymbolsImpl.coq_R **)

let rec sum_fin n f =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> iZR 0)
    (fun k -> RbaseSymbolsImpl.coq_Rplus (sum_fin k f) (f k))
    n

(** val mat_mul :
    int -> (int -> int -> RbaseSymbolsImpl.coq_R) -> (int -> int ->
    RbaseSymbolsImpl.coq_R) -> int -> int -> RbaseSymbolsImpl.coq_R **)

let mat_mul n a b i j =
  sum_fin n (fun k -> RbaseSymbolsImpl.coq_Rmult (a i k) (b k j))

type bilinearMM = { bm_U : (int -> int -> int -> RbaseSymbolsImpl.coq_R);
                    bm_V : (int -> int -> int -> RbaseSymbolsImpl.coq_R);
                    bm_W : (int -> int -> int -> RbaseSymbolsImpl.coq_R) }

(** val bilinear_eval :
    int -> int -> bilinearMM -> (int -> int -> RbaseSymbolsImpl.coq_R) ->
    (int -> int -> RbaseSymbolsImpl.coq_R) -> int -> int ->
    RbaseSymbolsImpl.coq_R **)

let bilinear_eval n r alg a b i j =
  sum_fin r (fun t ->
    RbaseSymbolsImpl.coq_Rmult
      (RbaseSymbolsImpl.coq_Rmult (alg.bm_W t i j)
        (sum_fin n (fun p ->
          sum_fin n (fun q0 ->
            RbaseSymbolsImpl.coq_Rmult (alg.bm_U t p q0) (a p q0)))))
      (sum_fin n (fun p ->
        sum_fin n (fun q0 ->
          RbaseSymbolsImpl.coq_Rmult (alg.bm_V t p q0) (b p q0)))))

(** val laderman_U : int -> int -> int -> RbaseSymbolsImpl.coq_R **)

let laderman_U t p q0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> iZR 1)
        (fun n ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 1)
          (fun n0 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR 1)
            (fun _ -> iZR 0)
            n0)
          n)
        q0)
      (fun n ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR ((~-) 1))
          (fun n0 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR ((~-) 1))
            (fun _ -> iZR 0)
            n0)
          q0)
        (fun n0 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR 0)
            (fun n1 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR ((~-) 1))
              (fun n2 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR ((~-) 1))
                (fun _ -> iZR 0)
                n2)
              n1)
            q0)
          (fun _ -> iZR 0)
          n0)
        n)
      p)
    (fun n ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 1)
          (fun _ -> iZR 0)
          q0)
        (fun n0 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR ((~-) 1))
            (fun _ -> iZR 0)
            q0)
          (fun _ -> iZR 0)
          n0)
        p)
      (fun n0 ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 0)
          (fun n1 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 0)
              (fun n2 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 1)
                (fun _ -> iZR 0)
                n2)
              q0)
            (fun _ -> iZR 0)
            n1)
          p)
        (fun n1 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR ((~-) 1))
              (fun _ -> iZR 0)
              q0)
            (fun n2 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 1)
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  n3)
                q0)
              (fun _ -> iZR 0)
              n2)
            p)
          (fun n2 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 0)
              (fun n3 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun n4 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun _ -> iZR 0)
                    n4)
                  q0)
                (fun _ -> iZR 0)
                n3)
              p)
            (fun n3 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  q0)
                (fun _ -> iZR 0)
                p)
              (fun n4 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR ((~-) 1))
                    (fun _ -> iZR 0)
                    q0)
                  (fun n5 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 0)
                    (fun n6 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 1)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun _ -> iZR 0)
                          n7)
                        q0)
                      (fun _ -> iZR 0)
                      n6)
                    n5)
                  p)
                (fun n5 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR ((~-) 1))
                      (fun _ -> iZR 0)
                      q0)
                    (fun n6 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n7 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun _ -> iZR 0)
                          q0)
                        (fun _ -> iZR 0)
                        n7)
                      n6)
                    p)
                  (fun n6 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n7 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n8 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 1)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 1)
                              (fun _ -> iZR 0)
                              n9)
                            q0)
                          (fun _ -> iZR 0)
                          n8)
                        n7)
                      p)
                    (fun n7 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 1)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 1)
                              (fun _ -> iZR 0)
                              n9)
                            n8)
                          q0)
                        (fun n8 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR ((~-) 1))
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR ((~-) 1))
                                (fun _ -> iZR 0)
                                n10)
                              n9)
                            q0)
                          (fun n9 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR ((~-) 1))
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR ((~-) 1))
                                (fun _ -> iZR 0)
                                n10)
                              q0)
                            (fun _ -> iZR 0)
                            n9)
                          n8)
                        p)
                      (fun n8 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n9 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun _ -> iZR 0)
                                  n11)
                                q0)
                              (fun _ -> iZR 0)
                              n10)
                            n9)
                          p)
                        (fun n9 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR ((~-) 1))
                                  (fun _ -> iZR 0)
                                  n11)
                                n10)
                              q0)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      n13)
                                    n12)
                                  q0)
                                (fun _ -> iZR 0)
                                n11)
                              n10)
                            p)
                          (fun n10 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun _ -> iZR 0)
                                    n12)
                                  n11)
                                q0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n12 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n14 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR ((~-) 1))
                                        (fun _ -> iZR 0)
                                        n14)
                                      n13)
                                    q0)
                                  (fun _ -> iZR 0)
                                  n12)
                                n11)
                              p)
                            (fun n11 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      n13)
                                    n12)
                                  q0)
                                (fun _ -> iZR 0)
                                p)
                              (fun n12 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n13 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            n16)
                                          n15)
                                        q0)
                                      (fun _ -> iZR 0)
                                      n14)
                                    n13)
                                  p)
                                (fun n13 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n14 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR ((~-) 1))
                                          (fun _ -> iZR 0)
                                          n15)
                                        n14)
                                      q0)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            n16)
                                          n15)
                                        q0)
                                      (fun _ -> iZR 0)
                                      n14)
                                    p)
                                  (fun n14 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            n16)
                                          n15)
                                        q0)
                                      (fun n15 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              iZR ((~-) 1))
                                              (fun _ -> iZR 0)
                                              n17)
                                            n16)
                                          q0)
                                        (fun _ -> iZR 0)
                                        n15)
                                      p)
                                    (fun n15 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n16 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun n18 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 1)
                                                (fun _ -> iZR 0)
                                                n18)
                                              n17)
                                            q0)
                                          (fun _ -> iZR 0)
                                          n16)
                                        p)
                                      (fun n16 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun _ -> iZR 0)
                                              n17)
                                            q0)
                                          (fun _ -> iZR 0)
                                          p)
                                        (fun n17 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n18 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n19 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n20 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ -> iZR 1)
                                                    (fun _ -> iZR 0)
                                                    n20)
                                                  n19)
                                                q0)
                                              (fun _ -> iZR 0)
                                              n18)
                                            p)
                                          (fun n18 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 0)
                                              (fun n19 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 1)
                                                  (fun _ -> iZR 0)
                                                  q0)
                                                (fun _ -> iZR 0)
                                                n19)
                                              p)
                                            (fun n19 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n20 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n21 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      iZR 1)
                                                      (fun _ -> iZR 0)
                                                      q0)
                                                    (fun _ -> iZR 0)
                                                    n21)
                                                  n20)
                                                p)
                                              (fun n20 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n21 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    iZR 0)
                                                    (fun n22 ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                        (fun _ ->
                                                        iZR 0)
                                                        (fun n23 ->
                                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                          (fun _ ->
                                                          iZR 0)
                                                          (fun n24 ->
                                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                            (fun _ ->
                                                            iZR 1)
                                                            (fun _ ->
                                                            iZR 0)
                                                            n24)
                                                          n23)
                                                        q0)
                                                      (fun _ -> iZR 0)
                                                      n22)
                                                    n21)
                                                  p)
                                                (fun _ -> iZR 0)
                                                n20)
                                              n19)
                                            n18)
                                          n17)
                                        n16)
                                      n15)
                                    n14)
                                  n13)
                                n12)
                              n11)
                            n10)
                          n9)
                        n8)
                      n7)
                    n6)
                  n5)
                n4)
              n3)
            n2)
          n1)
        n0)
      n)
    t

(** val laderman_V : int -> int -> int -> RbaseSymbolsImpl.coq_R **)

let laderman_V t p q0 =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ -> iZR 0)
      (fun n ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 0)
          (fun n0 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR 1)
            (fun _ -> iZR 0)
            n0)
          q0)
        (fun _ -> iZR 0)
        n)
      p)
    (fun n ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 0)
          (fun n0 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR ((~-) 1))
            (fun _ -> iZR 0)
            n0)
          q0)
        (fun n0 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR 0)
            (fun n1 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun _ -> iZR 0)
              n1)
            q0)
          (fun _ -> iZR 0)
          n0)
        p)
      (fun n0 ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR ((~-) 1))
            (fun n1 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun _ -> iZR 0)
              n1)
            q0)
          (fun n1 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun n2 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR ((~-) 1))
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR ((~-) 1))
                  (fun _ -> iZR 0)
                  n3)
                n2)
              q0)
            (fun n2 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR ((~-) 1))
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 0)
                  (fun n4 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun _ -> iZR 0)
                    n4)
                  n3)
                q0)
              (fun _ -> iZR 0)
              n2)
            n1)
          p)
        (fun n1 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun n2 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR ((~-) 1))
                (fun _ -> iZR 0)
                n2)
              q0)
            (fun n2 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 0)
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  n3)
                q0)
              (fun _ -> iZR 0)
              n2)
            p)
          (fun n2 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR ((~-) 1))
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  n3)
                q0)
              (fun _ -> iZR 0)
              p)
            (fun n3 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  q0)
                (fun _ -> iZR 0)
                p)
              (fun n4 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun n5 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n6 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR ((~-) 1))
                        (fun _ -> iZR 0)
                        n6)
                      n5)
                    q0)
                  (fun n5 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n6 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun _ -> iZR 0)
                          n7)
                        n6)
                      q0)
                    (fun _ -> iZR 0)
                    n5)
                  p)
                (fun n5 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n6 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun _ -> iZR 0)
                          n7)
                        n6)
                      q0)
                    (fun n6 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR ((~-) 1))
                            (fun _ -> iZR 0)
                            n8)
                          n7)
                        q0)
                      (fun _ -> iZR 0)
                      n6)
                    p)
                  (fun n6 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR ((~-) 1))
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 1)
                            (fun _ -> iZR 0)
                            n8)
                          n7)
                        q0)
                      (fun _ -> iZR 0)
                      p)
                    (fun n7 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n8 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 1)
                                (fun _ -> iZR 0)
                                n10)
                              n9)
                            q0)
                          (fun _ -> iZR 0)
                          n8)
                        p)
                      (fun n8 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR ((~-) 1))
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 1)
                                (fun _ -> iZR 0)
                                n10)
                              n9)
                            q0)
                          (fun n9 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 1)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR ((~-) 1))
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR ((~-) 1))
                                  (fun _ -> iZR 0)
                                  n11)
                                n10)
                              q0)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR ((~-) 1))
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun _ -> iZR 0)
                                  n11)
                                q0)
                              (fun _ -> iZR 0)
                              n10)
                            n9)
                          p)
                        (fun n9 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n11 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun _ -> iZR 0)
                                  n11)
                                q0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR ((~-) 1))
                                    (fun _ -> iZR 0)
                                    n12)
                                  q0)
                                (fun _ -> iZR 0)
                                n11)
                              n10)
                            p)
                          (fun n10 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun _ -> iZR 0)
                                    n12)
                                  q0)
                                (fun n12 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR ((~-) 1))
                                      (fun _ -> iZR 0)
                                      n13)
                                    q0)
                                  (fun _ -> iZR 0)
                                  n12)
                                n11)
                              p)
                            (fun n11 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n12 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n13 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      q0)
                                    (fun _ -> iZR 0)
                                    n13)
                                  n12)
                                p)
                              (fun n12 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 0)
                                  (fun n13 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR ((~-) 1))
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun _ -> iZR 0)
                                          n15)
                                        q0)
                                      (fun _ -> iZR 0)
                                      n14)
                                    n13)
                                  p)
                                (fun n13 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            n16)
                                          n15)
                                        q0)
                                      (fun n15 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              iZR ((~-) 1))
                                              (fun _ -> iZR 0)
                                              n17)
                                            n16)
                                          q0)
                                        (fun _ -> iZR 0)
                                        n15)
                                      n14)
                                    p)
                                  (fun n14 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n15 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun _ -> iZR 0)
                                              n17)
                                            n16)
                                          q0)
                                        (fun n16 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 0)
                                              (fun n18 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                iZR ((~-) 1))
                                                (fun _ -> iZR 0)
                                                n18)
                                              n17)
                                            q0)
                                          (fun _ -> iZR 0)
                                          n16)
                                        n15)
                                      p)
                                    (fun n15 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n16 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n17 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              iZR ((~-) 1))
                                              (fun n18 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n19 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 1)
                                                  (fun _ -> iZR 0)
                                                  n19)
                                                n18)
                                              q0)
                                            (fun _ -> iZR 0)
                                            n17)
                                          n16)
                                        p)
                                      (fun n16 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n17 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun _ -> iZR 0)
                                              q0)
                                            (fun _ -> iZR 0)
                                            n17)
                                          p)
                                        (fun n17 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n18 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 0)
                                              (fun n19 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n20 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ -> iZR 1)
                                                    (fun _ -> iZR 0)
                                                    n20)
                                                  q0)
                                                (fun _ -> iZR 0)
                                                n19)
                                              n18)
                                            p)
                                          (fun n18 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n19 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n20 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ -> iZR 1)
                                                    (fun _ -> iZR 0)
                                                    n20)
                                                  n19)
                                                q0)
                                              (fun _ -> iZR 0)
                                              p)
                                            (fun n19 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n20 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ -> iZR 1)
                                                    (fun _ -> iZR 0)
                                                    n20)
                                                  q0)
                                                (fun _ -> iZR 0)
                                                p)
                                              (fun n20 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n21 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    iZR 0)
                                                    (fun n22 ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                        (fun _ ->
                                                        iZR 0)
                                                        (fun n23 ->
                                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                          (fun _ ->
                                                          iZR 0)
                                                          (fun n24 ->
                                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                            (fun _ ->
                                                            iZR 1)
                                                            (fun _ ->
                                                            iZR 0)
                                                            n24)
                                                          n23)
                                                        q0)
                                                      (fun _ -> iZR 0)
                                                      n22)
                                                    n21)
                                                  p)
                                                (fun _ -> iZR 0)
                                                n20)
                                              n19)
                                            n18)
                                          n17)
                                        n16)
                                      n15)
                                    n14)
                                  n13)
                                n12)
                              n11)
                            n10)
                          n9)
                        n8)
                      n7)
                    n6)
                  n5)
                n4)
              n3)
            n2)
          n1)
        n0)
      n)
    t

(** val laderman_W : int -> int -> int -> RbaseSymbolsImpl.coq_R **)

let laderman_W t i j =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> iZR 0)
        (fun n ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 1)
          (fun _ -> iZR 0)
          n)
        j)
      (fun _ -> iZR 0)
      i)
    (fun n ->
    (fun fO fS n -> if n=0 then fO () else fS (n-1))
      (fun _ ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ -> iZR 0)
        (fun n0 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ -> iZR 1)
            (fun n1 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun _ -> iZR 0)
              n1)
            j)
          (fun _ -> iZR 0)
          n0)
        i)
      (fun n0 ->
      (fun fO fS n -> if n=0 then fO () else fS (n-1))
        (fun _ ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ -> iZR 0)
          (fun n1 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 1)
              (fun _ -> iZR 0)
              j)
            (fun _ -> iZR 0)
            n1)
          i)
        (fun n1 ->
        (fun fO fS n -> if n=0 then fO () else fS (n-1))
          (fun _ ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ -> iZR 0)
              (fun n2 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 1)
                (fun _ -> iZR 0)
                n2)
              j)
            (fun n2 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 1)
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  n3)
                j)
              (fun _ -> iZR 0)
              n2)
            i)
          (fun n2 ->
          (fun fO fS n -> if n=0 then fO () else fS (n-1))
            (fun _ ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ -> iZR 0)
                (fun n3 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun _ -> iZR 0)
                  n3)
                j)
              (fun n3 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 0)
                  (fun n4 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun _ -> iZR 0)
                    n4)
                  j)
                (fun _ -> iZR 0)
                n3)
              i)
            (fun n3 ->
            (fun fO fS n -> if n=0 then fO () else fS (n-1))
              (fun _ ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ -> iZR 1)
                  (fun n4 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun n5 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 1)
                      (fun _ -> iZR 0)
                      n5)
                    n4)
                  j)
                (fun n4 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 1)
                    (fun n5 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 1)
                      (fun _ -> iZR 0)
                      n5)
                    j)
                  (fun n5 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 1)
                      (fun n6 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun _ -> iZR 0)
                          n7)
                        n6)
                      j)
                    (fun _ -> iZR 0)
                    n5)
                  n4)
                i)
              (fun n4 ->
              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                (fun _ ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 0)
                    (fun n5 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n6 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 1)
                        (fun _ -> iZR 0)
                        n6)
                      n5)
                    j)
                  (fun n5 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 0)
                    (fun n6 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 1)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 1)
                            (fun _ -> iZR 0)
                            n8)
                          n7)
                        j)
                      (fun _ -> iZR 0)
                      n6)
                    n5)
                  i)
                (fun n5 ->
                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                  (fun _ ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ -> iZR 0)
                    (fun n6 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ -> iZR 0)
                      (fun n7 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 1)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 1)
                              (fun _ -> iZR 0)
                              n9)
                            n8)
                          j)
                        (fun _ -> iZR 0)
                        n7)
                      n6)
                    i)
                  (fun n6 ->
                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                    (fun _ ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n7 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 1)
                            (fun _ -> iZR 0)
                            n8)
                          n7)
                        j)
                      (fun n7 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ -> iZR 0)
                        (fun n8 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 1)
                                (fun _ -> iZR 0)
                                n10)
                              n9)
                            j)
                          (fun _ -> iZR 0)
                          n8)
                        n7)
                      i)
                    (fun n7 ->
                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                      (fun _ ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n8 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n9 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 1)
                              (fun _ -> iZR 0)
                              n9)
                            n8)
                          j)
                        (fun _ -> iZR 0)
                        i)
                      (fun n8 ->
                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                        (fun _ ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ -> iZR 0)
                          (fun n9 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ -> iZR 0)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 1)
                                (fun _ -> iZR 0)
                                j)
                              (fun _ -> iZR 0)
                              n10)
                            n9)
                          i)
                        (fun n9 ->
                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                          (fun _ ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n10 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 1)
                                (fun _ -> iZR 0)
                                n10)
                              j)
                            (fun n10 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun _ -> iZR 0)
                                    n12)
                                  j)
                                (fun _ -> iZR 0)
                                n11)
                              n10)
                            i)
                          (fun n10 ->
                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                            (fun _ ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ -> iZR 0)
                              (fun n11 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ -> iZR 0)
                                (fun n12 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      n13)
                                    j)
                                  (fun _ -> iZR 0)
                                  n12)
                                n11)
                              i)
                            (fun n11 ->
                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                              (fun _ ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ -> iZR 1)
                                  (fun n12 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      n13)
                                    n12)
                                  j)
                                (fun n12 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 1)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n14 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 1)
                                        (fun _ -> iZR 0)
                                        n14)
                                      n13)
                                    j)
                                  (fun n13 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun n14 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 1)
                                        (fun _ -> iZR 0)
                                        n14)
                                      j)
                                    (fun _ -> iZR 0)
                                    n13)
                                  n12)
                                i)
                              (fun n12 ->
                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                (fun _ ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n13 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 1)
                                      (fun _ -> iZR 0)
                                      n13)
                                    j)
                                  (fun n13 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ -> iZR 0)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun _ -> iZR 0)
                                          n15)
                                        j)
                                      (fun _ -> iZR 0)
                                      n14)
                                    n13)
                                  i)
                                (fun n13 ->
                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                  (fun _ ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n14 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 0)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun _ -> iZR 0)
                                          n15)
                                        n14)
                                      j)
                                    (fun n14 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ -> iZR 1)
                                        (fun n15 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            n16)
                                          n15)
                                        j)
                                      (fun _ -> iZR 0)
                                      n14)
                                    i)
                                  (fun n14 ->
                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                    (fun _ ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ -> iZR 0)
                                      (fun n15 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 1)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun _ -> iZR 0)
                                              n17)
                                            n16)
                                          j)
                                        (fun _ -> iZR 0)
                                        n15)
                                      i)
                                    (fun n15 ->
                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                      (fun _ ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ -> iZR 0)
                                          (fun n16 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 1)
                                              (fun _ -> iZR 0)
                                              n17)
                                            n16)
                                          j)
                                        (fun n16 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n17 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 0)
                                              (fun n18 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 1)
                                                (fun _ -> iZR 0)
                                                n18)
                                              n17)
                                            j)
                                          (fun _ -> iZR 0)
                                          n16)
                                        i)
                                      (fun n16 ->
                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                        (fun _ ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 1)
                                            (fun _ -> iZR 0)
                                            j)
                                          (fun _ -> iZR 0)
                                          i)
                                        (fun n17 ->
                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                          (fun _ ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ -> iZR 0)
                                            (fun n18 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n19 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 1)
                                                  (fun _ -> iZR 0)
                                                  n19)
                                                j)
                                              (fun _ -> iZR 0)
                                              n18)
                                            i)
                                          (fun n18 ->
                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                            (fun _ ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ -> iZR 0)
                                              (fun n19 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n20 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    iZR 0)
                                                    (fun n21 ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      iZR 1)
                                                      (fun _ -> iZR 0)
                                                      n21)
                                                    n20)
                                                  j)
                                                (fun _ -> iZR 0)
                                                n19)
                                              i)
                                            (fun n19 ->
                                            (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                              (fun _ ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ -> iZR 0)
                                                (fun n20 ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n21 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      iZR 0)
                                                      (fun n22 ->
                                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                        (fun _ ->
                                                        iZR 1)
                                                        (fun _ -> iZR 0)
                                                        n22)
                                                      j)
                                                    (fun _ -> iZR 0)
                                                    n21)
                                                  n20)
                                                i)
                                              (fun n20 ->
                                              (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                (fun _ ->
                                                (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                  (fun _ -> iZR 0)
                                                  (fun n21 ->
                                                  (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                    (fun _ ->
                                                    iZR 0)
                                                    (fun n22 ->
                                                    (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                      (fun _ ->
                                                      (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                        (fun _ ->
                                                        iZR 0)
                                                        (fun n23 ->
                                                        (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                          (fun _ ->
                                                          iZR 0)
                                                          (fun n24 ->
                                                          (fun fO fS n -> if n=0 then fO () else fS (n-1))
                                                            (fun _ ->
                                                            iZR 1)
                                                            (fun _ ->
                                                            iZR 0)
                                                            n24)
                                                          n23)
                                                        j)
                                                      (fun _ -> iZR 0)
                                                      n22)
                                                    n21)
                                                  i)
                                                (fun _ -> iZR 0)
                                                n20)
                                              n19)
                                            n18)
                                          n17)
                                        n16)
                                      n15)
                                    n14)
                                  n13)
                                n12)
                              n11)
                            n10)
                          n9)
                        n8)
                      n7)
                    n6)
                  n5)
                n4)
              n3)
            n2)
          n1)
        n0)
      n)
    t

(** val laderman_alg : bilinearMM **)

let laderman_alg =
  { bm_U = laderman_U; bm_V = laderman_V; bm_W = laderman_W }

(* === HARDWARE TEST HARNESS === *)

let _assert msg cond =
  if not cond then (Printf.eprintf "FAIL: %s\n" msg; exit 1)

let _close ?(tol=1e-9) a b = Float.abs (a -. b) <= tol

let () =
  let a i j = float_of_int (i * 3 + j + 1) in
  let b i j = float_of_int ((i + 1) * (j + 2) - 1) in
  for i = 0 to 2 do
    for j = 0 to 2 do
      let ref_v = mat_mul 3 a b i j in
      let lad_v = bilinear_eval 3 23 laderman_alg a b i j in
      _assert "Laderman 3x3 exact" (_close ref_v lad_v)
    done
  done;
  Printf.printf "Card #66 Laderman 23-product 3x3 verified on all 9 output entries: C[2][2]=%.1f\nPASS\n"
    (bilinear_eval 3 23 laderman_alg a b 2 2)
