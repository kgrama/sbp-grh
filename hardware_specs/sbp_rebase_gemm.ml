
(** val negb : bool -> bool **)

let negb = function
| true -> false
| false -> true

type nat =
| O
| S of nat

(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

(** val length : 'a1 list -> nat **)

let rec length = function
| [] -> O
| _ :: l' -> S (length l')

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | [] -> m
  | a :: l1 -> a :: (app l1 m)

type comparison =
| Eq
| Lt
| Gt

module Coq__1 = struct
 (** val add : nat -> nat -> nat **)

 let rec add n m =
   match n with
   | O -> m
   | S p -> S (add p m)
end
include Coq__1

(** val mul : nat -> nat -> nat **)

let rec mul n m =
  match n with
  | O -> O
  | S p -> add m (mul p m)

(** val sub : nat -> nat -> nat **)

let rec sub n m =
  match n with
  | O -> n
  | S k -> (match m with
            | O -> n
            | S l -> sub k l)

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

module Nat =
 struct
  (** val leb : nat -> nat -> bool **)

  let rec leb n m =
    match n with
    | O -> true
    | S n' -> (match m with
               | O -> false
               | S m' -> leb n' m')

  (** val ltb : nat -> nat -> bool **)

  let ltb n m =
    leb (S n) m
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
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun q -> (fun p->2*p) (add p q))
        (fun _ -> (fun p->1+2*p) p)
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->2*p) (succ q))
        (fun q -> (fun p->1+2*p) q)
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
        (fun q -> (fun p->1+2*p) (add_carry p q))
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun _ -> (fun p->1+2*p) (succ p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->2*p) (add_carry p q))
        (fun q -> (fun p->1+2*p) (add p q))
        (fun _ -> (fun p->2*p) (succ p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (fun p->1+2*p) (succ q))
        (fun q -> (fun p->2*p) (succ q))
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

  (** val mul : int -> int -> int **)

  let rec mul x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> add y ((fun p->2*p) (mul p y)))
      (fun p -> (fun p->2*p) (mul p y))
      (fun _ -> y)
      x

  (** val iter : ('a1 -> 'a1) -> 'a1 -> int -> 'a1 **)

  let rec iter f x n =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun n' -> f (iter f (iter f x n') n'))
      (fun n' -> iter f (iter f x n') n')
      (fun _ -> f x)
      n

  (** val div2 : int -> int **)

  let div2 p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> p0)
      (fun p0 -> p0)
      (fun _ -> 1)
      p

  (** val div2_up : int -> int **)

  let div2_up p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> succ p0)
      (fun p0 -> p0)
      (fun _ -> 1)
      p

  (** val compare_cont : comparison -> int -> int -> comparison **)

  let rec compare_cont r x y =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> compare_cont r p q)
        (fun q -> compare_cont Gt p q)
        (fun _ -> Gt)
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> compare_cont Lt p q)
        (fun q -> compare_cont r p q)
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

  (** val eqb : int -> int -> bool **)

  let rec eqb p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> eqb p0 q0)
        (fun _ -> false)
        (fun _ -> false)
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> false)
        (fun q0 -> eqb p0 q0)
        (fun _ -> false)
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> false)
        (fun _ -> false)
        (fun _ -> true)
        q)
      p

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> int -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> op a (iter_op op p0 (op a a)))
      (fun p0 -> iter_op op p0 (op a a))
      (fun _ -> a)
      p

  (** val to_nat : int -> nat **)

  let to_nat x =
    iter_op Coq__1.add x (S O)

  (** val of_succ_nat : nat -> int **)

  let rec of_succ_nat = function
  | O -> 1
  | S x -> succ (of_succ_nat x)
 end

module Coq_Pos =
 struct
  (** val succ : int -> int **)

  let rec succ = Stdlib.Int.succ

  (** val size : int -> int **)

  let rec size p =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 -> succ (size p0))
      (fun p0 -> succ (size p0))
      (fun _ -> 1)
      p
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
        (fun q -> double (pos_sub p q))
        (fun q -> succ_double (pos_sub p q))
        (fun _ -> ((fun p->2*p) p))
        y)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> pred_double (pos_sub p q))
        (fun q -> double (pos_sub p q))
        (fun _ -> (Pos.pred_double p))
        y)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q -> (~-) ((fun p->2*p) q))
        (fun q -> (~-) (Pos.pred_double q))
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

  (** val pow_pos : int -> int -> int **)

  let pow_pos z0 =
    Pos.iter (mul z0) 1

  (** val pow : int -> int -> int **)

  let pow x y =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 1)
      (fun p -> pow_pos x p)
      (fun _ -> 0)
      y

  (** val compare : int -> int -> comparison **)

  let compare = fun x y -> if x=y then Eq else if x<y then Lt else Gt

  (** val leb : int -> int -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> false
    | _ -> true

  (** val ltb : int -> int -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> true
    | _ -> false

  (** val eqb : int -> int -> bool **)

  let eqb x y =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> true)
        (fun _ -> false)
        (fun _ -> false)
        y)
      (fun p ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> false)
        (fun q -> Pos.eqb p q)
        (fun _ -> false)
        y)
      (fun p ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> false)
        (fun _ -> false)
        (fun q -> Pos.eqb p q)
        y)
      x

  (** val max : int -> int -> int **)

  let max = Stdlib.max

  (** val min : int -> int -> int **)

  let min = Stdlib.min

  (** val to_nat : int -> nat **)

  let to_nat z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> O)
      (fun p -> Pos.to_nat p)
      (fun _ -> O)
      z0

  (** val of_nat : nat -> int **)

  let of_nat = function
  | O -> 0
  | S n0 -> (Pos.of_succ_nat n0)

  (** val pos_div_eucl : int -> int -> int * int **)

  let rec pos_div_eucl a b =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = add (mul ((fun p->2*p) 1) r) 1 in
      if ltb r' b
      then ((mul ((fun p->2*p) 1) q), r')
      else ((add (mul ((fun p->2*p) 1) q) 1), (sub r' b)))
      (fun a' ->
      let (q, r) = pos_div_eucl a' b in
      let r' = mul ((fun p->2*p) 1) r in
      if ltb r' b
      then ((mul ((fun p->2*p) 1) q), r')
      else ((add (mul ((fun p->2*p) 1) q) 1), (sub r' b)))
      (fun _ -> if leb ((fun p->2*p) 1) b then (0, 1) else (1, 0))
      a

  (** val div_eucl : int -> int -> int * int **)

  let div_eucl a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> (0, 0))
      (fun a' ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> (0, a))
        (fun _ -> pos_div_eucl a' b)
        (fun b' ->
        let (q, r) = pos_div_eucl a' b' in
        ((fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
           (fun _ -> ((opp q), 0))
           (fun _ -> ((opp (add q 1)), (add b r)))
           (fun _ -> ((opp (add q 1)), (add b r)))
           r))
        b)
      (fun a' ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> (0, a))
        (fun _ ->
        let (q, r) = pos_div_eucl a' b in
        ((fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
           (fun _ -> ((opp q), 0))
           (fun _ -> ((opp (add q 1)), (sub b r)))
           (fun _ -> ((opp (add q 1)), (sub b r)))
           r))
        (fun b' -> let (q, r) = pos_div_eucl a' b' in (q, (opp r)))
        b)
      a

  (** val div : int -> int -> int **)

  let div a b =
    let (q, _) = div_eucl a b in q

  (** val modulo : int -> int -> int **)

  let modulo a b =
    let (_, r) = div_eucl a b in r

  (** val div2 : int -> int **)

  let div2 z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> (Pos.div2 p))
        (fun _ -> (Pos.div2 p))
        (fun _ -> 0)
        p)
      (fun p -> (~-) (Pos.div2_up p))
      z0

  (** val shiftl : int -> int -> int **)

  let shiftl a n =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> a)
      (fun p -> Pos.iter (mul ((fun p->2*p) 1)) a p)
      (fun p -> Pos.iter div2 a p)
      n

  (** val shiftr : int -> int -> int **)

  let shiftr a n =
    shiftl a (opp n)

  (** val succ : int -> int **)

  let succ = Stdlib.Int.succ

  (** val pred : int -> int **)

  let pred = Stdlib.Int.pred

  (** val sgn : int -> int **)

  let sgn z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun _ -> 1)
      (fun _ -> (~-) 1)
      z0

  (** val abs : int -> int **)

  let abs = Stdlib.Int.abs

  (** val log2 : int -> int **)

  let log2 z0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun p -> (Coq_Pos.size p))
        (fun p -> (Coq_Pos.size p))
        (fun _ -> 0)
        p0)
      (fun _ -> 0)
      z0

  (** val log2_up : int -> int **)

  let log2_up a =
    match compare 1 a with
    | Lt -> succ (log2 (pred a))
    | _ -> 0
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> []
| S len0 -> start :: (seq (S start) len0)

(** val repeat : 'a1 -> nat -> 'a1 list **)

let rec repeat x = function
| O -> []
| S k -> x :: (repeat x k)

(** val nth : nat -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n l default =
  match n with
  | O -> (match l with
          | [] -> default
          | x :: _ -> x)
  | S m -> (match l with
            | [] -> default
            | _ :: l' -> nth m l' default)

(** val firstn : nat -> 'a1 list -> 'a1 list **)

let rec firstn n l =
  match n with
  | O -> []
  | S n0 -> (match l with
             | [] -> []
             | a :: l0 -> a :: (firstn n0 l0))

(** val skipn : nat -> 'a1 list -> 'a1 list **)

let rec skipn n l =
  match n with
  | O -> l
  | S n0 -> (match l with
             | [] -> []
             | _ :: l0 -> skipn n0 l0)

(** val hd : 'a1 -> 'a1 list -> 'a1 **)

let hd default = function
| [] -> default
| x :: _ -> x

(** val concat : 'a1 list list -> 'a1 list **)

let rec concat = function
| [] -> []
| x :: l0 -> app x (concat l0)

(** val flat_map : ('a1 -> 'a2 list) -> 'a1 list -> 'a2 list **)

let rec flat_map f = function
| [] -> []
| x :: l0 -> app (f x) (flat_map f l0)

(** val fold_left : ('a1 -> 'a2 -> 'a1) -> 'a2 list -> 'a1 -> 'a1 **)

let rec fold_left f l a0 =
  match l with
  | [] -> a0
  | b :: l0 -> fold_left f l0 (f a0 b)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val existsb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec existsb f = function
| [] -> false
| a :: l0 -> (||) (f a) (existsb f l0)

(** val filter : ('a1 -> bool) -> 'a1 list -> 'a1 list **)

let rec filter f = function
| [] -> []
| x :: l0 -> if f x then x :: (filter f l0) else filter f l0

(** val combine : 'a1 list -> 'a2 list -> ('a1 * 'a2) list **)

let rec combine l l' =
  match l with
  | [] -> []
  | x :: tl ->
    (match l' with
     | [] -> []
     | y :: tl' -> (x, y) :: (combine tl tl'))

(** val omul_raw : int -> int -> int -> int **)

let omul_raw half0 a b =
  Z.sub (Z.add a b) half0

module W =
 struct
  (** val rdx : int -> int **)

  let rdx l =
    Z.pow ((fun p->2*p) 1) l

  (** val half : int -> int **)

  let half i =
    Z.pow ((fun p->2*p) 1) (Z.sub i 1)

  (** val quarter : int -> int **)

  let quarter i =
    Z.pow ((fun p->2*p) 1) (Z.sub i ((fun p->2*p) 1))

  (** val msb : int -> int -> int **)

  let msb i l =
    Z.mul (half i) (rdx l)

  (** val word : int -> int -> int -> int **)

  let word l i l0 =
    Z.add (Z.mul i (rdx l)) l0

  (** val idx_one : int -> int **)

  let idx_one i =
    Z.add (half i) (quarter i)

  (** val one : int -> int -> int **)

  let one i l =
    word l (idx_one i) 0
 end

(** val line_add : int -> int -> int -> int **)

let line_add =
  omul_raw

type ('w, 'x, 'p, 'a) sline = { s_mul : ('w -> 'x -> 'p);
                                s_switch : ('p -> 'a);
                                s_add : ('a -> 'a -> 'a) }

(** val lstep : ('a1, 'a2, 'a3, 'a4) sline -> 'a4 -> ('a1 * 'a2) -> 'a4 **)

let lstep l a p =
  l.s_add a (l.s_switch (l.s_mul (fst p) (snd p)))

(** val ldot :
    ('a1, 'a2, 'a3, 'a4) sline -> 'a4 -> 'a1 list -> 'a2 list -> 'a4 **)

let ldot l a ws xs =
  fold_left (lstep l) (combine ws xs) a

(** val lgemv :
    ('a1, 'a2, 'a3, 'a4) sline -> 'a1 list list -> 'a2 list -> 'a4 list -> 'a4
    list **)

let lgemv l m x y =
  map (fun p -> ldot l (snd p) (fst p) x) (combine m y)

(** val lgemm :
    ('a1, 'a2, 'a3, 'a4) sline -> 'a1 list list -> 'a2 list list -> 'a4 list
    list -> 'a4 list list **)

let lgemm l m n c =
  map (fun p ->
    map (fun q -> ldot l (snd q) (fst p) (fst q)) (combine n (snd p)))
    (combine m c)

type fmt = { f_i : int; f_l : int }

(** val fmsb : fmt -> int **)

let fmsb f =
  W.msb f.f_i f.f_l

(** val fone : fmt -> int **)

let fone f =
  W.one f.f_i f.f_l

(** val frdx : fmt -> int **)

let frdx f =
  W.rdx f.f_l

(** val dmax : fmt -> int **)

let dmax f =
  Z.sub (fmsb f) ((fun p->1+2*p) 1)

type word0 =
| Sent of int
| On of int * int

type opnd = word0

type acc = word0

(** val zero : word0 **)

let zero =
  Sent 0

(** val rdiv : int -> int -> int **)

let rdiv a b =
  Z.div (Z.add (Z.mul ((fun p->2*p) 1) a) b) (Z.mul ((fun p->2*p) 1) b)

(** val code_bad : fmt -> int -> bool **)

let code_bad f c =
  negb
    ((&&) (Z.leb ((fun p->2*p) 1) c)
      (Z.leb c (Z.sub (Z.mul ((fun p->2*p) 1) (fmsb f)) ((fun p->1+2*p) 1))))

(** val bad : fmt -> word0 -> bool **)

let bad f = function
| Sent c -> negb (Z.eqb c 0)
| On (c, _) -> code_bad f c

(** val up : fmt -> int -> bool **)

let up f c =
  Z.leb (fmsb f) c

(** val code_mag : fmt -> int -> int **)

let code_mag f c =
  if Z.leb (fmsb f) c
  then c
  else Z.sub (Z.sub (Z.mul ((fun p->2*p) 1) (fmsb f)) 1) c

(** val wplace : fmt -> fmt -> fmt -> int -> int -> int **)

let wplace fl fb f c b =
  Z.add (fone fl)
    (rdiv (Z.mul (Z.mul (Z.sub (code_mag f c) (fone f)) b) (frdx fl))
      (Z.mul (frdx f) (frdx fb)))

(** val mdist : fmt -> int -> int **)

let mdist fl p =
  Z.max 0 (Z.sub p (fmsb fl))

(** val c_bad : fmt -> int **)

let c_bad f =
  Z.sub (Z.mul ((fun p->2*p) 1) (fmsb f)) 1

(** val enc_d : fmt -> int -> int **)

let enc_d f d =
  if Z.ltb d 0 then Z.add (Z.sub (fmsb f) 1) d else Z.add (fmsb f) d

(** val dist : fmt -> int -> int **)

let dist f c =
  if Z.leb (fmsb f) c then Z.sub c (fmsb f) else Z.sub c (Z.sub (fmsb f) 1)

(** val anum : fmt -> acc -> int **)

let anum f = function
| Sent _ -> 0
| On (c, b) -> Z.mul (dist f c) b

(** val cdiv : int -> int -> int **)

let cdiv a b =
  Z.opp (Z.div (Z.opp a) b)

(** val store : fmt -> int -> int -> acc **)

let store f n b =
  if Z.leb (Z.abs (rdiv n b)) (dmax f)
  then On ((enc_d f (rdiv n b)), b)
  else let b' = cdiv (Z.abs n) (dmax f) in On ((enc_d f (rdiv n b')), b')

(** val nan : fmt -> word0 **)

let nan f =
  Sent (c_bad f)

(** val w_mul : fmt -> fmt -> fmt -> fmt -> opnd -> opnd -> acc **)

let w_mul fl fb fw fx w x =
  if (||) (bad fw w) (bad fx x)
  then nan fl
  else (match w with
        | Sent _ -> zero
        | On (c, b) ->
          (match x with
           | Sent _ -> zero
           | On (d, e) ->
             let m =
               mdist fl
                 (line_add (fone fl) (wplace fl fb fw c b)
                   (wplace fl fb fx d e))
             in
             store fl
               (Z.mul (if eqb (up fw c) (up fx d) then m else Z.opp m)
                 (frdx fl))
               (frdx fl)))

(** val widen : fmt -> fmt -> acc -> acc **)

let widen ft fa t =
  if bad ft t
  then nan fa
  else (match t with
        | Sent _ -> zero
        | On (c, b) ->
          On ((enc_d fa (dist ft c)), (Z.mul b (Z.div (frdx fa) (frdx ft)))))

(** val crossed : int -> int -> bool **)

let crossed a n =
  (&&) (negb (Z.eqb a 0)) (negb (Z.eqb (Z.sgn a) (Z.sgn n)))

(** val acc_add : fmt -> acc -> acc -> acc **)

let acc_add f a t =
  if (||) (bad f a) (bad f t)
  then nan f
  else (match a with
        | Sent _ -> t
        | On (_, b) ->
          (match t with
           | Sent _ -> a
           | On (_, _) ->
             let n = Z.add (anum f a) (anum f t) in
             if Z.eqb n 0
             then zero
             else store f n (if crossed (anum f a) n then 1 else b)))

(** val acc_rebase : fmt -> int -> acc -> acc **)

let acc_rebase f b a =
  if bad f a
  then nan f
  else (match a with
        | Sent _ -> zero
        | On (_, _) -> store f (anum f a) b)

(** val add_wide : fmt -> fmt -> acc -> acc -> acc **)

let add_wide ft fa s t =
  acc_add fa (widen ft fa s) (widen ft fa t)

(** val sbp_line :
    fmt -> fmt -> fmt -> fmt -> fmt -> (opnd, opnd, acc, acc) sline **)

let sbp_line fl fb fw fx fa =
  { s_mul = (w_mul fl fb fw fx); s_switch = (widen fl fa); s_add =
    (acc_add fa) }

(** val sbp_dot :
    fmt -> fmt -> fmt -> fmt -> fmt -> acc -> opnd list -> opnd list -> acc **)

let sbp_dot fl fb fw fx fa =
  ldot (sbp_line fl fb fw fx fa)

(** val sbp_gemv :
    fmt -> fmt -> fmt -> fmt -> fmt -> opnd list list -> opnd list -> acc list
    -> acc list **)

let sbp_gemv fl fb fw fx fa =
  lgemv (sbp_line fl fb fw fx fa)

(** val sbp_gemm :
    fmt -> fmt -> fmt -> fmt -> fmt -> opnd list list -> opnd list list -> acc
    list list -> acc list list **)

let sbp_gemm fl fb fw fx fa =
  lgemm (sbp_line fl fb fw fx fa)

(** val sbp4 : fmt **)

let sbp4 =
  { f_i = ((fun p->2*p) 1); f_l = ((fun p->2*p) 1) }

(** val sbp8 : fmt **)

let sbp8 =
  { f_i = ((fun p->1+2*p) 1); f_l = ((fun p->1+2*p) ((fun p->2*p) 1)) }

(** val sbp16 : fmt **)

let sbp16 =
  { f_i = ((fun p->1+2*p) ((fun p->2*p) 1)); f_l = ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->2*p) 1))) }

(** val mul_4_8 : opnd -> opnd -> acc **)

let mul_4_8 =
  w_mul sbp8 sbp16 sbp4 sbp8

(** val add_8_8 : acc -> acc -> acc **)

let add_8_8 =
  add_wide sbp8 sbp16

(** val dot_4_8 : acc -> opnd list -> opnd list -> acc **)

let dot_4_8 =
  sbp_dot sbp8 sbp16 sbp4 sbp8 sbp16

(** val gemv_4_8 : opnd list list -> opnd list -> acc list -> acc list **)

let gemv_4_8 =
  sbp_gemv sbp8 sbp16 sbp4 sbp8 sbp16

(** val gemm_4_8 :
    opnd list list -> opnd list list -> acc list list -> acc list list **)

let gemm_4_8 =
  sbp_gemm sbp8 sbp16 sbp4 sbp8 sbp16

(** val disp : fmt -> int -> int -> int **)

let disp fs c b =
  rdiv (Z.mul (Z.sub (code_mag fs c) (fone fs)) b) (frdx fs)

(** val k_lo : fmt -> int **)

let k_lo f =
  Z.sub (fmsb f) (fone f)

(** val k_hi : fmt -> int **)

let k_hi f =
  Z.sub (Z.add (fmsb f) (dmax f)) (fone f)

(** val k_of : fmt -> int -> int -> int **)

let k_of f b d =
  if Z.eqb b 0 then 0 else rdiv (Z.mul (Z.mul (Z.sgn b) d) (frdx f)) (Z.abs b)

(** val outside : fmt -> int -> int -> bool **)

let outside f b d =
  if Z.eqb b 0
  then negb (Z.eqb d 0)
  else negb ((&&) (Z.leb (k_lo f) (k_of f b d)) (Z.leb (k_of f b d) (k_hi f)))

(** val count_out : fmt -> fmt -> int -> word0 list -> int **)

let rec count_out fs f b = function
| [] -> 0
| w :: r ->
  (match w with
   | Sent _ -> count_out fs f b r
   | On (c, e) ->
     Z.add (if outside f b (disp fs c e) then 1 else 0) (count_out fs f b r))

(** val pick_base :
    fmt -> fmt -> int -> word0 list -> int -> int list -> int **)

let rec pick_base fs f budget ws b cands =
  if Z.leb (count_out fs f b ws) budget
  then b
  else (match cands with
        | [] -> b
        | b' :: r -> pick_base fs f budget ws b' r)

(** val enc_code : fmt -> int -> bool -> int -> int **)

let enc_code f b side d =
  let c = Z.add (fone f) (Z.max (k_lo f) (Z.min (k_hi f) (k_of f b d))) in
  if side then c else Z.sub (Z.sub (Z.mul ((fun p->2*p) 1) (fmsb f)) 1) c

(** val enc : fmt -> fmt -> int -> word0 -> word0 **)

let enc fs f b w =
  if bad fs w
  then nan f
  else (match w with
        | Sent _ -> zero
        | On (c, e) -> On ((enc_code f b (up fs c) (disp fs c e)), b))

(** val enc_block :
    fmt -> fmt -> int -> int -> int list -> word0 list -> word0 list **)

let enc_block fs f budget b cands ws =
  let b' = pick_base fs f budget ws b cands in map (enc fs f b') ws

(** val kdiv : int -> int -> int **)

let kdiv a b =
  if Z.eqb b 0
  then a
  else if Z.ltb 0 b
       then Z.div (Z.add a (Z.div b ((fun p->2*p) 1))) b
       else Z.div (Z.sub a (Z.div (Z.opp b) ((fun p->2*p) 1))) b

(** val q11 : int **)

let q11 =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) 1)))))))))))

(** val q15 : int **)

let q15 =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1)))))))))))))))

(** val ln_u : int -> int **)

let ln_u u =
  let v = kdiv (Z.mul u u) q15 in
  let h3 =
    Z.sub (Z.mul ((fun p->1+2*p) ((fun p->1+2*p) 1)) q15)
      (kdiv
        (Z.mul ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
          v)
        ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) 1))))
  in
  let h2 =
    Z.sub (Z.mul ((fun p->1+2*p) ((fun p->2*p) 1)) q15)
      (kdiv
        (Z.mul (Z.mul ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) 1))) v) q15)
        h3)
  in
  let h1 =
    Z.sub (Z.mul ((fun p->1+2*p) 1) q15)
      (kdiv (Z.mul (Z.mul ((fun p->2*p) ((fun p->2*p) 1)) v) q15) h2)
  in
  let h0 = Z.sub q15 (kdiv (Z.mul v q15) h1) in
  kdiv (Z.mul (Z.mul ((fun p->2*p) 1) u) q11) h0

(** val den : int -> int **)

let den x =
  let y = kdiv (Z.mul x x) q15 in
  let h =
    Z.add (Z.mul ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) 1))) q15)
      (kdiv y ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))
  in
  let h0 =
    Z.add (Z.mul ((fun p->2*p) ((fun p->1+2*p) 1)) q15) (kdiv (Z.mul y q15) h)
  in
  Z.add (Z.add (Z.mul ((fun p->2*p) 1) q15) x) (kdiv (Z.mul y q15) h0)

(** val exp_k : int list **)

let exp_k =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1))))))))))))))) :: (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->2*p) 1))))))))))))) :: (((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p)
    ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    1)))))))))))) :: (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1)))))))))) :: (((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p)
    ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) 1))))))))) :: (((fun p->1+2*p)
    ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->2*p) ((fun p->1+2*p) 1))))))) :: (((fun p->1+2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
    1)))))) :: (((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    1)))) :: (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p)
    1))) :: (((fun p->2*p) ((fun p->2*p) 1)) :: (1 :: []))))))))))

(** val exp16 : int -> int **)

let exp16 g =
  let x =
    Z.mul ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
      (Z.modulo g q11)
  in
  kdiv
    (Z.mul (nth (Z.to_nat (Z.div g q11)) exp_k 0)
      (Z.sub q15 (kdiv (Z.mul (Z.mul ((fun p->2*p) 1) x) q15) (den x))))
    q15

(** val ln16 : int -> int **)

let ln16 g =
  let k =
    Z.sub (Z.log2 g) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
  in
  let m = if Z.leb 0 k then Z.shiftr g k else Z.shiftl g (Z.opp k) in
  Z.add
    (ln_u
      (kdiv
        (Z.mul
          (Z.sub m ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
            ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
            ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
            ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p) 1))))))))))))))))
          q15)
        (Z.add m ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
          ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
          ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
          ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p) 1))))))))))))))))))
    (kdiv
      (Z.mul
        (Z.add (Z.mul ((fun p->2*p) 1) k) ((fun p->1+2*p) ((fun p->2*p)
          ((fun p->2*p) 1))))
        ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p)
        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p)
        ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p) 1))))))))))))))))
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
      ((fun p->2*p) 1)))))))

(** val sum16 : int -> int **)

let sum16 g =
  let t = exp16 g in
  ln_u (kdiv (Z.mul t q15) (Z.add (Z.mul ((fun p->2*p) 1) q15) t))

(** val dif16 : int -> int **)

let dif16 g =
  if Z.ltb g (Z.mul ((fun p->2*p) 1) q11)
  then Z.sub
         (ln16
           (Z.mul ((fun p->2*p) 1)
             (Z.mul ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
               1)))) g)))
         (ln16
           (den
             (Z.mul ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
               1)))) g)))
  else let t = exp16 g in
       Z.opp
         (ln_u (kdiv (Z.mul t q15) (Z.sub (Z.mul ((fun p->2*p) 1) q15) t)))

(** val up16 : int -> bool **)

let up16 c =
  up sbp16 c

(** val flip : int -> int **)

let flip c =
  Z.sub (Z.sub (Z.mul ((fun p->2*p) 1) (fmsb sbp16)) 1) c

(** val disp16 : int -> int -> int **)

let disp16 c b =
  disp sbp16 c b

(** val room : int **)

let room =
  k_hi sbp16

(** val wput : bool -> int -> word0 **)

let wput side p =
  let b =
    if Z.leb (Z.abs p) room
    then frdx sbp16
    else cdiv (Z.mul (Z.abs p) (frdx sbp16)) room
  in
  let c = Z.add (fone sbp16) (rdiv (Z.mul p (frdx sbp16)) b) in
  On ((if side then c else flip c), b)

(** val wneg : word0 -> word0 **)

let wneg a = match a with
| Sent c -> if Z.eqb c 0 then a else nan sbp16
| On (c, b) -> On ((flip c), b)

(** val wmul : word0 -> word0 -> word0 **)

let wmul x y =
  match x with
  | Sent s ->
    (match y with
     | Sent t -> if (&&) (Z.eqb s 0) (Z.eqb t 0) then zero else nan sbp16
     | On (_, _) -> if Z.eqb s 0 then zero else nan sbp16)
  | On (c, b) ->
    (match y with
     | Sent s -> if Z.eqb s 0 then zero else nan sbp16
     | On (d, e) ->
       wput (eqb (up16 c) (up16 d)) (Z.add (disp16 c b) (disp16 d e)))

(** val wadd : word0 -> word0 -> word0 **)

let wadd x y =
  match x with
  | Sent s -> if Z.eqb s 0 then y else nan sbp16
  | On (c, b) ->
    (match y with
     | Sent s -> if Z.eqb s 0 then x else nan sbp16
     | On (d, e) ->
       let p = disp16 c b in
       let q = disp16 d e in
       let g = Z.abs (Z.sub p q) in
       let side = up16 (if Z.leb q p then c else d) in
       if eqb (up16 c) (up16 d)
       then wput side (Z.add (Z.max p q) (sum16 g))
       else if Z.eqb g 0
            then zero
            else wput side (Z.add (Z.max p q) (dif16 g)))

(** val lsum : (int -> int) -> int -> int -> int **)

let lsum corr p q =
  Z.add (Z.max p q) (Z.max 0 (corr (Z.abs (Z.sub p q))))

(** val pairs : (int -> int) -> int list -> int list **)

let rec pairs corr l = match l with
| [] -> l
| p :: l0 ->
  (match l0 with
   | [] -> l
   | q :: r -> (lsum corr p q) :: (pairs corr r))

(** val tree : (int -> int) -> nat -> int list -> int list **)

let rec tree corr d l =
  match d with
  | O -> l
  | S d' -> tree corr d' (pairs corr l)

(** val depth : int list -> nat **)

let depth l =
  Z.to_nat (Z.log2_up (Z.of_nat (length l)))

(** val total : (int -> int) -> int list -> int **)

let total corr l =
  hd 0 (tree corr (depth l) l)

(** val top : int list -> int **)

let top l =
  fold_right Z.max (hd 0 l) l

(** val poss : int -> int -> int list -> int list **)

let poss sn sd ns =
  let t = top ns in map (fun n -> Z.opp (rdiv (Z.mul (Z.sub t n) sn) sd)) ns

(** val logp : (int -> int) -> int -> int -> int list -> int list **)

let logp corr sn sd ns =
  let ps = poss sn sd ns in
  let t = total corr ps in map (fun p -> Z.sub p t) ps

(** val softmax :
    (int -> int) -> fmt -> fmt -> int -> int -> int -> int -> int list -> acc
    list -> opnd list **)

let softmax corr fa fp sn sd budget b cands xs =
  if existsb (bad fa) xs
  then map (fun _ -> nan fp) xs
  else enc_block sbp16 fp budget b cands
         (map (wput true) (logp corr sn sd (map (anum fa) xs)))

(** val softmax_16 :
    int -> int -> int -> int -> int list -> acc list -> opnd list **)

let softmax_16 =
  softmax sum16 sbp16 sbp16

(** val softmax_8 :
    int -> int -> int -> int -> int list -> acc list -> opnd list **)

let softmax_8 =
  softmax sum16 sbp16 sbp8

(** val lnx : (int -> int) -> int -> int -> int **)

let lnx lnp sd n =
  Z.sub (lnp (Z.abs n)) (lnp (Z.mul sd q11))

(** val lin : (int -> int) -> int -> int -> word0 **)

let lin lnp sd n =
  if Z.eqb n 0 then zero else wput (Z.ltb 0 n) (lnx lnp sd n)

(** val logsig : (int -> int) -> int -> int **)

let logsig corr_n v =
  if Z.leb 0 v then Z.opp (corr_n v) else Z.sub v (corr_n (Z.opp v))

(** val sigmoid : (int -> int) -> int -> int -> word0 **)

let sigmoid corr_n sd n =
  wput true (logsig corr_n (rdiv n sd))

(** val tanh_rel :
    (int -> int) -> (int -> int) -> (int -> int) -> int -> int **)

let tanh_rel corr_n corr_d lnp v =
  Z.sub
    (Z.sub (corr_d (Z.mul ((fun p->2*p) 1) v))
      (corr_n (Z.mul ((fun p->2*p) 1) v)))
    (Z.sub (lnp v) (lnp q11))

(** val stanh :
    (int -> int) -> (int -> int) -> (int -> int) -> int -> int -> word0 **)

let stanh corr_n corr_d lnp sd n =
  let v = Z.abs (rdiv n sd) in
  if Z.ltb v ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
       ((fun p->2*p) ((fun p->2*p) 1))))))
  then lin lnp sd n
  else if Z.ltb v ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
            ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
            ((fun p->2*p) ((fun p->2*p) 1))))))))))
       then wput (Z.ltb 0 n)
              (Z.add (lnx lnp sd n) (tanh_rel corr_n corr_d lnp v))
       else wput (Z.ltb 0 n)
              (Z.sub (corr_d (Z.mul ((fun p->2*p) 1) v))
                (corr_n (Z.mul ((fun p->2*p) 1) v)))

(** val relu : (int -> int) -> int -> int -> word0 **)

let relu lnp sd n =
  if Z.ltb 0 n then lin lnp sd n else zero

(** val swish :
    (int -> int) -> (int -> int) -> int -> int -> int -> int -> word0 **)

let swish corr_n lnp bn bd sd n =
  wmul (lin lnp sd n) (sigmoid corr_n (Z.mul sd bd) (Z.mul n bn))

(** val silu : (int -> int) -> (int -> int) -> int -> int -> word0 **)

let silu corr_n lnp sd n =
  swish corr_n lnp 1 1 sd n

(** val gelu : (int -> int) -> (int -> int) -> int -> int -> word0 **)

let gelu corr_n lnp sd n =
  swish corr_n lnp ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p)
    ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
    ((fun p->1+2*p) 1)))))))))) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
    ((fun p->1+2*p) ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) 1))))))))) sd n

(** val swiglu :
    (int -> int) -> (int -> int) -> int -> int -> int -> word0 **)

let swiglu corr_n lnp sd a b =
  wmul (silu corr_n lnp sd a) (lin lnp sd b)

(** val geglu : (int -> int) -> (int -> int) -> int -> int -> int -> word0 **)

let geglu corr_n lnp sd a b =
  wmul (gelu corr_n lnp sd a) (lin lnp sd b)

(** val squares : (int -> int) -> int list -> int list **)

let squares lnp vs =
  map (fun v -> Z.mul ((fun p->2*p) 1) (lnp (Z.abs v)))
    (filter (fun v -> negb (Z.eqb v 0)) vs)

(** val half_rms :
    (int -> int) -> (int -> int) -> int list -> int list -> int **)

let half_rms corr_n lnp ext vs =
  rdiv
    (Z.sub (total corr_n (app ext (squares lnp vs)))
      (lnp (Z.mul (Z.of_nat (length vs)) q11)))
    ((fun p->2*p) 1)

(** val rmsnorm :
    (int -> int) -> (int -> int) -> int list -> int list -> word0 list **)

let rmsnorm corr_n lnp ext vs =
  match app ext (squares lnp vs) with
  | [] -> map (fun _ -> zero) vs
  | _ :: _ ->
    let h = half_rms corr_n lnp ext vs in
    map (fun v ->
      if Z.eqb v 0 then zero else wput (Z.ltb 0 v) (Z.sub (lnp (Z.abs v)) h))
      vs

(** val zsum : int list -> int **)

let zsum vs =
  fold_right Z.add 0 vs

(** val center : int list -> int list **)

let center vs =
  let n = Z.of_nat (length vs) in
  let s = zsum vs in map (fun v -> Z.sub (Z.mul n v) s) vs

(** val layernorm :
    (int -> int) -> (int -> int) -> int list -> int list -> word0 list **)

let layernorm corr_n lnp ext vs =
  rmsnorm corr_n lnp ext (center vs)

(** val num : fmt -> int -> acc -> int **)

let num fa sn a =
  Z.mul (anum fa a) sn

(** val act :
    (int -> int -> word0) -> fmt -> fmt -> int -> int -> int -> int -> int
    list -> acc list -> opnd list **)

let act f fa fp sn sd budget b cands xs =
  enc_block sbp16 fp budget b cands
    (map (fun a -> if bad fa a then nan sbp16 else f sd (num fa sn a)) xs)

(** val norm :
    (int list -> word0 list) -> fmt -> fmt -> int -> int -> int list -> acc
    list -> opnd list **)

let norm f fa fp budget b cands xs =
  if existsb (bad fa) xs
  then map (fun _ -> nan fp) xs
  else enc_block sbp16 fp budget b cands (f (map (anum fa) xs))

(** val lin16 : int -> int -> word0 **)

let lin16 =
  lin ln16

(** val sigmoid16 : int -> int -> word0 **)

let sigmoid16 =
  sigmoid sum16

(** val tanh16 : int -> int -> word0 **)

let tanh16 =
  stanh sum16 dif16 ln16

(** val relu16 : int -> int -> word0 **)

let relu16 =
  relu ln16

(** val silu16 : int -> int -> word0 **)

let silu16 =
  silu sum16 ln16

(** val gelu16 : int -> int -> word0 **)

let gelu16 =
  gelu sum16 ln16

(** val swiglu16 : int -> int -> int -> word0 **)

let swiglu16 =
  swiglu sum16 ln16

(** val geglu16 : int -> int -> int -> word0 **)

let geglu16 =
  geglu sum16 ln16

(** val rmsnorm16 : int list -> int list -> word0 list **)

let rmsnorm16 =
  rmsnorm sum16 ln16

(** val layernorm16 : int list -> int list -> word0 list **)

let layernorm16 =
  layernorm sum16 ln16

(** val act_8 :
    (int -> int -> word0) -> int -> int -> int -> int -> int list -> acc list
    -> opnd list **)

let act_8 f =
  act f sbp16 sbp8

(** val norm_8 :
    (int list -> word0 list) -> int -> int -> int list -> acc list -> opnd
    list **)

let norm_8 f =
  norm f sbp16 sbp8

(** val rot : (word0 * word0) -> word0 -> word0 -> word0 * word0 **)

let rot cs x y =
  ((wadd (wmul x (fst cs)) (wneg (wmul y (snd cs)))),
    (wadd (wmul x (snd cs)) (wmul y (fst cs))))

(** val rope16 : (word0 * word0) list -> word0 list -> word0 list **)

let rec rope16 cs l =
  match cs with
  | [] -> l
  | c :: cs' ->
    (match l with
     | [] -> l
     | x :: l0 ->
       (match l0 with
        | [] -> l
        | y :: r ->
          let p = rot c x y in (fst p) :: ((snd p) :: (rope16 cs' r))))

type cfg = { c_sn : int; c_sd : int; c_tn : int; c_td : int; c_budget : 
             int; c_base : int; c_cands : int list; c_eps : int list }

(** val dot_8_8 : acc -> opnd list -> opnd list -> acc **)

let dot_8_8 =
  sbp_dot sbp8 sbp16 sbp8 sbp8 sbp16

(** val enc8 : cfg -> word0 list -> opnd list **)

let enc8 c ps =
  enc_block sbp16 sbp8 c.c_budget c.c_base c.c_cands ps

(** val op16 : opnd -> word0 **)

let op16 o =
  if bad sbp8 o
  then nan sbp16
  else (match o with
        | Sent _ -> zero
        | On (c, b) -> wput (up sbp8 c) (disp sbp8 c b))

(** val vin16 : cfg -> acc -> int **)

let vin16 c a =
  num sbp16 c.c_sn a

(** val requant : cfg -> acc list -> opnd list **)

let requant c xs =
  act_8 lin16 c.c_sn c.c_sd c.c_budget c.c_base c.c_cands xs

(** val gain : word0 list -> word0 list -> word0 list **)

let rec gain gs ps =
  match gs with
  | [] -> ps
  | g :: gs' ->
    (match ps with
     | [] -> ps
     | p :: ps' -> (wmul p g) :: (gain gs' ps'))

(** val norm8 : cfg -> word0 list -> acc list -> opnd list **)

let norm8 c gs xs =
  norm_8 (fun vs -> gain gs (rmsnorm16 c.c_eps vs)) c.c_budget c.c_base
    c.c_cands xs

(** val rope : cfg -> (word0 * word0) list -> opnd list -> opnd list **)

let rope c cs xs =
  enc8 c (rope16 cs (map op16 xs))

(** val gate : cfg -> acc list -> acc list -> opnd list **)

let gate c xs ys =
  enc8 c
    (map (fun p ->
      if (||) (bad sbp16 (fst p)) (bad sbp16 (snd p))
      then nan sbp16
      else swiglu16 c.c_sd (vin16 c (fst p)) (vin16 c (snd p)))
      (combine xs ys))

type entry = opnd list * opnd list

(** val attend : cfg -> opnd list -> entry list -> acc list **)

let attend c q kv =
  let p =
    softmax_8 c.c_tn c.c_td c.c_budget c.c_base c.c_cands
      (map (fun e -> dot_8_8 zero q (fst e)) kv)
  in
  map (fun j -> dot_8_8 zero p (map (fun e -> nth j (snd e) zero) kv))
    (seq O (length (snd (hd ([], []) kv))))

type mat = opnd list list

type head = { h_q : mat; h_k : mat; h_v : mat }

(** val proj : mat -> opnd list -> acc list **)

let proj w x =
  gemv_4_8 w x (map (fun _ -> zero) w)

(** val head_step :
    cfg -> (word0 * word0) list -> head -> opnd list -> entry list -> acc
    list * entry list **)

let head_step c cs h x kv =
  let q = rope c cs (requant c (proj h.h_q x)) in
  let k = rope c cs (requant c (proj h.h_k x)) in
  let kv' = app kv ((k, (requant c (proj h.h_v x))) :: []) in
  ((attend c q kv'), kv')

type layer = { l_g1 : word0 list; l_heads : head list; l_wo : mat;
               l_g2 : word0 list; l_w1 : mat; l_w2 : mat; l_w3 : mat }

(** val ffn : cfg -> layer -> acc list -> acc list **)

let ffn c l x =
  let h = norm8 c l.l_g2 x in
  gemv_4_8 l.l_w3 (gate c (proj l.l_w1 h) (proj l.l_w2 h)) x

(** val block :
    cfg -> (word0 * word0) list -> layer -> entry list list -> acc list -> acc
    list * entry list list **)

let block c cs l caches x =
  let h = norm8 c l.l_g1 x in
  let r =
    map (fun p -> head_step c cs (fst p) h (snd p)) (combine l.l_heads caches)
  in
  let x1 = gemv_4_8 l.l_wo (requant c (concat (map fst r))) x in
  ((ffn c l x1), (map snd r))

(** val layers :
    cfg -> (word0 * word0) list -> layer list -> entry list list list -> acc
    list -> acc list * entry list list list **)

let rec layers c cs ls caches x =
  match ls with
  | [] -> (x, caches)
  | l :: ls' ->
    (match caches with
     | [] -> (x, caches)
     | k :: ks ->
       let r = block c cs l k x in
       let s = layers c cs ls' ks (fst r) in ((fst s), ((snd r) :: (snd s))))

type model = { m_emb : acc list list; m_layers : layer list; m_g : word0 list;
               m_out : mat }

(** val empty : model -> entry list list list **)

let empty m =
  map (fun l -> map (fun _ -> []) l.l_heads) m.m_layers

(** val step :
    cfg -> model -> (word0 * word0) list -> nat -> entry list list list -> acc
    list * entry list list list **)

let step c m cs t caches =
  let r = layers c cs m.m_layers caches (nth t m.m_emb []) in
  ((proj m.m_out (norm8 c m.m_g (fst r))), (snd r))

(** val argmax : nat -> nat -> int -> acc list -> nat **)

let rec argmax i best v = function
| [] -> best
| a :: r ->
  if Z.ltb v (anum sbp16 a)
  then argmax (S i) i (anum sbp16 a) r
  else argmax (S i) best v r

(** val greedy : acc list -> nat **)

let greedy = function
| [] -> O
| a :: r -> argmax (S O) O (anum sbp16 a) r

type 'a img = 'a list list list

(** val pix : nat -> nat -> opnd img -> nat -> nat -> opnd list **)

let pix ch p x i j =
  if (||) (Nat.ltb i p) (Nat.ltb j p)
  then repeat zero ch
  else nth (sub j p) (nth (sub i p) x []) (repeat zero ch)

(** val patch : nat -> nat -> nat -> opnd img -> nat -> nat -> opnd list **)

let patch ch k p x i j =
  flat_map (fun di ->
    flat_map (fun dj -> pix ch p x (add i di) (add j dj)) (seq O k)) 
    (seq O k)

(** val conv :
    mat -> nat -> nat -> nat -> nat -> opnd img -> acc img -> acc img **)

let conv w ch k s p x start =
  map (fun r ->
    map (fun q ->
      gemv_4_8 w (patch ch k p x (mul s (fst r)) (mul s (fst q))) (snd q))
      (combine (seq O (length (snd r))) (snd r)))
    (combine (seq O (length start)) start)

(** val up2 : 'a1 img -> 'a1 img **)

let up2 x =
  flat_map (fun r ->
    let r' = flat_map (fun q -> q :: (q :: [])) r in r' :: (r' :: [])) x

(** val cat : 'a1 img -> 'a1 img -> 'a1 img **)

let cat x y =
  map (fun r -> map (fun q -> app (fst q) (snd q)) (combine (fst r) (snd r)))
    (combine x y)

(** val chunks : nat -> nat -> 'a1 list -> 'a1 list list **)

let rec chunks fuel m l =
  match fuel with
  | O -> []
  | S f ->
    (match l with
     | [] -> []
     | _ :: _ -> (firstn m l) :: (chunks f m (skipn m l)))

(** val split : nat -> 'a1 list -> 'a1 list list **)

let split m l =
  chunks (length l) m l

(** val unlog : int -> int **)

let unlog p =
  if Z.leb p 0
  then kdiv (exp16 (Z.opp p)) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
         ((fun p->2*p) 1))))
  else kdiv (Z.mul q11 q15) (Z.max 1 (exp16 p))

(** val ln_silu : int list -> int list -> word0 list **)

let ln_silu ext vs =
  let cs = center vs in
  let h = half_rms sum16 ln16 ext cs in
  map (fun v ->
    if Z.eqb v 0
    then zero
    else let p = Z.sub (ln16 (Z.abs v)) h in
         wput (Z.ltb 0 v) (Z.add p (logsig sum16 (Z.mul (Z.sgn v) (unlog p)))))
    cs

(** val norm_silu : cfg -> acc list -> opnd list **)

let norm_silu c xs =
  norm_8 (ln_silu c.c_eps) c.c_budget c.c_base c.c_cands xs

(** val gn_silu : cfg -> nat -> nat -> acc img -> opnd img **)

let gn_silu c g m x =
  let px = concat x in
  let outs =
    map (fun i ->
      split m (norm_silu c (flat_map (fun q -> nth i (split m q) []) px)))
      (seq O g)
  in
  split (length (hd [] x))
    (map (fun n -> flat_map (fun o -> nth n o []) outs) (seq O (length px)))

type res = { r_g : nat; r_m : nat; r_w1 : mat; r_wt : mat; r_w2 : mat }

(** val resblock : cfg -> res -> opnd list -> acc img -> acc img **)

let resblock c r temb x =
  let ch = mul r.r_g r.r_m in
  let t = proj r.r_wt temb in
  let h =
    conv r.r_w1 ch (S (S (S O))) (S O) (S O) (gn_silu c r.r_g r.r_m x)
      (map (map (fun _ -> t)) x)
  in
  conv r.r_w2 ch (S (S (S O))) (S O) (S O) (gn_silu c r.r_g r.r_m h) x

(** val ctx_entry : cfg -> head -> opnd list -> entry **)

let ctx_entry c h t =
  ((requant c (proj h.h_k t)), (requant c (proj h.h_v t)))

(** val mha :
    cfg -> head list -> opnd list list -> opnd list list -> acc list list **)

let mha c hs ctx qs =
  let es = map (fun h -> (h, (map (ctx_entry c h) ctx))) hs in
  map (fun q ->
    flat_map (fun e -> attend c (requant c (proj (fst e).h_q q)) (snd e)) es)
    qs

(** val cross :
    cfg -> head list -> mat -> word0 list -> opnd list list -> acc list list
    -> acc list list **)

let cross c hs wo gs ctx xs =
  map (fun p -> gemv_4_8 wo (requant c (fst p)) (snd p))
    (combine (mha c hs ctx (map (norm8 c gs) xs)) xs)

(** val one16 : word0 **)

let one16 =
  wput true 0

(** val mod_norm : cfg -> acc list -> acc list -> acc list -> opnd list **)

let mod_norm c shift scale x =
  if existsb (bad sbp16) (app shift (app scale x))
  then map (fun _ -> nan sbp8) x
  else enc8 c
         (map (fun p ->
           wadd
             (wmul (fst p)
               (wadd one16 (lin16 c.c_sd (vin16 c (snd (snd p))))))
             (lin16 c.c_sd (vin16 c (fst (snd p)))))
           (combine (layernorm16 c.c_eps (map (anum sbp16) x))
             (combine shift scale)))

(** val gate_add : opnd list -> opnd list -> acc list -> acc list **)

let gate_add g y x =
  map (fun p -> dot_8_8 (fst p) ((fst (snd p)) :: []) ((snd (snd p)) :: []))
    (combine x (combine g y))

type ditw = { d_dim : nat; d_mod : mat; d_heads : head list; d_wo : mat;
              d_w1 : mat; d_w2 : mat }

(** val dit : cfg -> ditw -> opnd list -> acc list list -> acc list list **)

let dit c w cond xs =
  let m = split w.d_dim (proj w.d_mod cond) in
  let at_ = fun i -> nth i m [] in
  let hs = map (mod_norm c (at_ O) (at_ (S O))) xs in
  let g1 = requant c (at_ (S (S O))) in
  let g2 = requant c (at_ (S (S (S (S (S O)))))) in
  let x1 =
    map (fun p ->
      gate_add g1 (requant c (proj w.d_wo (requant c (fst p)))) (snd p))
      (combine (mha c w.d_heads hs hs) xs)
  in
  map (fun x ->
    let h = mod_norm c (at_ (S (S (S O)))) (at_ (S (S (S (S O))))) x in
    let u =
      act_8 gelu16 c.c_sn c.c_sd c.c_budget c.c_base c.c_cands (proj w.d_w1 h)
    in
    gate_add g2 (requant c (proj w.d_w2 u)) x) x1

(** val axpby : word0 -> word0 -> word0 -> word0 -> word0 **)

let axpby k1 k2 x e =
  wadd (wmul k1 x) (wmul k2 e)

(** val net_words : cfg -> acc list -> word0 list option **)

let net_words c es =
  if existsb (bad sbp16) es
  then None
  else Some (map (fun a -> lin16 c.c_sd (vin16 c a)) es)

(** val guide : word0 -> word0 -> word0 list -> word0 list -> word0 list **)

let guide g ng ec eu =
  map (fun p -> axpby g ng (fst p) (snd p)) (combine ec eu)

(** val sample_step :
    word0 -> word0 -> word0 list -> word0 list -> word0 list **)

let sample_step k1 k2 x e =
  map (fun p -> axpby k1 k2 (fst p) (snd p)) (combine x e)

(** val sample :
    ('a1 -> opnd list -> acc list) -> cfg -> ('a1 * (word0 * word0)) list ->
    word0 list -> word0 list option **)

let rec sample net c sched x =
  match sched with
  | [] -> Some x
  | p :: r ->
    let (t, p0) = p in
    let (k1, k2) = p0 in
    (match net_words c (net t (enc8 c x)) with
     | Some e -> sample net c r (sample_step k1 k2 x e)
     | None -> None)
