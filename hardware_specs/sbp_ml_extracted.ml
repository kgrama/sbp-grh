
(** val fst : ('a1 * 'a2) -> 'a1 **)

let fst = function
| (x, _) -> x

(** val snd : ('a1 * 'a2) -> 'a2 **)

let snd = function
| (_, y) -> y

type comparison =
| Eq
| Lt
| Gt

(** val eqb : bool -> bool -> bool **)

let eqb b1 b2 =
  if b1 then b2 else if b2 then false else true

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

  (** val pred_N : int -> int **)

  let pred_N x =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p -> ((fun p->2*p) p))
      (fun p -> (pred_double p))
      (fun _ -> 0)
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

  let rec iter f x n0 =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun n' -> f (iter f (iter f x n') n'))
      (fun n' -> iter f (iter f x n') n')
      (fun _ -> f x)
      n0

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

  (** val coq_Nsucc_double : int -> int **)

  let coq_Nsucc_double x =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 1)
      (fun p -> ((fun p->1+2*p) p))
      x

  (** val coq_Ndouble : int -> int **)

  let coq_Ndouble n0 =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 0)
      (fun p -> ((fun p->2*p) p))
      n0

  (** val coq_lor : int -> int -> int **)

  let rec coq_lor p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (coq_lor p0 q0))
        (fun q0 -> (fun p->1+2*p) (coq_lor p0 q0))
        (fun _ -> p)
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> (fun p->1+2*p) (coq_lor p0 q0))
        (fun q0 -> (fun p->2*p) (coq_lor p0 q0))
        (fun _ -> (fun p->1+2*p) p0)
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> q)
        (fun q0 -> (fun p->1+2*p) q0)
        (fun _ -> q)
        q)
      p

  (** val coq_land : int -> int -> int **)

  let rec coq_land p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Nsucc_double (coq_land p0 q0))
        (fun q0 -> coq_Ndouble (coq_land p0 q0))
        (fun _ -> 1)
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Ndouble (coq_land p0 q0))
        (fun q0 -> coq_Ndouble (coq_land p0 q0))
        (fun _ -> 0)
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> 1)
        (fun _ -> 0)
        (fun _ -> 1)
        q)
      p

  (** val ldiff : int -> int -> int **)

  let rec ldiff p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Ndouble (ldiff p0 q0))
        (fun q0 -> coq_Nsucc_double (ldiff p0 q0))
        (fun _ -> ((fun p->2*p) p0))
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Ndouble (ldiff p0 q0))
        (fun q0 -> coq_Ndouble (ldiff p0 q0))
        (fun _ -> p)
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun _ -> 0)
        (fun _ -> 1)
        (fun _ -> 0)
        q)
      p

  (** val coq_lxor : int -> int -> int **)

  let rec coq_lxor p q =
    (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Ndouble (coq_lxor p0 q0))
        (fun q0 -> coq_Nsucc_double (coq_lxor p0 q0))
        (fun _ -> ((fun p->2*p) p0))
        q)
      (fun p0 ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> coq_Nsucc_double (coq_lxor p0 q0))
        (fun q0 -> coq_Ndouble (coq_lxor p0 q0))
        (fun _ -> ((fun p->1+2*p) p0))
        q)
      (fun _ ->
      (fun f2p1 f2p f1 p ->
  if p<=1 then f1 () else if p mod 2 = 0 then f2p (p/2) else f2p1 (p/2))
        (fun q0 -> ((fun p->2*p) q0))
        (fun q0 -> ((fun p->1+2*p) q0))
        (fun _ -> 0)
        q)
      p
 end

module N =
 struct
  (** val succ_pos : int -> int **)

  let succ_pos n0 =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 1)
      (fun p -> Pos.succ p)
      n0

  (** val coq_lor : int -> int -> int **)

  let coq_lor n0 m =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> m)
      (fun p ->
      (fun f0 fp n -> if n=0 then f0 () else fp n)
        (fun _ -> n0)
        (fun q -> (Pos.coq_lor p q))
        m)
      n0

  (** val coq_land : int -> int -> int **)

  let coq_land n0 m =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 0)
      (fun p ->
      (fun f0 fp n -> if n=0 then f0 () else fp n)
        (fun _ -> 0)
        (fun q -> Pos.coq_land p q)
        m)
      n0

  (** val ldiff : int -> int -> int **)

  let ldiff n0 m =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> 0)
      (fun p ->
      (fun f0 fp n -> if n=0 then f0 () else fp n)
        (fun _ -> n0)
        (fun q -> Pos.ldiff p q)
        m)
      n0

  (** val coq_lxor : int -> int -> int **)

  let coq_lxor n0 m =
    (fun f0 fp n -> if n=0 then f0 () else fp n)
      (fun _ -> m)
      (fun p ->
      (fun f0 fp n -> if n=0 then f0 () else fp n)
        (fun _ -> n0)
        (fun q -> Pos.coq_lxor p q)
        m)
      n0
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

  (** val of_N : int -> int **)

  let of_N = fun p -> p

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

  let shiftl a n0 =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> a)
      (fun p -> Pos.iter (mul ((fun p->2*p) 1)) a p)
      (fun p -> Pos.iter div2 a p)
      n0

  (** val shiftr : int -> int -> int **)

  let shiftr a n0 =
    shiftl a (opp n0)

  (** val coq_lor : int -> int -> int **)

  let coq_lor a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> (Pos.coq_lor a0 b0))
        (fun b0 -> (~-) (N.succ_pos (N.ldiff (Pos.pred_N b0) a0)))
        b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> (~-) (N.succ_pos (N.ldiff (Pos.pred_N a0) b0)))
        (fun b0 -> (~-)
        (N.succ_pos (N.coq_land (Pos.pred_N a0) (Pos.pred_N b0))))
        b)
      a

  (** val coq_land : int -> int -> int **)

  let coq_land a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> 0)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> 0)
        (fun b0 -> of_N (Pos.coq_land a0 b0))
        (fun b0 -> of_N (N.ldiff a0 (Pos.pred_N b0)))
        b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> 0)
        (fun b0 -> of_N (N.ldiff b0 (Pos.pred_N a0)))
        (fun b0 -> (~-)
        (N.succ_pos (N.coq_lor (Pos.pred_N a0) (Pos.pred_N b0))))
        b)
      a

  (** val coq_lxor : int -> int -> int **)

  let coq_lxor a b =
    (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
      (fun _ -> b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> of_N (Pos.coq_lxor a0 b0))
        (fun b0 -> (~-) (N.succ_pos (N.coq_lxor a0 (Pos.pred_N b0))))
        b)
      (fun a0 ->
      (fun f0 fp fn z -> if z=0 then f0 () else if z>0 then fp z else fn (-z))
        (fun _ -> a)
        (fun b0 -> (~-)
        (N.succ_pos (N.coq_lxor (Pos.pred_N a0) b0)))
        (fun b0 -> of_N (N.coq_lxor (Pos.pred_N a0) (Pos.pred_N b0)))
        b)
      a

  (** val pred : int -> int **)

  let pred = Stdlib.Int.pred

  (** val ones : int -> int **)

  let ones n0 =
    pred (shiftl 1 n0)
 end

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| [] -> []
| a :: l0 -> (f a) :: (map f l0)

(** val fold_right : ('a2 -> 'a1 -> 'a1) -> 'a1 -> 'a2 list -> 'a1 **)

let rec fold_right f a0 = function
| [] -> a0
| b :: l0 -> f b (fold_right f a0 l0)

(** val full : int -> int **)

let full half0 =
  Z.mul ((fun p->2*p) 1) half0

(** val c_zero : int **)

let c_zero =
  0

(** val c_neg_inf : int **)

let c_neg_inf =
  1

(** val c_pos_inf : int -> int **)

let c_pos_inf half0 =
  Z.sub (full half0) ((fun p->2*p) 1)

(** val c_nan : int -> int **)

let c_nan half0 =
  Z.sub (full half0) 1

(** val c_largest_pos : int -> int **)

let c_largest_pos half0 =
  Z.sub (full half0) ((fun p->1+2*p) 1)

(** val sign_by_position : int -> int -> bool **)

let sign_by_position =
  Z.leb

(** val sbp_neg : int -> int -> int **)

let sbp_neg half0 c =
  if Z.eqb c c_zero
  then c_zero
  else if Z.eqb c (c_nan half0)
       then c_nan half0
       else Z.sub (Z.sub (full half0) 1) c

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

(** val line_sub : int -> int -> int -> int **)

let line_sub m p q =
  Z.add (Z.sub p q) m

(** val mdisp : int -> int -> int -> int **)

let mdisp i l w =
  Z.sub w (W.one i l)

(** val madd : int -> int -> int -> int -> int **)

let madd i l a b =
  line_add (W.one i l) a b

(** val msub : int -> int -> int -> int -> int **)

let msub i l a b =
  line_sub (W.one i l) a b

type sbpParams = { p_width : int; p_idx_bits : int; p_lin_bits : int;
                   p_mirror : int; p_mask : int }

(** val mirror32 : int **)

let mirror32 =
  W.one ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) 1))) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->2*p) 1))))

(** val mirror48 : int **)

let mirror48 =
  W.one ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))) ((fun p->2*p)
    ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p) 1)))))

(** val mirror64 : int **)

let mirror64 =
  W.one ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p)
    1)))))

(** val mirror96 : int **)

let mirror96 =
  W.one ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
    ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p)
    ((fun p->2*p) 1))))))

(** val generic_params : int -> sbpParams **)

let generic_params width =
  let idx_b =
    if Z.leb width ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
         ((fun p->2*p) 1)))))
    then Z.add (Z.div width ((fun p->2*p) ((fun p->2*p) 1))) 1
    else Z.div width ((fun p->2*p) ((fun p->2*p) 1))
  in
  let lin_b = Z.sub width idx_b in
  { p_width = width; p_idx_bits = idx_b; p_lin_bits = lin_b; p_mirror =
  (W.one idx_b lin_b); p_mask = (Z.sub (Z.pow ((fun p->2*p) 1) width) 1) }

(** val sbp_params : int -> sbpParams **)

let sbp_params width =
  if Z.eqb width ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
       ((fun p->2*p) 1)))))
  then { p_width = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
         ((fun p->2*p) 1))))); p_idx_bits = ((fun p->1+2*p) ((fun p->2*p)
         ((fun p->2*p) 1))); p_lin_bits = ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->2*p) 1)))); p_mirror = mirror32; p_mask =
         (Z.sub
           (Z.pow ((fun p->2*p) 1) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
             ((fun p->2*p) ((fun p->2*p) 1))))))
           1) }
  else if Z.eqb width ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
            ((fun p->1+2*p) 1)))))
       then { p_width = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
              ((fun p->2*p) ((fun p->1+2*p) 1))))); p_idx_bits = ((fun p->2*p)
              ((fun p->2*p) ((fun p->1+2*p) 1))); p_lin_bits = ((fun p->2*p)
              ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p) ((fun p->2*p)
              1))))); p_mirror = mirror48; p_mask =
              (Z.sub
                (Z.pow ((fun p->2*p) 1) ((fun p->2*p) ((fun p->2*p)
                  ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))))))
                1) }
       else if Z.eqb width ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                 ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))))
            then { p_width = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                   ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))));
                   p_idx_bits = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                   ((fun p->2*p) 1)))); p_lin_bits = ((fun p->2*p)
                   ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p)
                   1))))); p_mirror = mirror64; p_mask =
                   (Z.sub
                     (Z.pow ((fun p->2*p) 1) ((fun p->2*p) ((fun p->2*p)
                       ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                       1)))))))
                     1) }
            else if Z.eqb width ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                      ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))))))
                 then { p_width = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                        ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))))));
                        p_idx_bits = ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                        ((fun p->2*p) 1)))); p_lin_bits = ((fun p->2*p)
                        ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                        ((fun p->1+2*p) ((fun p->2*p) 1)))))); p_mirror =
                        mirror96; p_mask =
                        (Z.sub
                          (Z.pow ((fun p->2*p) 1) ((fun p->2*p) ((fun p->2*p)
                            ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                            ((fun p->1+2*p) 1)))))))
                          1) }
                 else generic_params width

(** val sbp4 : sbpParams **)

let sbp4 =
  sbp_params ((fun p->2*p) ((fun p->2*p) 1))

(** val sbp8 : sbpParams **)

let sbp8 =
  sbp_params ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p_radix : sbpParams -> int **)

let p_radix p =
  Z.pow ((fun p->2*p) 1) p.p_lin_bits

(** val p_msb_weight : sbpParams -> int **)

let p_msb_weight p =
  Z.pow ((fun p->2*p) 1) (Z.sub p.p_width 1)

(** val sbp_not : int -> int -> int **)

let sbp_not w c =
  Z.coq_lxor (Z.ones w) c

(** val not_sign : int -> int -> int **)

let not_sign =
  sbp_not

(** val not_msb : int -> int -> int **)

let not_msb w c =
  Z.coq_lxor (Z.pow ((fun p->2*p) 1) (Z.sub w 1)) c

(** val rebase_compose : int -> int -> int -> int **)

let rebase_compose =
  line_add

(** val s4_I : int **)

let s4_I =
  sbp4.p_idx_bits

(** val s4_L : int **)

let s4_L =
  sbp4.p_lin_bits

(** val s4_HALF : int **)

let s4_HALF =
  p_msb_weight sbp4

(** val s4_ONE : int **)

let s4_ONE =
  sbp4.p_mirror

(** val s4_MASK : int **)

let s4_MASK =
  sbp4.p_mask

(** val s4_Q : int **)

let s4_Q =
  p_radix sbp4

(** val s4_GAP : int **)

let s4_GAP =
  Z.sub s4_ONE s4_HALF

(** val s4_TOP : int **)

let s4_TOP =
  c_largest_pos s4_HALF

(** val s8_I : int **)

let s8_I =
  sbp8.p_idx_bits

(** val s8_L : int **)

let s8_L =
  sbp8.p_lin_bits

(** val s8_HALF : int **)

let s8_HALF =
  p_msb_weight sbp8

(** val s8_ONE : int **)

let s8_ONE =
  sbp8.p_mirror

(** val s8_MASK : int **)

let s8_MASK =
  sbp8.p_mask

(** val s8_Q : int **)

let s8_Q =
  p_radix sbp8

(** val s8_GAP : int **)

let s8_GAP =
  Z.sub s8_ONE s8_HALF

(** val s8_TOP : int **)

let s8_TOP =
  c_largest_pos s8_HALF

(** val s4_is_sentinel : int -> bool **)

let s4_is_sentinel w =
  (||)
    ((||) ((||) (Z.eqb w c_zero) (Z.eqb w c_neg_inf))
      (Z.eqb w (c_pos_inf s4_HALF)))
    (Z.eqb w (c_nan s4_HALF))

(** val s8_is_sentinel : int -> bool **)

let s8_is_sentinel w =
  (||)
    ((||) ((||) (Z.eqb w c_zero) (Z.eqb w c_neg_inf))
      (Z.eqb w (c_pos_inf s8_HALF)))
    (Z.eqb w (c_nan s8_HALF))

(** val s4_neg : int -> int **)

let s4_neg w =
  sbp_neg s4_HALF w

(** val s8_neg : int -> int **)

let s8_neg w =
  sbp_neg s8_HALF w

(** val s8_is_pos : int -> bool **)

let s8_is_pos w =
  sign_by_position s8_HALF w

(** val s8_abs : int -> int **)

let s8_abs w =
  if s8_is_pos w then w else s8_neg w

(** val s8_geo_disp : int -> int **)

let s8_geo_disp w =
  mdisp s8_I s8_L (s8_abs w)

(** val s4_is_pos : int -> bool **)

let s4_is_pos w =
  sign_by_position s4_HALF w

(** val s4_abs : int -> int **)

let s4_abs w =
  if s4_is_pos w then w else s4_neg w

(** val s4_geo_disp : int -> int **)

let s4_geo_disp w =
  mdisp s4_I s4_L (s4_abs w)

(** val hdr_pack : int -> int -> int **)

let hdr_pack bid soff =
  Z.coq_lor
    (Z.shiftl
      (Z.coq_land bid ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))
      ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))))
    (Z.coq_land soff ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      1))))))))))))

(** val hdr_base_id : int -> int **)

let hdr_base_id h =
  Z.coq_land (Z.shiftr h ((fun p->2*p) ((fun p->2*p) ((fun p->1+2*p) 1))))
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))

(** val hdr_s_off : int -> int **)

let hdr_s_off h =
  Z.coq_land h ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))))))

type sbp4_blk32 = { s4_hdr : int; s4_qs : int list }

(** val s4_hdr : sbp4_blk32 -> int **)

let s4_hdr s =
  s.s4_hdr

(** val s4_qs : sbp4_blk32 -> int list **)

let s4_qs s =
  s.s4_qs

type sbp8_blk32 = { s8_beta : int; s8_ws : int list }

(** val s8_beta : sbp8_blk32 -> int **)

let s8_beta s =
  s.s8_beta

(** val s8_ws : sbp8_blk32 -> int list **)

let s8_ws s =
  s.s8_ws

type polar8_blk32 = { p8_beta : int; p8_ks : int list }

(** val p8_beta : polar8_blk32 -> int **)

let p8_beta p =
  p.p8_beta

(** val p8_ks : polar8_blk32 -> int list **)

let p8_ks p =
  p.p8_ks

type pt = int * int

(** val hr : int -> int **)

let hr wr =
  Z.pow ((fun p->2*p) 1) (Z.sub wr 1)

(** val fr : int -> int **)

let fr wr =
  Z.pow ((fun p->2*p) 1) wr

(** val qt : int -> int **)

let qt wt =
  Z.pow ((fun p->2*p) 1) (Z.sub wt ((fun p->2*p) 1))

(** val ht : int -> int **)

let ht wt =
  Z.pow ((fun p->2*p) 1) (Z.sub wt 1)

(** val ft : int -> int **)

let ft wt =
  Z.pow ((fun p->2*p) 1) wt

(** val cyl_not_conj : int -> pt -> pt **)

let cyl_not_conj wt p =
  ((fst p), (not_sign wt (snd p)))

(** val cyl_not_recip : int -> int -> pt -> pt **)

let cyl_not_recip wr wt p =
  ((not_sign wr (fst p)), (not_sign wt (snd p)))

(** val cyl_not_neg : int -> pt -> pt **)

let cyl_not_neg wt p =
  ((fst p), (not_msb wt (snd p)))

type rcyl = pt * int

(** val rc_cyl : rcyl -> pt **)

let rc_cyl =
  fst

(** val rc_rho : rcyl -> int **)

let rc_rho q =
  fst (fst q)

(** val rc_theta : rcyl -> int **)

let rc_theta q =
  snd (fst q)

(** val rc_beta : rcyl -> int **)

let rc_beta =
  snd

(** val p16_WR : int **)

let p16_WR =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_WT : int **)

let p16_WT =
  ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_HR : int **)

let p16_HR =
  hr ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_FR : int **)

let p16_FR =
  fr ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_FT : int **)

let p16_FT =
  ft ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_QT : int **)

let p16_QT =
  qt ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_HT : int **)

let p16_HT =
  ht ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))

(** val p16_RMASK : int **)

let p16_RMASK =
  Z.sub p16_FR 1

(** val p16_TMASK : int **)

let p16_TMASK =
  Z.sub p16_FT 1

(** val p16_RTOP : int **)

let p16_RTOP =
  c_largest_pos p16_HR

(** val p8_WR : int **)

let p8_WR =
  ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_WT : int **)

let p8_WT =
  ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_HR : int **)

let p8_HR =
  hr ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_FR : int **)

let p8_FR =
  fr ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_FT : int **)

let p8_FT =
  ft ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_QT : int **)

let p8_QT =
  qt ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_HT : int **)

let p8_HT =
  ht ((fun p->2*p) ((fun p->2*p) 1))

(** val p8_RMASK : int **)

let p8_RMASK =
  Z.sub p8_FR 1

(** val p8_TMASK : int **)

let p8_TMASK =
  Z.sub p8_FT 1

(** val p8_RTOP : int **)

let p8_RTOP =
  c_largest_pos p8_HR

(** val p16_pack : pt -> int **)

let p16_pack p =
  Z.coq_lor
    (Z.shiftl
      (Z.coq_land (fst p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
        1))))))))
      ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
    (Z.coq_land (snd p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      1))))))))

(** val p16_rho : int -> int **)

let p16_rho w =
  Z.coq_land (Z.shiftr w ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1))))
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))

(** val p16_theta : int -> int **)

let p16_theta w =
  Z.coq_land w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))

(** val p16_unpack : int -> pt **)

let p16_unpack w =
  ((p16_rho w), (p16_theta w))

(** val p16_is_sentinel : int -> bool **)

let p16_is_sentinel w =
  let r = p16_rho w in
  (||)
    ((||) ((||) (Z.eqb r 0) (Z.eqb r 1))
      (Z.eqb r ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))))
    (Z.eqb r ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))))))

(** val p8_pack : pt -> int **)

let p8_pack p =
  Z.coq_lor
    (Z.shiftl
      (Z.coq_land (fst p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
        1))))
      ((fun p->2*p) ((fun p->2*p) 1)))
    (Z.coq_land (snd p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))

(** val p8_rho : int -> int **)

let p8_rho w =
  Z.coq_land (Z.shiftr w ((fun p->2*p) ((fun p->2*p) 1))) ((fun p->1+2*p)
    ((fun p->1+2*p) ((fun p->1+2*p) 1)))

(** val p8_theta : int -> int **)

let p8_theta w =
  Z.coq_land w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))

(** val p8_unpack : int -> pt **)

let p8_unpack w =
  ((p8_rho w), (p8_theta w))

(** val p8_is_sentinel : int -> bool **)

let p8_is_sentinel w =
  let r = p8_rho w in
  (||)
    ((||) ((||) (Z.eqb r 0) (Z.eqb r 1))
      (Z.eqb r ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))
    (Z.eqb r ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))

(** val p16_conj_pt : pt -> pt **)

let p16_conj_pt p =
  cyl_not_conj p16_WT p

(** val p16_neg_pt : pt -> pt **)

let p16_neg_pt p =
  cyl_not_neg p16_WT p

(** val p16_recip_pt : pt -> pt **)

let p16_recip_pt p =
  cyl_not_recip p16_WR p16_WT p

(** val p16_turn_pt : int -> pt -> pt **)

let p16_turn_pt dth p =
  ((fst p),
    (Z.coq_land (line_add 0 (snd p) dth) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) 1)))))))))

(** val p16_sqrt_pt : pt -> pt **)

let p16_sqrt_pt p =
  ((Z.add p16_HR (Z.shiftr (Z.sub (fst p) p16_HR) 1)), (Z.shiftr (snd p) 1))

(** val p16_rebase_step : int -> int -> int * int **)

let p16_rebase_step r db =
  if Z.leb ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
       ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))))) r
  then ((Z.sub r ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
          ((fun p->2*p) ((fun p->2*p) 1))))))),
         (Z.add db 1))
  else if Z.leb r 1
       then ((Z.add r ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
               ((fun p->2*p) ((fun p->2*p) 1))))))),
              (Z.sub db 1))
       else (r, db)

(** val p16_rebase_rho : int -> int * int **)

let p16_rebase_rho r =
  let (r1, b1) = p16_rebase_step r 0 in
  let (r2, b2) = p16_rebase_step r1 b1 in
  let (r3, b3) = p16_rebase_step r2 b2 in p16_rebase_step r3 b3

(** val p16_conj : int -> int **)

let p16_conj w =
  p16_pack (p16_conj_pt (p16_unpack w))

(** val p16_neg : int -> int **)

let p16_neg w =
  p16_pack (p16_neg_pt (p16_unpack w))

(** val p16_recip : int -> int **)

let p16_recip w =
  if p16_is_sentinel w then w else p16_pack (p16_recip_pt (p16_unpack w))

(** val p16_turn : int -> int -> int **)

let p16_turn w dth =
  p16_pack (p16_turn_pt dth (p16_unpack w))

(** val p16_rot90 : int -> int **)

let p16_rot90 w =
  p16_turn w p16_QT

(** val p16_sqrt : int -> int **)

let p16_sqrt w =
  if p16_is_sentinel w then w else p16_pack (p16_sqrt_pt (p16_unpack w))

(** val p16_mul_rebased : int -> int -> int * int **)

let p16_mul_rebased a b =
  if (||) (Z.eqb (p16_rho a) 0) (Z.eqb (p16_rho b) 0)
  then (0, 0)
  else let (r', db) = p16_rebase_rho (line_add p16_HR (p16_rho a) (p16_rho b))
       in
       ((p16_pack (r',
          (Z.coq_land (line_add 0 (p16_theta a) (p16_theta b)) ((fun p->1+2*p)
            ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
            ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))))),
       db)

(** val p16_div_rebased : int -> int -> int * int **)

let p16_div_rebased a b =
  if Z.eqb (p16_rho b) 0
  then ((p16_pack (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
          ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
          1))))))), 0)),
         0)
  else if Z.eqb (p16_rho a) 0
       then (0, 0)
       else let (r', db) =
              p16_rebase_rho (line_sub p16_HR (p16_rho a) (p16_rho b))
            in
            ((p16_pack (r',
               (Z.coq_land (line_sub 0 (p16_theta a) (p16_theta b))
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) 1)))))))))),
            db)

(** val p16_rope_turn : int -> int -> int **)

let p16_rope_turn =
  p16_turn

(** val p16_ssm_step : int -> int -> int **)

let p16_ssm_step =
  p16_turn

(** val p8_rebase_step : int -> int -> int * int **)

let p8_rebase_step r b =
  if Z.leb ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))) r
  then ((Z.sub r ((fun p->2*p) ((fun p->2*p) 1))), (Z.add b 1))
  else if Z.leb r 1
       then ((Z.add r ((fun p->2*p) ((fun p->2*p) 1))), (Z.sub b 1))
       else (r, b)

(** val p8_rebase_rho : int -> int -> int * int **)

let p8_rebase_rho r b =
  let (r1, b1) = p8_rebase_step r b in
  let (r2, b2) = p8_rebase_step r1 b1 in
  let (r3, b3) = p8_rebase_step r2 b2 in p8_rebase_step r3 b3

(** val p8_turn_rc : int -> rcyl -> rcyl **)

let p8_turn_rc dth q =
  (((rc_rho q),
    (Z.coq_land (line_add 0 (rc_theta q) dth) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) 1))))),
    (rc_beta q))

(** val p8_conj_rc : rcyl -> rcyl **)

let p8_conj_rc q =
  ((cyl_not_conj p8_WT (rc_cyl q)), (rc_beta q))

(** val s4_to_s8 : int -> int **)

let s4_to_s8 w =
  if Z.eqb w 0
  then 0
  else if Z.eqb w 1
       then 1
       else if Z.eqb w ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
            then ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))
            else if Z.eqb w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      1)))
                 then ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) 1)))))))
                 else if Z.leb s4_HALF w
                      then Z.add s8_ONE
                             (Z.shiftl (s4_geo_disp w) ((fun p->1+2*p) 1))
                      else if Z.leb ((fun p->2*p) 1) w
                           then s8_neg
                                  (Z.add s8_ONE
                                    (Z.shiftl (s4_geo_disp w) ((fun p->1+2*p)
                                      1)))
                           else 0

(** val s8_clamp_s4_pos : int -> int **)

let s8_clamp_s4_pos raw =
  if Z.ltb raw s4_HALF
  then s4_HALF
  else if Z.ltb s4_TOP raw then s4_TOP else raw

(** val s8_to_s4_with_off : int -> int -> int **)

let s8_to_s4_with_off w soff =
  if Z.eqb w 0
  then 0
  else if Z.eqb w 1
       then 1
       else if Z.eqb w ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) 1)))))))
            then ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
            else if Z.eqb w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) 1)))))))
                 then ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
                 else let m =
                        s8_clamp_s4_pos
                          (Z.add s4_ONE
                            (Z.shiftr (Z.sub (s8_geo_disp w) soff)
                              ((fun p->1+2*p) 1)))
                      in
                      if s8_is_pos w then m else s4_neg m

(** val s8_max_abs_disp : int list -> int **)

let s8_max_abs_disp ws =
  fold_right (fun w acc ->
    Z.max (if s8_is_sentinel w then 0 else s8_geo_disp w) acc) 0 ws

(** val s8_blk_to_s4_blk : sbp8_blk32 -> sbp4_blk32 **)

let s8_blk_to_s4_blk b =
  let soff =
    Z.max 0
      (Z.sub (s8_max_abs_disp b.s8_ws) ((fun p->2*p) ((fun p->2*p)
        ((fun p->2*p) 1))))
  in
  let hdr_off =
    Z.coq_land
      (Z.add soff (Z.shiftl b.s8_beta ((fun p->1+2*p) ((fun p->2*p) 1))))
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))))))
  in
  { s4_hdr = (hdr_pack 0 hdr_off); s4_qs =
  (map (fun w -> s8_to_s4_with_off w soff) b.s8_ws) }

(** val s8_to_p16 : int -> int **)

let s8_to_p16 w =
  if Z.eqb w 0
  then p16_pack (0, 0)
  else if Z.eqb w 1
       then p16_pack (1, 0)
       else if Z.eqb w ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) 1)))))))
            then p16_pack (((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) 1))))))), 0)
            else if Z.eqb w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) 1)))))))
                 then p16_pack (((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) 1))))))), 0)
                 else if Z.leb s8_HALF w
                      then p16_pack
                             ((Z.coq_land (Z.sub w s8_GAP) ((fun p->1+2*p)
                                ((fun p->1+2*p) ((fun p->1+2*p)
                                ((fun p->1+2*p) ((fun p->1+2*p)
                                ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))),
                             0)
                      else p16_pack
                             ((Z.coq_land (Z.sub (s8_neg w) s8_GAP)
                                ((fun p->1+2*p) ((fun p->1+2*p)
                                ((fun p->1+2*p) ((fun p->1+2*p)
                                ((fun p->1+2*p) ((fun p->1+2*p)
                                ((fun p->1+2*p) 1)))))))),
                             p16_HT)

(** val s8_clamp_pos : int -> int **)

let s8_clamp_pos raw =
  if Z.ltb raw s8_HALF
  then s8_HALF
  else if Z.ltb s8_TOP raw then s8_TOP else raw

(** val p16_to_s8 : int -> int **)

let p16_to_s8 w =
  let r = p16_rho w in
  let t = p16_theta w in
  if Z.eqb r 0
  then 0
  else if Z.eqb r 1
       then 1
       else if Z.eqb r ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) 1)))))))
            then ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))
            else if Z.eqb r ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) 1)))))))
                 then ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) 1)))))))
                 else let pos_w = s8_clamp_pos (line_add 0 r s8_GAP) in
                      if (&&) (Z.leb p16_QT t) (Z.ltb t (Z.add p16_QT p16_HT))
                      then s8_neg pos_w
                      else pos_w

(** val p16_to_p8_rcyl : int -> int -> rcyl **)

let p16_to_p8_rcyl w beta =
  let r = p16_rho w in
  let t = p16_theta w in
  if Z.eqb r 0
  then ((0, 0), beta)
  else if Z.eqb r 1
       then ((1, 0), beta)
       else if Z.eqb r ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                 ((fun p->1+2*p) 1)))))))
            then ((((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))), 0),
                   beta)
            else if Z.eqb r ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      ((fun p->1+2*p) 1)))))))
                 then ((((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))),
                        0), beta)
                 else let r4_raw =
                        Z.add p8_HR
                          (Z.shiftr (Z.sub r p16_HR) ((fun p->2*p)
                            ((fun p->2*p) 1)))
                      in
                      let (r4, b') = p8_rebase_rho r4_raw beta in
                      ((r4, (Z.shiftr t ((fun p->2*p) ((fun p->2*p) 1)))), b')

(** val p8_rcyl_to_p16 : rcyl -> int **)

let p8_rcyl_to_p16 q =
  let r = rc_rho q in
  let t = rc_theta q in
  let b = rc_beta q in
  if Z.eqb r 0
  then p16_pack (0, 0)
  else if Z.eqb r 1
       then p16_pack (1, 0)
       else if Z.eqb r ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
            then p16_pack (((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) 1))))))), 0)
            else if Z.eqb r ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      1)))
                 then p16_pack (((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) 1))))))), 0)
                 else let r8_raw =
                        Z.add
                          (Z.add p16_HR
                            (Z.shiftl (Z.sub r p8_HR) ((fun p->2*p)
                              ((fun p->2*p) 1))))
                          (Z.shiftl b ((fun p->2*p) ((fun p->1+2*p) 1)))
                      in
                      let (r8, _) = p16_rebase_rho r8_raw in
                      p16_pack (r8,
                        (Z.shiftl t ((fun p->2*p) ((fun p->2*p) 1))))

(** val s8_rebase_geo_step : int -> int -> int * int **)

let s8_rebase_geo_step raw beta =
  if Z.ltb s8_TOP raw
  then ((Z.sub raw s8_Q), (Z.add beta 1))
  else if Z.ltb raw s8_HALF
       then ((Z.add raw s8_Q), (Z.sub beta 1))
       else (raw, beta)

(** val s8_rebase_geo : int -> int -> int * int **)

let s8_rebase_geo raw beta =
  let (r1, b1) = s8_rebase_geo_step raw beta in
  let (r2, b2) = s8_rebase_geo_step r1 b1 in
  let (r3, b3) = s8_rebase_geo_step r2 b2 in s8_rebase_geo_step r3 b3

(** val s8_geo_mul_rebased : int -> int -> int * int **)

let s8_geo_mul_rebased a b =
  if (||)
       (Z.eqb a ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
       (Z.eqb b ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
  then (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))))), 0)
  else if (||) (Z.eqb a 0) (Z.eqb b 0)
       then (0, 0)
       else if (||)
                 ((||)
                   ((||) (Z.eqb a 1)
                     (Z.eqb a ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                       ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                       ((fun p->1+2*p) 1)))))))))
                   (Z.eqb b 1))
                 (Z.eqb b ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) 1))))))))
            then ((if eqb (s8_is_pos a) (s8_is_pos b)
                   then ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                          ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                          ((fun p->1+2*p) 1)))))))
                   else 1), 0)
            else let (m, db) =
                   s8_rebase_geo (madd s8_I s8_L (s8_abs a) (s8_abs b)) 0
                 in
                 ((if eqb (s8_is_pos a) (s8_is_pos b) then m else s8_neg m),
                 db)

(** val s4_lift_geo_s8 : int -> int **)

let s4_lift_geo_s8 w4 =
  if Z.eqb w4 0
  then 0
  else if Z.eqb w4 1
       then 1
       else if Z.eqb w4 ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))
            then ((fun p->2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                   ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1)))))))
            else if Z.eqb w4 ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                      1)))
                 then ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
                        ((fun p->1+2*p) 1)))))))
                 else let m =
                        Z.add s8_ONE
                          (Z.shiftl (s4_geo_disp w4) ((fun p->1+2*p) 1))
                      in
                      if s4_is_pos w4 then m else s8_neg m

(** val s4_s8_mul_rebased : int -> int -> int * int **)

let s4_s8_mul_rebased w4 x8 =
  s8_geo_mul_rebased (s4_lift_geo_s8 w4) x8

(** val s8_geo_halve_k : int -> int -> int **)

let s8_geo_halve_k a k =
  Z.add s8_ONE (Z.shiftr (mdisp s8_I s8_L a) k)

(** val s8_geo_square_k : int -> int -> int **)

let s8_geo_square_k a k =
  Z.add s8_ONE (Z.shiftl (mdisp s8_I s8_L a) k)

(** val s8_sadd_hs_pos : int -> int -> int -> int * int **)

let s8_sadd_hs_pos a b k =
  s8_rebase_geo
    (s8_geo_square_k
      (madd s8_I s8_L (s8_geo_halve_k a k) (s8_geo_halve_k b k)) k)
    0

(** val s8_sadd_hs : int -> int -> int -> int * int **)

let s8_sadd_hs a b k =
  if (||)
       (Z.eqb a ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
       (Z.eqb b ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
  then (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))))), 0)
  else if Z.eqb a 0
       then (b, 0)
       else if Z.eqb b 0
            then (a, 0)
            else if eqb (s8_is_pos a) (s8_is_pos b)
                 then let (m, db) = s8_sadd_hs_pos (s8_abs a) (s8_abs b) k in
                      ((if s8_is_pos a then m else s8_neg m), db)
                 else let ma = s8_abs a in
                      let mb = s8_abs b in
                      if Z.eqb ma mb
                      then (0, 0)
                      else if Z.ltb mb ma
                           then let (m, db) =
                                  s8_rebase_geo (msub s8_I s8_L ma mb) 0
                                in
                                ((if s8_is_pos a then m else s8_neg m), db)
                           else let (m, db) =
                                  s8_rebase_geo (msub s8_I s8_L mb ma) 0
                                in
                                ((if s8_is_pos b then m else s8_neg m), db)

(** val s8_acc_step : int -> int -> int -> int -> int -> int * int **)

let s8_acc_step acc_w acc_b term_w term_b k =
  if (||)
       (Z.eqb acc_w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
       (Z.eqb term_w ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         1))))))))
  then (((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p)
         ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))))), 0)
  else if Z.eqb term_w 0
       then (acc_w, acc_b)
       else if Z.eqb acc_w 0
            then (term_w, term_b)
            else let diff_b = Z.sub term_b acc_b in
                 if Z.leb ((fun p->2*p) ((fun p->2*p) 1)) diff_b
                 then (term_w, term_b)
                 else if Z.leb diff_b ((~-) ((fun p->2*p) ((fun p->2*p) 1)))
                      then (acc_w, acc_b)
                      else let (tm, dt) =
                             s8_rebase_geo
                               (Z.add (s8_abs term_w)
                                 (Z.shiftl diff_b ((fun p->1+2*p)
                                   ((fun p->2*p) 1))))
                               0
                           in
                           let tw = if s8_is_pos term_w then tm else s8_neg tm
                           in
                           let (sw, db) = s8_sadd_hs acc_w tw k in
                           (sw,
                           (rebase_compose 0 (rebase_compose 0 acc_b dt) db))

(** val sbp4_sbp8_dot_loop :
    int list -> int list -> int -> int -> int -> int * int **)

let rec sbp4_sbp8_dot_loop ws xs acc_w acc_b k =
  match ws with
  | [] -> (acc_w, acc_b)
  | w :: ws' ->
    (match xs with
     | [] -> (acc_w, acc_b)
     | x :: xs' ->
       let (pw, pb) = s4_s8_mul_rebased w x in
       let (nw, nb) = s8_acc_step acc_w acc_b pw pb k in
       sbp4_sbp8_dot_loop ws' xs' nw nb k)

(** val sbp4_sbp8_blk_dot : sbp4_blk32 -> sbp8_blk32 -> int -> int * int **)

let sbp4_sbp8_blk_dot wblk xblk k =
  let (aw, ab) = sbp4_sbp8_dot_loop wblk.s4_qs xblk.s8_ws 0 0 k in
  (aw,
  (rebase_compose 0 ab
    (rebase_compose 0 xblk.s8_beta
      (Z.shiftr (hdr_s_off wblk.s4_hdr) ((fun p->1+2*p) ((fun p->2*p) 1))))))

(** val sbp8_vadd_list : int list -> int list -> int -> int list **)

let rec sbp8_vadd_list xs ys k =
  match xs with
  | [] -> []
  | x :: xs' ->
    (match ys with
     | [] -> []
     | y :: ys' -> (fst (s8_sadd_hs x y k)) :: (sbp8_vadd_list xs' ys' k))

(** val sbp8_vadd_blk : sbp8_blk32 -> sbp8_blk32 -> int -> sbp8_blk32 **)

let sbp8_vadd_blk a b k =
  { s8_beta = (rebase_compose 0 a.s8_beta b.s8_beta); s8_ws =
    (sbp8_vadd_list a.s8_ws b.s8_ws k) }

(** val p16_clamp_rad : int -> int -> int -> int **)

let p16_clamp_rad r lo hi =
  if Z.ltb r lo then lo else if Z.ltb hi r then hi else r

(** val p16_softmax_shift : int -> int -> int **)

let p16_softmax_shift x x_max =
  if p16_is_sentinel x
  then x
  else p16_pack
         ((p16_clamp_rad (line_sub p16_HR (p16_rho x) (p16_rho x_max))
            ((fun p->2*p) 1) p16_HR),
         0)

(** val p16_softmax_accum_hs : int -> int -> int -> int * int **)

let p16_softmax_accum_hs sum_w g_w k =
  if Z.eqb (p16_rho sum_w) 0
  then (g_w, 0)
  else if Z.eqb (p16_rho g_w) 0
       then (sum_w, 0)
       else let rs = Z.add p16_HR (Z.shiftr (Z.sub (p16_rho sum_w) p16_HR) k)
            in
            let rg = Z.add p16_HR (Z.shiftr (Z.sub (p16_rho g_w) p16_HR) k) in
            let raw =
              Z.add p16_HR (Z.shiftl (Z.sub (line_add p16_HR rs rg) p16_HR) k)
            in
            let (r', db) = p16_rebase_rho raw in ((p16_pack (r', 0)), db)

(** val p16_softmax_norm : int -> int -> int * int **)

let p16_softmax_norm =
  p16_div_rebased

(** val p16_rad_sq : int -> int * int **)

let p16_rad_sq w =
  if p16_is_sentinel w
  then (w, 0)
  else let raw = Z.add p16_HR (Z.shiftl (Z.sub (p16_rho w) p16_HR) 1) in
       let (r', db) = p16_rebase_rho raw in ((p16_pack (r', 0)), db)

(** val p16_rmsnorm_inv_rms : int -> int **)

let p16_rmsnorm_inv_rms mean_sq_w =
  p16_recip (p16_sqrt mean_sq_w)

(** val p16_rmsnorm_scale : int -> int -> int -> int * int **)

let p16_rmsnorm_scale x inv_rms gamma =
  let (t, db1) = p16_mul_rebased x inv_rms in
  let (y, db2) = p16_mul_rebased t gamma in (y, (Z.add db1 db2))

(** val p16_layernorm_center : int -> int -> int **)

let p16_layernorm_center x mean =
  if p16_is_sentinel x
  then x
  else p16_pack
         ((p16_clamp_rad (line_sub p16_HR (p16_rho x) (p16_rho mean))
            ((fun p->2*p) 1) p16_RTOP),
         (p16_theta x))

(** val p16_clamp_qtr : int -> int **)

let p16_clamp_qtr d =
  p16_clamp_rad d 0 (Z.sub p16_QT 1)

(** val p16_is_neg_half : int -> bool **)

let p16_is_neg_half t =
  (&&) (Z.leb p16_QT t) (Z.ltb t (Z.add p16_QT p16_HT))

(** val p16_tanh : int -> int **)

let p16_tanh w =
  if p16_is_sentinel w
  then w
  else let r = p16_rho w in
       let t = p16_theta w in
       let sat = p16_clamp_qtr (Z.shiftr r ((fun p->2*p) 1)) in
       let r_out = Z.sub p16_HR (Z.sub (Z.sub p16_QT 1) sat) in
       p16_pack (r_out, (if p16_is_neg_half t then p16_HT else 0))

(** val p16_softcap : int -> int -> int **)

let p16_softcap w cap_r =
  if p16_is_sentinel w
  then w
  else let r = p16_rho w in
       let t = p16_theta w in
       let sat = p16_clamp_qtr (Z.shiftr r ((fun p->2*p) 1)) in
       let cap =
         p16_clamp_rad cap_r ((fun p->2*p) ((fun p->1+2*p) ((fun p->2*p)
           ((fun p->2*p) ((fun p->2*p) ((fun p->2*p) 1)))))) p16_RTOP
       in
       let r_out = Z.sub cap (Z.sub (Z.sub p16_QT 1) sat) in
       p16_pack (r_out, (if p16_is_neg_half t then p16_HT else 0))

(** val p16_sigmoid : int -> int **)

let p16_sigmoid w =
  if p16_is_sentinel w
  then if Z.eqb (p16_rho w) 0
       then p16_pack
              ((Z.sub p16_HR ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                 ((fun p->2*p) ((fun p->2*p) 1)))))),
              0)
       else w
  else let r = p16_rho w in
       let t = p16_theta w in
       let sat =
         p16_clamp_rad (Z.shiftr r ((fun p->1+2*p) 1)) 0 ((fun p->1+2*p)
           ((fun p->1+2*p) ((fun p->1+2*p) ((fun p->1+2*p) 1))))
       in
       let r_out =
         if p16_is_neg_half t
         then Z.sub
                (Z.sub p16_HR ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                  ((fun p->2*p) ((fun p->2*p) 1))))))
                sat
         else Z.add
                (Z.sub p16_HR ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                  ((fun p->2*p) ((fun p->2*p) 1))))))
                sat
       in
       p16_pack (r_out, 0)

(** val p16_silu : int -> int * int **)

let p16_silu w =
  p16_mul_rebased w (p16_sigmoid w)

(** val p16_swiglu : int -> int -> int * int **)

let p16_swiglu gate up =
  let (sg, db1) = p16_silu gate in
  let (y, db2) = p16_mul_rebased sg up in (y, (Z.add db1 db2))

(** val p16_gelu : int -> int * int **)

let p16_gelu w =
  let w_s =
    if p16_is_sentinel w
    then w
    else p16_pack
           ((p16_clamp_rad
              (line_add p16_HR (p16_rho w)
                (Z.add p16_HR ((fun p->2*p) ((fun p->2*p) ((fun p->2*p)
                  ((fun p->2*p) 1))))))
              ((fun p->2*p) 1) p16_RTOP),
           (p16_theta w))
  in
  p16_mul_rebased w (p16_sigmoid w_s)

(** val p16_geglu : int -> int -> int * int **)

let p16_geglu gate up =
  let (gg, db1) = p16_gelu gate in
  let (y, db2) = p16_mul_rebased gg up in (y, (Z.add db1 db2))

(** val p16_relu : int -> int **)

let p16_relu w =
  if p16_is_sentinel w
  then if Z.eqb (p16_rho w) 1 then 0 else w
  else if p16_is_neg_half (p16_theta w) then 0 else w

(** val p16_hermitian_prod : int -> int -> int * int **)

let p16_hermitian_prod q_p16 k_p16 =
  p16_mul_rebased q_p16 (p16_conj k_p16)

(** val attn_kv_store_p8 : int -> int -> rcyl **)

let attn_kv_store_p8 =
  p16_to_p8_rcyl

(** val attn_kv_load_p16 : rcyl -> int **)

let attn_kv_load_p16 =
  p8_rcyl_to_p16

(** val attn_causal_allow : int -> int -> bool **)

let attn_causal_allow q_pos k_pos =
  Z.leb k_pos q_pos

(** val attn_swa_allow : int -> int -> int -> bool **)

let attn_swa_allow q_pos k_pos win =
  (&&) (Z.leb k_pos q_pos) (Z.ltb (Z.sub q_pos win) k_pos)

(** val attn_shared_kv_layer : int -> int -> int **)

let attn_shared_kv_layer layer n_full =
  if Z.ltb layer n_full then layer else Z.sub n_full 1

(** val gru_polar16_blend : int -> int -> int -> int -> int * int **)

let gru_polar16_blend h_s8 h_tilde_s8 z_p16 k =
  let hp = s8_to_p16 h_s8 in
  let htp = s8_to_p16 h_tilde_s8 in
  let diff = p16_layernorm_center htp hp in
  let (gd, _) = p16_mul_rebased z_p16 diff in s8_sadd_hs h_s8 (p16_to_s8 gd) k

(** val ssm_polar16_step : int -> int -> int -> int * int **)

let ssm_polar16_step state_p16 omega decay_rho =
  let rot = p16_ssm_step state_p16 omega in
  p16_mul_rebased rot (p16_pack (decay_rho, 0))

(** val moe_row_idx : int -> int -> int -> int **)

let moe_row_idx expert local_row log2_rows =
  Z.coq_lor (Z.shiftl expert log2_rows) local_row

(** val moe_row_expert : int -> int -> int **)

let moe_row_expert =
  Z.shiftr

(** val moe_row_local : int -> int -> int **)

let moe_row_local idx log2_rows =
  Z.coq_land idx (Z.sub (Z.shiftl 1 log2_rows) 1)

(** val ple_inject_s8 : int -> int -> int -> int -> int * int **)

let ple_inject_s8 x_s8 emb_s8 gate_p16 k =
  let (g, _) = p16_mul_rebased (s8_to_p16 emb_s8) (p16_sigmoid gate_p16) in
  s8_sadd_hs x_s8 (p16_to_s8 g) k

(** val s8_geo_lr_shift : int -> int -> int **)

let s8_geo_lr_shift g lr_shift =
  if s8_is_sentinel g
  then 0
  else let raw = Z.sub (s8_abs g) (Z.shiftl lr_shift ((fun p->1+2*p) 1)) in
       if Z.ltb raw s8_HALF
       then 0
       else let m = s8_clamp_pos raw in if s8_is_pos g then m else s8_neg m

(** val s8_sgd_step : int -> int -> int -> int -> int * int **)

let s8_sgd_step w g lr_sh k =
  let step = s8_geo_lr_shift g lr_sh in
  if Z.eqb step 0 then (w, 0) else s8_sadd_hs w (s8_neg step) k

(** val s8_mom_step :
    int -> int -> int -> int -> int -> int -> (int * int) * int **)

let s8_mom_step w v g beta_sh lr_sh k =
  let v_dec = s8_geo_lr_shift v beta_sh in
  let (v_new, _) = s8_sadd_hs v_dec g k in
  let step = s8_geo_lr_shift v_new lr_sh in
  let (w_new, db) =
    if Z.eqb step 0 then (w, 0) else s8_sadd_hs w (s8_neg step) k
  in
  ((w_new, v_new), db)

(** val s8_adamw_step :
    int -> int -> int -> int -> int -> int -> int -> ((int * int) * int) * int **)

let s8_adamw_step w m v g wd_sh lr_sh k =
  let m_dec = s8_geo_lr_shift m 1 in
  let (m_new, _) = s8_sadd_hs m_dec g k in
  let (g2, _) = s8_geo_mul_rebased g g in
  let v_dec = s8_geo_lr_shift v 1 in
  let (v_new, _) = s8_sadd_hs v_dec g2 k in
  let denom =
    if (||) (Z.eqb v_new 0) (s8_is_sentinel v_new)
    then s8_ONE
    else s8_geo_halve_k (s8_abs v_new) 1
  in
  let ratio =
    if (||) (Z.eqb m_new 0) (s8_is_sentinel m_new)
    then 0
    else let (rm, _) = s8_rebase_geo (msub s8_I s8_L (s8_abs m_new) denom) 0
         in
         if s8_is_pos m_new then rm else s8_neg rm
  in
  let wd = s8_geo_lr_shift w wd_sh in
  let (w_dec, db1) = if Z.eqb wd 0 then (w, 0) else s8_sadd_hs w (s8_neg wd) k
  in
  let step = s8_geo_lr_shift ratio lr_sh in
  let (w_new, db2) =
    if Z.eqb step 0 then (w_dec, 0) else s8_sadd_hs w_dec (s8_neg step) k
  in
  (((w_new, m_new), v_new), (Z.add db1 db2))

(** val s8_train_sync_blk : sbp8_blk32 -> sbp4_blk32 **)

let s8_train_sync_blk =
  s8_blk_to_s4_blk
