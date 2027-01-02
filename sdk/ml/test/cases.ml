(* License: PolyForm Noncommercial License 1.0.0, modified: no patent license (see LICENSE.md).
   Copyright (c) 2026 kgrama. No patent license is granted. *)
(* Random inputs and the extracted OCaml's outputs, for test_ops.c.
   Arguments: the seed and the number of rounds. *)
open Oracle
let ri = Random.int
let pr fmt = Printf.printf fmt
let out = function Sent c -> pr " %d 0 0" c | On (c, b) -> pr " %d %d 1" c b
let outs l = List.iter out l; pr "\n"

(* A word near position mid; one in z is zero, one in 50 is far away. *)
let rnd z mid wide =
  if ri z = 0 then Sent 0
  else wput (Random.bool ()) (if ri 50 = 0 then ri 60000 - 40000 else mid + ri (2 * wide + 1) - wide)
let vec n z mid wide = List.init n (fun _ -> rnd z mid wide)
let rec blocks n l =
  if l = [] then []
  else List.filteri (fun i _ -> i < n) l :: blocks n (List.filteri (fun i _ -> i >= n) l)
let q8 n l = List.map (quant sbp8) (blocks n l)
let q f n l = if f = 4 then List.map (quant_near sbp4) (blocks n l) else q8 n l

(* One row in four gets a block of zeros, or is all zeros, or has one entry
   left in a block. *)
let gaps l =
  let b = ri (List.length l / 32 + 1) in
  match ri 12 with
  | 0 -> List.map (fun _ -> Sent 0) l
  | 1 -> List.mapi (fun i w -> if i / 32 = b then Sent 0 else w) l
  | 2 -> List.mapi (fun i w -> if i / 32 = b && i mod 32 <> 5 then Sent 0 else w) l
  | _ -> l

(* One matrix in five has positions up to 300000 codes, where bases are large. *)
let gemv () =
  let bits = if Random.bool () then 4 else 8 and rows = 1 + ri 20 and cols = 1 + ri 150 in
  let blk = if Random.bool () then 64 else 32 in
  let far = ri 5 = 0 in
  let wide () = if far then 1 + ri 300000 else 1 + ri 6000 in
  let w = wide () in
  let m = List.init rows (fun _ -> gaps (vec cols 20 (-9000) w)) in
  let x = gaps (vec cols 9 0 (wide ())) and a0 = vec rows 3 0 (wide ()) in
  pr "G %d %d %d %d %d\n" bits rows cols blk (blk_for cols);
  List.iter outs m; outs x; outs a0;
  let mq = List.map (fun r -> keep_row (q bits blk r)) m and xq = q8 blk x in
  if bits = 4 then outs (List.map2 (fun r a -> csum blk r xq a) mq a0)
  else begin
    outs (List.map2 (fun r a -> pdot blk r xq a) mq a0);
    outs (List.map2 (fun r a -> mdot sbp8 r xq a) mq a0)
  end

let mix () =
  let n = 1 + ri 40 and d = 1 + ri 20 in
  let p = vec n 9 (-4000) 4000 and v = List.init n (fun _ -> vec d 9 0 5000) in
  pr "M %d %d\n" n d; outs p; List.iter outs v;
  outs (List.init d (fun j -> wdot p (List.map (fun r -> List.nth r j) v)))

let rest () =
  let n = 1 + ri 90 in
  let x = gaps (vec n 9 (ri 4000 - 2000) 5000) and g = rnd 1000000 (-3000) 3000 in
  pr "N %d\n" n; outs x; out g; pr "\n";
  outs (wnorm x); outs (wsoft g x); outs (List.map wsilu x);
  outs (List.concat_map (unquant sbp8) (q8 32 x));
  List.iter (fun f -> outs (List.map f x)) [wgelu; wsigmoid; wrelu; wexp; wsoftplus; wtanh; wgelut];
  outs (wcenter x);
  let y = vec n 9 (-6000) 5000 and z = vec n 9 (-1000) 5000 in
  let rot l = List.tl l @ [List.hd l] in
  outs y; outs z;
  outs (List.mapi (fun i s -> sstep (List.nth x i) (List.nth y i) (List.nth (rot y) i) (List.nth z i) s) (rot z));
  outs (List.map2 (fun a b -> axpby g (List.hd y) a b) x z)

(* Logits, one in four a copy of an earlier one: of equals the first counts. *)
let route () =
  let n = 1 + ri 40 in
  let k = 1 + ri n and l = Array.of_list (vec n 9 0 4000) in
  Array.iteri (fun i _ -> if i > 0 && ri 4 = 0 then l.(i) <- l.(ri i)) l;
  let l = Array.to_list l and one = wput true 0 in
  pr "R %d %d\n" n k; outs l;
  outs (Oracle.route true k one l); outs (Oracle.route false k one l)

let bin () =
  let s = Random.bool () and m = ri (1 lsl 24) and e = ri 60 - 50 in
  pr "B %d %d %d\n" (if s then 1 else 0) m e; out (of_bin s m e); pr "\n"

let () =
  Random.init (int_of_string Sys.argv.(1));
  for _ = 1 to int_of_string Sys.argv.(2) do gemv (); mix (); rest (); route (); bin () done;
  pr "E\n"
