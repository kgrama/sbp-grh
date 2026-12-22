let () =
  let ps = primes_up_to 100 in
  let rec twins = function p :: (q :: _ as tl) -> if q - p = 2 then (p, q) :: twins tl else twins tl | _ -> [] in
  let tw = twins ps in
  Printf.printf "Card #44 Twin primes <= 100 (%d pairs): (3,5)...(%d,%d)\n"
    (List.length tw) (fst (List.hd (List.rev tw))) (snd (List.hd (List.rev tw)));
  _assert "8 twin prime pairs <= 100" (List.length tw = 8);
  Printf.printf "PASS: Twin prime cylinder gap witnesses verified.\n"
