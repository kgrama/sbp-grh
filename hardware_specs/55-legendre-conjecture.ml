let () =
  let ps = primes_up_to 130 in
  for n = 1 to 10 do
    let hits = List.filter (fun p -> n*n < p && p < (n+1)*(n+1)) ps in
    _assert ("Legendre witness for n=" ^ string_of_int n) (hits <> []);
    Printf.printf "  n=%2d: (%d, %d) contains prime %d\n" n (n*n) ((n+1)*(n+1)) (List.hd hits)
  done;
  _assert "Legendre polyhedron n=10 p=101" (_poly_ok (legendre_gap_polyhedron 10 101) [101.0]);
  Printf.printf "PASS: Legendre n=1..10 primes & P03e polyhedron verified.\n"
