let () =
  List.iter (fun p ->
    let mp = mersenne p in
    Printf.printf "  M_%d = %d (prime=%b)\n" p mp (is_prime_b mp);
    _assert "M_p prime for p in {2,3,5,7}" (is_prime_b mp)
  ) [2; 3; 5; 7];
  let m11 = mersenne 11 in
  Printf.printf "  M_11 = %d = 23 * 89 (prime=%b)\n" m11 (is_prime_b m11);
  _assert "M_11 composite" (m11 = 2047 && m11 = 23 * 89 && not (is_prime_b m11));
  Printf.printf "PASS: Mersenne primes M_2..M_7 & M_11=23*89 verified.\n"
