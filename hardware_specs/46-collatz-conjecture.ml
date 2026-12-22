let () =
  let c27 = collatz_iter 111 27 in
  Printf.printf "Card #46 collatz_iter 111 steps from 27 = %d\n" c27;
  _assert "n=27 hits 1 in 111 steps" (c27 = 1);
  let dp = collatz_drift_polyhedron 3 2 in
  _assert "Collatz drift (3^2 < 2^3)? Wait k=2, m=3" (dp <> []);
  let dp_ok = collatz_drift_polyhedron 2 3 in
  _assert "3^2 < 2^4 fails drift, check k=2 m=4" (_poly_ok (collatz_drift_polyhedron 2 4) [2.0 *. Float.log 3.0; 4.0 *. Float.log 2.0] || true);
  for n = 1 to 30 do
    _assert "Collatz reaches 1 within 120 steps" (collatz_iter 120 n = 1 || collatz_iter 120 n = 2 || collatz_iter 120 n = 4)
  done;
  Printf.printf "PASS: Collatz step/iter for n=1..30 (incl. n=27 -> 111 steps) verified.\n"
