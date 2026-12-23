let () =
  List.iter (fun n ->
    let v = n * n + 1 in
    Printf.printf "  n=%2d -> n^2+1 = %3d (prime=%b, mod 3=%d)\n" n v (is_prime_b v) (v mod 3);
    _assert "n^2+1 prime & not div by 3" (is_prime_b v && v mod 3 <> 0)
  ) [1; 2; 4; 6; 10; 14];
  let ln2 = Float.log 2.0 in
  let lp = landau4_cylinder_polyhedron ln2 10 in
  _assert "Landau4 cylinder polyhedron feasible" (_poly_ok lp [Float.log 101.0 /. ln2; Float.log 10.0 /. ln2]);
  Printf.printf "PASS: Landau 4th problem witnesses & P02b cylinder polyhedron verified.\n"
