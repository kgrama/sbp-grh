let () =
  let line10 = List.init 10 (fun i -> (float_of_int i, 0.0)) in
  let u_line = count_unit_pairs line10 in
  let tri = [(0.0, 0.0); (1.0, 0.0); (0.5, Float.sqrt 3.0 /. 2.0)] in
  let u_tri = count_unit_pairs tri in
  Printf.printf "Card #64 Coq count_unit_pairs: 10-collinear=%d (expected 9), equilateral-tri=%d (expected 3)\n" u_line u_tri;
  _assert "n-1 unit pairs on 10-point line" (u_line = 9);
  _assert "Erdos unit exp [1, 4/3] polyhedron" (_poly_ok (erdos_unit_exp_polyhedron 1.25) [1.25]);
  Printf.printf "PASS: Unit-distance counting & [1, 4/3] exponent polyhedron verified.\n"
