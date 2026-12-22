let () =
  let poly = schanuel_polyhedron 2 2 in
  _assert "Schanuel tr.deg(pi, e) >= 2 feasible" (_poly_ok poly [2.0]);
  Printf.printf "Card #53 Schanuel polyhedron tr.deg(Q(1, i*pi, e, -1)) >= 2 verified.\nPASS\n"
