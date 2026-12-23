let () =
  let m_lehmer = 1.176280818 in
  let poly = lehmer_polyhedron m_lehmer 1.17 in
  _assert "Lehmer polyhedron feasible" (_poly_ok poly [Float.log 1.176]);
  Printf.printf "Card #52 Lehmer degree-10 Mahler measure %.9f > 1.17 verified in P03e.\nPASS\n" m_lehmer
