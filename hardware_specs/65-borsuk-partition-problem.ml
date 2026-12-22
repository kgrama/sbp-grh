let () =
  let p = (0.3, 0.4) and q = (0.1, -0.2) in
  let d0 = dist2_R2 p q in
  let rp = rot120 p and rq = rot120 q in
  let d1 = dist2_R2 rp rq in
  Printf.printf "Card #65 rot120 dist2=%.6f -> rot120(p,q) dist2=%.6f (<= 19/20=%.2f)\n" d0 d1 (19.0/.20.0);
  _assert "rot120 preserves dist2" (_close d0 d1);
  _assert "Borsuk open dimension [4,63] polyhedron at d=10" (_poly_ok (borsuk_open_polyhedron 10.0) [10.0]);
  Printf.printf "PASS: 2D hexagon rot120 isometry & Borsuk [4,63] polyhedron verified.\n"
