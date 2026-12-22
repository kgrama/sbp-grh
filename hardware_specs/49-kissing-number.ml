let () =
  let d3 = List.length (dn_specs 3) in
  let d4 = List.length (dn_specs 4) in
  let d5 = List.length (dn_specs 5) in
  let d8 = List.length (dn_specs 8) in
  Printf.printf "Card #49 D_d kissing root counts: d=3:%d d=4:%d d=5:%d d=8:%d\n" d3 d4 d5 d8;
  _assert "D_3 = 12, D_4 = 24, D_5 = 40, D_8 = 112" (d3 = 12 && d4 = 24 && d5 = 40 && d8 = 112);
  _assert "5D kissing polyhedron [40,44]" (_poly_ok (kissing_5d_polyhedron 42.0) [42.0]);
  Printf.printf "PASS: Universal D_d root counts & 5D [40,44] polyhedron verified.\n"
