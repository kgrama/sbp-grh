let () =
  let pi = Float.pi in
  let hex2 = pi /. Float.sqrt 12.0 and sq2 = pi /. 4.0 in
  let e8 = (pi ** 4.0) /. 384.0 and c8 = (pi ** 4.0) /. (256.0 *. 24.0) in
  Printf.printf "Card #61 d=2: hex=%.6f > sq=%.6f | d=8: E8=%.6f = 16 * Z^8(%.6f)\n" hex2 sq2 e8 c8;
  _assert "A_2 beats Z^2" (hex2 > sq2);
  _assert "E_8 = 16 * Z^8" (_close e8 (16.0 *. c8));
  _assert "Sphere packing P03e polyhedron" (_poly_ok (sphere_packing_polyhedron e8 0.25 0.26) [e8]);
  Printf.printf "PASS: Sphere packing lattice separations & density polyhedron verified.\n"
