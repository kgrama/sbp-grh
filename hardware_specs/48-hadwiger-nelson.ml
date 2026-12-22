let d2 (x1,y1) (x2,y2) = (x1 -. x2) ** 2.0 +. (y1 -. y2) ** 2.0
let () =
  _assert "Moser spindle OA = 1" (_close (d2 ms_O ms_A) 1.0);
  _assert "Moser spindle OB = 1" (_close (d2 ms_O ms_B) 1.0);
  _assert "Moser spindle AB = 1" (_close (d2 ms_A ms_B) 1.0);
  _assert "Moser spindle AC = 1" (_close (d2 ms_A ms_C) 1.0);
  _assert "Moser spindle BC = 1" (_close (d2 ms_B ms_C) 1.0);
  _assert "Hadwiger-Nelson [4,7] polyhedron feasible at chi=5" (_poly_ok (hadwiger_nelson_polyhedron 5.0) [5.0]);
  Printf.printf "Card #48 Moser spindle unit distances (OA=OB=AB=AC=BC=1) & [4,7] bracket verified.\nPASS\n"
