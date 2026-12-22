let () =
  let nu = 1.2 and lam1 = 1.1 and cs = 1.0 in
  let om_star = ns_instability_omega nu lam1 cs in
  let om_fold = ns_fold_omega nu lam1 cs in
  let f_crit = ns_critical_forcing nu lam1 cs in
  let rhs_fold = ns_enstrophy_rhs nu lam1 cs om_fold in
  let rhs_star = ns_enstrophy_rhs nu lam1 cs om_star in
  let rhs_super = ns_enstrophy_rhs nu lam1 cs (1.5 *. om_star) in
  let nu_c = ns_critical_viscosity lam1 cs om_star in
  Printf.printf "NS-ERH: Om*=%.4f Om_fold=%.4f F_crit=%.4f RHS(fold)=%.4f RHS(Om*)=%.2e RHS(1.5 Om*)=%.4f\n"
    om_star om_fold f_crit rhs_fold rhs_star rhs_super;
  _assert "Om_fold = 4/9 Om*" (_close om_fold ((4.0 /. 9.0) *. om_star));
  _assert "RHS(Om_fold) = -F_crit" (_close rhs_fold (~-. f_crit));
  _assert "RHS(Om*) = 0" (_close rhs_star 0.0);
  _assert "Supercritical RHS > 0" (rhs_super > 0.0);
  _assert "nu_crit(Om*) = nu" (_close nu_c nu);
  Printf.printf "PASS: NS-ERH separatrix, 4/9 fold, F_crit & viscosity threshold verified.\n"
