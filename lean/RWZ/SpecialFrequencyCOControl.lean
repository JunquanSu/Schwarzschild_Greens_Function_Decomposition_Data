import RWZ.SpecialFrequencyCO

/-! Retained fresh-replay Mathematica Notebook, extraction boundary:
Notebook[{
 Cell["Ell2 actual AS outgoing selection algebra", "Title"],
 Cell["The input derives the rational candidate from the actual rho-coordinate RW equation. It checks the rational primitive against the separate finite-sum formula, verifies W=32, and retains growing-real-infinity nonuniqueness and wrong phase/normalization controls. CAS does not select a physical bank: the Lean principal-Log inverse, actual two vertical rows, closed-damping uniqueness, and actual Jost limits do that. All generated polynomial factors are checked by Lean ring identities.", "Text"],
 Cell[BoxData["ClearAll[r,a,j,rr,dt,q,eq,sol,num,u,v,p,aa,S,T,wpoly,epoly,fac,wfac,iprim,ipaper,ch,co,wh,checks,wrong];\ndt[f_]:=(r-1)/r D[f,r]; q=(r-1)(6r-3)/r^4;\nrr=Sum[a[j] r^j,{j,0,9}]/(r (r-1)^8);\neq=CoefficientList[Numerator[Together[dt[dt[rr]]+8dt[rr]-q rr]],r];\nsol=First[Solve[Join[Thread[eq==0],{a[9]==1}],Table[a[j],{j,0,9}]]];\nnum=Expand[Sum[a[j] r^j,{j,0,9}]/.sol]; rr=rr/.sol;\np=524288+771549v-574941v^2+378333v^3-212445v^4+97245v^5-33885v^6+7965v^7-945v^8;aa=-1164765/524288;\nS=aa(u^3-u^2)-u v D[p,v]/524288;\nT=aa(3u^2-2u)(u^3-u^2)-((u^3-u^2)v-u^2 v)D[p,v]/524288+u^2 v^2 D[p,{v,2}]/524288;\nepoly=Expand[T+8S-(6u^2-9u^3+3u^4)(aa u+p/524288)];\nwpoly=Expand[(32+24u+3u^2-3u^3)(aa u+p/524288)+(4+3u)S-32];\nfac=Factor[epoly/(u v-v+u)]; wfac=Factor[wpoly/(u v-v+u)];\niprim=(Exp[8r] num/(4r+3)+135Exp[8]/524288)/32;\nipaper=(135/16777216)(Exp[8]-Exp[8r] Sum[(8(1-r))^j/j!,{j,0,6}])+Exp[8r](r-1)^7(4r^2-7r+6)/(128(4r+3));\nco=32/(Exp[8](num/.r->1)/7);ch=-310604/(3Exp[8]);wh=Together[32(co-ch)/(7co)];\nwrong={Together[(dt[dt[rr]]-8dt[rr]-q rr)/.r->2],16, -32, Together[co-ch]};\nchecks={Together[dt[dt[rr]]+8dt[rr]-q rr]==0,\n Together[rr-(aa/r+(p/.v->1/(r-1))/524288)]==0,\n Together[(4+3/r)(8rr+dt[rr])+3(r-1)rr/r^3]==32,\n (num/.r->1)==-945/524288,\n Expand[epoly-fac(u v-v+u)]==0,Expand[wpoly-wfac(u v-v+u)]==0,\n Together[D[iprim,r]-Exp[8r](r-1)^7 r^3/(4r+3)^2]==0,\n Together[iprim-ipaper]==0, (iprim/.r->1)==0,\n co==-16777216/(135Exp[8]),wh==700009/917504,\n Limit[rr,r->Infinity]==1,Limit[dt[rr],r->Infinity]==0,\n wrong[[1]]!=0,wrong[[2]]!=32,wrong[[3]]!=32,wrong[[4]]!=0,\n Limit[(Exp[r]+Exp[-r])/Exp[r],r->Infinity]==1,\n Limit[D[Exp[r]+Exp[-r],r]/Exp[r],r->Infinity]==1,\n (Exp[r]+Exp[-r]-Exp[r]/.r->0)==1};\nIf[!And@@checks,Print[InputForm[checks]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"numerator\"->Table[a[j]/.sol,{j,0,9}],\"CO\"->co,\"finiteW\"->wh,\"wrongSignResidualAtR2\"->wrong[[1]],\"envelopeFactor\"->fac,\"WFactor\"->wfac|>]];\nQuit[]"], "Input"],
 Cell[BoxData["InputForm[<|\"checks\" -> 20, \"passed\" -> 20, \"numerator\" -> {-1164765/524288, 1941275/131072, -388255/8192, 388255/4096, -132149/1024, 31345/256, -80, 275/8, -35/4, 1}, \"CO\" -> -16777216/(135*E^8), \"finiteW\" -> 700009/917504, \"wrongSignResidualAtR2\" -> -212781/262144, \"envelopeFactor\" -> (3*u*(2057464 + 19844*u - 2077308*u^2 - 3066352*v - 39688*u*v + 1305759*u^2*v + 3026664*v^2 + 3918*u*v^2 - 730818*u^2*v^2 - 2266080*v^3 + 21930*u*v^3 + 352485*u^2*v^3 + 1296600*v^4 - 23520*u*v^4 - 140040*u^2*v^4 - 542160*v^5 + 13140*u*v^5 + 42795*u^2*v^5 + 148680*v^6 - 4230*u*v^6 - 8910*u^2*v^6 - 20160*v^7 + 630*u*v^7 + 945*u^2*v^7))/524288, \"WFactor\" -> (3*(-8229856 - 7240812*u - 2077308*u^2 + 6132704*v + 5163504*u*v + 1305759*u^2*v - 4035552*v^2 - 3282804*u*v^2 - 730818*u^2*v^2 + 2266080*v^3 + 1795320*u*v^3 + 352485*u^2*v^3 - 1037280*v^4 - 805500*u*v^4 - 140040*u^2*v^4 + 361440*v^5 + 276480*u*v^5 + 42795*u^2*v^5 - 84960*v^6 - 64260*u*v^6 - 8910*u^2*v^6 + 10080*v^7 + 7560*u*v^7 + 945*u^2*v^7))/524288|>]"], "Output"]
}]
-/
namespace RWZ

theorem co_control_W_normalization (X : ℝ) :
    (specialXi 6 X:ℂ)*coRealPrime X-((deriv (specialXi 6) X:ℝ):ℂ)*coRealU X ≠ 16 := by
  rw [co_xi_wronskian]
  norm_num

theorem co_control_connections_not_equal : coSelected ≠ chSelected 6 8 :=
  sub_ne_zero.mp co_connections_distinct

theorem co_control_actual_W_nonzero {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    wronskian (chFiniteField 6 8 X) (deriv (chFiniteField 6 8) X)
      (ContinuedUP.value .axial 2 σ (-4) X) (ContinuedUP.first .axial 2 σ (-4) X) ≠ 0 := by
  rw [co_actual_finite_bank_W hσ X]
  norm_num

theorem co_control_zero_damping_is_not_strict :
    ¬ 0 < (ExteriorJost.damping (-4) 1).re := by
  rw [(co_as_damping (Or.inl rfl)).1]
  norm_num

end RWZ
