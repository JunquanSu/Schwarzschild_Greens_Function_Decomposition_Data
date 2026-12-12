import RWZ.SpecialFrequencyCHExact

/-!
Retained self-contained Mathematica Notebook. Every actual source-table and
CH equality used by Lean is proved from the constructed inverse derivative;
these cells are separate symbolic controls, not imported numeric premises.
Notebook[{
 Cell["Exact actual ell2 source jets and CH constant", "Title"],
 Cell["rho(0)=1, rho'=-Exp[-rho]/rho; F_(n,P)=Exp[-n rho] P[1/rho]. Its derivative uses T_n P=n u P+u^3 P'. Initial RW P=6u^2-9u^3+3u^4, seed P=(4+3u)/7. Taylor coefficients are Exp[-n] P_n[1]/n!, n=0..8. These are the exact source inputs, not fitted values.", "Text"],
 Cell[BoxData["ClearAll[r,u,n,p,jet,source,seed,wrong]; jet=FullSimplify[-Exp[-r]/r D[Exp[-n r] p[1/r],r]-Exp[-(n+1) r] (n/r p[1/r]+p'[1/r]/r^3),Assumptions->r>0&&Element[n,Integers]&&n>=0]; source=Together[6/r^2-9/r^3+3/r^4-(r-1)(6r-3)/r^4]; seed=Together[4/7+3/(7r)-(4+3/r)/7]; wrong=(6u^2+9u^3+3u^4)/.u->1; If[jet=!=0||source=!=0||seed=!=0||wrong=!=18,Abort[]]; {jet,source,seed,wrong}"], "Input"],
 Cell[BoxData["{0,0,0,18}"], "Output"],
 Cell[BoxData["ClearAll[u,n,j,m,pr,pa,w,a,b,d,wt,st,dt,finite,ch,z,rho,independent]; pr[0]=6u^2-9u^3+3u^4; pa[0]=(4+3u)/7; Do[pr[n+1]=Expand[n u pr[n]+u^3 D[pr[n],u]];pa[n+1]=Expand[n u pa[n]+u^3 D[pa[n],u]],{n,0,7}]; Do[w[n]=Together[(pr[n]/n!)/.u->1];a[n]=Together[(pa[n]/n!)/.u->1],{n,0,8}];b[0]=1;d[0]=0;Do[b[m]=Together[(w[m]+Sum[w[m-j] b[j],{j,1,m-1}])/(m(m-8))];d[m]=Together[(Sum[w[m-j] d[j],{j,1,m-1}]-2m b[m])/(m(m-8))],{m,1,7}]; finite=Together[Sum[w[8-j]d[j],{j,1,7}]/16];ch=Together[8*7^2*(finite-a[8])];wt=Table[w[n],{n,0,8}];st=Table[a[n],{n,0,8}];dt=Table[d[n],{n,0,7}];rho=1+ProductLog[-z/E];independent=Table[FullSimplify[SeriesCoefficient[(rho-1)(6rho-3)/rho^4,{z,0,n}] E^n],{n,0,8}];If[wt=!=independent||Table[b[n]-a[n],{n,0,7}]=!=ConstantArray[0,8]||ch=!=-310604/3,Abort[]];{wt,st,dt,finite,ch}"], "Input"],
 Cell[BoxData["{{0,-3,-9,-45/2,-50,-765/8,-657/5,7469/240,8564/7},{1,3/7,6/7,27/14,32/7,625/56,972/35,16807/240,131072/735},{0,6/49,31/98,89/98,275/98,13861/1470,26629/735,318923/1680},-42037/490,-310604/3}"], "Output"]
}]
-/

namespace RWZ

theorem ch_exact_control_actual_w8 :
    physicalRWCoeff 6 8 = (8564/7:ℂ)*chExactUnit^8 := by
  simpa [chExactRWValue] using ch_exact_actual_rw_table 8 (by norm_num)

theorem ch_exact_control_actual_seed8 :
    physicalTaylorCoeff (miracleSeed 6) 8 = (131072/735:ℂ)*chExactUnit^8 := ch_exact_seed_eight

theorem ch_exact_control_actual_selected_nonzero : selectionCoeff (physicalRWCoeff 6) 8 8 ≠ 0 := by
  rw [ch_exact_selected_coefficient]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ch_exact_unit_ne_zero)

theorem ch_exact_control_ch_has_no_premises :
    chSelected (multipoleL 2) (removableASIndex 2) = -(310604:ℂ)/(3*(Real.exp 8:ℂ)) :=
  ch_exact_integer_ell_two_ch

end RWZ
