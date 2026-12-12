import RWZ.SpecialFrequencyFullKernel

/-! Saved-input Mathematica Notebook; extraction boundary:
Notebook[{
 Cell["Actual ell2 full Green AS composition and finite-part signs", "Title"],
 Cell["Exact algebra controls only. Actual canonical state limits, source residue identification, exterior-bank selection, W equality, whole kernel limits and source jumps are proved in Lean. Finite-part derivative existence and bank derivative inequality are NOT premises of the pole and are NOT proved by CAS. Equal derivatives give equal finite parts despite a nonzero common pole. Source normalization W=fgprime-fprimeg; s=-ik. Literal CH/CO constants are read-only inputs already proved by actual source jets/selection, not numerical fit inputs.", "Text"],
 Cell[BoxData["ClearAll[x,y,ii,u,a,h,c,s,n0,n1,nR,nL,del,f,up,zup,w,w0,ch,co,rs,rz,transfer,finite,deriv,checks,contact];\nf=a[x](1+h ii[x])/7; up=(32/c)a[x](1+c ii[x]);\nrules={a'[x]->-u[x]a[x],ii'[x]->1/a[x]^2};\nw=Together[(f D[up,x]-D[f,x]up)/.rules];\nderiv=Together[(D[f,x]+u[x]f)/.rules];\nzup=Together[((D[up,x]+u[x]up)/8)/.rules];\nw0=700009/917504; ch=-310604/(3Exp[8]);co=-16777216/(135Exp[8]);\nrs=Together[(ch/(7 a[x]))*(4/a[y])/w0];rz=Together[ch/49];\ntransfer=(n0+n1 del)/(16-(-4+del)^2);\nfinite=Limit[transfer-(n0/8)/del,del->0];\ncontact=D[Exp[x],{x,2}];\nchecks={w==32(c-h)/(7c),deriv==h/(7a[x]),zup==4/a[x],\n Together[32(co-ch)/(7co)]==w0,\n rs==-162845949952/(2100027 Exp[8] a[x] a[y]),rz==-310604/(147Exp[8]),\n Together[finite-n1/8-n0/64]==0,\n Together[(n0+n1 del)/(16-(-4+del)^2)-(n0/8)/del-\n   ((n1/(8-del))+(n0/8)/(8-del))]==0,\n Expand[(16-s^2)-(s+4)(4-s)]==0,\n Together[(nR/8+n0/64)-(nL/8+n0/64)-(nR-nL)/8]==0,\n Together[(n1/8+n0/64)-(n1/8+n0/64)]==0,\n (0/8+(1/8)/8)==1/64,(0/8+(1/8)/8)!=-1/64,\n Together[4/a[x]-7/a[x]]==-3/a[x],\n Together[rs-(ch/(28w0))*(4/a[x])*(4/a[y])]==0,\n contact==Exp[x],D[0,{x,2}]==0,\n Together[1/(-I s+4)-I/(s+4I)]==0};\nIf[!TrueQ[And@@checks],Print[InputForm[checks]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"finiteW\"->w0,\"sourceResidueZ8\"->rz,\"sKernelResidue\"->rs,\"finitePart\"->finite,\"bankFinitePartDifference\"->(nR-nL)/8,\"curvatureControl\"->1/64|>]];Quit[]"], "Input"],
 Cell[BoxData["InputForm[<|\"checks\" -> 18, \"passed\" -> 18, \"finiteW\" -> 700009/917504, \"sourceResidueZ8\" -> -44372/(21*E^8), \"sKernelResidue\" -> -162845949952/(2100027*E^8*a[x]*a[y]), \"finitePart\" -> (n0 + 8*n1)/64, \"bankFinitePartDifference\" -> (-nL + nR)/8, \"curvatureControl\" -> 1/64|>]"], "Output"]
}]
-/
namespace RWZ

theorem full_kernel_control_UP_not_horizon_seed (X : ℝ) :
    fullKernelZUp X ≠ specialInverseXi 6 X := by
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  dsimp [fullKernelZUp,specialInverseXi]
  norm_num
  field_simp [hn]
  norm_num

theorem full_kernel_control_curvature : (0/8+(1/8)/8:ℂ) = 1/64 := by norm_num

theorem full_kernel_control_common_pole_equal_finite_parts (X Y : ℝ) (d : ℂ) :
    fullKernelZResidue X Y ≠ 0 ∧
      (d/8+fullKernelZResidue X Y/8)-(d/8+fullKernelZResidue X Y/8) = 0 :=
  ⟨full_kernel_Z_residue_nonzero X Y,by ring⟩

theorem full_kernel_control_sources (Y : ℝ) :
    (derivWithin (fun X => fullKernelRWValue X Y) (Set.Ici Y) Y-
      derivWithin (fun X => fullKernelRWValue X Y) (Set.Iic Y) Y = 1) ∧
    (derivWithin (fun X => fullKernelZResidue X Y) (Set.Ici Y) Y-
      derivWithin (fun X => fullKernelZResidue X Y) (Set.Iic Y) Y = 0) :=
  ⟨full_kernel_rw_source_jump Y,full_kernel_polar_residue_source_jump Y⟩

end RWZ
