import RWZ.SpecialFrequencySelection

/-!
Self-contained Mathematica Notebook for all new finite algebra. The final
ell2 evaluation is a separately labeled CAS computation from the principal
inverse source; its printed coefficients are not premises of any Lean theorem.
Notebook[{
 Cell["Finite resonant selection and ell2 source evaluation", "Title"],
 Cell["Frequency s=-ik; z=-exp X. Prefix b0=1,d0=0. For 1<=m<N, b_m=(w_m+Sum[w_(m-j)b_j,{j,1,m-1}])/(m(m-N)); d_m=(Sum[w_(m-j)d_j,{j,1,m-1}]-2m b_m)/(m(m-N)). Finite b_N=Sum[w_(N-j)d_j,{j,1,N-1}]/(2N). Actual w_j=[z^j]((rho-1)(L rho-3)/rho^4), rho=1+ProductLog[-z/E], principal germ rho(0)=1. Source inputs j=0..8 are printed explicitly below. CAS inputs are derived, not desired CH numbers.", "Text"],
 Cell[BoxData["ClearAll[z,s,j,m,rho,v,w,b,d,aa,ff,finite,seed,source,prefix,derivatives,check,wrong]; rho=1+ProductLog[-z/E]; v=(rho-1)(6 rho-3)/rho^4; source=Table[FullSimplify[SeriesCoefficient[v,{z,0,j}] E^j],{j,0,8}]; Do[w[j]=source[[j+1]]/E^j,{j,0,8}]; b[0]=1; d[0]=0; Do[b[m]=Together[(w[m]+Sum[w[m-j] b[j],{j,1,m-1}])/(m (m-8))]; d[m]=Together[(Sum[w[m-j] d[j],{j,1,m-1}]-2 m b[m])/(m (m-8))],{m,1,7}]; finite=Together[Sum[w[8-j] d[j],{j,1,7}]/16]; aa[0]=1; Do[aa[m]=Together[(w[m]+Sum[w[m-j] aa[j],{j,1,m-1}])/(m (m+2 s))],{m,1,7}]; ff=Together[w[8]+Sum[w[8-j] aa[j],{j,1,7}]]; check=Together[(D[ff,s]/.s->-4)/16-finite]; seed=FullSimplify[SeriesCoefficient[(4+3/rho)/7,{z,0,8}] E^8]; prefix=Table[FullSimplify[b[j] E^j],{j,0,7}]; derivatives=Table[FullSimplify[d[j] E^j],{j,0,7}]; wrong=Limit[(1+1/(1+2 s))/(2 (2+2 s)),s->-1]; If[Together[ff/.s->-4]=!=0||check=!=0||wrong=!=-1/2,Abort[]]; {source,prefix,derivatives,FullSimplify[finite E^8],seed,check,wrong}"], "Input"],
 Cell[BoxData["{{0,-3,-9,-45/2,-50,-765/8,-657/5,7469/240,8564/7},{1,3/7,6/7,27/14,32/7,625/56,972/35,16807/240},{0,6/49,31/98,89/98,275/98,13861/1470,26629/735,318923/1680},-42037/490,131072/735,0,-1/2}"], "Output"],
 Cell["Finite polynomial inverse check, independent of evaluating ProductLog: the inverse residual vanishes through order8, and the same nine source inputs are recovered. The nonzero inverse derivative at rho=1 is -E, so the unit analytic branch has unique coefficients through this order. This is CAS evidence, not a kernel theorem identifying the source table.", "Text"],
 Cell[BoxData["ClearAll[z,j,rp,wp,inverse,inputs]; rp=1-Sum[j^(j-1) (z/E)^j/j!,{j,1,8}]; inverse=FullSimplify[Normal[Series[(1-rp) Exp[rp]-z,{z,0,8}]]]; wp=Normal[Series[(rp-1) (6 rp-3)/rp^4,{z,0,8}]]; inputs=Table[FullSimplify[Coefficient[wp,z,j] E^j],{j,0,8}]; If[inverse=!=0,Abort[]]; {inverse,inputs}"], "Input"],
 Cell[BoxData["{0,{0,-3,-9,-45/2,-50,-765/8,-657/5,7469/240,8564/7}}"], "Output"]
}]
-/

namespace RWZ
open Finset

/-- Synthetic exact recurrence input, not an assumed physical RW coefficient table. -/
def selectionControlSource (j : ℕ) : ℂ := if j = 1 ∨ j = 2 then 1 else 0

theorem selection_control_source_zero : selectionControlSource 0 = 0 := by
  norm_num [selectionControlSource]

theorem selection_control_first_coefficient (s : ℂ) :
    physicalFrobeniusCoeff selectionControlSource s 1 = 1/(1+2*s) := by
  rw [selection_coefficient_quotient selectionControlSource s 1 (by norm_num)]
  norm_num [physicalFrobeniusNumerator, selectionControlSource]

theorem selection_control_zero_obstruction :
    physicalFrobeniusResidue selectionControlSource 2 = 0 := by
  change physicalFrobeniusNumerator selectionControlSource 2 (-(2:ℂ)/2)/(2*(2:ℂ)) = 0
  norm_num [physicalFrobeniusNumerator, selection_control_first_coefficient,
    selectionControlSource, sum_Ico_eq_sum_range]

theorem selection_control_prefix_derivative :
    selectionPrefixDerivative selectionControlSource 2 1 = -2 := by
  rw [selection_prefix_derivative_step selectionControlSource 2 1 (by norm_num) (by norm_num)]
  norm_num [selectionControlSource, selection_control_first_coefficient]

theorem selection_control_finite_nonzero_raw_zero :
    selectionCoeff selectionControlSource 2 2 = -(1:ℂ)/2 ∧
    physicalFrobeniusCoeff selectionControlSource (-1) 2 = 0 := by
  constructor
  · have h := selection_resonant_finite_prefix_formula selectionControlSource 2 (by norm_num)
      selection_control_zero_obstruction
    change selectionCoeff selectionControlSource 2 2 = _ at h
    norm_num [sum_Ico_eq_sum_range, selection_control_prefix_derivative, selectionControlSource] at h
    simpa only [neg_div] using h
  · convert selection_resonant_raw_assigned selectionControlSource 2 (by norm_num) using 1 <;> norm_num

end RWZ
