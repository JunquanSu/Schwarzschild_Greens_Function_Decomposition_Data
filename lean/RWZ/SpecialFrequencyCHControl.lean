import RWZ.SpecialFrequencyCH
import RWZ.SpecialFrequencySelectionControl

/-!
Retained self-contained CAS Notebook for the new reduction and selector
algebra. It does not identify the earlier ell2 CAS source table in Lean.
Notebook[{
 Cell["Actual RW CH selection: normalization and reduction", "Title"],
 Cell["W[u,v]=u v'-v u'; ph=L+1; phi=xi/ph; I'=xi^-2. The actual analytic inputs, quadrature finiteness, canonical endpoint limits, selected Taylor interchange and global field identity are proved in Lean, not supplied by these algebra checks.", "Text"],
 Cell[BoxData["ClearAll[x,y,i,ph,g,v,n,L,rho,c,delta,w,ode,radial,phase]; phi=y[x]/ph; psi=phi i[x]; rules={y''[x]->(g^2+v[x]) y[x],i''[x]->-2 y'[x]/y[x]^3,i'[x]->1/y[x]^2}; w=FullSimplify[(phi D[psi,x]-psi D[phi,x])/.rules,Assumptions->ph!=0&&y[x]!=0]; ode=FullSimplify[(D[psi,{x,2}]-(g^2+v[x]) psi)/.rules,Assumptions->ph!=0&&y[x]!=0]; radial=FullSimplify[Exp[n (rho+Log[rho-1])] rho/((rho-1) (L-2+3/rho)^2)-Exp[n rho] (rho-1)^(n-1) rho^3/((L-2) rho+3)^2,Assumptions->rho>1&&L>=6&&Element[n,Integers]&&n>0]; phase=FullSimplify[Exp[-n x/2] (-Exp[x])^n-(-1)^n Exp[n x/2],Assumptions->Element[n,Integers]&&n>0&&Element[x,Reals]]; c=n ph^2 (-1)^n delta; If[w=!=1/ph^2||ode=!=0||radial=!=0||phase=!=0,Abort[]]; {w,ode,radial,phase,FullSimplify[(-1)^n c/(n ph^2)-delta,Assumptions->Element[n,Integers]&&n>0&&ph!=0]}"], "Input"],
 Cell[BoxData["{1/ph^2,0,0,0,0}"], "Output"],
 Cell["Ell2 arithmetic below consumes the previously derived shared CAS coefficient pair. It is not an evaluated physical CH Lean theorem. The manuscript finite sum is independently compared, not used to select the field.", "Text"],
 Cell[BoxData["ClearAll[n,ph,bfinite,bseed,delta,c,cpaper,wrong]; n=8; ph=7; bfinite=-42037/490; bseed=131072/735; delta=Together[bfinite-bseed]; c=n ph^2 (-1)^n delta; cpaper=-(9 n/2 Sum[n^j/j!,{j,0,n-2}]+3 ph n^(n+1)/n!); wrong={2 7^2 (-1)^2 (-1/2),2 (-1/2),2 7^2 (-1),3 7^2 (-1)^3}; If[c-cpaper=!=0||delta=!=-11093/42,Abort[]]; {delta,c,cpaper,c-cpaper,wrong}"], "Input"],
 Cell[BoxData["{-11093/42,-310604/3,-310604/3,0,{-49,-1,-98,-147}}"], "Output"]
}]
-/

namespace RWZ

def chSelectorMap (N : ℕ) (p delta : ℂ) : ℂ := (N:ℂ)*p^2*(-1)^N*delta

theorem ch_selected_map_identity (L : ℝ) (N : ℕ) :
    chSelected L N = chSelectorMap N ((L+1:ℝ):ℂ) (chDelta L N) := rfl

/-- The odd-index phase test is a coordinate-algebra control. Physical
integer ell has N a multiple of8, so its sign alone cannot detect omission. -/
theorem ch_control_odd_phase : chSelectorMap 3 7 1 = -147 := by
  norm_num [chSelectorMap]

theorem ch_control_finite_selector :
    chSelectorMap 2 7 (selectionCoeff selectionControlSource 2 2) = -49 := by
  rw [selection_control_finite_nonzero_raw_zero.1]
  norm_num [chSelectorMap]

theorem ch_control_raw_selector :
    chSelectorMap 2 7 (physicalFrobeniusCoeff selectionControlSource (-1) 2) = 0 := by
  rw [selection_control_finite_nonzero_raw_zero.2]
  norm_num [chSelectorMap]

/-- Pure arithmetic on the separately classified CAS inputs, not a source
table premise or an evaluated physical CH theorem. -/
theorem ch_control_ell_two_arithmetic :
    chSelectorMap 8 7 ((-42037/490:ℂ)-(131072/735)) = -310604/3 := by
  norm_num [chSelectorMap]

end RWZ
