import RWZ.ExteriorJostBoundaryApproach

namespace RWZ.ExteriorJost

theorem missing_ray_jacobian_rejected {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (speed σ)^2 ≠ 1 := by rw [speed_sq hσ]; norm_num

theorem right_approach_positive (s : ℂ) (hs : s.im = 0) (n : ℕ) :
    0 < (Complex.I*strictApproach 1 s n).re := by
  rw [frequency_approach_real]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,hs,sub_self,zero_add]
  positivity

theorem left_approach_negative (s : ℂ) (hs : s.im = 0) (n : ℕ) :
    (Complex.I*strictApproach (-1) s n).re < 0 := by
  rw [frequency_approach_real]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,hs,sub_self,zero_add,neg_one_mul]
  exact neg_neg_of_pos (by positivity)

end RWZ.ExteriorJost

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior Jost spatial bridge and lateral paths", "Title"], Cell["Exact controls: actual tail integral arithmetic; buffered-disk Lorentzian majorant factors; translation and k=i s path signs. Negative uniqueness control uses the exact free ODE at Re s=-1: both outgoing unit rows do NOT imply equality. These CAS controls do not certify spatial holomorphy; Lean supplies the analytic proofs.", "Text"], Cell[BoxData["ClearAll[A,h,t,u,X,v,ss,a,b,eps,sig];\nf=Exp[h];g=Exp[h]+Exp[-h];\nm=Integrate[A/h^2,{t,0,h},Assumptions->h>0&&A>0]+Integrate[A/t^2,{t,h,Infinity},Assumptions->h>0&&A>0];\nchecks={FullSimplify[m-2A/h,Assumptions->h>0&&A>0]==0,\nFullSimplify[8A/(1+u^2)-4A/u^2-4A(u^2-1)/(u^2(1+u^2))]==0,\n(4/(1+u^2)-4/u^2/.u->2)==-1/5,\nExpand[(X+v*t)-v*u-(X-v*(u-t))]==0,\nComplexExpand[Re[I*((a+I b)-sig I eps)]-Re[I*(a+I b)]-sig eps]==0,\nD[f,{h,2}]-f==0,D[g,{h,2}]-g==0,\nLimit[g/Exp[h],h->Infinity]==1,Limit[D[g,h]/Exp[h],h->Infinity]==1,\n(g-f/.h->0)==1};\nIf[!And@@checks,Print[checks];Exit[2]];\n<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"largeMass\"->m,\"wrongUniquenessResidual\"->(g-f/.h->0)|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "10"}], ",", RowBox[{"\"passed\"", "", "10"}], ",", RowBox[{"\"largeMass\"", "", FractionBox[RowBox[{"2", " ", "A"}], "h"]}], ",", RowBox[{"\"wrongUniquenessResidual\"", "", "1"}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
