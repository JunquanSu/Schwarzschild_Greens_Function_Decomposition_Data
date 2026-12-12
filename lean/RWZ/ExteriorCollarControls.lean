import RWZ.ExteriorCollarFamily

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex

theorem known_collar_center {a R sig : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R)
    (hsig : sig = 1 ∨ sig = -1) :
    1 ≤ (damping (-(R:ℂ)) (collarTilt a R) sig).re :=
  collar_disk_damping ha hR hsig (by simp; exact ha.le)

theorem wrong_tilt_rejected {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (sig : ℝ) :
    (damping (-(R:ℂ)) (-collarTilt a R) sig).re < 0 := by
  rw [damping,Complex.mul_re,speed_re,speed_im]
  simp only [Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero]
  have he : 0 < -collarTilt a R := neg_pos.mpr
    (div_neg_of_neg_of_pos (by linarith : -2*(a+1)<0) hR)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hR) he

/-- A real physical countercontrol to a false geometric shortcut:
the allowed tilted ray actually leaves Re X>0 and stays on the FAR
exterior sheet. No fake periodic identification appears. -/
theorem tilted_far_leaves_right_halfplane {h B eta sig : ℝ}
    (ha : RayAdmissible h B eta sig) (hh : 0 ≤ h) (he : eta < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (point h B eta sig t).re = -1 ∧
      point h B eta sig t ∈ exteriorFarDomain := by
  let t := (h+1)/(-eta)
  have ht : 0 < t := div_pos (by linarith) (neg_pos.mpr he)
  refine ⟨t,ht.le,?_,point_far_domain ha ht.le⟩
  rw [point_re]
  dsimp [t]
  field_simp [ne_of_lt he]
  ring

end RWZ.ExteriorCollar

/- BEGIN_COLLAR_FINAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior collar finite descent and corruption controls", "Title"], Cell["Exact controls for both normalized rows, v squared Jacobian, fixed geometry, whole-disk corner checks, horizontal mass arithmetic, contour reversal and a FREE growing-uniqueness corruption control. These checks do not certify actual analytic continuation; the Lean theorem constructs and identifies the physical RWZ family.", "Text"], Cell[BoxData["ClearAll[eta,sig,a,b,R,B,t,h,u,s,q,v,Q];\nv=eta+I sig;\nmat={{0,-I sig},{-I sig(s^2+q),0}};\nnormmat=DiagonalMatrix[{1,-1/s}];\nexpected={{0,I sig s},{I sig s+I sig q/s,0}};\nwrongmat=DiagonalMatrix[{1,1/s}];\nchecks={\nSimplify[normmat.mat.Inverse[normmat]-expected]==ConstantArray[0,{2,2}],\nSimplify[(wrongmat.mat.Inverse[wrongmat]-expected)/.{s->1,sig->1,q->1}]=!={{0,0},{0,0}},\nSimplify[(v^2 q)/v^2-q]==0,\nSimplify[(q/v^2-q)/.{eta->0,sig->1,q->1}]==-2,\nSimplify[(q/v^2-q)/.{eta->0,sig->-1,q->1}]==-2,\nAnd@@Flatten[Table[ComplexExpand[Re[(-32+u+I b)(-1/8+I sig)]]>=1,{sig,{-1,1}},{u,{-1,1}},{b,{-1,1}}]],\nAnd@@Table[ComplexExpand[Re[(-32)(1/8+I sig)]]<0,{sig,{-1,1}}],\nSimplify[2(16 A/h+4 A/h)-40 A/h]==0,\nIntegrate[(B-t)^2+1,{t,0,B}]==B+B^3/3,\nSimplify[(Integrate[(B+t)^2+1,{t,0,B}]-Integrate[(B-t)^2+1,{t,0,B}])/.B->1]==2,\nFullSimplify[ComplexExpand[Re[-(a+I b)(h+I sig B)]]-(-a h+sig b B)]==0,\nFullSimplify[ComplexExpand[Re[I sig(a+I b)]]+sig b]==0,\nAnd@@Table[Limit[(Exp[x]+Exp[-x])/Exp[x],x->Infinity]==1,{x,{t}}],\nLimit[D[Exp[t]+Exp[-t],t]/Exp[t],t->Infinity]==1,\n(Exp[0]+Exp[-0])!=Exp[0],\nSimplify[D[Exp[-s(h+I sig B+v t)],t]+s v Exp[-s(h+I sig B+v t)]]==0,\nSimplify[(-s v)^2/v^2-s^2]==0,\nSimplify[(1/R)(-R+u)+1-u/R]==0,\nD[1/R,s]==0,\nD[-2(a+1)/R,s]==0};\nIf[Count[checks,True]=!=Length[checks],Print[ToString[checks,InputForm]];Exit[2]];\n<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"matrixBothRows\"->True,\"growingUniquenessControl\"->\"free control only; physical RWZ proved separately\",\"largeMassCoefficient\"->40|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "20"}], ",", RowBox[{"\"passed\"", "", "20"}], ",", RowBox[{"\"matrixBothRows\"", "", "True"}], ",", RowBox[{"\"growingUniquenessControl\"", "", "\"free control only; physical RWZ proved separately\""}], ",", RowBox[{"\"largeMassCoefficient\"", "", "40"}]}], ""}]], "Output"]}]
END_COLLAR_FINAL_WOLFRAM_NOTEBOOK -/
