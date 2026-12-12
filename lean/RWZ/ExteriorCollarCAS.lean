import RWZ.ExteriorJostSpaceCAS

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

noncomputable def speed (eta sig : ℝ) : ℂ := (eta:ℂ)+(sig:ℂ)*Complex.I
noncomputable def point (h B eta sig t : ℝ) : ℂ :=
  (h:ℂ)+(sig*B:ℝ)*Complex.I+speed eta sig*(t:ℂ)

theorem speed_re (eta sig : ℝ) : (speed eta sig).re = eta := by simp [speed]
theorem speed_im (eta sig : ℝ) : (speed eta sig).im = sig := by simp [speed]
theorem point_re (h B eta sig t : ℝ) : (point h B eta sig t).re = h+eta*t := by
  simp [point,speed,Complex.mul_re,Complex.mul_im]
theorem point_im (h B eta sig t : ℝ) : (point h B eta sig t).im = sig*(B+t) := by
  simp only [point,speed,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem speed_ne_zero (eta : ℝ) {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) : speed eta sig ≠ 0 := by
  intro he
  have hi := congrArg Complex.im he
  rw [speed_im] at hi
  rcases hsig with rfl|rfl <;> norm_num at hi

end RWZ.ExteriorCollar

/- BEGIN_CANONICAL_WOLFRAM_NOTEBOOK
Notebook[{Cell["Exterior collar exact path controls", "Title"], Cell["Fixed geometry, actual path phases and strict Boolean known/corruption controls. First saved replay retained in EXTERIOR_COLLAR_SCOPE.md: one unnormalized polynomial equality was not True and the old harness failed to reject it. This version requires every check to be literally True. CAS controls do not prove the analytic inverse or physical continuation; Lean constructs those separately.", "Text"], Cell[BoxData["ClearAll[eta,sig,a,b,R,c,B,t,h,x,P,v,q,F];v=eta+I sig;\nchecks={ComplexExpand[Re[v]]==eta,ComplexExpand[Im[v]]==sig,\nComplexExpand[Re[(a+I b)v]]==a eta-b sig,\nFullSimplify[ComplexExpand[Re[(-R+I b)(-c/R+I sig)]]-(c-b sig),Assumptions->R>0]==0,\nFullSimplify[ComplexExpand[Re[(-R)(c/R+I sig)]]+c,Assumptions->R>0]==0,\nSimplify[ComplexExpand[Im[h+I sig B+v t]]-sig(B+t)]==0,\nFullSimplify[Re[h+I sig B+v t]/.{t->(-1-h)/eta},Assumptions->Element[{h,B,eta,sig},Reals]&&eta<0]==-1,\nIntegrate[A/(B+t)^2,{t,0,Infinity},Assumptions->A>0&&B>0]==A/B,\nIntegrate[A/(B+Abs[x])^2,{x,-Infinity,Infinity},Assumptions->A>0&&B>0]==2A/B,\nFullSimplify[Abs[x]+x,Assumptions->Element[x,Reals]&&x<=0]==0,\nComplexExpand[Re[-(a+I b)(h+I sig B)]+a h]-sig b B==0,\nSimplify[(Abs[b]+sig b)B-(Abs[-b]-sig(-b))B,Assumptions->Element[b,Reals]]==0,\nFullSimplify[D[Exp[-s v t]F[t],t]/(-s v Exp[-s v t])-(F[t]-F'[t]/(s v))]==0};\nIf[Count[checks,True]=!=Length[checks],Print[checks];Exit[2]];\n<|\"checks\"->Length[checks],\"passed\"->Count[checks,True],\"wrongTiltAtCenter\"->-c,\"mirrorMass\"->2A/B|>"], "Input"], Cell[BoxData[RowBox[{"", RowBox[{RowBox[{"\"checks\"", "", "13"}], ",", RowBox[{"\"passed\"", "", "13"}], ",", RowBox[{"\"wrongTiltAtCenter\"", "", RowBox[{"-", "c"}]}], ",", RowBox[{"\"mirrorMass\"", "", FractionBox[RowBox[{"2", " ", "A"}], "B"]}]}], ""}]], "Output"]}]
END_CANONICAL_WOLFRAM_NOTEBOOK -/
