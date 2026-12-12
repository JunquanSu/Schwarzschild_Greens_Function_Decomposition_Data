import RWZ.PhysicalIncidenceN1

namespace RWZ.PhysicalIncidenceN1.Controls
open Set Filter Metric GreenKernel
open scoped Topology

theorem actual_ell2_plus :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ 1 →
      ‖PhysicalIncidenceProjector.hatA .axial 2 (by decide) 1 R 1 s-(1+3*(mu s)⁻¹^2)‖ ≤ C/Real.sqrt R :=
  actual_plus_error 2 (by decide) (by norm_num)

theorem actual_ell2_minus :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ 1 →
      ‖PhysicalIncidenceProjector.bankHatA .axial 2 (by decide) 1 R (-1) s-(1+3*(mu s)^2)‖ ≤ C/Real.sqrt R :=
  actual_minus_error 2 (by decide) (by norm_num)

theorem lattice_model_retained :
    horizonStateDet ((0,2*Complex.I):RadialState) (2*Complex.I,1) = 4 := by
  simp only [horizonStateDet,Prod.fst,Prod.snd]
  ring_nf
  norm_num [Complex.I_sq]

theorem lattice_zero_value_rejected : ((0,2*Complex.I):RadialState) ≠ 0 := by
  intro he
  have hh := congrArg Prod.snd he
  norm_num at hh

theorem physical_frame_order :
    horizonPeriodLeadingInverse 0 0 ((3,1):RadialState) = (2,1) := by
  rw [horizon_period_leading_inverse_apply]
  norm_num

theorem up_coordinate_order :
    horizonStateDet ((1,2):RadialState) (3,4) = -2 := by norm_num [horizonStateDet]

theorem reversed_up_coordinates_rejected :
    horizonStateDet ((1,2):RadialState) (3,4) ≠ horizonStateDet (1,2) (4,3) := by
  norm_num [horizonStateDet]

theorem plus_model_known :
    horizonStateDet ((3/4,Complex.I):RadialState) (Complex.I,1) = 7/4 := by
  norm_num [horizonStateDet]

theorem minus_model_known :
    horizonStateDet ((-3,-4*Complex.I):RadialState) (-4*Complex.I,1) = 13 := by
  simp only [horizonStateDet,Prod.fst,Prod.snd]
  ring_nf
  norm_num [Complex.I_sq]

theorem wrong_bank_rejected : (7/4:ℂ) ≠ 13 := by norm_num
theorem wrong_W_sign_rejected : (-7/4:ℂ) ≠ 7/4 := by norm_num

theorem wrong_horizon_shear_rejected :
    horizonStateDet ((3/4,-Complex.I):RadialState) (Complex.I,1) ≠ 7/4 := by
  norm_num [horizonStateDet]

theorem wrong_frame_orientation_rejected :
    horizonPeriodLeadingInverse 0 0 ((3,1):RadialState) ≠ (1,2) := by
  rw [horizon_period_leading_inverse_apply]
  norm_num

end RWZ.PhysicalIncidenceN1.Controls

/-
Retained exact Notebook input; CAS is orthogonal algebra evidence only.
PHYSICAL_INCIDENCE_N1_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual hatted incidence: physical frame, real transport, two bank determinants", "Title"],
Cell["Exact symbolic controls only. Physical estimates are Lean theorems consuming frozen actual HRL and actual right return; no model algebra supplies a physical matching premise. Conjugacy is first proved in the original bank overlap and extended analytically, including lattice points. No roots, inverse bounds or far-circle conclusions follow from these tests.", "Text"],
Cell[BoxData["ClearAll[s,x,t,R,m,H,p,q,v,w,a,b];\nchecks=Association[]; ck[name_,prop_]:=(checks[name]=TrueQ[prop]);\nass=Element[{s,m,H,p,q,v,w,a,b},Complexes]&&m!=0&&s!=0&&Element[{x,t,R},Reals]&&R>0;\nB[s_,x_]:={{Exp[s x],Exp[-s x]},{Exp[s x],-Exp[-s x]}};\nBi[s_,x_]:={{Exp[-s x]/2,Exp[-s x]/2},{Exp[s x]/2,-Exp[s x]/2}};\nF[s_,t_]:=MatrixExp[{{0,s},{s,0}}t];\nck[\"physical frame determinant\",FullSimplify[Det[B[s,x]],Assumptions->ass]===-2];\nck[\"both frame inverses\",FullSimplify[Bi[s,x].B[s,x]-IdentityMatrix[2],Assumptions->ass]===ConstantArray[0,{2,2}]&&FullSimplify[B[s,x].Bi[s,x]-IdentityMatrix[2],Assumptions->ass]===ConstantArray[0,{2,2}]];\nck[\"real free frame shift\",FullSimplify[F[s,t].B[s,x]-B[s,x+t],Assumptions->ass]===ConstantArray[0,{2,2}]];\nck[\"negative to positive anchor\",FullSimplify[Bi[s,1/R].F[s,2/R]-Bi[s,-1/R],Assumptions->ass]===ConstantArray[0,{2,2}]];\nck[\"wrong interval orientation rejected\",FullSimplify[(Bi[-4,1/4].F[-4,-1/2]-Bi[-4,-1/4])[[1,1]]]!=0];\nhcoords=Bi[s,x].{H,p}; ucoords={Exp[-s x](q-v)/2,Exp[s x](q+v)/2};\nactual=FullSimplify[Det[{hcoords,ucoords}],Assumptions->ass];\nck[\"actual determinant both rows\",actual===(H v+p q)/2];\nwr=H(-s v)-(s p)q;\nck[\"source W normalization\",FullSimplify[wr/(-2 s)-(H v+p q)/2,Assumptions->ass]===0];\nck[\"wrong W denominator rejected\",FullSimplify[wr/(2 s)-(H v+p q)/2,Assumptions->ass]=!=0];\nck[\"wrong UP order rejected\",FullSimplify[Det[{hcoords,Reverse[ucoords]}]-(H v+p q)/2,Assumptions->ass]=!=0];\nhplus={1-m^-2,2 I/m}; uplus={2 I/m,1};\nhminus={1-m^2,-2 I m}; uminus={-2 I m,1};\nck[\"actual normalization plus model algebra\",FullSimplify[Det[{hplus,uplus}]-(1+3/m^2),Assumptions->ass]===0];\nck[\"minus model algebra\",FullSimplify[Det[{hminus,uminus}]-(1+3 m^2),Assumptions->ass]===0];\nck[\"minus with plus factor rejected\",FullSimplify[Det[{hplus,uminus}]-(-3-m^-2),Assumptions->ass]===0&&FullSimplify[Det[{hplus,uminus}]-(1+3 m^2),Assumptions->ass]=!=0];\nck[\"natural factors\",FullSimplify[-m^2(1-m^-2)-(1-m^2),Assumptions->ass]===0];\nck[\"wrong one-shear sign rejected\",FullSimplify[Det[{{1-m^-2,-2 I/m},uplus}]-(1+3/m^2),Assumptions->ass]=!=0];\nck[\"retained lattice model\",(hplus/.m->1)==={0,2 I}&&(uplus/.m->1)==={2 I,1}&&(Det[{hplus,uplus}]/.m->1)===4];\nck[\"zero assigned lattice state rejected\",(hplus/.m->1)=!={0,0}];\nck[\"nonlattice plus known\",(Det[{hplus,uplus}]/.m->2)===7/4];\nck[\"nonlattice minus known\",(Det[{hminus,uminus}]/.m->2)===13];\nck[\"missing determinant half rejected\",(2 Det[{hplus,uplus}]/.m->2)===7/2];\nmu=Exp[2 Pi I s];\nck[\"frequency phase dictionary\",FullSimplify[Exp[-2 s I Pi]-1/mu]===0];\nck[\"genuine conjugate multiplier\",FullSimplify[Conjugate[Exp[2 Pi I Conjugate[s]]]-1/mu]===0];\nck[\"conjugate plus main term\",FullSimplify[Conjugate[1+3/Exp[2 Pi I Conjugate[s]]^2]-(1+3 mu^2)]===0];\nck[\"natural bank factors conjugate\",FullSimplify[Conjugate[1-Exp[-4 Pi I Conjugate[s]]]-(1-Exp[4 Pi I s])]===0];\nck[\"plus raw bank lower imaginary\",ComplexExpand[Re[(a+I b)I]]===-b];\nck[\"minus raw bank upper imaginary\",ComplexExpand[Re[(a+I b)(-I)]]===b];\nck[\"fixed anchor under frequency derivative\",D[1/R,s]===0];\nck[\"normdet telescoping\",Expand[Det[{{a,b},{v,w}}]-Det[{{H,p},{q,t}}]-Det[{{a-H,b-p},{v,w}}]-Det[{{H,p},{v-q,w-t}}]]===0];\nck[\"transport R^-2 dominated\",FullSimplify[1/R^2<=1/Sqrt[R],Assumptions->Element[R,Reals]&&R>=1]];\nchecks"], "Input"]
}]
PHYSICAL_INCIDENCE_N1_NOTEBOOK_END
-/
