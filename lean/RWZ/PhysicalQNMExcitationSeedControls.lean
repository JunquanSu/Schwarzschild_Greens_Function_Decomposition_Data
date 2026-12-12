import RWZ.PhysicalQNMExcitationIdentity

namespace RWZ.PhysicalQNMExcitation.SeedControls
open Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem actual_ell2_hatB :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R → ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ 1 →
      ‖hatB 2 (by decide) R s-2*Complex.I/PhysicalIncidenceN1.mu s‖ ≤ C/Real.sqrt R :=
  actual_hatB_error 2 (by decide) (by norm_num)

theorem zero_potential_unit_rows {s : ℂ} (hs : 0 < s.re) (X : ℝ) :
    complexHorizonIN (fun _ => 0) s X/Complex.exp (s*(X:ℂ)) = 1 ∧
    deriv (complexHorizonIN (fun _ => 0) s) X/(s*Complex.exp (s*(X:ℂ))) = 1 := by
  have hh := unit_errors (V:=fun _ => 0) hs (integrable_zero ℝ ℝ volume)
    continuous_const (by simp [potentialMass]) X
  simp only [potentialMass,abs_zero,integral_zero,mul_zero,zero_div] at hh
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh.1 (norm_nonneg _))),
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh.2 (norm_nonneg _)))⟩

theorem coefficient_order (s : ℂ) :
    horizonStateDet ((1,0):RadialState) (PhysicalIncidenceN1.hModel s) =
      2*Complex.I/PhysicalIncidenceN1.mu s := by simp [horizonStateDet,PhysicalIncidenceN1.hModel]

theorem reflected_known : horizonStateDet ((1,0):RadialState) (3/4,Complex.I) = Complex.I := by
  norm_num [horizonStateDet]

theorem wrong_order_rejected : horizonStateDet ((3/4,Complex.I):RadialState) (1,0) ≠ Complex.I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [horizonStateDet] at hi

theorem normalizer_cancellation_known : ((4/3:ℂ)*2)/((4/3:ℂ)*3) = 2/3 := by norm_num
theorem missing_normalizer_rejected : ((4/3:ℂ)*2)/3 ≠ 2/3 := by norm_num
theorem residue_Jacobian_known : Complex.I*(-(2:ℂ)) = -2*Complex.I := by ring
theorem clockwise_weight_known : (-Complex.I)*(-2*Complex.I) = -2 := by
  ring_nf
  norm_num [Complex.I_sq]

end RWZ.PhysicalQNMExcitation.SeedControls

/-
PHYSICAL_QNM_EXCITATION_NOTEBOOK_BEGIN
Notebook[{
Cell["Actual QNM excitation: ordered W, regularizer cancellation, residue and time signs", "Title"],
Cell["Exact independent algebra controls with a planted simple meromorphic zero. This toy is not a physical root existence proof. Native theorems consume actual frozen N1, actual unit UP, actual selected roots and actual fixed-X radial rates; no fitted coefficient or CAS result is a physical premise. Both source and inverse-Fourier signs are retained. Full F6 and all-T paired divergence remain open.", "Text"],
Cell[BoxData["ClearAll[s,h,m,a,b,x,y,c,a1,a2,b0,b1,f0,f1,k,T]; checks=Association[];\nck[name_,v_]:=(checks[name]=TrueQ[v]);\nass=Element[{s,m,a,b,a1,a2,b0,b1,f0,f1,c},Complexes]&&s!=0&&m!=0&&c!=0&&a1!=0&&f0!=0&&Element[{x,y,h,T},Reals];\nframe={{Exp[s h],Exp[-s h]},{Exp[s h],-Exp[-s h]}};\nd=frame.{1,0}; hv=frame.{1-m^-2,2 I/m};\nwb=s(d[[1]]hv[[2]]-hv[[1]]d[[2]]);\nbhat=FullSimplify[wb/(-2 s),Assumptions->ass];\nck[\"physical W D Hhat order\",bhat===2 I/m];\nck[\"opposite UHP free unit rows\",FullSimplify[D[Exp[s x],x]/(s Exp[s x]),Assumptions->ass]===1];\nck[\"opposite UHP reflected derivative sign\",FullSimplify[D[Exp[(-s)(-x)],x]-s Exp[s x]]===0];\nck[\"wrong W order rejected\",FullSimplify[-bhat-2 I/m,Assumptions->ass]=!=0];\nck[\"shared s normalization\",FullSimplify[wb/(-2 s)-Det[{{1,0},{1-m^-2,2 I/m}}],Assumptions->ass]===0];\nck[\"no spatial anchor phase survives\",D[bhat,h]===0];\nck[\"lattice hhat retained\",({1-m^-2,2 I/m}/.m->1)==={0,2 I}];\nck[\"lattice Bhat nonzero\",(bhat/.m->1)===2 I];\nck[\"one row sign corruption rejected\",FullSimplify[(s(d[[1]]hv[[2]]+hv[[1]]d[[2]]))/(-2 s)-2 I/m,Assumptions->ass]=!=0];\nck[\"actual model determinant plus\",FullSimplify[Det[{{1-m^-2,2 I/m},{2 I/m,1}}]-(1+3/m^2),Assumptions->ass]===0];\nah[s_]:=a1(s-c)+a2(s-c)^2; bh[s_]:=b0+b1(s-c); reg[s_]:=f0+f1(s-c);\nai[s_]:=ah[s]/reg[s]; ar[s_]:=bh[s]/reg[s];\naiPrime=FullSimplify[D[ai[s],s]/.s->c,Assumptions->ass];\nck[\"factor derivative at actual zero\",FullSimplify[aiPrime-a1/f0,Assumptions->ass]===0];\nck[\"factor cancellation\",FullSimplify[(ar[c]/aiPrime)-(bh[c]/a1),Assumptions->ass]===0];\nck[\"omitted factor in one row rejected\",FullSimplify[(bh[c]/aiPrime)-(bh[c]/a1),Assumptions->ass]=!=0];\nexc=FullSimplify[ar[c]/(2 c aiPrime),Assumptions->ass];\nck[\"excitation normalized sign\",exc===b0/(2 a1 c)];\nux=Exp[-s x]; uy=Exp[-s y]; H=ai[s]Exp[s x]+ar[s]Exp[-s x];\nwr=FullSimplify[H D[ux,x]-ux D[H,x],Assumptions->ass];\nck[\"actual source W sign\",FullSimplify[wr+2 s ai[s],Assumptions->ass]===0];\nG=H uy/wr;\nrs=FullSimplify[Limit[(s-c)G,s->c],Assumptions->ass];\nck[\"s residue source normalization\",FullSimplify[rs+exc Exp[-c(x+y)],Assumptions->ass]===0];\nck[\"hatted residue cancellation\",FullSimplify[rs-b0 Exp[-c(x+y)]/(-2 c a1),Assumptions->ass]===0];\nrk=FullSimplify[Limit[(k-I c)(G/.s->-I k),k->I c],Assumptions->ass];\nck[\"k equals i s Jacobian\",FullSimplify[rk-I rs,Assumptions->ass]===0];\nck[\"wrong inverse Jacobian rejected\",FullSimplify[rk+I rs,Assumptions->ass]=!=0];\nck[\"time Fourier exponential\",FullSimplify[Exp[-I(I c)T]-Exp[c T]]===0];\nck[\"lower clockwise normalization\",FullSimplify[(-I)Exp[-I(I c)T]rk+Exp[c T]exc Exp[-c(x+y)],Assumptions->ass]===0];\nck[\"excitation leading\",FullSimplify[(2 I/m)/(2 s(4 Pi I))-1/(4 Pi m s),Assumptions->ass]===0];\nck[\"Green leading has minus sign\",FullSimplify[(2 I/m)/(-2 s(4 Pi I))+1/(4 Pi m s),Assumptions->ass]===0];\nck[\"inverseR product error scale\",FullSimplify[(1/Sqrt[a])/a-1/(a Sqrt[a]),Assumptions->a>0]===0];\nck[\"wrong half rejected\",FullSimplify[(2 I/m)/(s(4 Pi I))-1/(4 Pi m s),Assumptions->ass]=!=0];\nck[\"fixed anchor frequency derivative\",D[h,s]===0];\nck[\"different bank phase rejected\",(2 I/m/.m->2)=!=(-2 I m/.m->2)];\nck[\"quotient stability split\",FullSimplify[(a/b-f0/f1)-((a-f0)/b+f0(f1-b)/(b f1)),Assumptions->b!=0&&f1!=0]===0];\nck[\"centered leading sign\",FullSimplify[(1/(4 Pi m s)+1/(4 Pi m a))/.s->-a,Assumptions->a!=0&&m!=0]===0];\nck[\"reversed source derivative jump\",FullSimplify[(s Exp[s x] Exp[-s y]-Exp[s y](-s Exp[-s x]))/(-2 s)/.x->y,Assumptions->s!=0]===-1];\nchecks"], "Input"]
}]
PHYSICAL_QNM_EXCITATION_NOTEBOOK_END
-/
