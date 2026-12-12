import RWZ.GeneralASStokesContour

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1700000

theorem gasc_control_ell_two_slope :
    gascQPrime 2= -45*Real.pi*(30148389005+2100027*Real.exp 8)/137438953472 := by
  rw [←gasc_actual_q_derivative 2 (by norm_num)]
  have hg : gascGamma 2=4 := by norm_num [gascGamma,multipoleL,darbouxGamma]
  rw [hg]
  exact strength_contour_actual_qprime_exact

/-- Omitting the physical origin is rejected for every multipole. -/
theorem gasc_control_missing_origin (ell:ℕ) (hell:2≤ell) :
    Complex.I*(gascQPrime ell:ℂ)≠2*Real.pi*Complex.I*gsrResidueOne ell := by
  rw [gasc_actual_stokes_residues ell hell]
  have hc : (2*Real.pi*Complex.I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  exact fun h => gsr_actual_origin_cannot_be_omitted ell hell (mul_left_cancel₀ hc h)

theorem gasc_control_center_damping (ell:ℕ) (hell:2≤ell) (σ:ℝ) :
    0<(ExteriorCollar.damping (waeAS ell) bankDerivativeTilt σ).re ∧
      ¬0<(ExteriorCollar.damping (waeAS ell) 0 σ).re := by
  rw [gasc_as_damping ell]
  exact ⟨div_pos (gasc_gamma_positive ell hell) (by norm_num),by
    simp [waeAS,ExteriorCollar.damping,ExteriorCollar.speed,Complex.mul_re]⟩

/-- The ell2 factor8 is wrong at the next actual multipole, N=40. -/
theorem gasc_control_not_eight :
    (removableASIndex 3:ℂ)≠8 := by
  norm_num [removableASIndex,Nat.choose]

theorem gasc_control_wrong_jet_eight (X:ℝ) :
    wronskian (asOutgoingReal 3 X) (deriv (asOutgoingReal 3) X)
      ((gascUPJet 3 1 X).1-(gascUPJet 3 (-1) X).1)
      ((gascUPJet 3 1 X).2-(gascUPJet 3 (-1) X).2)≠8*Complex.I*(gascQPrime 3:ℂ) := by
  rw [gasc_actual_jet_W 3 (by norm_num)]
  have hq : gascQPrime 3≠0 := by
    rw [←gasc_actual_q_derivative 3 (by norm_num)]
    exact gasc_actual_qprime_nonzero 3 (by norm_num)
  intro he
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr gasc_control_not_eight) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hq)
  linear_combination he

theorem gasc_control_wrong_finitepart_eight (ell:ℕ) (hell:2≤ell) (X Y:ℝ) :
    waePolarFinitePart ell 1 X Y-waePolarFinitePart ell (-1) X Y≠
      (waePolarFinitePart ell 1 X Y-waePolarFinitePart ell (-1) X Y)/8 := by
  intro he
  apply sub_ne_zero.mpr (gasc_actual_finite_parts_distinct ell hell X Y)
  linear_combination (8/7:ℂ)*he

/-- A zero or a common pole alone supplies no distinction argument. -/
theorem gasc_control_zero_and_pole_alone (r d:ℂ) :
    HasDerivAt (fun ν:ℝ => (ν-4)^2) 0 4 ∧
      ((d+r)-(d+r)=0) := by
  constructor
  · convert ((hasDerivAt_id (4:ℝ)).sub_const 4).pow 2 using 1 <;> norm_num
  · ring

end RWZ

/-! Self-contained exact Notebook for NEW analytic-consumer algebra.
No physical path, endpoint, residue sign or qprime value is a CAS premise.
Notebook[{Cell["General AS Stokes consumer normalization", "Title"],
Cell["The planted entire numerator is exp(v*r)(2-3r+5r^2-7r^3). Orders0..5 verify the derivative and partial-fraction recurrences; local Laurent checks use orders1..5. These are finite controls for native all-order theorems. Actual physical Laurent coefficients/sign come from the separately frozen Pauli SR1 producer, and actual paths/frequency normalization are proved in Lean. The formal quadratic polar coefficient is an algebra check only.", "Text"],
Cell[BoxData["ClearAll[r,t,h,v,n,m,f,pol,checks,ck,c,b,p,w,x,y,q,dp,dm,s,s0,a0,a1,b0,b1,gamma];\nchecks=Association[];ck[name_,prop_]:=(checks[name]=TrueQ[prop]);\npol=2-3r+5r^2-7r^3;f=Exp[v r]pol;\nDo[ck[\"quotient derivative \"<>ToString[n],Together[D[f/(r-1)^(n+1),r]-D[f,r]/(r-1)^(n+1)+(n+1)f/(r-1)^(n+2)]===0],{n,0,5}];\nDo[ck[\"mixed pole recurrence \"<>ToString[n],Together[1/(r(r-1)^(n+1))-1/(r-1)^(n+1)+1/(r(r-1)^n)]===0],{n,0,5}];\nDo[ck[\"local quotient jet recurrence \"<>ToString[n],Together[SeriesCoefficient[(f/.r->1+t)/(1+t),{t,0,n+1}]+SeriesCoefficient[(f/.r->1+t)/(1+t),{t,0,n}]-SeriesCoefficient[(f/.r->1+t),{t,0,n+1}]]===0],{n,0,5}];\nDo[ck[\"origin Laurent coefficient \"<>ToString[m],Together[Residue[f/(r(r-1)^m),{r,0}]-(-1)^m(f/.r->0)]===0];ck[\"horizon Laurent coefficient \"<>ToString[m],Together[Residue[f/(r(r-1)^m),{r,1}]-SeriesCoefficient[(f/.r->1+t)/(1+t),{t,0,m-1}]]===0],{m,1,5}];\nck[\"nonzero planted origin omitted rejected\",Together[Residue[f/(r(r-1)^3),{r,0}]]=!=0];\nck[\"two-frequency factor\",Together[(s^2-s0^2)/(s-s0)-(s+s0)]===0];\nck[\"frequency normalization N\",Together[-2s0-n/.s0->-n/2]===0];\nck[\"nu and k derivative signs\",Expand[I I q+q]===0];\nck[\"selected W derivative normalization\",Together[(-I q/b)*(-c/p)-I q c/(b p)]===0];\nck[\"whole quotient jet difference\",Together[SeriesCoefficient[(a0+a1 h)(b0+b1 h)/(w+dp h)-(a0+a1 h)(b0+b1 h)/(w+dm h),{h,0,1}]+a0 b0(dp-dm)/w^2]===0];\nck[\"general separated finitepart\",Together[-(c/(p b w)*(b/x)*(b/y))/w*(I q c/(b p))+I q c^2/(p^2 w^2 x y)]===0];\nck[\"extra eight is rejected\",Together[-I q c^2/(p^2 w^2 x y)+I q c^2/(8p^2 w^2 x y)]=!=0];\nck[\"ell3 N is forty\",3(3+1)(3(3+1)-2)/3===40];ck[\"ell2 eight does not generalize\",40=!=8];\nck[\"polar formal first jet zero\",SeriesCoefficient[-h/(2gamma+h)*q h,{h,0,1}]===0];\nck[\"polar formal second jet\",Together[SeriesCoefficient[-h/(2gamma+h)*q h,{h,0,2}]+q/(2gamma)]===0];\nck[\"zero alone permits double zero\",(D[(v-4)^2,v]/.v->4)===0];\nck[\"pole alone permits equal finiteparts\",Together[(c/h+a0)-(c/h+a0)]===0];\nck[\"right incoming clockwise sign\",Together[-n*(-2Pi I b)-n I*(2Pi b)]===0];\nck[\"wrong clockwise sign rejected\",Together[-n*(2Pi I b)-n I*(2Pi b)]=!=0];\nck[\"ell2 native coefficient arithmetic\",Together[2Pi*(-1356677505225-94501215Exp[8])/274877906944+45Pi*(30148389005+2100027Exp[8])/137438953472]===0];\nIf[!TrueQ[And@@Values[checks]],Print[InputForm[checks]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[Values[checks],True],\"plantedNumerator\"->pol,\"orders\"->{0,1,2,3,4,5},\"physicalAllEllProof\"->\"native Lean; finite CAS examples are algebra controls only\",\"finitepart\"->-I q c^2/(p^2 w^2 x y)|>]];Quit[]"], "Input"],
Cell[BoxData["InputForm[<|\"checks\" -> 45, \"passed\" -> 45, \"plantedNumerator\" -> 2 - 3*r + 5*r^2 - 7*r^3, \"orders\" -> {0, 1, 2, 3, 4, 5}, \"physicalAllEllProof\" -> \"native Lean; finite CAS examples are algebra controls only\", \"finitepart\" -> (-I*c^2*q)/(p^2*w^2*x*y)|>]"], "Output"]}]
-/
