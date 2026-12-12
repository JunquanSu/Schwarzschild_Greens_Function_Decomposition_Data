import RWZ.SpecialFrequencyStrengthContour

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1800000

/-- Exactly the fixed actual geometry: damping at the AS center is
positive, while zero tilt has zero damping and cannot justify this proof. -/
theorem strength_contour_control_damping {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    (ExteriorCollar.damping (-4) bankDerivativeTilt σ).re=1/2 ∧
      ¬0<(ExteriorCollar.damping (-4) 0 σ).re := by
  rcases hσ with rfl|rfl <;>
    norm_num [ExteriorCollar.damping,ExteriorCollar.speed,bankDerivativeTilt,Complex.mul_re]

theorem strength_contour_control_missing_zero_residue :
    strengthDerivativeActual≠2*Real.pi*(-94501215*Real.exp 8/274877906944) := by
  rw [strength_contour_actual_qprime_value]
  dsimp [strengthContourResidueSum]
  intro he
  have hp := Real.pi_pos
  nlinarith

theorem strength_contour_control_missing_one_residue :
    strengthDerivativeActual≠2*Real.pi*(-1356677505225/274877906944) := by
  rw [strength_contour_actual_qprime_value]
  dsimp [strengthContourResidueSum]
  intro he
  have hp := mul_pos Real.pi_pos (Real.exp_pos 8)
  nlinarith

theorem strength_contour_control_orientation :
    strengthDerivativeActual≠-2*Real.pi*strengthContourResidueSum := by
  rw [strength_contour_actual_qprime_value]
  have hh := mul_neg_of_pos_of_neg (by positivity : 0<2*Real.pi)
    strength_contour_residue_sum_negative
  linarith

/-- This falsifies the temporary density hypothesis at a regular exact
point. It is not an assertion that the article used that hypothesis. -/
theorem strength_contour_control_wrong_density :
    strengthDerivativeDensity 3≠
      Complex.exp (8*3)*(coNumerator.eval 3)^2/((3:ℂ)*(3-1)) := by
  norm_num [strengthDerivativeDensity,coNumerator]
  intro hh
  apply Complex.exp_ne_zero (24:ℂ)
  linear_combination -(140737488355328:ℂ)/8620117596531201285*hh

/-- A pole alone permits identical finite parts. This planted control is
retained alongside the new physical distinction theorem. -/
theorem strength_contour_control_pole_alone (d:ℂ) (X Y:ℝ) :
    fullKernelZResidue X Y≠0 ∧
      (d/8+fullKernelZResidue X Y/8)-(d/8+fullKernelZResidue X Y/8)=0 :=
  ⟨full_kernel_Z_residue_nonzero X Y,by ring⟩

/-- A zero alone does not force a nonzero derivative. -/
theorem strength_contour_control_zero_alone :
    ((fun ν:ℝ => (ν-4)^2) 4)=0 ∧ HasDerivAt (fun ν:ℝ => (ν-4)^2) 0 4 := by
  constructor
  · norm_num
  · convert ((hasDerivAt_id (4:ℝ)).sub_const 4).pow 2 using 1 <;> norm_num

theorem strength_contour_control_article_sign :
    0< -deriv (niaStrengthReal .axial 2) 4 := by
  linarith [strength_contour_actual_qprime_negative]

end RWZ

/-! Exact self-contained verification Notebook. The actual physical path
and far endpoint are proved by Lean; CAS checks only the printed algebra,
normalization transformations and planted corruptions. No fitted inputs.
Notebook[{Cell["Actual AS contour and finite-part algebra", "Title"],
Cell["Temporary rho(rho-1) was MAIN hypothesis, not an article formula. The actual P9 density is rho(rho-1)^9. T16 coefficients and both logarithmic coefficients are printed explicitly and checked. The quotient calculation presumes nonzero denominators; native Lean proves them for the actual physical germs. The formal quadratic polar coefficient is an algebra check, not a separate native multiplicity theorem.", "Text"],
Cell[BoxData["ClearAll[r,h,v,p,tt,a,b,den,u,dx,checks,ck,aa,bb,ww,dr,dl,ch,qq,xx,yy,rr,qp];\nchecks=Association[];ck[name_,prop_]:=(checks[name]=TrueQ[prop]);\np=-1164765/524288+1941275r/131072-388255r^2/8192+388255r^3/4096-132149r^4/1024+31345r^5/256-80r^6+275r^7/8-35r^8/4+r^9;\ntt=FromDigits[Reverse[{9541534256245/2199023255552,-6602113578865/137438953472,138264402920415/549755813888,-228593000378155/274877906944,2148858838269025/1099511627776,-955238302646343/274877906944,2664132760049881/549755813888,-1486116264002747/274877906944,5107097349/1048576,-465012973/131072,68100091/32768,-3960129/4096,715829/2048,-24259/256,1161/64,-35/16,1/8}],r];\na=-1356677505225/274877906944;b=-94501215/274877906944;\nden=Exp[8r]p^2/(r(r-1)^9);u=Exp[4r]p/(r(r-1)^4);dx[f_]:=(r-1)/r D[f,r];\nck[\"actual RW ODE\",Together[(dx[dx[u]]-(16+(r-1)(6r-3)/r^4)u)/Exp[4r]]===0];\nck[\"actual density Jacobian\",Together[u^2*r/(r-1)-den]===0];\nck[\"temporary simple denominator rejected\",Together[((den-Exp[8r]p^2/(r(r-1)))/Exp[8r])/.r->3]=!=0];\nck[\"P9 horizon nonzero\",(p/.r->1)===-945/524288];\nck[\"polynomial primitive certificate\",Expand[r((r-1)(8tt+D[tt,r])-8tt)-p^2+a(r-1)^9+b r(r-1)^8]===0];\nck[\"differential decomposition\",Together[(den-D[Exp[8r]tt/(r-1)^8,r]-Exp[8r](a/r+b/(r-1)))/Exp[8r]]===0];\nck[\"actual residue zero\",Together[Residue[den,{r,0}]-a]===0];\nck[\"actual residue one\",Together[Residue[den,{r,1}]-Exp[8]b]===0];\nck[\"Laurent zero\",Together[SeriesCoefficient[den,{r,0,-1}]-a]===0];\nck[\"Laurent one\",Together[SeriesCoefficient[den,{r,1,-1}]-Exp[8]b]===0];\nck[\"both residues negative\",a<0&&b Exp[8]<0];\nqp=2Pi(a+Exp[8]b);\nck[\"actual slope arithmetic\",Together[qp+45Pi(30148389005+2100027Exp[8])/137438953472]===0];\nck[\"article alpha1 positive sign\",-qp>0];\nck[\"omit origin rejected\",Together[qp-2Pi Exp[8]b]=!=0];\nck[\"omit horizon rejected\",Together[qp-2Pi a]=!=0];\nck[\"reverse contour rejected\",Together[qp+2Pi(a+Exp[8]b)]=!=0];\nck[\"extra variation eight rejected\",Together[8qp-qp]=!=0];\nck[\"incoming clockwise normalization\",Together[-8(-2Pi I(a+Exp[8]b))-8I qp]===0];\nck[\"outward primitive normalization\",Together[I qp-2Pi I(a+Exp[8]b)]===0];\nck[\"finite-frequency cancellation\",Together[( (-4+h)^2-16)/h-(-8+h)]===0];\nck[\"two actual tilted damping centers\",And@@Table[Re[(-4)(-1/8+I v)]===1/2,{v,{-1,1}}]];\nck[\"zero tilt lacks strict damping\",And@@Table[Re[(-4)I v]===0,{v,{-1,1}}]];\nck[\"quotient jet difference\",Together[SeriesCoefficient[(aa[0]+aa[1]h)(bb[0]+bb[1]h)/(ww+dr h)-(aa[0]+aa[1]h)(bb[0]+bb[1]h)/(ww+dl h),{h,0,1}]+aa[0]bb[0](dr-dl)/ww^2]===0];\nck[\"finite part eight cancels\",Together[-(8rr)/ww*(I qq ch/28)/8+rr/ww*(I qq ch/28)]===0];\nck[\"actual separated residue and finite part\",Together[-(ch/(28ww)*(4/xx)*(4/yy))/ww*(I qq ch/28)+I qq ch^2/(49ww^2 xx yy)]===0];\nck[\"missing ph squared rejected\",Together[-I qq ch^2/(49ww^2 xx yy)+I qq ch^2/(ww^2 xx yy)]=!=0];\nck[\"finite part wrong orientation rejected\",Together[-I qq ch^2/(49ww^2 xx yy)-I qq ch^2/(49ww^2 xx yy)]=!=0];\nck[\"polar first derivative zero\",Together[SeriesCoefficient[(4-(4+h))/(4+(4+h))*qq h,{h,0,1}]]===0];\nck[\"polar formal second coefficient\",Together[SeriesCoefficient[(4-(4+h))/(4+(4+h))*qq h,{h,0,2}]+qq/8]===0];\nck[\"zero alone does not imply simple\",(D[(v-4)^2,v]/.v->4)===0];\nck[\"pole alone does not imply finitepart jump\",Together[(rr/h+aa[0])-(rr/h+aa[0])]===0];\nck[\"exact regular point rejection coefficient\",Together[((den-Exp[8r]p^2/(r(r-1)))/Exp[8r])/.r->3]===-8620117596531201285/140737488355328];\nIf[!TrueQ[And@@Values[checks]],Print[InputForm[checks]];Exit[2]];\nPrint[InputForm[<|\"checks\"->Length[checks],\"passed\"->Count[Values[checks],True],\"primitiveCertificate\"->\"exact zero\",\"qprime\"->Together[qp],\"finitepartDifference\"->-I qq ch^2/(49ww^2 xx yy),\"physicalPathProof\"->\"Lean native; no CAS premise\"|>]];Quit[]"], "Input"],
Cell[BoxData["InputForm[<|\"checks\" -> 32, \"passed\" -> 32, \"primitiveCertificate\" -> \"exact zero\", \"qprime\" -> (-45*(30148389005 + 2100027*E^8)*Pi)/137438953472, \"finitepartDifference\" -> ((-1/49*I)*ch^2*qq)/(ww^2*xx*yy), \"physicalPathProof\" -> \"Lean native; no CAS premise\"|>]"], "Output"]}]
-/
