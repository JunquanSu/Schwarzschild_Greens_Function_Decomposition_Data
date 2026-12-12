import RWZ.ContinuedUPKernel

namespace RWZ.ContinuedUP.Controls
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

/-- Exact free-state control of the ACTUAL finite propagator and anchor
phase. It does not replace the physical Jost seed by a free ansatz. -/
theorem free_propagation (s : ℂ) (X : ℝ) :
    physicalRadialPropagator (fun _=>0) s 1 X (Complex.exp (-s),(-s)*Complex.exp (-s)) =
      (Complex.exp ((-s)*(X:ℂ)),(-s)*Complex.exp ((-s)*(X:ℂ))) := by
  let f : ℝ → ℂ := fun Y => Complex.exp ((-s)*(Y:ℂ))
  have hf (Y : ℝ) : HasDerivAt f ((-s)*f Y) Y := by
    simpa only [f,mul_comm] using complex_horizon_exp_derivative (-s) Y
  have hd : deriv f = fun Y => (-s)*f Y := funext (fun Y => (hf Y).deriv)
  have hdd (Y : ℝ) : HasDerivAt (deriv f) ((s^2+(0:ℂ))*f Y) Y := by
    rw [hd]
    convert (hf Y).const_mul (-s) using 1
    ring
  have hp := physical_radial_propagator_reproduces (V:=fun _=>0) continuous_const s 1
    (fun Y => (hf Y).differentiableAt.hasDerivAt) hdd X
  rw [hd] at hp
  simpa [f] using hp

theorem actual_negative_X_identity :
    state .axial 2 (-1) Complex.I (-3) =
      ((Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1).value (-3),
        deriv (Volt.upClassical (s:=Complex.I) (by norm_num) Complex.I_ne_zero
          (physical_potential_properties .axial 2 (by decide)).2.1
          (physical_potential_properties .axial 2 (by decide)).1).value (-3)) :=
  state_eq_UP_closed .axial 2 (by decide) (Or.inr rfl) (by norm_num) Complex.I_ne_zero
    (by norm_num [damping,speed]) (-3)

theorem actual_NIA_lateral_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun n => state p ell σ (strictApproach σ (-1) n) X) atTop
      (𝓝 (state p ell σ (-1) X)) :=
  state_strictApproach_limit p ell hell hσ (by norm_num) (by simp [damping,speed]) X

theorem actual_NIA_filter_nontrivial {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    NeBot (𝓝[rayDampingDomain σ] (-1:ℂ)) :=
  boundary_filter_nontrivial hσ (by simp [damping,speed])

/-- Nonvacuous derivative witness from the ACTUAL real-boundary current.
No nonzero value, current or derivative is supplied as a premise. -/
theorem actual_first_nonzero (X : ℝ) : first .axial 2 (-1) Complex.I X ≠ 0 := by
  have he := first_eq_UP_closed .axial 2 (by decide) (Or.inr rfl)
    (by norm_num) Complex.I_ne_zero (by norm_num [damping,speed]) X
  have hc := RealBoundary.up_current (V:=physicalPotential .axial 2)
    (by norm_num : Complex.I.re=0) Complex.I_ne_zero
    (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1 X
  intro hz
  unfold RealBoundary.current at hc
  rw [←he,hz] at hc
  norm_num at hc

theorem wrong_first_sign_factor_rejected (X : ℝ) :
    first .axial 2 (-1) Complex.I X ≠ -first .axial 2 (-1) Complex.I X ∧
    first .axial 2 (-1) Complex.I X ≠ 2*first .axial 2 (-1) Complex.I X := by
  constructor
  · intro he
    apply actual_first_nonzero X
    linear_combination he/2
  · intro he
    apply actual_first_nonzero X
    linear_combination -he

/-- outgoingPrime is the spatial derivative. Multiplying it by the ray
speed (-i here) would corrupt the seed's second row. -/
theorem wrong_ray_derivative_rejected (X : ℝ) :
    first .axial 2 (-1) Complex.I X ≠ speed (-1)*first .axial 2 (-1) Complex.I X := by
  intro he
  have hh : (1:ℂ) = speed (-1) := mul_right_cancel₀ (actual_first_nonzero X)
    (by simpa only [one_mul] using he)
  have hr := congrArg Complex.re hh
  norm_num [speed] at hr

theorem actual_global_source (Y : ℝ) :
    derivWithin (fun X => green .axial 2 (by decide) (-1) Complex.I X Y) (Ici Y) Y -
      derivWithin (fun X => green .axial 2 (by decide) (-1) Complex.I X Y) (Iic Y) Y = 1 :=
  green_closed_source .axial 2 (by decide) (Or.inr rfl) (by norm_num) Complex.I_ne_zero
    (by norm_num [damping,speed]) Y

theorem wrong_green_W_sign_rejected (Y : ℝ) :
    let H := incoming .axial 2 (by decide) Complex.I
    let U := classical .axial 2 (by decide) (-1) Complex.I
    derivWithin (fun X => kernel H.value U.value (-denominator H U) X Y) (Ici Y) Y -
      derivWithin (fun X => kernel H.value U.value (-denominator H U) X Y) (Iic Y) Y ≠ 1 := by
  dsimp only
  exact reversed_denominator_not_unit_jump _ _
    (fullW_closed_nonzero .axial 2 (by decide) (Or.inr rfl) (by norm_num) Complex.I_ne_zero
      (by norm_num [damping,speed])) Y

theorem positive_axis_banks_agree (X : ℝ) : value .polar 2 1 1 X = value .polar 2 (-1) 1 X :=
  congrFun (banks_agree_positive_axis .polar 2 (by decide) (by norm_num) (by norm_num)) X

end RWZ.ContinuedUP.Controls

#print axioms RWZ.ContinuedUP.Controls.free_propagation
#print axioms RWZ.ContinuedUP.Controls.actual_negative_X_identity
#print axioms RWZ.ContinuedUP.Controls.actual_NIA_lateral_limit
#print axioms RWZ.ContinuedUP.Controls.wrong_first_sign_factor_rejected
#print axioms RWZ.ContinuedUP.Controls.wrong_ray_derivative_rejected
#print axioms RWZ.ContinuedUP.Controls.wrong_green_W_sign_rejected

/-
Retained executable saved-input Notebook; no CAS result is a Lean premise.
CONTINUED_UP_NOTEBOOK_BEGIN
Notebook[{
Cell["Continued actual UP: anchor state, finite propagation, and lateral labels", "Title"],
Cell["These exact algebra controls accompany the actual physical Lean state/IVP proofs. The free fundamental matrix is a control only, not a replacement physical Jost seed. Wronskian preservation does not imply that the full physical IN/UP W is nonzero in a lower bank. Spatial outgoingPrime differs from the ray tangent derivative by speed sigma. No growing-endpoint uniqueness is used.", "Text"],
Cell[BoxData["ClearAll[ss,x,a,b,eps,sig,h,hp,u,up];\nchecks=Association[];\nck[name_,prop_]:=(checks[name]=TrueQ[prop]);\npm={{Cosh[ss(x-1)],Sinh[ss(x-1)]/ss},{ss Sinh[ss(x-1)],Cosh[ss(x-1)]}};\nass=Element[ss,Complexes]&&ss!=0&&Element[x,Reals];\nck[\"propagator anchor\",FullSimplify[pm/.x->1,Assumptions->ass]===IdentityMatrix[2]];\nck[\"propagator ODE\",FullSimplify[D[pm,x]-{{0,1},{ss^2,0}}.pm,Assumptions->ass]===ConstantArray[0,{2,2}]];\nck[\"propagator determinant one\",FullSimplify[Det[pm],Assumptions->ass]===1];\nfree=FullSimplify[TrigToExp[pm.{Exp[-ss],-ss Exp[-ss]}],Assumptions->ass];\nck[\"free exact global rows\",FullSimplify[free-{Exp[-ss x],-ss Exp[-ss x]},Assumptions->ass]==={0,0}];\nck[\"free exact spatial derivative\",FullSimplify[D[Exp[-ss x],x]+ss Exp[-ss x],Assumptions->ass]===0];\nck[\"missing anchor phase rejected\",FullSimplify[1!=Exp[-1]]];\nwh=pm.{h,hp}; wu=pm.{u,up};\nck[\"Wronskian propagated without extra factor\",FullSimplify[wh[[1]]wu[[2]]-wu[[1]]wh[[2]]-(h up-u hp),Assumptions->ass]===0];\nck[\"ordered opposite right basis\",FullSimplify[Exp[ss x]D[Exp[-ss x],x]-Exp[-ss x]D[Exp[ss x],x],Assumptions->ass]===-2 ss];\nck[\"ray speed square both directions\",And@@Table[(sig I)^2==-1,{sig,{-1,1}}]];\nck[\"wrong ray seed second row rejected\",(-I)!=1];\nck[\"strict approach damping\",And@@Table[Expand[(a+I b-sig I eps)(sig I)-(a+I b)(sig I)-eps]===0,{sig,{-1,1}}]];\nck[\"frequency lateral label\",Expand[ComplexExpand[Re[I(a+I b-sig I eps)]]-ComplexExpand[Re[I(a+I b)]]-sig eps]===0];\nck[\"positive real approach preserves bank damping\",Expand[ComplexExpand[Re[(a+I b+eps)(sig I)]]-ComplexExpand[Re[(a+I b)(sig I)]]]===0];\nck[\"source plus one and wrong sign\",FullSimplify[(-2 ss)/(-2 ss),Assumptions->ass]===1&&FullSimplify[(-2 ss)/(2 ss),Assumptions->ass]===-1];\nchecks"], "Input"]
}]
CONTINUED_UP_NOTEBOOK_END
-/

