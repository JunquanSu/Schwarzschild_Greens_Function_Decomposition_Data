import RWZ.StaticHorizonComplexBracket
import RWZ.StaticHorizonControls

/-! Exact printed inputs: ell2 P=rho^3,a=1,K=5,c=3; ell3
P=rho^3(6rho-5),a=6,K=42,c=15. No fitted or physical oracle data. -/
namespace RWZ.StaticHorizonComplex.Controls
open Set Filter Polynomial ExteriorJost
open scoped Topology

theorem polynomial_two : polynomial 2 = (X:ℂ[X])^3 := by
  simp [polynomial,static_horizon_ell2_polynomial]

theorem polynomial_three : polynomial 3 = 6*(X:ℂ[X])^4-5*X^3 := by
  simp [polynomial,static_horizon_ell3_polynomial]

theorem leading_two : staticInfinityLeading 2=1 := by
  rw [static_infinity_leading_factorial 2 (by decide)]
  norm_num [Nat.factorial]

theorem leading_three : staticInfinityLeading 3=6 := by
  rw [static_infinity_leading_factorial 3 (by decide)]
  norm_num [Nat.factorial]

theorem K_two : staticInfinityNormalization 2=5 := by norm_num [staticInfinityNormalization,leading_two]
theorem K_three : staticInfinityNormalization 3=42 := by norm_num [staticInfinityNormalization,leading_three]
theorem c_two : lowFrequencyActualUPConstant 2=3 := by norm_num [lowFrequencyActualUPConstant,Nat.doubleFactorial]
theorem c_three : lowFrequencyActualUPConstant 3=15 := by norm_num [lowFrequencyActualUPConstant,Nat.doubleFactorial]

theorem value_two (Z : ℂ) : value 2 Z=(exteriorAnalyticRho Z)^3 := by simp [value,polynomial_two]
theorem value_three (Z : ℂ) : value 3 Z=6*(exteriorAnalyticRho Z)^4-5*(exteriorAnalyticRho Z)^3 := by
  simp [value,polynomial_three]

theorem first_two (Z : ℂ) : first 2 Z=3*(exteriorAnalyticRho Z)^2*((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z) := by
  norm_num [first,polynomial_two]

theorem first_three (Z : ℂ) : first 3 Z=(24*(exteriorAnalyticRho Z)^3-15*(exteriorAnalyticRho Z)^2)*
    ((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z) := by
  norm_num [first,polynomial_three]
  left
  ring

theorem bracket_two {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    bracket 2 (lowFrequencyActualUPConstant 2) Z = -15*((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z) := by
  rw [c_two,bracket_formula 2 (by decide) 3 hZ,value_two,first_two]
  field_simp [rho_nonzero hZ]
  ring

theorem bracket_three {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    bracket 3 (lowFrequencyActualUPConstant 3) Z =
      ((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z)*(-630+450/exteriorAnalyticRho Z) := by
  rw [c_three,bracket_formula 3 (by decide) 15 hZ,value_three,first_three]
  field_simp [rho_nonzero hZ]
  ring

theorem constant_two : -(staticInfinityNormalization 2:ℂ)*lowFrequencyActualUPConstant 2 = -15 := by
  norm_num [K_two,c_two]
theorem constant_three : -(staticInfinityNormalization 3:ℂ)*lowFrequencyActualUPConstant 3 = -630 := by
  norm_num [K_three,c_three]

theorem wrong_W_sign_rejected : -(staticInfinityNormalization 2:ℂ)*lowFrequencyActualUPConstant 2 ≠ 15 := by
  rw [constant_two];norm_num

theorem missing_c_rejected : -(staticInfinityNormalization 2:ℂ)*lowFrequencyActualUPConstant 2 ≠ -5 := by
  rw [constant_two];norm_num

theorem missing_actual_leading_rejected : -(staticInfinityNormalization 3:ℂ)*lowFrequencyActualUPConstant 3 ≠ -105 := by
  rw [constant_three];norm_num

theorem derivative_three_leading : (polynomial 3).derivative.leadingCoeff=24 := by
  rw [polynomial_derivative_leading 3 (by decide),leading_three]
  norm_num

theorem ray_tangent_not_Z_derivative : (polynomial 3).derivative.leadingCoeff≠24*Complex.I := by
  rw [derivative_three_leading]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

/-- Actual ray normalization, with a wrong-sign limit excluded by uniqueness. -/
theorem wrong_actual_ray_limit {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ¬Tendsto (fun t : ℝ => bracket 2 (lowFrequencyActualUPConstant 2)
      (exteriorRayPoint A 0 σ t)) atTop (𝓝 (15:ℂ)) := by
  intro h
  have hc := tendsto_nhds_unique (ray_bracket_limit 2 (by decide) (lowFrequencyActualUPConstant 2) hA hσ) h
  norm_num [K_two,c_two] at hc


end RWZ.StaticHorizonComplex.Controls
#print axioms RWZ.StaticHorizonComplex.Controls.bracket_three
