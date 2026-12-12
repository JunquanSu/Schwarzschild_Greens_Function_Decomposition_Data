import RWZ.QNMFirstCorrectionUnitBounds

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The two distinct entries that vanish after the right contour closure. -/
noncomputable def passiveKernel (square : Bool) (z : ℂ) : ℂ :=
  (if square then (besselK1UnitRecessiveState z)^2 else
    besselSecondScaledRegularState z*besselK1UnitRecessiveState z)/(besselSecondSqrt z)^3

theorem passive_differentiable (square : Bool) {z : ℂ} (hz : 0<z.re) :
    DifferentiableAt ℂ (passiveKernel square) z := by
  have hs : z∈Complex.slitPlane := Or.inl hz
  have hroot := (bessel_second_sqrt_hasDerivAt hs).differentiableAt
  have hv := (bessel_unit_connection_unit_hasDerivAt hs).differentiableAt
  have hu : DifferentiableAt ℂ besselSecondScaledRegularState z := by
    unfold besselSecondScaledRegularState besselSecondRegularState
    exact (hroot.mul (bessel_I1_analytic z).differentiableAt).const_mul _
  cases square
  · exact (hu.mul hv).div (hroot.pow 3) (pow_ne_zero _ (Complex.exp_ne_zero _))
  · exact (hv.pow 2).div (hroot.pow 3) (pow_ne_zero _ (Complex.exp_ne_zero _))

theorem passive_bound (square : Bool) {z : ℂ} (hz : z.im≠0) (hx : 0≤z.re) (hn : 1≤‖z‖) :
    ‖passiveKernel square z‖≤2*unitBound^2/(‖z‖*sqrt ‖z‖) := by
  have hv := recessive_unit_bound (Or.inr hz) hn
  have hC : 0<unitBound := unit_bound_positive
  have he : Real.exp (-z.re)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnum : ‖if square then (besselK1UnitRecessiveState z)^2 else
      besselSecondScaledRegularState z*besselK1UnitRecessiveState z‖≤2*unitBound^2 := by
    cases square
    · simp only [Bool.false_eq_true,if_false,norm_mul]
      have hu := regular_unit_bound hz hn
      have hab := mul_le_mul hu hv (norm_nonneg _) (by positivity : 0≤unitBound*(Real.exp z.re+Real.exp (-z.re)))
      have hcan : Real.exp z.re*Real.exp (-z.re)=1 := by rw [←Real.exp_add];simp
      have hcost : (unitBound*(Real.exp z.re+Real.exp (-z.re)))*(unitBound*Real.exp (-z.re))≤2*unitBound^2 := by
        calc
          _=unitBound^2*(Real.exp z.re*Real.exp (-z.re)+(Real.exp (-z.re))^2) := by ring
          _=unitBound^2*(1+(Real.exp (-z.re))^2) := by rw [hcan]
          _≤2*unitBound^2 := by nlinarith only [pow_le_pow_left₀ (Real.exp_pos _).le he 2,sq_nonneg unitBound]
      exact hab.trans hcost
    · simp only [if_true,norm_pow]
      have hvC : ‖besselK1UnitRecessiveState z‖≤unitBound :=
        hv.trans ((mul_le_mul_of_nonneg_left he unit_bound_positive.le).trans_eq (mul_one _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hvC 2).trans (by nlinarith only [sq_nonneg unitBound])
  unfold passiveKernel
  rw [norm_div,norm_pow,sqrt_norm_cube (Or.inr hz)]
  exact div_le_div_of_nonneg_right hnum (by positivity)

end RWZ.QNMFirstCorrection
