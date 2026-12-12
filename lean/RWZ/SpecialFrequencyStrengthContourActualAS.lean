import RWZ.SpecialFrequencyStrengthContourGeometry

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def strengthContourAS (X : ℂ) : ℂ :=
  Complex.exp (4*X)*coR (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹
noncomputable def strengthContourASPrime (X : ℂ) : ℂ :=
  Complex.exp (4*X)*(4*coR (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹+
    coS (exteriorAnalyticRho X)⁻¹ (exteriorAnalyticRho X-1)⁻¹)

/-- The actual inverse derivative on the glued domain, including the
negative-real portions of BOTH tilted far rays. -/
theorem strength_contour_inverse_derivative {X : ℂ} (hX : X ∈ exteriorAnalyticDomain) :
    HasDerivAt exteriorAnalyticRho ((exteriorAnalyticRho X-1)/exteriorAnalyticRho X) X := by
  rcases hX with hr|hf
  · have he : exteriorAnalyticRho =ᶠ[𝓝 X] exteriorComplexRho := by
      filter_upwards [exterior_right_halfplane_open.mem_nhds hr] with Y hY
      exact exterior_analytic_rho_right Y hY
    simpa only [exterior_analytic_rho_right X hr] using
      (exterior_complex_derivative X hr).congr_of_eventuallyEq he
  · have he : exteriorAnalyticRho =ᶠ[𝓝 X] exteriorFarRho := by
      filter_upwards [exterior_far_domain_open.mem_nhds hf] with Y hY
      exact exterior_analytic_rho_far Y hY
    simpa only [exterior_analytic_rho_far X hf] using
      (exterior_far_derivative X hf).congr_of_eventuallyEq he

theorem strength_contour_inverse_rows {X : ℂ} (hX : X ∈ exteriorAnalyticDomain) :
    HasDerivAt (fun Y => (exteriorAnalyticRho Y)⁻¹)
      ((exteriorAnalyticRho X)⁻¹^3-(exteriorAnalyticRho X)⁻¹^2) X ∧
    HasDerivAt (fun Y => (exteriorAnalyticRho Y-1)⁻¹)
      (-(exteriorAnalyticRho X)⁻¹*(exteriorAnalyticRho X-1)⁻¹) X := by
  have hi := exterior_analytic_inverse X hX
  have h0 := exterior_slit_rho_ne_zero hi.1
  have h1 := Complex.slitPlane_ne_zero hi.1
  constructor
  · convert (strength_contour_inverse_derivative hX).inv h0 using 1
    field_simp
    <;> ring
  · convert ((strength_contour_inverse_derivative hX).sub_const 1).inv h1 using 1
    field_simp
    <;> ring

theorem strength_contour_AS_derivative {X : ℂ} (hX : X ∈ exteriorAnalyticDomain) :
    HasDerivAt strengthContourAS (strengthContourASPrime X) X := by
  have hi := strength_contour_inverse_rows hX
  have hR := co_envelope_derivative hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (4:ℂ)).cexp
  convert he.mul hR using 1
  dsimp [strengthContourASPrime]
  ring

theorem strength_contour_AS_prime_derivative {X : ℂ} (hX : X ∈ exteriorAnalyticDomain) :
    HasDerivAt strengthContourASPrime ((16+exteriorPotential .axial 2 X)*strengthContourAS X) X := by
  have hi := strength_contour_inverse_rows hX
  have hR := co_envelope_derivative hi.1 hi.2 rfl rfl
  have hS := co_envelope_second hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (4:ℂ)).cexp
  convert he.mul ((hR.const_mul 4).add hS) using 1
  have hn := exterior_analytic_inverse X hX
  have hq := co_rational_equation _ (exterior_slit_rho_ne_zero hn.1) (Complex.slitPlane_ne_zero hn.1)
  have hp : exteriorPotential .axial 2 X=complexRWPotential 6 (exteriorAnalyticRho X) := by
    norm_num [exteriorPotential,exteriorRadialQ,multipoleL]
  dsimp [strengthContourAS]
  rw [hp]
  linear_combination -Complex.exp (4*X)*hq

theorem strength_contour_AS_right {X : ℂ} (hX : 0<X.re) :
    strengthContourAS X=coU X ∧ strengthContourASPrime X=coUPrime X := by
  simp [strengthContourAS,strengthContourASPrime,coU,coUPrime,exterior_analytic_rho_right X hX]

/-- Actual AS radial form on the physical Log sheet, including both
complex tilted rays. The fourth power is required even though N=8. -/
theorem strength_contour_AS_radial {X : ℂ} (hX : X ∈ exteriorAnalyticDomain) :
    strengthContourAS X = Complex.exp (4*exteriorAnalyticRho X)*
      coNumerator.eval (exteriorAnalyticRho X)/
        (exteriorAnalyticRho X*(exteriorAnalyticRho X-1)^4) := by
  let r := exteriorAnalyticRho X
  have hi := exterior_analytic_inverse X hX
  have h0 : r≠0 := exterior_slit_rho_ne_zero hi.1
  have h1 : r-1≠0 := Complex.slitPlane_ne_zero hi.1
  have he : Complex.exp (4*X)=Complex.exp (4*r)*(r-1)^4 := by
    rw [←hi.2]
    change Complex.exp (4*(r+Complex.log (r-1))) = _
    rw [mul_add,Complex.exp_add]
    congr 1
    rw [show (4:ℂ)=(4:ℕ) by norm_num,Complex.exp_nat_mul,Complex.exp_log h1]
  rw [strengthContourAS,co_numerator_identity r h0 h1,he]
  change Complex.exp (4*r)*(r-1)^4*(coNumerator.eval r/(r*(r-1)^8)) =
    Complex.exp (4*r)*coNumerator.eval r/(r*(r-1)^4)
  field_simp [h0,h1]
  <;> ring

end RWZ
