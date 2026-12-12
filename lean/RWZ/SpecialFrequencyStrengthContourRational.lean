import RWZ.SpecialFrequencyStrengthContourAlgebra

namespace RWZ
open Polynomial
set_option maxHeartbeats 2200000

noncomputable def strengthContourRational (r:ℂ) : ℂ :=
  strengthContourRationalNumerator.eval r/(r-1)^8
noncomputable def strengthContourRationalPrime (r:ℂ) : ℂ :=
  ((r-1)*strengthContourRationalNumerator.derivative.eval r-8*strengthContourRationalNumerator.eval r)/(r-1)^9
noncomputable def strengthContourExact (r:ℂ) : ℂ := Complex.exp (8*r)*strengthContourRational r

theorem strength_contour_rational_derivative {r:ℂ} (h1:r-1≠0) :
    HasDerivAt strengthContourRational (strengthContourRationalPrime r) r := by
  have hp := strengthContourRationalNumerator.hasDerivAt r
  convert hp.div (((hasDerivAt_id r).sub_const 1).pow 8) (pow_ne_zero 8 h1) using 1
  dsimp [strengthContourRationalPrime]
  field_simp [h1]
  <;> ring

theorem strength_contour_exact_derivative {r:ℂ} (h1:r-1≠0) :
    HasDerivAt strengthContourExact
      (Complex.exp (8*r)*(8*strengthContourRational r+strengthContourRationalPrime r)) r := by
  convert (((hasDerivAt_id r).const_mul (8:ℂ)).cexp).mul (strength_contour_rational_derivative h1) using 1
  simp only [id_eq]
  ring

/-- Exact finite source identity. All coefficients are checked by the
kernel polynomial certificate; neither residue values nor a contour
formula are supplied as hypotheses. -/
theorem strength_contour_density_decomposition {r:ℂ} (h0:r≠0) (h1:r-1≠0) :
    strengthDerivativeDensity r =
      Complex.exp (8*r)*(8*strengthContourRational r+strengthContourRationalPrime r)+
      strengthContourLog0*Complex.exp (8*r)/r+
      strengthContourLog1*Complex.exp (8*r)/(r-1) := by
  have hp := strength_contour_polynomial_primitive r
  have he : 8*strengthContourRational r+strengthContourRationalPrime r =
      ((r-1)*(8*strengthContourRationalNumerator.eval r+
        strengthContourRationalNumerator.derivative.eval r)-8*strengthContourRationalNumerator.eval r)/(r-1)^9 := by
    dsimp [strengthContourRational,strengthContourRationalPrime]
    field_simp [h1]
    <;> ring
  have hP : (coNumerator.eval r)^2 =
      r*((r-1)*(8*strengthContourRationalNumerator.eval r+
        strengthContourRationalNumerator.derivative.eval r)-8*strengthContourRationalNumerator.eval r)+
      strengthContourLog0*(r-1)^9+strengthContourLog1*r*(r-1)^8 := by
    linear_combination -hp
  rw [he,strengthDerivativeDensity,hP]
  field_simp [h0,h1]
  <;> ring

end RWZ
