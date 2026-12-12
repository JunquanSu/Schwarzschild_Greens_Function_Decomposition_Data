import RWZ.CriticalBesselRayAction

namespace RWZ
open Real Complex

theorem critical_bessel_control_ell_two : criticalBesselConstant 2 = 582 := by
  norm_num [criticalBesselConstant,multipoleL]

theorem critical_bessel_control_nonvacuous_upper :
    0 < (besselBoundsDirection true/Complex.I).re := by
  norm_num [besselBoundsDirection]

theorem critical_bessel_control_nonvacuous_lower :
    0 < (besselBoundsDirection false/(-Complex.I)).re := by
  norm_num [besselBoundsDirection]

theorem critical_bessel_control_actual_path (t : ℝ) :
    criticalBesselPoint Complex.I Complex.I t = criticalExteriorDomainPoint+(t:ℂ) := by
  simp [criticalBesselPoint]

theorem critical_bessel_control_ray_sign (ell : ℕ) (t : ℝ) :
    criticalBesselCoefficient ell Complex.I Complex.I t =
      exteriorPotential .axial ell (criticalExteriorDomainPoint+(t:ℂ)) -
        3/(4*(t:ℂ)^2) := by
  rw [criticalBesselCoefficient,critical_bessel_control_actual_path]
  simp only [Complex.I_sq,div_neg,div_one,mul_pow,Complex.I_sq,
    neg_one_mul,mul_neg,div_neg,neg_sub,neg_neg]
  ring

theorem critical_bessel_control_omitted_ray_factor_rejected (upper : Bool) :
    (besselBoundsDirection upper)^2 ≠ (1:ℂ) := by
  cases upper <;> norm_num [besselBoundsDirection]

theorem critical_bessel_control_wrong_critical_coefficient :
    (3/(4*(2:ℂ)^2):ℂ) ≠ 3/((2:ℂ)^2) := by norm_num

end RWZ

#print axioms RWZ.critical_bessel_actual_coefficient
#print axioms RWZ.critical_bessel_actual_action
#print axioms RWZ.critical_bessel_control_ray_sign
