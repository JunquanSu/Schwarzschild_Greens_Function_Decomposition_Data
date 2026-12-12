import RWZ.LowFrequencyAmplitudeJet

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

/-- A real spatial primitive of the actual residual first-parameter jet.
This exact logarithmic tail explains why a first-jet dominated-convergence
argument needs Coulomb subtraction. It proves no UP common remainder. -/
theorem low_frequency_amplitude_actual_residual_log_primitive (ell : ℕ) (hell : 1 ≤ ell) (X : ℝ) :
    HasDerivAt (fun Y : ℝ => (2*(ell:ℂ)+1)*((Real.log (exteriorRho Y):ℝ):ℂ))
      ((exteriorRho X:ℂ)*deriv (fun s : ℂ => lowFrequencyAmplitudePerturbation ell s X) 0) X := by
  have hr : exteriorRho X ≠ 0 := ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X))
  have h := (((exterior_rho_derivative X).log hr).ofReal_comp).const_mul (2*(ell:ℂ)+1)
  rw [(low_frequency_amplitude_actual_residual_first_jet ell hell X).deriv]
  convert h using 1
  dsimp [lowFrequencyAmplitudeF]
  push_cast
  have hrc : (exteriorRho X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp [hrc]
  ring

theorem low_frequency_amplitude_actual_residual_log_integral (ell : ℕ) (hell : 1 ≤ ell) (A B : ℝ) :
    (∫ Y in A..B, (exteriorRho Y:ℂ)*deriv (fun s : ℂ => lowFrequencyAmplitudePerturbation ell s Y) 0) =
      (2*(ell:ℂ)+1)*((Real.log (exteriorRho B)-Real.log (exteriorRho A):ℝ):ℂ) := by
  have hr (Y : ℝ) : (exteriorRho Y:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one Y)))
  have hc : Continuous (fun Y => (exteriorRho Y:ℂ)*
      deriv (fun s : ℂ => lowFrequencyAmplitudePerturbation ell s Y) 0) := by
    simp_rw [(low_frequency_amplitude_actual_residual_first_jet ell hell _).deriv]
    have hρ : Continuous (fun Y => (exteriorRho Y:ℂ)) := Complex.continuous_ofReal.comp exterior_rho_continuous
    exact hρ.mul ((continuous_const.mul (continuous_const.sub (continuous_const.div hρ hr))).div
      (hρ.pow 2) (fun Y => pow_ne_zero 2 (hr Y)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun Y _ => low_frequency_amplitude_actual_residual_log_primitive ell hell Y) (hc.intervalIntegrable A B)
  convert he using 1
  push_cast
  ring

end RWZ
