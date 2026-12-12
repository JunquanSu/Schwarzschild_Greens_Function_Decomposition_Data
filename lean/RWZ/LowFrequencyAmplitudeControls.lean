import RWZ.LowFrequencyAmplitudeSolution
import RWZ.LowFrequencyAmplitudeActualUnit
import RWZ.StaticHorizonPolarControls

namespace RWZ
open Polynomial Filter
open scoped Topology

theorem low_frequency_amplitude_ell2_residual_value :
    lowFrequencyAmplitudePerturbation 2 0 2 = (-5/16:ℂ) := by
  norm_num [lowFrequencyAmplitudePerturbation,lowFrequencyAmplitudeResidualEnvelope,
    lowFrequencyAmplitudeEnvelope,lowFrequencyAmplitudeComplexPolynomial,
    lowFrequencyAmplitudeResidualPolynomial,low_frequency_amplitude_polynomial_ell2,
    lowFrequencyAmplitudeF,staticHorizonTheta,static_polar_rho_two,
    derivative_mul,derivative_pow,map_ofNat]

theorem low_frequency_amplitude_ell2_reference_zero :
    lowFrequencyAmplitudeReference 2 0 2 = (3/4:ℂ) := by
  norm_num [lowFrequencyAmplitudeReference,lowFrequencyAmplitudeEnvelope,
    lowFrequencyAmplitudeComplexPolynomial,low_frequency_amplitude_polynomial_ell2,static_polar_rho_two]

theorem low_frequency_amplitude_ell2_nonstatic_reference :
    lowFrequencyAmplitudePerturbation 2 0 2 ≠ 0 := by
  rw [low_frequency_amplitude_ell2_residual_value]
  norm_num

theorem low_frequency_amplitude_actual_ell2_unit :
    Tendsto (lowFrequencyAmplitudeActualRatio 2 1 1) atTop (𝓝 1) := by
  apply low_frequency_amplitude_actual_ratio_unit 2 (by decide) (Or.inl rfl)
  · simpa using low_frequency_amplitude_sector_positive_real 2 (by norm_num : (0:ℝ)≤1)
  · norm_num
  · simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]

theorem low_frequency_amplitude_free_term (n : ℕ) (X : ℝ) :
    lowFrequencyAmplitudeOrderedTerm (fun _ _ => 0) n X = if n=0 then 1 else 0 := by
  cases n <;> simp [lowFrequencyAmplitudeOrderedTerm]

theorem low_frequency_amplitude_free_envelope (X : ℝ) :
    lowFrequencyAmplitudeOrderedEnvelope (fun _ _ => 0) X = 1 := by
  simp [lowFrequencyAmplitudeOrderedEnvelope,low_frequency_amplitude_free_term]

theorem low_frequency_amplitude_wrong_constant_rejected :
    (lowFrequencyAmplitudePolynomial 2).eval 0 ≠ 1 := by
  rw [low_frequency_amplitude_polynomial_zero]
  norm_num [Nat.doubleFactorial]

end RWZ
