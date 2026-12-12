import RWZ.LowFrequencyAmplitudeControls
import RWZ.LowFrequencyAmplitudeLateralUnit
import RWZ.LowFrequencyAmplitudeLogTail
import RWZ.LowFrequencyAmplitudePhase
import RWZ.LowFrequencyAmplitudeIncidence

namespace RWZ

theorem low_frequency_amplitude_actual_ell2_residual_slope :
    deriv (fun s : ℂ => lowFrequencyAmplitudePerturbation 2 s 2) 0 = (5/8:ℂ) := by
  rw [(low_frequency_amplitude_actual_residual_first_jet 2 (by decide) 2).deriv]
  norm_num [static_polar_rho_two,lowFrequencyAmplitudeF]

theorem low_frequency_amplitude_spherical_ell2_wronskian :
    2*(lowFrequencyAmplitudeComplexPolynomial 2).eval Complex.I*(lowFrequencyAmplitudeComplexPolynomial 2).eval (-Complex.I)-
      (lowFrequencyAmplitudeComplexPolynomial 2).eval Complex.I*(lowFrequencyAmplitudeComplexPolynomial 2).derivative.eval (-Complex.I)-
        (lowFrequencyAmplitudeComplexPolynomial 2).eval (-Complex.I)*(lowFrequencyAmplitudeComplexPolynomial 2).derivative.eval Complex.I = 2 := by
  simpa [Complex.I_sq,pow_succ] using low_frequency_amplitude_spherical_wronskian 2 Complex.I

theorem low_frequency_amplitude_wrong_residual_slope_rejected :
    deriv (fun s : ℂ => lowFrequencyAmplitudePerturbation 2 s 2) 0 ≠ (-5/8:ℂ) := by
  rw [low_frequency_amplitude_actual_ell2_residual_slope]
  norm_num

end RWZ
