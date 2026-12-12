import RWZ.LowFrequencyAmplitudeBankFactor

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_factor_known_RW (T : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginPIAFactor .axial 2 ν T (-2) 1) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeOriginPIACoefficient .axial 2 (-2) 1:ℂ)) :=
  (low_frequency_amplitude_origin_actual_prefactor_limits .axial 2 (by norm_num) T (-2) 1).1

theorem low_frequency_amplitude_factor_known_Z (T : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIAFactor .polar 3 (by norm_num) ν T 0 (-1)) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeOriginNIACoefficient .polar 3 0 (-1):ℂ)) :=
  (low_frequency_amplitude_origin_actual_prefactor_limits .polar 3 (by norm_num) T 0 (-1)).2

theorem low_frequency_amplitude_factor_known_nonzero :
    0<lowFrequencyAmplitudeOriginPIACoefficient .polar 2 (-3) 0 ∧
      0<lowFrequencyAmplitudeOriginNIACoefficient .polar 2 (-3) 0 :=
  low_frequency_amplitude_origin_actual_coefficients_positive .polar 2 (by norm_num) (-3) 0

end RWZ
