import RWZ.LowFrequencyAmplitudeBankDensityPower

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_density_known_even_PIA (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => (ν:ℂ)^4*lowFrequencyAmplitudeOriginPIADensity .axial 2 ν T X Y)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudePIAOriginMagnitude .axial 2 X Y:ℂ)) := by
  simpa [lowFrequencyAmplitudePIAOriginCoefficient] using
    low_frequency_amplitude_actual_PIA_origin_power_limit .axial 2 (by norm_num) T X Y

theorem low_frequency_amplitude_density_known_odd_NIA (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIADensity .polar 3 (by norm_num) ν T X Y/(ν:ℂ)^8)
      (𝓝[>] 0) (𝓝 (-(lowFrequencyAmplitudeNIAOriginMagnitude .polar 3 X Y:ℂ))) := by
  have h := low_frequency_amplitude_actual_NIA_origin_power_limit .polar 3 (by norm_num) T X Y
  norm_num [lowFrequencyAmplitudeNIAOriginCoefficient] at h
  exact h

theorem low_frequency_amplitude_density_known_direct_divergence (T X Y : ℝ) :
    Tendsto (fun a : ℝ => (∫ ν in a..(1:ℝ),lowFrequencyAmplitudeOriginPIADensity .axial 2 ν T X Y).re)
      (𝓝[>] 0) atTop := by
  simpa using low_frequency_amplitude_actual_PIA_improper_diverges .axial 2 (by norm_num) T X Y (b:=1) (by norm_num)

theorem low_frequency_amplitude_density_known_full_NIA_L1 (T X Y : ℝ) :
    ∃ ε : ℝ,0<ε ∧ IntegrableOn (fun ν => lowFrequencyAmplitudeOriginNIADensity .polar 3 (by norm_num) ν T X Y) (Ioc 0 ε) := by
  obtain ⟨ε,hε,_hq,hi,_rest⟩ := low_frequency_amplitude_actual_NIA_density_origin_integral .polar 3 (by norm_num) T X Y
  exact ⟨ε,hε,hi⟩

end RWZ
