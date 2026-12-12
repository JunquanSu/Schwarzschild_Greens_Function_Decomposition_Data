import RWZ.LowFrequencyAmplitudeBankDensityPowerDivergence

namespace RWZ
open Set Filter
open scoped Topology

/-- Both sharp magnitudes are two-sided, with automatic nonzero coefficients.
This is stronger than a mere upper-bound classification. -/
theorem low_frequency_amplitude_actual_density_origin_two_sided (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) : ∀ᶠ ν : ℝ in 𝓝[>] 0,
    lowFrequencyAmplitudePIAOriginMagnitude p ell X Y/2≤ν^(2*ell)*‖lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y‖ ∧
    ν^(2*ell)*‖lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y‖≤2*lowFrequencyAmplitudePIAOriginMagnitude p ell X Y ∧
    (lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y/2)*ν^(2*ell+2)≤‖lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y‖ ∧
    ‖lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y‖≤(2*lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y)*ν^(2*ell+2) := by
  have hP := (low_frequency_amplitude_actual_PIA_origin_power_limit p ell hell T X Y).norm
  have hN := (low_frequency_amplitude_actual_NIA_origin_power_limit p ell hell T X Y).norm
  rw [(low_frequency_amplitude_density_origin_coefficient_norms p ell hell X Y).1] at hP
  rw [(low_frequency_amplitude_density_origin_coefficient_norms p ell hell X Y).2] at hN
  have hp := (low_frequency_amplitude_density_origin_magnitudes_positive p ell hell X Y).1
  have hn := (low_frequency_amplitude_density_origin_magnitudes_positive p ell hell X Y).2
  have hpl := (tendsto_order.mp hP).1 _ (half_lt_self hp)
  have hpu := (tendsto_order.mp hP).2 (2*lowFrequencyAmplitudePIAOriginMagnitude p ell X Y) (by linarith)
  have hnl := (tendsto_order.mp hN).1 _ (half_lt_self hn)
  have hnu := (tendsto_order.mp hN).2 (2*lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y) (by linarith)
  filter_upwards [hpl,hpu,hnl,hnu,self_mem_nhdsWithin] with ν hpl hpu hnl hnu hν
  have hpos : 0<ν := hν
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at hpl hpu hnl hnu
  exact ⟨hpl.le,hpu.le,(le_div_iff₀ (pow_pos hpos _)).mp hnl.le,
    (div_le_iff₀ (pow_pos hpos _)).mp hnu.le⟩

end RWZ
