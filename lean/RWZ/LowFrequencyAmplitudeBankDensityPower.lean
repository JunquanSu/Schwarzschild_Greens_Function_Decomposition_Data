import RWZ.LowFrequencyAmplitudeBankDensityPowerNIAIntegral
import RWZ.LowFrequencyAmplitudeBankSplit

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Final physical origin powers. Every premise is a physical parameter;
actual strength, absolute UP/static normalization and full-W nonvanishing
are proved upstream. The coefficient formulas are explicit definitions. -/
theorem low_frequency_amplitude_actual_origin_power_classification (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    lowFrequencyAmplitudePIAOriginCoefficient p ell X Y≠0 ∧
    lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y≠0 ∧
    Tendsto (fun ν : ℝ => (ν:ℂ)^(2*ell)*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudePIAOriginCoefficient p ell X Y)) ∧
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y/(ν:ℂ)^(2*ell+2))
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y)) :=
  ⟨(low_frequency_amplitude_density_origin_coefficients_nonzero p ell hell X Y).1,
    (low_frequency_amplitude_density_origin_coefficients_nonzero p ell hell X Y).2,
    low_frequency_amplitude_actual_PIA_origin_power_limit p ell hell T X Y,
    low_frequency_amplitude_actual_NIA_origin_power_limit p ell hell T X Y⟩

/-- Both isolated PIA components diverge; the imported actual COMMON
cutoff and COMMON indentation results perform cancellation before limits. -/
theorem low_frequency_amplitude_actual_isolated_PIA_origin_failure (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    ¬IntegrableOn (fun ν => lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) (Ioo 0 b) ∧
    ¬IntegrableOn (fun ν => lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) (Ioo 0 b) ∧
    (¬∃ L : ℂ, Tendsto (fun a : ℝ => ∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)
      (𝓝[>] 0) (𝓝 L)) ∧
    (¬∃ L : ℂ, Tendsto (fun a : ℝ => ∫ ν in a..b, lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y)
      (𝓝[>] 0) (𝓝 L)) :=
  ⟨low_frequency_amplitude_actual_PIA_not_integrable p ell hell T X Y hb,
    low_frequency_amplitude_actual_PIA_reflected_not_integrable p ell hell T X Y hb,
    low_frequency_amplitude_actual_PIA_no_improper_limit p ell hell T X Y hb,
    low_frequency_amplitude_actual_PIA_reflected_no_improper_limit p ell hell T X Y hb⟩

end RWZ
