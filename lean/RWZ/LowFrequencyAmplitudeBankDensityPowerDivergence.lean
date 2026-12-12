import RWZ.LowFrequencyAmplitudeBankDensityPowerImproper

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_actual_PIA_no_improper_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    ¬∃ L : ℂ, Tendsto (fun a : ℝ =>
      ∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L,hL⟩
  have hr := (Complex.continuous_re.tendsto (((-1:ℂ)^ell)*L)).comp (hL.const_mul ((-1:ℂ)^ell))
  exact not_tendsto_nhds_of_tendsto_atTop
    (low_frequency_amplitude_actual_PIA_improper_diverges p ell hell T X Y hb) _ hr

theorem low_frequency_amplitude_actual_PIA_reflected_no_improper_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    ¬∃ L : ℂ, Tendsto (fun a : ℝ =>
      ∫ ν in a..b, lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L,hL⟩
  apply low_frequency_amplitude_actual_PIA_no_improper_limit p ell hell T X Y hb
  refine ⟨-L,hL.neg.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with a ha hab
  have h := (low_frequency_amplitude_actual_PIA_common_cutoff p ell hell T X Y ha hab.le).2.2
  exact neg_eq_of_add_eq_zero_left h

end RWZ
