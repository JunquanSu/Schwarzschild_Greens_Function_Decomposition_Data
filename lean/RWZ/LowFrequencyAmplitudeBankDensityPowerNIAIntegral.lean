import RWZ.LowFrequencyAmplitudeBankDensityPowerBounds
import RWZ.LowFrequencyAmplitudeOriginIntegral

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- The literally normalized full NIA density is genuinely L1 at the
origin; its ordinary improper integral exists and its upper-end contribution
vanishes. The actual frequency window/full-W guards came from v7. -/
theorem low_frequency_amplitude_actual_NIA_density_origin_integral (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) : ∃ ε : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧
    IntegrableOn (fun ν => lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y) (Ioc 0 ε) ∧
    (∀ b ∈ Ioc (0:ℝ) ε,
      IntervalIntegrable (fun ν => lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y) volume 0 b ∧
      Tendsto (fun a : ℝ => ∫ ν in a..b, lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y)
        (𝓝[>] 0) (𝓝 (∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y))) ∧
    Tendsto (fun b : ℝ => ∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,_C,hε,hεq,_hC,_hCf,_hc,hi,_hW,hcut,hupper⟩ :=
    low_frequency_amplitude_actual_origin_IR p ell hell T X Y
  let c : ℂ := 2*(Real.pi:ℂ)*Complex.I
  have heq : (fun ν => lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y)=
      fun ν => lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν/c := rfl
  rw [heq]
  refine ⟨ε,hε,hεq,hi.div_const c,?_,?_⟩
  · intro b hb
    have h := hcut b hb
    refine ⟨h.1.div_const c,?_⟩
    simpa only [intervalIntegral.integral_div] using h.2.2.div_const c
  · simpa only [intervalIntegral.integral_div,zero_div] using hupper.div_const c

end RWZ
