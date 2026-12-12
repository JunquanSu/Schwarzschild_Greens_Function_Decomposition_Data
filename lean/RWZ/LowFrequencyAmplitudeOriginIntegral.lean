import RWZ.LowFrequencyAmplitudeOriginIntegralLimit

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Actual NIA-axis infrared completion for the weighted FULL bank jump.
All small-frequency windows/bounds, continuity and Bochner integrability
are conclusions. No angular estimate or sharp power is asserted. -/
theorem low_frequency_amplitude_actual_origin_IR (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) : ∃ ε C : ℝ, 0 < ε ∧ ε < (1/4:ℝ) ∧ 0 < C ∧
      C=(2*(‖staticInfinityGreen p ell hell X Y‖+1))*Real.exp (|T| * ε) ∧
      ContinuousOn (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Icc 0 ε) ∧
      IntegrableOn (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) (Ioc 0 ε) ∧
      (∀ ν ∈ Ioc 0 ε, ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0 ∧
        ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0) ∧
      (∀ b ∈ Ioc 0 ε,
        IntervalIntegrable (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) volume 0 b ∧
        ‖∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν‖ ≤ C*b ∧
        Tendsto (fun a : ℝ => ∫ ν in a..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)
          (𝓝[>] 0) (𝓝 (∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν))) ∧
      Tendsto (fun b : ℝ => ∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,hε,hεq,hc,hB,hW⟩ := low_frequency_amplitude_actual_origin_continuous_window p ell hell T X Y
  let C := (2*(‖staticInfinityGreen p ell hell X Y‖+1))*Real.exp (|T| * ε)
  have hC : 0 < C := by dsimp [C]; positivity
  have hi := low_frequency_amplitude_origin_interval_integrable p ell hell T X Y hc
    (a:=0) le_rfl hε.le le_rfl
  refine ⟨ε,C,hε,hεq,hC,rfl,hc,hi.1,hW,?_,?_⟩
  · intro b hb
    exact ⟨low_frequency_amplitude_origin_interval_integrable p ell hell T X Y hc le_rfl hb.1.le hb.2,
      low_frequency_amplitude_origin_small_integral_bound p ell hell T X Y hB hb.1.le hb.2,
      low_frequency_amplitude_origin_lower_cutoff_limit p ell hell T X Y hε hc hB hb.1 hb.2⟩
  · exact low_frequency_amplitude_origin_upper_integral_zero p ell hell T X Y hε hB

end RWZ
