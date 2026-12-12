import RWZ.LowFrequencyAmplitudeOriginIntegral

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_origin_IR_axial_ell2 (T X Y : ℝ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ IntegrableOn
      (lowFrequencyAmplitudeOriginIntegrand .axial 2 (by norm_num) T X Y) (Ioc 0 ε) := by
  obtain ⟨ε,C,hε,_,hC,_,_,hi,_⟩ := low_frequency_amplitude_actual_origin_IR .axial 2 (by norm_num) T X Y
  exact ⟨ε,C,hε,hC,hi⟩

theorem low_frequency_amplitude_origin_IR_polar_ell3 (T X Y : ℝ) :
    Tendsto (fun b : ℝ => ∫ ν in (0:ℝ)..b,
      lowFrequencyAmplitudeOriginIntegrand .polar 3 (by norm_num) T X Y ν) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,C,_,_,_,_,_,_,_,_,h⟩ := low_frequency_amplitude_actual_origin_IR .polar 3 (by norm_num) T X Y
  exact h

theorem low_frequency_amplitude_origin_IR_zero_known :
    lowFrequencyAmplitudeOriginZeroIntegrand .axial 2 (by norm_num) (-3) 0 2 0=0 := by
  exact low_frequency_amplitude_origin_zero_integrand_zero _ _ _ _ _ _

theorem low_frequency_amplitude_origin_IR_formula (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y ν : ℝ) : lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν=
      Complex.exp (-(ν:ℂ)*(T:ℂ))*(ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y-
        ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y) := rfl

end RWZ
