import RWZ.LowFrequencyAmplitudeBankDensityPowerCoefficients

namespace RWZ
open Set Filter
open scoped Topology

private theorem actual_strength_complex_first (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun ν : ℝ => (niaStrengthReal p ell ν:ℂ)/(ν:ℂ)) (𝓝[>] 0)
      (𝓝 (2*(Real.pi:ℂ)*(-1:ℂ)^ell)) := by
  have h := (Complex.continuous_ofReal.tendsto (2*Real.pi*(-1:ℝ)^ell)).comp
    (LowFrequencyBranchFirst.Physical.actual_strength_first p ell hell)
  simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_one] using h

/-- ACTUAL isolated RIGHT-same-side PIA density has a nonzero
nu^(-2ell) leading coefficient. Actual qN first slope and the SAME
frozen positive-UP factor supply every matching/strength input. -/
theorem low_frequency_amplitude_actual_PIA_origin_power_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => (ν:ℂ)^(2*ell)*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudePIAOriginCoefficient p ell X Y)) := by
  have h := (actual_strength_complex_first p ell hell).mul
    (low_frequency_amplitude_origin_actual_PIA_factor_limit p ell hell T X Y)
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (2*(Real.pi:ℂ)*(-1:ℂ)^ell)*
      (lowFrequencyActualUPConstant ell^2*(staticInfinityMode p ell X:ℂ)*(staticInfinityMode p ell Y:ℂ)/(4*(Real.pi:ℂ)))=
        lowFrequencyAmplitudePIAOriginCoefficient p ell X Y := by
    dsimp [lowFrequencyAmplitudePIAOriginCoefficient,lowFrequencyAmplitudePIAOriginMagnitude,lowFrequencyActualUPConstant]
    push_cast
    field_simp [hπ]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact (low_frequency_amplitude_origin_actual_PIA_factorization p ell hell hν T X Y).symm

/-- ACTUAL full NIA density has the sharp nu^(2ell+2) leading
coefficient. The full-W guards and true source normalization are
discharged by the frozen actual factor theorem, not caller hypotheses. -/
theorem low_frequency_amplitude_actual_NIA_origin_power_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y/(ν:ℂ)^(2*ell+2))
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y)) := by
  have h := (actual_strength_complex_first p ell hell).mul
    (low_frequency_amplitude_origin_actual_NIA_factor_limit p ell hell T X Y)
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC : lowFrequencyActualUPConstant ell≠0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hK : (staticInfinityNormalization ell:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  have he : (2*(Real.pi:ℂ)*(-1:ℂ)^ell)*
      ((staticInfinityHorizon p ell X:ℂ)*(staticInfinityHorizon p ell Y:ℂ)/
        ((Real.pi:ℂ)*lowFrequencyActualUPConstant ell^2*(staticInfinityNormalization ell:ℂ)^2))=
          lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y := by
    dsimp [lowFrequencyAmplitudeNIAOriginCoefficient,lowFrequencyAmplitudeNIAOriginMagnitude,lowFrequencyActualUPConstant] at *
    push_cast
    field_simp [hπ,hC,hK]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [low_frequency_amplitude_origin_actual_NIA_factorization p ell hell T X Y,
    self_mem_nhdsWithin] with ν hν hp
  have hn : (ν:ℂ)^(2*ell+2)≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne')
  symm
  rw [hν]
  calc
    _ = ((ν:ℂ)^(2*ell+2)*(((niaStrengthReal p ell ν:ℂ)/(ν:ℂ))*
        lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y))/(ν:ℂ)^(2*ell+2) := by ring
    _ = _ := mul_div_cancel_left₀ _ hn

end RWZ
