import RWZ.LowFrequencyAmplitudeBankFactorNIA

namespace RWZ
open Set Filter
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginPIACoefficient (p : Parity) (ell : ℕ) (X Y : ℝ) : ℝ :=
  (Nat.doubleFactorial (2*ell-1):ℝ)^2*staticInfinityMode p ell X*staticInfinityMode p ell Y/(4*Real.pi)

noncomputable def lowFrequencyAmplitudeOriginNIACoefficient (p : Parity) (ell : ℕ) (X Y : ℝ) : ℝ :=
  staticInfinityHorizon p ell X*staticInfinityHorizon p ell Y/
    (Real.pi*(Nat.doubleFactorial (2*ell-1):ℝ)^2*staticInfinityNormalization ell^2)

theorem low_frequency_amplitude_origin_actual_coefficients_positive (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (X Y : ℝ) : 0<lowFrequencyAmplitudeOriginPIACoefficient p ell X Y ∧
      0<lowFrequencyAmplitudeOriginNIACoefficient p ell X Y := by
  have hc : 0<(Nat.doubleFactorial (2*ell-1):ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2*ell-1)
  have hvx := low_frequency_amplitude_factor_static_UP_positive p ell hell X
  have hvy := low_frequency_amplitude_factor_static_UP_positive p ell hell Y
  have hhx := low_frequency_amplitude_factor_static_horizon_positive p ell hell X
  have hhy := low_frequency_amplitude_factor_static_horizon_positive p ell hell Y
  have hK := static_infinity_normalization_positive ell
  dsimp [lowFrequencyAmplitudeOriginPIACoefficient,lowFrequencyAmplitudeOriginNIACoefficient]
  exact ⟨by positivity,by positivity⟩

theorem low_frequency_amplitude_origin_actual_prefactor_limits (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginPIAFactor p ell ν T X Y) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeOriginPIACoefficient p ell X Y:ℂ)) ∧
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeOriginNIACoefficient p ell X Y:ℂ)) := by
  constructor
  · convert low_frequency_amplitude_origin_actual_PIA_factor_limit p ell hell T X Y using 1
    simp only [lowFrequencyAmplitudeOriginPIACoefficient,lowFrequencyActualUPConstant]
    push_cast
    rfl
  · convert low_frequency_amplitude_origin_actual_NIA_factor_limit p ell hell T X Y using 1
    simp only [lowFrequencyAmplitudeOriginNIACoefficient,lowFrequencyActualUPConstant]
    push_cast
    rfl

/-- Uniform nonzero factor bounds are actual outputs. They leave only
the actual branch-strength order unresolved, without assuming that order. -/
theorem low_frequency_amplitude_origin_actual_prefactor_bounds (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      lowFrequencyAmplitudeOriginPIACoefficient p ell X Y/2≤‖lowFrequencyAmplitudeOriginPIAFactor p ell ν T X Y‖ ∧
      ‖lowFrequencyAmplitudeOriginPIAFactor p ell ν T X Y‖≤2*lowFrequencyAmplitudeOriginPIACoefficient p ell X Y ∧
      lowFrequencyAmplitudeOriginNIACoefficient p ell X Y/2≤‖lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y‖ ∧
      ‖lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y‖≤2*lowFrequencyAmplitudeOriginNIACoefficient p ell X Y := by
  have hp := low_frequency_amplitude_origin_actual_coefficients_positive p ell hell X Y
  have hl := low_frequency_amplitude_origin_actual_prefactor_limits p ell hell T X Y
  have hP := hl.1.norm
  have hN := hl.2.norm
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp.1,abs_of_pos hp.2] at hP hN
  have heP := (hP.eventually (eventually_ge_nhds (by linarith :
    lowFrequencyAmplitudeOriginPIACoefficient p ell X Y/2<lowFrequencyAmplitudeOriginPIACoefficient p ell X Y))).and
      (hP.eventually (eventually_le_nhds (by linarith :
        lowFrequencyAmplitudeOriginPIACoefficient p ell X Y<2*lowFrequencyAmplitudeOriginPIACoefficient p ell X Y)))
  have heN := (hN.eventually (eventually_ge_nhds (by linarith :
    lowFrequencyAmplitudeOriginNIACoefficient p ell X Y/2<lowFrequencyAmplitudeOriginNIACoefficient p ell X Y))).and
      (hN.eventually (eventually_le_nhds (by linarith :
        lowFrequencyAmplitudeOriginNIACoefficient p ell X Y<2*lowFrequencyAmplitudeOriginNIACoefficient p ell X Y)))
  filter_upwards [heP,heN] with ν hP hN
  exact ⟨hP.1,hP.2,hN.1,hN.2⟩

end RWZ
