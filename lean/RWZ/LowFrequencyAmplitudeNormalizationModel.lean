import RWZ.LowFrequencyAmplitudeNormalizationState

namespace RWZ
open ExteriorJost

theorem low_frequency_amplitude_normalization_model_eq (ell : ℕ) (Z : ℂ) :
    lowFrequencyActualUPConstant ell/(exteriorAnalyticRho Z)^ell=
      lowFrequencyAmplitudeSheetReference ell 0 Z := by
  simp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,
    low_frequency_amplitude_complex_zero]

/-- Dictionary for the literal inverse-power model in the complex horizon
bracket helper. The derivative is ordinary complex-spatial, not tangent. -/
theorem low_frequency_amplitude_normalization_model_ordinary (ell : ℕ) (Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain) :
    deriv (fun W : ℂ => lowFrequencyActualUPConstant ell/(exteriorAnalyticRho W)^ell) Z=
      lowFrequencyAmplitudeSheetFirst ell 0 Z := by
  have he : (fun W : ℂ => lowFrequencyActualUPConstant ell/(exteriorAnalyticRho W)^ell)=
      lowFrequencyAmplitudeSheetReference ell 0 :=
    funext (low_frequency_amplitude_normalization_model_eq ell)
  rw [he]
  exact (low_frequency_amplitude_sheet_reference_derivative ell 0 Z hZ).deriv

end RWZ
