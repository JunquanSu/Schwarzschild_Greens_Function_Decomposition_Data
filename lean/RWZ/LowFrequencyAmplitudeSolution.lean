import RWZ.LowFrequencyAmplitudeInteraction

/-! Constructed physical-RW comparison ratio. The equality with the actual
UP ratio is a separate obligation, not a premise of this construction. -/
namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeComparisonRatio (ell : ℕ) (s : ℂ)
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) : ℂ :=
  lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeOrderedPhysical ell hs).kernel (-X)

theorem low_frequency_amplitude_comparison_ratio_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) :
    ‖lowFrequencyAmplitudeComparisonRatio ell s hs X‖ ≤
      Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeWeight ell)) :=
  low_frequency_amplitude_ordered_envelope_bound (lowFrequencyAmplitudeOrderedPhysical ell hs)
    (low_frequency_amplitude_weight_integrable ell) (low_frequency_amplitude_weight_continuous ell) (-X)

theorem low_frequency_amplitude_comparison_ratio_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) : Continuous (lowFrequencyAmplitudeComparisonRatio ell s hs) :=
  (low_frequency_amplitude_ordered_envelope_continuous (lowFrequencyAmplitudeOrderedPhysical ell hs)
    (low_frequency_amplitude_weight_integrable ell) (low_frequency_amplitude_weight_continuous ell)).comp continuous_neg

theorem low_frequency_amplitude_comparison_ratio_unit (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) :
    Tendsto (lowFrequencyAmplitudeComparisonRatio ell s hs) atTop (𝓝 1) :=
  (low_frequency_amplitude_ordered_unit (lowFrequencyAmplitudeOrderedPhysical ell hs)
    (low_frequency_amplitude_weight_integrable ell) (low_frequency_amplitude_weight_continuous ell)).comp
      tendsto_neg_atTop_atBot

/-- Exact physical-reference Volterra equation with the actual RW residual.
All iterates and the factorial remainder are constructed, not assumed. -/
theorem low_frequency_amplitude_comparison_ratio_equation (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {X : ℝ} (hX : 0 ≤ X) :
    lowFrequencyAmplitudeComparisonRatio ell s hs X = 1-
      ∫ Y in Ioi X, lowFrequencyAmplitudeKernel ell s X Y*
        lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeComparisonRatio ell s hs Y := by
  have h := low_frequency_amplitude_ordered_equation (lowFrequencyAmplitudeOrderedPhysical ell hs)
    (low_frequency_amplitude_weight_integrable ell) (low_frequency_amplitude_weight_continuous ell) (-X)
  change lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeOrderedPhysical ell hs).kernel (-X) = 1+∫ u,
    -lowFrequencyAmplitudeKernel ell s (max (-(-X)) 0) (-u)*lowFrequencyAmplitudePerturbation ell s (-u)*
      lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeOrderedPhysical ell hs).kernel u at h
  simp only [neg_neg,max_eq_left hX] at h
  have he := integral_neg_eq_self (fun Y : ℝ => -lowFrequencyAmplitudeKernel ell s X Y*
    lowFrequencyAmplitudePerturbation ell s Y*
    lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeOrderedPhysical ell hs).kernel (-Y)) volume
  simp only [neg_neg] at he
  rw [he] at h
  have hr : (∫ Y in Ioi X, lowFrequencyAmplitudeKernel ell s X Y*
      lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeComparisonRatio ell s hs Y) =
      ∫ Y, lowFrequencyAmplitudeKernel ell s X Y*
        lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeComparisonRatio ell s hs Y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun Y hY => by
      rw [low_frequency_amplitude_kernel_zero ell s (le_of_not_gt hY)]; ring)
  rw [hr]
  simpa only [lowFrequencyAmplitudeComparisonRatio,neg_mul,integral_neg,sub_eq_add_neg] using h

end RWZ
