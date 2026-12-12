import RWZ.LowFrequencyAmplitudeTailLimit

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_actual_comparison_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {X : ℝ} (hX : 0 ≤ X) :
    IntegrableOn (fun Y => lowFrequencyAmplitudeKernel ell s X Y*
      lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeActualRatio ell σ s Y) (Ioi X) := by
  obtain ⟨A,hA,hAb⟩ := low_frequency_amplitude_actual_ratio_bounded ell hell hσ hs hs0 hd
  have hE : Continuous (lowFrequencyAmplitudeActualRatio ell σ s) := continuous_iff_continuousAt.mpr
    (fun Y => (low_frequency_amplitude_actual_ratio_derivative ell hell σ hs Y).continuousAt)
  have hK := low_frequency_amplitude_kernel_row_continuous ell hs X
  have hR := low_frequency_amplitude_perturbation_continuous ell hs
  apply ((low_frequency_amplitude_comparison_majorant_integrable ell hX).const_mul A).mono'
    ((hK.mul hR).mul hE).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hY0 : 0 ≤ Y := hX.trans hY.le
  change ‖(lowFrequencyAmplitudeKernel ell s X Y*lowFrequencyAmplitudePerturbation ell s Y)*
    lowFrequencyAmplitudeActualRatio ell σ s Y‖ ≤ A*((8*lowFrequencyAmplitudeResidualConstant ell)*Y*
      (exteriorRho Y-1)/exteriorRho Y^4)
  rw [norm_mul]
  calc
    _ ≤ ‖lowFrequencyAmplitudeKernel ell s X Y*lowFrequencyAmplitudePerturbation ell s Y‖*A :=
      mul_le_mul_of_nonneg_left (hAb Y hY0) (norm_nonneg _)
    _ ≤ ((8*lowFrequencyAmplitudeResidualConstant ell)*Y*(exteriorRho Y-1)/exteriorRho Y^4)*A :=
      mul_le_mul_of_nonneg_right (low_frequency_amplitude_comparison_kernel_bound ell hs hX hY.le) hA.le
    _ = _ := by ring

/-- Actual outgoing Volterra equation on a genuine right-half-plane cone.
The physical unit, actual terminal flux and tail integrability are derived.
There is no matching, amplitude or error hypothesis. -/
theorem low_frequency_amplitude_actual_volterra_equation (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {X : ℝ} (hX : 0 ≤ X) :
    lowFrequencyAmplitudeActualRatio ell σ s X = 1-
      ∫ Y in Ioi X, lowFrequencyAmplitudeKernel ell s X Y*
        lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeActualRatio ell σ s Y := by
  have hi := low_frequency_amplitude_actual_comparison_integrable ell hell hσ hs hs0 hd hX
  have hu := low_frequency_amplitude_actual_ratio_unit ell hell hσ hs hs0 hd
  have ht := low_frequency_amplitude_actual_terminal_zero ell hell hσ hs hs0 hd hX
  have hL := (hu.sub ht).sub_const (lowFrequencyAmplitudeActualRatio ell σ s X)
  simp only [sub_zero] at hL
  have he : (fun B => lowFrequencyAmplitudeActualRatio ell σ s B-
      lowFrequencyAmplitudeActualFlux ell σ s B*
        (lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)-
      lowFrequencyAmplitudeActualRatio ell σ s X) =ᶠ[atTop]
      (fun B => ∫ Y in X..B, lowFrequencyAmplitudeKernel ell s X Y*
        lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeActualRatio ell σ s Y) := by
    filter_upwards [eventually_ge_atTop X] with B hXB
    exact low_frequency_amplitude_actual_finite_identity ell hell σ hs hXB
  have hR := intervalIntegral_tendsto_integral_Ioi X hi tendsto_id
  have hEq := tendsto_nhds_unique (hL.congr' he) hR
  linear_combination -hEq

end RWZ
