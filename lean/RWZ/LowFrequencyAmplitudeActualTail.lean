import RWZ.LowFrequencyAmplitudeInfinity

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeActualDensity (ell : ℕ) (σ : ℝ) (s : ℂ) (Y : ℝ) : ℂ :=
  lowFrequencyAmplitudePerturbation ell s Y*(lowFrequencyAmplitudeReference ell s Y)^2*
    lowFrequencyAmplitudeActualRatio ell σ s Y

theorem low_frequency_amplitude_actual_density_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (lowFrequencyAmplitudeActualDensity ell σ s) (Ioi B) := by
  obtain ⟨A,hA,hAb⟩ := low_frequency_amplitude_actual_ratio_bounded ell hell hσ hs hs0 hd
  let C := lowFrequencyAmplitudeMajorant ell s (exteriorRho 0)
  have hC : 0 < C := low_frequency_amplitude_majorant_positive ell s
    (lt_trans zero_lt_one (exterior_rho_gt_one 0))
  have hM : Continuous (lowFrequencyAmplitudeReference ell s) := continuous_iff_continuousAt.mpr
    (fun Y => (low_frequency_amplitude_reference_derivative ell s Y).continuousAt)
  have hE : Continuous (lowFrequencyAmplitudeActualRatio ell σ s) := continuous_iff_continuousAt.mpr
    (fun Y => (low_frequency_amplitude_actual_ratio_derivative ell hell σ hs Y).continuousAt)
  have hR := low_frequency_amplitude_perturbation_continuous ell hs
  apply (((low_frequency_amplitude_perturbation_integrable ell hs B).norm).const_mul (C^2*A)).mono'
    ((hR.mul (hM.pow 2)).mul hE).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hY0 : 0 ≤ Y := hB.trans hY.le
  change ‖lowFrequencyAmplitudePerturbation ell s Y*(lowFrequencyAmplitudeReference ell s Y)^2*
    lowFrequencyAmplitudeActualRatio ell σ s Y‖ ≤ (C^2*A)*‖lowFrequencyAmplitudePerturbation ell s Y‖
  rw [norm_mul,norm_mul,norm_pow]
  have hM2 := pow_le_pow_left₀ (norm_nonneg _) (low_frequency_amplitude_reference_right_bound ell hs hY0) 2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hM2 (norm_nonneg _)) (hAb Y hY0)
    (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)

/-- Actual tail representation; the zero flux endpoint and integrability
are proved physical inputs, not caller-supplied matching hypotheses. -/
theorem low_frequency_amplitude_actual_flux_tail (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {B : ℝ} (hB : 0 ≤ B) :
    lowFrequencyAmplitudeActualFlux ell σ s B =
      ∫ Y in Ioi B, lowFrequencyAmplitudeActualDensity ell σ s Y := by
  have hi := low_frequency_amplitude_actual_density_integrable ell hell hσ hs hs0 hd hB
  have hder (Y : ℝ) : HasDerivAt (lowFrequencyAmplitudeActualFlux ell σ s)
      (-lowFrequencyAmplitudeActualDensity ell σ s Y) Y := by
    simpa only [lowFrequencyAmplitudeActualDensity,neg_mul] using
      low_frequency_amplitude_actual_flux_derivative ell hell σ hs Y
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun Y _ => hder Y) hi.neg
    (low_frequency_amplitude_actual_flux_infinity ell hell hσ hs hs0 hd)
  rw [integral_neg,zero_sub] at h
  exact (neg_inj.mp h).symm

end RWZ
