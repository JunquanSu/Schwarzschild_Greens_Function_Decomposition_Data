import RWZ.LowFrequencyAmplitudeActualUnit
import RWZ.LowFrequencyAmplitudeInteraction

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

/-- Exact actual-UP finite comparison identity. The terminal flux term is
retained explicitly; removing it at infinity is a separate proof obligation. -/
theorem low_frequency_amplitude_actual_finite_identity (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s) {X B : ℝ} (hXB : X ≤ B) :
    lowFrequencyAmplitudeActualRatio ell σ s B-
      lowFrequencyAmplitudeActualFlux ell σ s B*
        (lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)-
      lowFrequencyAmplitudeActualRatio ell σ s X =
      ∫ Y in X..B, lowFrequencyAmplitudeKernel ell s X Y*
        lowFrequencyAmplitudePerturbation ell s Y*lowFrequencyAmplitudeActualRatio ell σ s Y := by
  let E := lowFrequencyAmplitudeActualRatio ell σ s
  let W := lowFrequencyAmplitudeActualFlux ell σ s
  let M := lowFrequencyAmplitudeReference ell s
  let P := lowFrequencyAmplitudePrimitive ell s
  let R := lowFrequencyAmplitudePerturbation ell s
  have hM : Continuous M := continuous_iff_continuousAt.mpr
    (fun Y => (low_frequency_amplitude_reference_derivative ell s Y).continuousAt)
  have hMi : Continuous (fun Y => (M Y^2)⁻¹) :=
    (hM.pow 2).inv₀ (fun Y => pow_ne_zero _ (low_frequency_amplitude_reference_ne_zero ell hs Y))
  have hP (Y : ℝ) : HasDerivAt P ((M Y^2)⁻¹) Y :=
    intervalIntegral.integral_hasDerivAt_right (hMi.intervalIntegrable 0 Y)
      hMi.aestronglyMeasurable.stronglyMeasurableAtFilter hMi.continuousAt
  have hE (Y : ℝ) : HasDerivAt E (W Y/M Y^2) Y :=
    low_frequency_amplitude_actual_ratio_derivative ell hell σ hs Y
  have hW (Y : ℝ) : HasDerivAt W (-R Y*M Y^2*E Y) Y :=
    low_frequency_amplitude_actual_flux_derivative ell hell σ hs Y
  have hg (Y : ℝ) : HasDerivAt (fun Z => E Z-W Z*(P Z-P X))
      (R Y*M Y^2*E Y*(P Y-P X)) Y := by
    apply ((hE Y).sub ((hW Y).mul ((hP Y).sub_const (P X)))).congr_deriv
    have hn := low_frequency_amplitude_reference_ne_zero ell hs Y
    change M Y ≠ 0 at hn
    field_simp [hn]
  have hcE : Continuous E := continuous_iff_continuousAt.mpr (fun Y => (hE Y).continuousAt)
  have hcP : Continuous P := low_frequency_amplitude_primitive_continuous ell hs
  have hcR : Continuous R := low_frequency_amplitude_perturbation_continuous ell hs
  have hi : IntervalIntegrable (fun Y => R Y*M Y^2*E Y*(P Y-P X)) volume X B :=
    (((hcR.mul (hM.pow 2)).mul hcE).mul (hcP.sub continuous_const)).intervalIntegrable X B
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun Y _ => hg Y) hi
  have he : (∫ Y in X..B, R Y*M Y^2*E Y*(P Y-P X)) =
      ∫ Y in X..B, lowFrequencyAmplitudeKernel ell s X Y*R Y*E Y := by
    apply intervalIntegral.integral_congr
    intro Y hY
    rw [uIcc_of_le hXB] at hY
    dsimp only
    rw [low_frequency_amplitude_kernel_primitive ell hs X Y,max_eq_right hY.1]
    ring
  rw [he] at h
  simpa only [sub_self,mul_zero,sub_zero] using h.symm

/-- The exact terminal multiplier has an integrable-tail majorant after
using the physical residual. It is the quantitative input needed to remove
the terminal flux in the actual finite identity. -/
theorem low_frequency_amplitude_terminal_kernel_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {X B Y : ℝ}
    (hX : 0 ≤ X) (hXB : X ≤ B) (hBY : B ≤ Y) :
    ‖(lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)*
      (lowFrequencyAmplitudeReference ell s Y)^2‖ ≤ 16*Y := by
  have hn := low_frequency_amplitude_reference_ne_zero ell hs B
  have he : (lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)*
      (lowFrequencyAmplitudeReference ell s Y)^2 = lowFrequencyAmplitudeKernel ell s X B*
      (lowFrequencyAmplitudeReference ell s Y/lowFrequencyAmplitudeReference ell s B)^2 := by
    rw [low_frequency_amplitude_kernel_primitive ell hs X B,max_eq_right hXB]
    field_simp [hn]
    ring
  rw [he,norm_mul,norm_pow]
  have hk := low_frequency_amplitude_kernel_bound ell hs X B
  rw [max_eq_left (sub_nonneg.mpr hXB)] at hk
  have hr := pow_le_pow_left₀ (norm_nonneg _) (low_frequency_amplitude_reference_ratio ell hs hBY) 2
  have hB : 0 ≤ B-X := sub_nonneg.mpr hXB
  have h := mul_le_mul hk hr (by positivity) (by positivity)
  norm_num at h
  have hb : 4*(B-X)*4 ≤ 16*Y := by linarith
  rw [norm_div]
  exact h.trans hb

end RWZ

