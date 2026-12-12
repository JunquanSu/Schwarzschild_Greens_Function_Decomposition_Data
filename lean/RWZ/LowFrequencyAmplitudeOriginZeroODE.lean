import RWZ.LowFrequencyAmplitudeOriginZeroIntegrals

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroExtension (ell : ℕ) (A σ t : ℝ) : ℂ :=
  1-(∫ u in Ioi t, lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ u*
    lowFrequencyAmplitudeVerticalZeroDensity ell A σ u)+
      lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t*lowFrequencyAmplitudeVerticalZeroG ell A σ t

theorem low_frequency_amplitude_zero_extension_eq (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    lowFrequencyAmplitudeZeroExtension ell A σ t=lowFrequencyAmplitudeVerticalZeroRatio ell A σ t := by
  have hE := low_frequency_amplitude_zero_ratio_equation ell hell hA hσ ht
  have hiP := (low_frequency_amplitude_zero_primitive_density_integrable ell hell hA hσ).mono_set (Ioi_subset_Ioi ht)
  have hiD := (low_frequency_amplitude_zero_density_integrable ell hell hA hσ).mono_set (Ioi_subset_Ioi ht)
  have hInt : (∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
      (∫ u in Ioi t, lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ u*
        lowFrequencyAmplitudeVerticalZeroDensity ell A σ u)-
      lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t*(∫ u in Ioi t, lowFrequencyAmplitudeVerticalZeroDensity ell A σ u) := by
    rw [←MeasureTheory.integral_const_mul,←MeasureTheory.integral_sub hiP (hiD.const_mul _)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [low_frequency_amplitude_vertical_zero_kernel_primitive ell hA t u,max_eq_right hu.le]
    dsimp only [lowFrequencyAmplitudeVerticalZeroDensity]
    ring
  rw [hInt] at hE
  dsimp [lowFrequencyAmplitudeZeroExtension,lowFrequencyAmplitudeVerticalZeroG]
  linear_combination -hE

theorem low_frequency_amplitude_zero_primitive_derivative (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (t : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ)
      (((lowFrequencyAmplitudeVerticalM ell 0 A σ t)^2)⁻¹) t := by
  have hc : Continuous (fun u => ((lowFrequencyAmplitudeVerticalM ell 0 A σ u)^2)⁻¹) :=
    ((low_frequency_amplitude_vertical_M_continuous ell 0 hA).pow 2).inv₀
      (fun u => pow_ne_zero 2 (low_frequency_amplitude_vertical_M_zero_nonzero ell hA u))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem low_frequency_amplitude_zero_extension_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeZeroExtension ell A σ)
      (lowFrequencyAmplitudeVerticalZeroG ell A σ t/(lowFrequencyAmplitudeVerticalM ell 0 A σ t)^2) t := by
  have hcD := low_frequency_amplitude_zero_density_continuous ell hell hA hσ
  have hiD := low_frequency_amplitude_zero_density_integrable ell hell hA hσ
  have hcP := low_frequency_amplitude_vertical_zero_primitive_continuous ell (σ:=σ) hA
  have hiP := low_frequency_amplitude_zero_primitive_density_integrable ell hell hA hσ
  have hP := low_frequency_amplitude_zero_primitive_derivative ell (σ:=σ) hA t
  have hG := low_frequency_amplitude_continuous_tail_derivative hcD hiD t
  have hA' := low_frequency_amplitude_continuous_tail_derivative (hcP.mul hcD) hiP t
  apply ((hA'.const_sub (1:ℂ)).add (hP.mul hG)).congr_deriv
  dsimp only [lowFrequencyAmplitudeVerticalZeroG]
  ring

theorem low_frequency_amplitude_zero_G_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lowFrequencyAmplitudeVerticalZeroG ell A σ)
      (-lowFrequencyAmplitudeVerticalR ell 0 A σ t*(lowFrequencyAmplitudeVerticalM ell 0 A σ t)^2*
        lowFrequencyAmplitudeZeroExtension ell A σ t) t := by
  have h := low_frequency_amplitude_continuous_tail_derivative
    (low_frequency_amplitude_zero_density_continuous ell hell hA hσ)
    (low_frequency_amplitude_zero_density_integrable ell hell hA hσ) t
  apply h.congr_deriv
  rw [low_frequency_amplitude_zero_extension_eq ell hell hA hσ ht]
  dsimp only [lowFrequencyAmplitudeVerticalZeroDensity]
  ring

end RWZ
