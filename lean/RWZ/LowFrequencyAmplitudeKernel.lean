import RWZ.LowFrequencyAmplitudeSector
import RWZ.LowFrequencyAmplitudeTail

namespace RWZ
open Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

/-- Ratio form of the outgoing distorted comparison kernel. This retains
the exact tortoise phase and has no singular free-kernel 1/s prefactor. -/
noncomputable def lowFrequencyAmplitudeKernel (ell : ℕ) (s : ℂ) (X Y : ℝ) : ℂ :=
  ∫ Z in X..max X Y, (lowFrequencyAmplitudeReference ell s Y/
    lowFrequencyAmplitudeReference ell s Z)^2

theorem low_frequency_amplitude_kernel_zero (ell : ℕ) (s : ℂ) {X Y : ℝ} (hYX : Y ≤ X) :
    lowFrequencyAmplitudeKernel ell s X Y = 0 := by
  simp [lowFrequencyAmplitudeKernel,max_eq_left hYX]

/-- Actual constructed reference-kernel bound, uniform down to s=0 on
the nonvacuous closed complex cone. No smallness or matching premise. -/
theorem low_frequency_amplitude_kernel_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X Y : ℝ) :
    ‖lowFrequencyAmplitudeKernel ell s X Y‖ ≤ 4*max (Y-X) 0 := by
  by_cases hXY : X ≤ Y
  · rw [lowFrequencyAmplitudeKernel,max_eq_right hXY,max_eq_left (sub_nonneg.mpr hXY)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=X) (b:=Y) (C:=4) (f:=fun Z =>
        (lowFrequencyAmplitudeReference ell s Y/lowFrequencyAmplitudeReference ell s Z)^2)
      (fun Z hZ => by
        rw [uIoc_of_le hXY] at hZ
        rw [norm_pow]
        have hh := pow_le_pow_left₀ (norm_nonneg _) (low_frequency_amplitude_reference_ratio ell hs hZ.2) 2
        norm_num at hh ⊢
        exact hh)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hXY)] using h
  · rw [low_frequency_amplitude_kernel_zero ell s (le_of_not_ge hXY)]
    simp

theorem low_frequency_amplitude_kernel_integrand_continuous (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (Y : ℝ) :
    Continuous (fun Z => (lowFrequencyAmplitudeReference ell s Y/
      lowFrequencyAmplitudeReference ell s Z)^2) := by
  have hc : Continuous (lowFrequencyAmplitudeReference ell s) :=
    continuous_iff_continuousAt.mpr (fun X => (low_frequency_amplitude_reference_derivative ell s X).continuousAt)
  exact (continuous_const.div hc (low_frequency_amplitude_reference_ne_zero ell hs)).pow 2

end RWZ
