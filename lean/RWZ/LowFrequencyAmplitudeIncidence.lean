import RWZ.LowFrequencyAmplitudeWronskian

namespace RWZ
open Set Filter
open scoped Topology

/-- Actual incidence normalization, preserving W=H U'-U H' and s=-ik.
This is a sector leading amplitude, not a NIA origin-density conclusion. -/
theorem low_frequency_amplitude_actual_incidence_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
      a.val^(ell+1)*PhysicalIncidence.Ainc p ell hell σ a.val)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ)/2)) := by
  have h := (low_frequency_amplitude_actual_fullW_limit p ell hell hσ).div_const (-2:ℂ)
  have he : (-lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ))/(-2:ℂ)=
      lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ)/2 := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  dsimp only [PhysicalIncidence.Ainc]
  rw [pow_succ]
  field_simp [ha.1]
  ring

end RWZ
