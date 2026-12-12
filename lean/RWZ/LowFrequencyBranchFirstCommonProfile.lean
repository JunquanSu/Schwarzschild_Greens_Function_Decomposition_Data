import RWZ.LowFrequencyBranchFirstZeroIntegral
import RWZ.LowFrequencyAmplitudeNormalizationComplex

namespace RWZ.LowFrequencyBranchFirst.Forcing
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- A common SPATIAL field for the actual zero ratios. Absolute static
normalization is the frozen physical v9 theorem; this is no frequency
first-jet assertion or assumed equality between independent solutions. -/
noncomputable def commonZeroRatio (ell : ℕ) (Z : ℂ) : ℂ :=
  (exteriorAnalyticRho Z)^ell*StaticInfinityComplex.value ell Z

theorem actual_common_zero_ratio_analytic (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (commonZeroRatio ell) StaticInfinityComplex.domain := by
  have hd : DifferentiableOn ℂ exteriorAnalyticRho StaticInfinityComplex.domain := by
    intro Z hZ
    exact (low_frequency_amplitude_sheet_rho_derivative Z (Or.inl hZ)).differentiableAt.differentiableWithinAt
  exact ((hd.analyticOnNhd StaticInfinityComplex.domain_open).pow ell).mul
    (StaticInfinityComplex.value_analytic ell hell)

/-- Both physical rays restrict the SAME normalized holomorphic field
at the SAME point Z, not a conjugate point or another logarithmic lift. -/
theorem actual_zero_ratio_common_field (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
      commonZeroRatio ell (exteriorRayPoint A 0 σ t) := by
  let Z := exteriorRayPoint A 0 σ t
  let r := exteriorAnalyticRho Z
  let c := lowFrequencyActualUPConstant ell
  have hr : r≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hc : c≠0 := by
    unfold c lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have h0 := low_frequency_amplitude_actual_zero_ratio_complex_field ell hell hA hσ ht
  simp only [lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero] at h0
  change lowFrequencyAmplitudeSheetReference ell 0 Z*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
    c*StaticInfinityComplex.value ell Z at h0
  rw [zero_reference] at h0
  change (c/r^ell)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=c*StaticInfinityComplex.value ell Z at h0
  change lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=r^ell*StaticInfinityComplex.value ell Z
  apply mul_left_cancel₀ hc
  calc
    c*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
        ((c/r^ell)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)*r^ell := by
      field_simp [hr]
    _ = (c*StaticInfinityComplex.value ell Z)*r^ell := by rw [h0]
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst.Forcing
