import RWZ.LowFrequencyBranchFirstPrimitive

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem zero_reference (ell : ℕ) (Z : ℂ) :
    lowFrequencyAmplitudeSheetReference ell 0 Z =
      lowFrequencyActualUPConstant ell/(exteriorAnalyticRho Z)^ell := by
  simp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,
    low_frequency_amplitude_complex_zero]

/-- A genuine antiderivative in the real ray parameter. The inverse
tangent is essential; it is not the spatial primitive. -/
theorem actual_ray_primitive_derivative (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/speed σ)
      ((exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^(2*ell)) t := by
  have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  convert (low_frequency_amplitude_vertical_comp_derivative A σ t
    (actual_primitive_spatial_derivative ell hZ)).div_const (speed σ) using 1
  field_simp

/-- Exact formula for the frozen TRUE zero-frequency vertical kernel.
The physical UP is not assigned a value at frequency zero. -/
theorem actual_zero_kernel (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u =
      (radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))-
        radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))/
        (speed σ*(exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^(2*ell)) := by
  let r := fun v : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ v)
  have hr (v : ℝ) : r v ≠ 0 := exterior_slit_rho_ne_zero
    (exterior_analytic_inverse _ (Or.inl (by
      change 0 < (exteriorRayPoint A 0 σ v).re
      simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have he (v : ℝ) :
      (lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ u)/
        lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ v))^2 =
        (r v)^(2*ell)/(r u)^(2*ell) := by
    rw [zero_reference,zero_reference]
    change (lowFrequencyActualUPConstant ell/(r u)^ell/
      (lowFrequencyActualUPConstant ell/(r v)^ell))^2=(r v)^(2*ell)/(r u)^(2*ell)
    rw [mul_comm 2 ell,pow_mul,pow_mul]
    field_simp [hc,hr u,hr v]
    ring
  have hd (v : ℝ) := (actual_ray_primitive_derivative ell hA hσ v).div_const ((r u)^(2*ell))
  have hcont : Continuous (fun v => (r v)^(2*ell)/(r u)^(2*ell)) := by
    apply Continuous.div_const
    apply Continuous.pow
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (low_frequency_amplitude_vertical_comp_derivative A σ v
      (low_frequency_amplitude_sheet_rho_derivative _ (Or.inl (by
        change 0 < (exteriorRayPoint A 0 σ v).re
        simpa only [exterior_ray_re,zero_mul,add_zero] using hA)))).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hcont.intervalIntegrable t u)
  rw [lowFrequencyAmplitudeVerticalKernel,max_eq_right htu]
  simp_rw [Complex.ofReal_zero,neg_zero,he]
  rw [hi]
  dsimp only [r]
  ring

end RWZ.LowFrequencyBranchFirst
