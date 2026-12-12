import RWZ.LowFrequencyBranchFirstFarPhase

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

theorem actual_free_mode_nonzero (ell : ℕ) {s Z : ℂ} (hs : s ≠ 0)
    (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Z) ≠ 0 := by
  have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  unfold SphericalVolterraPrimitive.freeMode SphericalVolterraPrimitive.m SphericalVolterraPrimitive.P
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hp) (pow_ne_zero _ (mul_ne_zero hs hr))

/-- Exact relative-phase comparison on the SAME actual inverse sheet.
The polynomial guard is a natural comparison-pole guard; actual NIA
wrappers discharge it from the frozen global ray root separation. -/
theorem actual_free_ratio (ell : ℕ) {s Y Z : ℂ} (hs : s ≠ 0)
    (hY : Y ∈ exteriorAnalyticDomain) (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    (SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Y)/
      SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Z))^2 =
    (lowFrequencyAmplitudeSheetReference ell s Y/lowFrequencyAmplitudeSheetReference ell s Z)^2*
      Complex.exp (2*s*(Complex.log (exteriorAnalyticRho Y-1)-Complex.log (exteriorAnalyticRho Z-1))) := by
  have hf := actual_free_mode_nonzero ell hs hZ hp
  have he : Complex.exp (2*s*(Complex.log (exteriorAnalyticRho Y-1)-Complex.log (exteriorAnalyticRho Z-1))) =
      (Complex.exp (-s*Complex.log (exteriorAnalyticRho Z-1)))^2/
        (Complex.exp (-s*Complex.log (exteriorAnalyticRho Y-1)))^2 := by
    simp only [pow_two,←Complex.exp_add,←Complex.exp_sub]
    congr 1
    ring
  rw [actual_reference_free_factor ell hs hY,actual_reference_free_factor ell hs hZ,he]
  field_simp [hs,hf,Complex.exp_ne_zero]
  ring

/-- Free equation kernel transported along the ACTUAL scaled radial
curve. The factor F is its actual change-of-variable Jacobian. This is
a comparison term, not an assertion that the true kernel is free. -/
noncomputable def freeRayKernel (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  ∫ a in t..u,(SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
    SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)))^2*
      lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))

theorem actual_free_kernel_integrand_difference (ell : ℕ) {s Y Z : ℂ} (hs : s ≠ 0)
    (hY : Y ∈ exteriorAnalyticDomain) (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    (lowFrequencyAmplitudeSheetReference ell s Y/lowFrequencyAmplitudeSheetReference ell s Z)^2-
      (SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Y)/
        SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho Z))^2*lowFrequencyAmplitudeF (exteriorAnalyticRho Z) =
      (lowFrequencyAmplitudeSheetReference ell s Y/lowFrequencyAmplitudeSheetReference ell s Z)^2*
        (1-lowFrequencyAmplitudeF (exteriorAnalyticRho Z)*
          Complex.exp (2*s*(Complex.log (exteriorAnalyticRho Y-1)-Complex.log (exteriorAnalyticRho Z-1)))) := by
  rw [actual_free_ratio ell hs hY hZ hp]
  ring

end RWZ.LowFrequencyBranchFirst.Far
