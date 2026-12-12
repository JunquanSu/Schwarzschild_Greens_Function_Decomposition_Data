import RWZ.LowFrequencyBranchFirstCounterterm
import RWZ.LowFrequencyAmplitudeCountertermJet

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Pointwise frequency derivative of the true reduction-of-order
kernel integrand. No infinite integral is differentiated here. -/
theorem actual_kernel_integrand_first (ell : ℕ) (hell : 1 ≤ ell)
    {Y Z : ℂ} (hY : Y ∈ exteriorAnalyticDomain) (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (fun s : ℂ =>
      (lowFrequencyAmplitudeSheetReference ell s Y/lowFrequencyAmplitudeSheetReference ell s Z)^2)
      (2*(Complex.log (exteriorAnalyticRho Z-1)-Complex.log (exteriorAnalyticRho Y-1))*
        (lowFrequencyAmplitudeSheetReference ell 0 Y/lowFrequencyAmplitudeSheetReference ell 0 Z)^2) 0 := by
  have hM := low_frequency_amplitude_actual_sheet_reference_first_jet ell hell Y hY
  have hN := low_frequency_amplitude_actual_sheet_reference_first_jet ell hell Z hZ
  have hn : lowFrequencyAmplitudeSheetReference ell 0 Z ≠ 0 := by
    apply low_frequency_amplitude_sheet_reference_ne_zero ell 0 Z hZ
    simp only [zero_mul,low_frequency_amplitude_complex_zero]
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  apply ((hM.div hN hn).pow 2).congr_deriv
  simp only [Nat.reduceAdd,Nat.add_one_sub_one,pow_one]
  field_simp
  ring

/-- The counterterm identity consumes the DERIVATIVE of the SAME actual
residual, with the physical tangent factors, not a supplied jet value. -/
theorem actual_zero_kernel_residual_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      deriv (fun s : ℂ => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s
        (exteriorRayPoint A 0 σ u)) 0 =
      speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))*
        (1/exteriorAnalyticRho (exteriorRayPoint A 0 σ u)+
          radialRemainder (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))
            (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))) := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  rw [((low_frequency_amplitude_actual_sheet_residual_first_jet ell (by omega)
    _ hZ).const_mul ((speed σ)^2)).deriv]
  simpa only [mul_assoc] using actual_zero_kernel_first_density ell hA hσ t u htu

/-- The frozen real parameter is nu with s=-nu. Its jet has the
ADDITIONAL minus sign, independent of the two spatial tangent factors. -/
theorem actual_parameter_residual_first (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun ν : ℝ => lowFrequencyAmplitudeVerticalR ell ν A σ u)
      (-(speed σ)^2*((2*(ell:ℂ)+1)*
        lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2)) 0 := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hf := (low_frequency_amplitude_actual_sheet_residual_first_jet ell (by omega) _ hZ).const_mul
    ((speed σ)^2)
  have hn : HasDerivAt (fun s : ℂ => -s) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).neg
  have hh := (show HasDerivAt _ _ (-(0:ℂ)) from by simpa only [neg_zero] using hf).comp (0:ℂ) hn
  convert hh.comp_ofReal using 1
  ring

end RWZ.LowFrequencyBranchFirst
