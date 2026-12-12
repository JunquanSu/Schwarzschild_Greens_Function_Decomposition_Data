import RWZ.LowFrequencyAmplitudeLateralFrame

namespace RWZ
open Filter
open scoped Topology

/-- Actual inverse-log-sheet reference jet in the full complex frequency
plane. The logarithm follows from the exact inverse relation, not from a
remembered Coulomb phase. This is a reference jet, not an UP remainder. -/
theorem low_frequency_amplitude_actual_sheet_reference_first_jet (ell : ℕ) (hell : 1 ≤ ell)
    (Z : ℂ) (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (fun s => lowFrequencyAmplitudeSheetReference ell s Z)
      (-Complex.log (exteriorAnalyticRho Z-1)*lowFrequencyAmplitudeSheetReference ell 0 Z) 0 := by
  let r := exteriorAnalyticRho Z
  have hinv := (exterior_analytic_inverse Z hZ).2
  have hlin : HasDerivAt (fun s : ℂ => s*r) r 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).mul_const r
  have hp : HasDerivAt (fun z => (lowFrequencyAmplitudeComplexPolynomial ell).eval z)
      ((lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval 0) ((fun s : ℂ => s*r) 0) := by
    simpa only [zero_mul] using (lowFrequencyAmplitudeComplexPolynomial ell).hasDerivAt (0:ℂ)
  have hP := hp.comp 0 hlin
  have hY : HasDerivAt (fun s : ℂ => lowFrequencyAmplitudeEnvelope ell s r)
      (lowFrequencyActualUPConstant ell*r/r^ell) 0 := by
    simpa only [zero_mul,low_frequency_amplitude_complex_first_zero ell hell,mul_one] using
      hP.div_const (r^ell)
  have he : HasDerivAt (fun s : ℂ => Complex.exp (-s*Z)) (-Z) 0 := by
    simpa [id_eq] using
      (((hasDerivAt_id (0:ℂ)).neg).mul_const Z).cexp
  apply (he.mul hY).congr_deriv
  dsimp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope]
  simp only [neg_zero,zero_mul,Complex.exp_zero,one_mul,low_frequency_amplitude_complex_zero]
  change exteriorComplexTortoise r=Z at hinv
  dsimp [exteriorComplexTortoise] at hinv
  change -Z*(lowFrequencyActualUPConstant ell/r^ell)+lowFrequencyActualUPConstant ell*r/r^ell=
    -Complex.log (r-1)*(lowFrequencyActualUPConstant ell/r^ell)
  rw [←hinv]
  ring

/-- Exact complex-sheet jet of the same actual RW residual already used
by the NIA comparison. The non-L1 logarithmic counterterm is not assumed. -/
theorem low_frequency_amplitude_actual_sheet_residual_first_jet (ell : ℕ) (hell : 1 ≤ ell)
    (Z : ℂ) (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (fun s => lowFrequencyAmplitudeSheetPerturbation ell s Z)
      ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^2) 0 := by
  let r := exteriorAnalyticRho Z
  have hr : r ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have hlin : HasDerivAt (fun s : ℂ => s*r) r 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).mul_const r
  have hout : HasDerivAt (lowFrequencyAmplitudeResidualRatio ell) (2*(ell:ℂ)+1) ((fun s : ℂ => s*r) 0) := by
    simpa using low_frequency_amplitude_residual_ratio_derivative_zero ell hell
  apply ((hout.comp 0 hlin).const_mul (lowFrequencyAmplitudeF r/r^3)).congr_deriv
  change lowFrequencyAmplitudeF r/r^3*((2*(ell:ℂ)+1)*r)=
    (2*(ell:ℂ)+1)*lowFrequencyAmplitudeF r/r^2
  field_simp [hr]
  ring

end RWZ
