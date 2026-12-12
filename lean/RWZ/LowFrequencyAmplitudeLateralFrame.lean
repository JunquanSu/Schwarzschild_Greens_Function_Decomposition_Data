import RWZ.LowFrequencyAmplitudeLateralSheet

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeSheetPerturbation (ell : ℕ) (s Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^3*
    lowFrequencyAmplitudeResidualRatio ell (s*exteriorAnalyticRho Z)

noncomputable def lowFrequencyAmplitudeSheetActualRatio (ell : ℕ) (σ : ℝ) (s Z : ℂ) : ℂ :=
  s^ell*spatialJost .axial ell σ s Z/lowFrequencyAmplitudeSheetReference ell s Z

noncomputable def lowFrequencyAmplitudeSheetActualFlux (ell : ℕ) (σ : ℝ) (s Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeSheetReference ell s Z*(s^ell*deriv (spatialJost .axial ell σ s) Z)-
    s^ell*spatialJost .axial ell σ s Z*lowFrequencyAmplitudeSheetFirst ell s Z

theorem low_frequency_amplitude_sheet_reference_ne_zero (ell : ℕ) (s Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain)
    (hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    lowFrequencyAmplitudeSheetReference ell s Z ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero hQ
    (pow_ne_zero _ (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1)))

theorem low_frequency_amplitude_sheet_corrected_ode (ell : ℕ) (s Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain)
    (hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    HasDerivAt (lowFrequencyAmplitudeSheetFirst ell s)
      ((s^2+exteriorPotential .axial ell Z+lowFrequencyAmplitudeSheetPerturbation ell s Z)*
        lowFrequencyAmplitudeSheetReference ell s Z) Z := by
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have he : lowFrequencyAmplitudeSheetPerturbation ell s Z*lowFrequencyAmplitudeSheetReference ell s Z =
      Complex.exp (-s*Z)*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^3*
        lowFrequencyAmplitudeResidualEnvelope ell s (exteriorAnalyticRho Z) := by
    dsimp [lowFrequencyAmplitudeSheetPerturbation,lowFrequencyAmplitudeSheetReference,
      lowFrequencyAmplitudeResidualRatio,lowFrequencyAmplitudeEnvelope,lowFrequencyAmplitudeResidualEnvelope]
    field_simp [hn,hQ]
    ring
  have h := low_frequency_amplitude_sheet_first_derivative ell s Z hZ
  rw [←he] at h
  convert h using 1
  ring

theorem low_frequency_amplitude_sheet_actual_ratio_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s Z : ℂ} (hZ : 0 < Z.re) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re)
    (hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    HasDerivAt (lowFrequencyAmplitudeSheetActualRatio ell σ s)
      (lowFrequencyAmplitudeSheetActualFlux ell σ s Z/lowFrequencyAmplitudeSheetReference ell s Z^2) Z := by
  have hU := (spatial_jost_holomorphic .axial ell hell hσ hs hd Z hZ).differentiableAt.hasDerivAt
  have hM := low_frequency_amplitude_sheet_reference_derivative ell s Z (Or.inl hZ)
  convert (hU.const_mul (s^ell)).div hM (low_frequency_amplitude_sheet_reference_ne_zero ell s Z (Or.inl hZ) hQ) using 1
  dsimp [lowFrequencyAmplitudeSheetActualFlux]
  ring

theorem low_frequency_amplitude_sheet_actual_flux_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s Z : ℂ} (hZ : 0 < Z.re) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re)
    (hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z) ≠ 0) :
    HasDerivAt (lowFrequencyAmplitudeSheetActualFlux ell σ s)
      (-lowFrequencyAmplitudeSheetPerturbation ell s Z*lowFrequencyAmplitudeSheetReference ell s Z^2*
        lowFrequencyAmplitudeSheetActualRatio ell σ s Z) Z := by
  have hU := (spatial_jost_holomorphic .axial ell hell hσ hs hd Z hZ).differentiableAt.hasDerivAt
  have hU' := spatial_jost_ode .axial ell hell hZ hσ hs hd
  have hM := low_frequency_amplitude_sheet_reference_derivative ell s Z (Or.inl hZ)
  have hM' := low_frequency_amplitude_sheet_corrected_ode ell s Z (Or.inl hZ) hQ
  have h := (hM.mul (hU'.const_mul (s^ell))).sub ((hU.const_mul (s^ell)).mul hM')
  convert h using 1
  dsimp only [lowFrequencyAmplitudeSheetActualRatio]
  have hn := low_frequency_amplitude_sheet_reference_ne_zero ell s Z (Or.inl hZ) hQ
  field_simp [hn]
  ring

end RWZ
