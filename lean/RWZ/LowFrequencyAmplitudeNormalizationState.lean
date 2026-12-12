import RWZ.LowFrequencyAmplitudeNormalizationFlux

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeNormalizationY (ell : ℕ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalM ell 0 A σ t*lowFrequencyAmplitudeZeroExtension ell A σ t

noncomputable def lowFrequencyAmplitudeNormalizationJ (ell : ℕ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t)*lowFrequencyAmplitudeZeroExtension ell A σ t+
    lowFrequencyAmplitudeVerticalZeroG ell A σ t/(speed σ*lowFrequencyAmplitudeVerticalM ell 0 A σ t)

theorem low_frequency_amplitude_normalization_reference_rows (ell : ℕ)
    {A σ : ℝ} (hA : 0 < A) (t : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeVerticalM ell 0 A σ)
      (speed σ*lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t)) t ∧
    HasDerivAt (fun u : ℝ => lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ u))
      (speed σ*(exteriorPotential .axial ell (exteriorRayPoint A 0 σ t)+
        lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ t))*
          lowFrequencyAmplitudeVerticalM ell 0 A σ t) t := by
  have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain :=
    Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  have hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval ((0:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) ≠ 0 := by
    simpa only [zero_mul,low_frequency_amplitude_complex_zero] using
      (show lowFrequencyActualUPConstant ell ≠ 0 by
        unfold lowFrequencyActualUPConstant
        exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')
  have hM := low_frequency_amplitude_vertical_comp_derivative A σ t
    (low_frequency_amplitude_sheet_reference_derivative ell 0 _ hZ)
  have hJ := low_frequency_amplitude_vertical_comp_derivative A σ t
    (low_frequency_amplitude_sheet_corrected_ode ell 0 _ hZ hQ)
  refine ⟨?_,?_⟩
  · change HasDerivAt (fun u : ℝ => lowFrequencyAmplitudeSheetReference ell (-(0:ℂ)) (exteriorRayPoint A 0 σ u)) _ t
    simpa only [neg_zero] using hM
  ·
    convert hJ using 1
    simp only [zero_pow (by decide : (2:ℕ)≠0),zero_add,
      lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero,mul_assoc]

/-- Actual zero-profile ordinary state satisfies the actual zero RW ODE
along the complex ray. No absolute static matching is assumed. -/
theorem low_frequency_amplitude_normalization_state_rows (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lowFrequencyAmplitudeNormalizationY ell A σ)
      (speed σ*lowFrequencyAmplitudeNormalizationJ ell A σ t) t ∧
    HasDerivAt (lowFrequencyAmplitudeNormalizationJ ell A σ)
      (speed σ*exteriorPotential .axial ell (exteriorRayPoint A 0 σ t)*
        lowFrequencyAmplitudeNormalizationY ell A σ t) t := by
  have hM := low_frequency_amplitude_normalization_reference_rows ell (σ:=σ) hA t
  have hE := low_frequency_amplitude_zero_extension_derivative ell hell hA hσ t
  have hG := low_frequency_amplitude_zero_G_derivative ell hell hA hσ ht
  have hn := low_frequency_amplitude_vertical_M_zero_nonzero ell (σ:=σ) hA t
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  constructor
  · apply (hM.1.mul hE).congr_deriv
    dsimp only [lowFrequencyAmplitudeNormalizationJ]
    field_simp [hn,hv]
    ring
  · apply ((hM.2.mul hE).add (hG.div (hM.1.const_mul (speed σ)) (mul_ne_zero hv hn))).congr_deriv
    dsimp only [lowFrequencyAmplitudeNormalizationY,lowFrequencyAmplitudeVerticalR,
      lowFrequencyAmplitudeVerticalM] at hn ⊢
    simp only [Complex.ofReal_zero,neg_zero] at hn ⊢
    field_simp [hn,hv]
    ring

theorem low_frequency_amplitude_normalization_profile_rows (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    lowFrequencyAmplitudeNormalizationY ell A σ t=lowFrequencyAmplitudeVerticalZeroProfile ell A σ t ∧
    lowFrequencyAmplitudeNormalizationJ ell A σ t=lowFrequencyAmplitudeVerticalZeroFirst ell A σ t := by
  rw [lowFrequencyAmplitudeNormalizationY,lowFrequencyAmplitudeNormalizationJ,
    low_frequency_amplitude_zero_extension_eq ell hell hA hσ ht]
  refine ⟨rfl,?_⟩
  have hn := low_frequency_amplitude_vertical_M_zero_nonzero ell (σ:=σ) hA t
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  dsimp only [lowFrequencyAmplitudeVerticalZeroFirst,lowFrequencyAmplitudeVerticalZeroProfile]
  field_simp [hn,hv]
  ring

end RWZ
