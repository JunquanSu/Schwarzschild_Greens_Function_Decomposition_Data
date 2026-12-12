import RWZ.LowFrequencyAmplitudeBankZeroResponseGreen

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroResponseM (ell : ℕ) (Z : ℂ) : ℂ :=
  lowFrequencyAmplitudeSheetReference ell 0 Z

theorem low_frequency_amplitude_zero_response_polynomial_guard (ell : ℕ) (Z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval ((0:ℂ)*exteriorAnalyticRho Z)≠0 := by
  simp only [zero_mul,low_frequency_amplitude_complex_zero]
  unfold lowFrequencyActualUPConstant
  exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'

theorem low_frequency_amplitude_zero_response_M_ne_zero (ell : ℕ) {Z : ℂ} (hZ : 0<Z.re) :
    lowFrequencyAmplitudeZeroResponseM ell Z≠0 :=
  low_frequency_amplitude_sheet_reference_ne_zero ell 0 Z (Or.inl hZ)
    (low_frequency_amplitude_zero_response_polynomial_guard ell Z)

theorem low_frequency_amplitude_zero_response_M_rows (ell : ℕ) {Z : ℂ} (hZ : 0<Z.re) :
    HasDerivAt (lowFrequencyAmplitudeZeroResponseM ell) (lowFrequencyAmplitudeSheetFirst ell 0 Z) Z ∧
    HasDerivAt (lowFrequencyAmplitudeSheetFirst ell 0)
      ((exteriorPotential .axial ell Z+lowFrequencyAmplitudeSheetPerturbation ell 0 Z)*
        lowFrequencyAmplitudeZeroResponseM ell Z) Z := by
  refine ⟨low_frequency_amplitude_sheet_reference_derivative ell 0 Z (Or.inl hZ),?_⟩
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0),zero_add,lowFrequencyAmplitudeZeroResponseM] using
    low_frequency_amplitude_sheet_corrected_ode ell 0 Z (Or.inl hZ)
      (low_frequency_amplitude_zero_response_polynomial_guard ell Z)

noncomputable def lowFrequencyAmplitudeZeroResponseColumn (ell : ℕ) (A σ B t : ℝ) : ℂ :=
  lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ B)/
    lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)

noncomputable def lowFrequencyAmplitudeZeroResponseFlux (ell : ℕ) (A σ B t : ℝ) : ℂ :=
  speed σ*(lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)*
    lowFrequencyAmplitudeZeroResponseGreenFirst ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ B)-
      lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ B)*
        lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t))

/-- Actual zero physical propagation column in the corrected M0 frame.
The same v² residual and v flux signs as the selected Jost system are
derived from the ordinary spatial ODE; no UP zero-free premise is used. -/
theorem low_frequency_amplitude_zero_response_column_system (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (B t : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeZeroResponseColumn ell A σ B)
      (lowFrequencyAmplitudeZeroResponseFlux ell A σ B t/
        (lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t))^2) t ∧
    HasDerivAt (lowFrequencyAmplitudeZeroResponseFlux ell A σ B)
      (-lowFrequencyAmplitudeVerticalR ell 0 A σ t*
        (lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t))^2*
          lowFrequencyAmplitudeZeroResponseColumn ell A σ B t) t := by
  let Z := exteriorRayPoint A 0 σ t
  let W := exteriorRayPoint A 0 σ B
  have hZ : 0<Z.re := by simpa only [Z,exterior_ray_re,zero_mul,add_zero] using hA
  have hn := low_frequency_amplitude_zero_response_M_ne_zero ell hZ
  change lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)≠0 at hn
  have hm := low_frequency_amplitude_zero_response_M_rows ell hZ
  have hg := low_frequency_amplitude_zero_response_green_rows ell hell hZ W
  have he := low_frequency_amplitude_vertical_comp_derivative A σ t (hg.1.div hm.1 hn)
  have hf := (low_frequency_amplitude_vertical_comp_derivative A σ t
    ((hm.1.mul hg.2).sub (hg.1.mul hm.2))).const_mul (speed σ)
  refine ⟨?_,?_⟩
  · apply he.congr_deriv
    dsimp [lowFrequencyAmplitudeZeroResponseFlux,Z,W]
    ring
  · apply hf.congr_deriv
    dsimp [lowFrequencyAmplitudeZeroResponseFlux,lowFrequencyAmplitudeZeroResponseColumn,
      lowFrequencyAmplitudeVerticalR,Z,W]
    simp only [Complex.ofReal_zero,neg_zero]
    field_simp [hn]
    ring

end RWZ
