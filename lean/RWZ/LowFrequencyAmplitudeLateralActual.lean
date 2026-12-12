import RWZ.LowFrequencyAmplitudeLateralFrame

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_sheet_reference_real (ell : ℕ) (s : ℂ) {X : ℝ} (hX : 0 < X) :
    lowFrequencyAmplitudeSheetReference ell s (X:ℂ)=lowFrequencyAmplitudeReference ell s X ∧
    lowFrequencyAmplitudeSheetFirst ell s (X:ℂ)=lowFrequencyAmplitudeReferenceFirst ell s X := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  dsimp [lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeSheetFirst,
    lowFrequencyAmplitudeReference,lowFrequencyAmplitudeReferenceFirst]
  rw [exterior_analytic_rho_right (X:ℂ) hX,exterior_complex_real]
  refine ⟨rfl,?_⟩
  dsimp [lowFrequencyAmplitudeF]
  push_cast
  field_simp [hr]

/-- The frame on the actual complex sheet restricts to the SAME frozen
global physical UP at the anchor. Both value and ordinary derivative enter. -/
theorem low_frequency_amplitude_sheet_actual_anchor (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    lowFrequencyAmplitudeSheetActualRatio ell σ s 1=lowFrequencyAmplitudeActualRatio ell σ s 1 ∧
    lowFrequencyAmplitudeSheetActualFlux ell σ s 1=lowFrequencyAmplitudeActualFlux ell σ s 1 := by
  have hu := ContinuedUP.state_eq_spatial .axial ell hell hσ hs hd (by norm_num : (0:ℝ)<1)
  have hm := low_frequency_amplitude_sheet_reference_real ell s (by norm_num : (0:ℝ)<1)
  change ContinuedUP.state .axial ell σ s 1 = (_,_) at hu
  norm_num only [Complex.ofReal_one] at hm
  dsimp [lowFrequencyAmplitudeSheetActualRatio,lowFrequencyAmplitudeSheetActualFlux,
    lowFrequencyAmplitudeActualRatio,lowFrequencyAmplitudeActualFlux,ContinuedUP.value,ContinuedUP.first]
  rw [hu,hm.1,hm.2]
  constructor <;> rfl

/-- Actual NIA comparison frame on both genuine banks: no desired
lateral amplitude, strength, error or shared-germ hypothesis. The reference
denominator is discharged uniformly along each complete vertical line.
The missing L1 comparison estimates are not consequences of this theorem. -/
theorem low_frequency_amplitude_actual_nia_frame (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ Z : ℂ, Z.re=A →
      lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) Z ≠ 0 ∧
      HasDerivAt (lowFrequencyAmplitudeSheetActualRatio ell σ (-(ν:ℂ)))
        (lowFrequencyAmplitudeSheetActualFlux ell σ (-(ν:ℂ)) Z/
          lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) Z^2) Z ∧
      HasDerivAt (lowFrequencyAmplitudeSheetActualFlux ell σ (-(ν:ℂ)))
        (-lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) Z*
          lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) Z^2*
            lowFrequencyAmplitudeSheetActualRatio ell σ (-(ν:ℂ)) Z) Z := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A]
    with ν hν hQ Z hZ
  change 0 < ν at hν
  have hpos : 0 < Z.re := hZ ▸ hA
  have hneq : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd : 0 ≤ (damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hpoly := hQ Z (Or.inl hpos) hZ
  exact ⟨low_frequency_amplitude_sheet_reference_ne_zero ell _ Z (Or.inl hpos) hpoly,
    low_frequency_amplitude_sheet_actual_ratio_derivative ell hell hσ hpos hneq hd hpoly,
    low_frequency_amplitude_sheet_actual_flux_derivative ell hell hσ hpos hneq hd hpoly⟩

end RWZ
