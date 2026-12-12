import RWZ.LowFrequencyAmplitudeOrigin

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_normalization_zero_ratio_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ t‖ ≤ C := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  refine ⟨Real.exp (mass (lowFrequencyAmplitudeVerticalWeight C)),Real.exp_pos _,fun t => ?_⟩
  simpa only [hK,lowFrequencyAmplitudeVerticalZeroRatio] using
    low_frequency_amplitude_ordered_envelope_bound K
      (low_frequency_amplitude_vertical_weight_integrable C)
      (low_frequency_amplitude_vertical_weight_continuous C) (-t)

theorem low_frequency_amplitude_normalization_zero_residual_bound (ell : ℕ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalR ell 0 A σ t‖ ≤ C/(1+t)^3 := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  refine ⟨C,hC,fun t ht => ?_⟩
  apply le_of_tendsto (((low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ t).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).norm)
  exact he.mono (fun ν hν => hν t ht)

theorem low_frequency_amplitude_normalization_zero_reference (ell : ℕ) (A σ t : ℝ) :
    lowFrequencyAmplitudeVerticalM ell 0 A σ t=
      lowFrequencyActualUPConstant ell/(exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^ell := by
  simp [lowFrequencyAmplitudeVerticalM,lowFrequencyAmplitudeSheetReference,
    lowFrequencyAmplitudeEnvelope,low_frequency_amplitude_complex_zero]

theorem low_frequency_amplitude_normalization_zero_reference_bound (ell : ℕ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalM ell 0 A σ t‖ ≤ C/(1+t)^ell := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  have hcl : 0 < ‖lowFrequencyActualUPConstant ell‖ := norm_pos_iff.mpr (by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')
  refine ⟨‖lowFrequencyActualUPConstant ell‖/c^ell,div_pos hcl (pow_pos hc _),fun t ht => ?_⟩
  have hp : 0 < 1+t := by linarith
  have hg := (hgeom (SphericalSheetComparison.line A σ t) (SphericalSheetComparison.line_re _ _ _)).1
  rw [SphericalSheetComparison.line_abs_im A hσ ht,←low_frequency_amplitude_vertical_line_dictionary] at hg
  rw [low_frequency_amplitude_normalization_zero_reference,norm_div,norm_pow]
  calc
    _ ≤ ‖lowFrequencyActualUPConstant ell‖/(c*(1+t))^ell :=
      div_le_div_of_nonneg_left hcl.le (pow_pos (mul_pos hc hp) _)
        (pow_le_pow_left₀ (mul_pos hc hp).le hg _)
    _ = _ := by rw [mul_pow]; ring

/-- Sharp actual ZERO-frequency density decay. Its stronger powers come
from the zero reference, not from a frequency-uniform bound on the full
physical singular UP or a desired normalization. -/
theorem low_frequency_amplitude_normalization_zero_density_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalZeroDensity ell A σ t‖ ≤ C/(1+t)^(2*ell+3) := by
  obtain ⟨CR,hCR,hR⟩ := low_frequency_amplitude_normalization_zero_residual_bound ell hA hσ
  obtain ⟨CM,hCM,hM⟩ := low_frequency_amplitude_normalization_zero_reference_bound ell hA hσ
  obtain ⟨CE,hCE,hE⟩ := low_frequency_amplitude_normalization_zero_ratio_bound ell hell hA hσ
  refine ⟨CR*CM^2*CE,by positivity,fun t ht => ?_⟩
  have hp : 0 < 1+t := by linarith
  rw [lowFrequencyAmplitudeVerticalZeroDensity,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (CR/(1+t)^3)*(CM/(1+t)^ell)^2*CE :=
      mul_le_mul (mul_le_mul (hR t ht) (pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
        (by positivity) (by positivity)) (hE t) (norm_nonneg _) (by positivity)
    _ = _ := by
      have hpowers : (1+t)^(2*ell+3)=(1+t)^3*((1+t)^ell)^2 := by
        rw [show 2*ell+3=ell*2+3 by omega,pow_add,pow_mul]
        ring
      rw [hpowers,div_pow]
      field_simp [hp.ne']

end RWZ
