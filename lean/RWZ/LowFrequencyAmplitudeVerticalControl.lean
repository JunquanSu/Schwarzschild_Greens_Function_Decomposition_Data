import RWZ.LowFrequencyAmplitudeVerticalFinite

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_actual_vertical_reference_ratio (ell : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, 0 ≤ t → t ≤ u →
        ‖lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ t‖ ≤ C := by
  obtain ⟨C,hC,he⟩ := SphericalSheetComparison.actual_reference_ratio ell A hA
  refine ⟨C,hC,he.mono ?_⟩
  intro ν hν σ hσ t u ht htu
  have hu := ht.trans htu
  have h := hν (SphericalSheetComparison.line A σ t) (SphericalSheetComparison.line A σ u)
    (SphericalSheetComparison.line_re _ _ _) (SphericalSheetComparison.line_re _ _ _)
    (by simpa only [SphericalSheetComparison.line_abs_im A hσ ht,
      SphericalSheetComparison.line_abs_im A hσ hu] using htu)
  simpa only [lowFrequencyAmplitudeVerticalM,low_frequency_amplitude_vertical_reference_dictionary,
    low_frequency_amplitude_vertical_line_dictionary] using h

/-- The actual reference terminal multiplier has a common linear bound
after both finite primitive identities and the sealed reference ratio bound. -/
theorem low_frequency_amplitude_actual_vertical_terminal_kernel (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t B u : ℝ, 0 ≤ t → t ≤ B → B ≤ u →
        ‖(lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)*
          (lowFrequencyAmplitudeVerticalM ell ν A σ u)^2‖ ≤ T*u := by
  obtain ⟨C,hC,hRatio⟩ := low_frequency_amplitude_actual_vertical_reference_ratio ell A hA
  obtain ⟨K,hK,hKernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  refine ⟨K*C^2,mul_pos hK (pow_pos hC 2),?_⟩
  filter_upwards [hRatio,hKernel,low_frequency_amplitude_actual_vertical_system ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_primitive ell hell hA hσ]
    with ν hratio hkernel hsys hprimitive t B u ht htB hBu
  have hB := ht.trans htB
  have hn := (hsys B).1
  have he : (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)*
      (lowFrequencyAmplitudeVerticalM ell ν A σ u)^2 =
      lowFrequencyAmplitudeVerticalKernel ell ν A σ t B*
        (lowFrequencyAmplitudeVerticalM ell ν A σ u/lowFrequencyAmplitudeVerticalM ell ν A σ B)^2 := by
    rw [hprimitive t B,max_eq_right htB]
    field_simp [hn]
    ring
  rw [he,norm_mul,norm_pow]
  have hk := hkernel σ hσ t B ht
  rw [max_eq_left (sub_nonneg.mpr htB)] at hk
  have hr := pow_le_pow_left₀ (norm_nonneg _) (hratio σ hσ B u hB hBu) 2
  have hBt : 0 ≤ B-t := sub_nonneg.mpr htB
  calc
    _ ≤ (K*(B-t))*C^2 := mul_le_mul hk hr (by positivity) (by positivity)
    _ ≤ (K*C^2)*u := by
      have h := mul_le_mul_of_nonneg_left (show B-t ≤ u by linarith)
        (show 0 ≤ K*C^2 by positivity)
      nlinarith

theorem low_frequency_amplitude_actual_vertical_moment_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      IntegrableOn (fun u : ℝ => u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖) (Ioi 0) := by
  obtain ⟨K,hK,he⟩ := low_frequency_amplitude_vertical_actual_first_moment ell A hA
  filter_upwards [he,low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hν hreg
  have hi : IntegrableOn (fun u : ℝ => (1+u)*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖) (Ioi 0) := by
    simpa only [low_frequency_amplitude_vertical_R_sign ell ν A _ hσ,norm_neg] using (hν σ hσ).1
  apply hi.mono' ((continuous_id.mul hreg.2.2.1.norm).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  dsimp only [id_eq]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hu0,abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (lowFrequencyAmplitudeVerticalR ell ν A σ u)]

end RWZ
