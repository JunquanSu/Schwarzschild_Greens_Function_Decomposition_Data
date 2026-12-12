import RWZ.LowFrequencyAmplitudeVerticalEquation
import RWZ.LowFrequencyAmplitudeIdentification
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeVerticalWeight (C u : ℝ) : ℂ :=
  ((C/(1+u^2):ℝ):ℂ)

theorem low_frequency_amplitude_vertical_weight_continuous (C : ℝ) :
    Continuous (lowFrequencyAmplitudeVerticalWeight C) := by
  exact Complex.continuous_ofReal.comp (continuous_const.div
    (continuous_const.add (continuous_id.pow 2)) (fun u => by positivity))

theorem low_frequency_amplitude_vertical_weight_integrable (C : ℝ) :
    Integrable (lowFrequencyAmplitudeVerticalWeight C) := by
  have h := Complex.ofRealCLM.integrable_comp (integrable_inv_one_add_sq.const_mul C)
  simpa only [lowFrequencyAmplitudeVerticalWeight,div_eq_mul_inv] using h

theorem low_frequency_amplitude_actual_vertical_residual_bound (ell : ℕ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalR ell ν A σ t‖ ≤ C/(1+t)^3 := by
  obtain ⟨C,hC,he⟩ := spherical_sheet_actual_residual_majorant ell A hA
  refine ⟨C,hC,he.mono ?_⟩
  intro ν hν t ht
  have h := hν (SphericalSheetComparison.line A σ t) (SphericalSheetComparison.line_re _ _ _)
  rw [SphericalSheetComparison.line_abs_im A hσ ht] at h
  simpa only [low_frequency_amplitude_vertical_R_sign ell ν A _ hσ,norm_neg,
    low_frequency_amplitude_vertical_residual_dictionary,
    low_frequency_amplitude_vertical_line_dictionary] using h

theorem low_frequency_amplitude_actual_vertical_kernel_column_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ u : ℝ,
      Continuous (fun t => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_primitive_derivative ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_primitive ell hell hA hσ] with ν hP hK u
  have hcP : Continuous (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ) :=
    continuous_iff_continuousAt.mpr (fun t => (hP t).continuousAt)
  have hc : Continuous (fun t : ℝ => (lowFrequencyAmplitudeVerticalM ell ν A σ u)^2*
      (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ (max t u)-
        lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)) :=
    continuous_const.mul ((hcP.comp (continuous_id.max continuous_const)).sub hcP)
  exact hc.congr (fun t => (hK t u).symm)

theorem low_frequency_amplitude_vertical_kernel_zero (ell : ℕ) (ν A σ : ℝ)
    {t u : ℝ} (htu : u ≤ t) : lowFrequencyAmplitudeVerticalKernel ell ν A σ t u = 0 := by
  simp only [lowFrequencyAmplitudeVerticalKernel,max_eq_left htu,intervalIntegral.integral_same]

noncomputable def lowFrequencyAmplitudeVerticalInteraction (ell : ℕ) (ν A σ X u : ℝ) : ℂ :=
  -lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) (-u)*
    lowFrequencyAmplitudeVerticalR ell ν A σ (-u)

/-- A frequency-independent integrable weight dominates the actual NIA
interaction on its whole ordered domain. All physical bounds are derived. -/
theorem low_frequency_amplitude_actual_vertical_ordered_kernel (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
        K.kernel = lowFrequencyAmplitudeVerticalInteraction ell ν A σ := by
  obtain ⟨B,hB,hkernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  obtain ⟨D,hD,hres⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  refine ⟨B*D,mul_pos hB hD,?_⟩
  filter_upwards [hkernel,hres,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_column_continuous ell hell hA hσ]
    with ν hk hr hreg hrow hcol
  refine ⟨{
    kernel := lowFrequencyAmplitudeVerticalInteraction ell ν A σ
    row := fun X => (((hrow (max (-X) 0)).comp continuous_neg).neg).mul
      (hreg.2.2.1.comp continuous_neg)
    column := fun u => (((hcol (-u)).comp (continuous_neg.max continuous_const)).neg).mul continuous_const
    support := ?_
    bound := ?_},rfl⟩
  · intro X u hXu
    unfold lowFrequencyAmplitudeVerticalInteraction
    rw [low_frequency_amplitude_vertical_kernel_zero ell ν A σ
      ((neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  · intro X u
    by_cases hu : -u ≤ max (-X) 0
    · unfold lowFrequencyAmplitudeVerticalInteraction
      rw [low_frequency_amplitude_vertical_kernel_zero ell ν A σ hu]
      simpa only [neg_zero,zero_mul,norm_zero] using
        (norm_nonneg (lowFrequencyAmplitudeVerticalWeight (B*D) u))
    · have ht : 0 ≤ max (-X) 0 := le_max_right _ _
      have htu : max (-X) 0 ≤ -u := le_of_not_ge hu
      have hy : 0 ≤ -u := ht.trans htu
      have hdiff : 0 ≤ -u-max (-X) 0 := sub_nonneg.mpr htu
      have hk' := hk σ hσ (max (-X) 0) (-u) ht
      rw [max_eq_left hdiff] at hk'
      have hp : 0 < 1+(-u) := by linarith
      have hq : 0 < 1+u^2 := by positivity
      rw [lowFrequencyAmplitudeVerticalInteraction,norm_mul,norm_neg,
        lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos (mul_pos hB hD) hq)]
      calc
        _ ≤ (B*(-u-max (-X) 0))*(D/(1+(-u))^3) :=
          mul_le_mul hk' (hr (-u) hy) (norm_nonneg _) (by positivity)
        _ ≤ (B*(1+(-u)))*(D/(1+(-u))^3) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (show -u-max (-X) 0 ≤ 1+(-u) by linarith) hB.le)
            (by positivity)
        _ = (B*D)/(1+(-u))^2 := by field_simp [hp.ne']; ring
        _ ≤ (B*D)/(1+u^2) := by
          apply div_le_div_of_nonneg_left (mul_pos hB hD).le hq
          nlinarith

end RWZ
