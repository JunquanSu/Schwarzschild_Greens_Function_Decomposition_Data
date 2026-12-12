import RWZ.LowFrequencyAmplitudeBankKernel
import RWZ.LowFrequencyAmplitudeAngularOrdered

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- The SAME true comparison operator now has a frequency-independent L1
weight on ALL angular directions of each compatible bank. Only the physical
half-ray is used; clamping proves continuity without an opposite-ray claim. -/
theorem low_frequency_amplitude_bank_actual_ordered_kernel (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ LowFrequencyAmplitudeBankEventually (fun s =>
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
          K.kernel=lowFrequencyAmplitudeAngularInteraction ell s A σ) := by
  obtain ⟨B,hB,heK⟩ := low_frequency_amplitude_bank_actual_kernel_bound ell A hA
  obtain ⟨D,hD,heR⟩ := low_frequency_amplitude_bank_actual_residual_majorant ell A hA
  have he := low_frequency_amplitude_bank_window_and heK
    (low_frequency_amplitude_bank_window_and heR
      (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_regular ell A hA)
        (low_frequency_amplitude_bank_actual_kernel_regular ell A hA)))
  refine ⟨B*D,mul_pos hB hD,he.mono ?_⟩
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hk := hp.1 σ hσ hd
  have hr := hp.2.1 σ hσ hd
  have hc := hp.2.2.1 σ hσ hd
  have hkc := hp.2.2.2 σ hσ hd
  refine ⟨{
    kernel := lowFrequencyAmplitudeAngularInteraction ell s A σ
    row := ?_
    column := fun u => ((continuous_const.mul ((hkc.2 (-u)).comp continuous_neg)).neg).mul continuous_const
    support := ?_
    bound := ?_},rfl⟩
  · intro X
    have hrow : Continuous (fun u : ℝ =>
        -((speed σ)^2*lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) (-u))*
          lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ (max (-u) 0))) :=
      ((continuous_const.mul ((hkc.1 (max (-X) 0) (le_max_right _ _)).comp continuous_neg)).neg).mul
        (hc.2.2.1.comp continuous_neg)
    apply hrow.congr
    intro u
    by_cases hu : 0≤ -u
    · simp only [max_eq_left hu,lowFrequencyAmplitudeAngularInteraction,lowFrequencyAmplitudeAngularPathKernel]
    · have hzero : -u≤max (-X) 0 := (le_of_not_ge hu).trans (le_max_right _ _)
      simp only [lowFrequencyAmplitudeAngularInteraction,lowFrequencyAmplitudeAngularPathKernel,
        low_frequency_amplitude_angular_kernel_zero ell s A σ hzero,mul_zero,neg_zero,zero_mul]
  · intro X u hXu
    unfold lowFrequencyAmplitudeAngularInteraction lowFrequencyAmplitudeAngularPathKernel
    rw [low_frequency_amplitude_angular_kernel_zero ell s A σ ((neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  · intro X u
    by_cases hu : -u≤max (-X) 0
    · unfold lowFrequencyAmplitudeAngularInteraction lowFrequencyAmplitudeAngularPathKernel
      rw [low_frequency_amplitude_angular_kernel_zero ell s A σ hu]
      simpa only [mul_zero,neg_zero,zero_mul,norm_zero] using norm_nonneg (lowFrequencyAmplitudeVerticalWeight (B*D) u)
    · have ht : 0≤max (-X) 0 := le_max_right _ _
      have htu : max (-X) 0≤ -u := le_of_not_ge hu
      have hy : 0≤ -u := ht.trans htu
      have hdiff : 0≤ -u-max (-X) 0 := sub_nonneg.mpr htu
      have hkb := (hk (max (-X) 0) (-u) ht).2
      rw [max_eq_left hdiff] at hkb
      have hrr := hr (-u) hy
      have hpos : 0<1+(-u) := by linarith
      have hq : 0<1+u^2 := by positivity
      rw [lowFrequencyAmplitudeAngularInteraction,norm_mul,norm_neg,
        lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (div_pos (mul_pos hB hD) hq)]
      calc
        _ ≤ (B*(-u-max (-X) 0))*(D/(1+(-u))^3) :=
          mul_le_mul hkb hrr (norm_nonneg _) (by positivity)
        _ ≤ (B*(1+(-u)))*(D/(1+(-u))^3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (show -u-max (-X) 0≤1+(-u) by linarith) hB.le) (by positivity)
        _ = (B*D)/(1+(-u))^2 := by field_simp [hpos.ne']; ring
        _ ≤ (B*D)/(1+u^2) := by
          apply div_le_div_of_nonneg_left (mul_pos hB hD).le hq
          nlinarith

theorem low_frequency_amplitude_bank_actual_interaction_L1 (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ X : ℝ, Integrable (lowFrequencyAmplitudeAngularInteraction ell s A σ X)) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_bank_actual_ordered_kernel ell A hA
  apply he.mono
  intro ν hν s hsn σ hσ hd X
  obtain ⟨K,hK⟩ := hν s hsn σ hσ hd
  have hi := (low_frequency_amplitude_ordered_operator K (low_frequency_amplitude_vertical_weight_integrable C)
    (continuous_const (y:=(1:ℂ))) (by norm_num : (0:ℝ)≤1) (fun u => by norm_num)).1 X |>.1
  simpa only [hK,mul_one] using hi

end RWZ
