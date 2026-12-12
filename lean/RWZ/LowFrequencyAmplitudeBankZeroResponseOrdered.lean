import RWZ.LowFrequencyAmplitudeBankZeroResponseKernel

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Reflection X=-t of the actual physical zero response column. It
is constructed from the two proven static fields, before any assertion
that its integral is the inverse S0. -/
noncomputable def lowFrequencyAmplitudeZeroResponseInteraction (ell : ℕ) (A σ X u : ℝ) : ℂ :=
  -lowFrequencyAmplitudeZeroResponseKernel ell A σ (max (-X) 0) (-u)

/-- The proposed response column is genuinely controlled by one
derived full-line integrable weight. This is a pointwise bound, not just
a uniform integral, on the actual whole ordered ray. -/
theorem low_frequency_amplitude_zero_response_ordered_kernel (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0<C ∧ ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
      K.kernel=lowFrequencyAmplitudeZeroResponseInteraction ell A σ := by
  obtain ⟨C,hC,hbound⟩ := low_frequency_amplitude_zero_response_kernel_bound ell hell hA hσ
  have hc := low_frequency_amplitude_zero_response_kernel_continuous ell hell hA hσ
  refine ⟨C,hC,{
    kernel := lowFrequencyAmplitudeZeroResponseInteraction ell A σ
    row := fun X => ((hc.1 (max (-X) 0)).comp continuous_neg).neg
    column := fun u => ((hc.2 (-u)).comp (continuous_neg.max continuous_const)).neg
    support := ?_
    bound := ?_},rfl⟩
  · intro X u hXu
    unfold lowFrequencyAmplitudeZeroResponseInteraction
    rw [low_frequency_amplitude_zero_response_kernel_zero ell A σ
      ((neg_le_neg hXu).trans (le_max_left _ _)),neg_zero]
  · intro X u
    by_cases hu : -u≤max (-X) 0
    · rw [lowFrequencyAmplitudeZeroResponseInteraction,
        low_frequency_amplitude_zero_response_kernel_zero ell A σ hu,neg_zero,norm_zero]
      exact norm_nonneg _
    · have ht : 0≤max (-X) 0 := le_max_right _ _
      have htu : max (-X) 0≤ -u := (lt_of_not_ge hu).le
      have hy : 0≤ -u := ht.trans htu
      have hp : 0<1+(-u) := by linarith
      have hq : 0<1+u^2 := by positivity
      rw [lowFrequencyAmplitudeZeroResponseInteraction,norm_neg,
        lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (show 0<C/(1+u^2) from div_pos hC hq)]
      exact (hbound (max (-X) 0) (-u) ht htu).trans
        (div_le_div_of_nonneg_left hC.le hq (by nlinarith))

end RWZ
