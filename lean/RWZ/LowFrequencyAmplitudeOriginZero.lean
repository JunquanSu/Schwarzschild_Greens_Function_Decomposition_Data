import RWZ.LowFrequencyAmplitudeOriginState

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_zero_ordered_kernel (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
      K.kernel=lowFrequencyAmplitudeVerticalInteraction ell 0 A σ := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_kernel ell hell hA hσ
  have hzero := low_frequency_amplitude_vertical_zero_interaction_regular ell (σ:=σ) hA
  refine ⟨C,hC,{
    kernel := lowFrequencyAmplitudeVerticalInteraction ell 0 A σ
    row := hzero.1
    column := hzero.2
    support := ?_
    bound := ?_},rfl⟩
  · intro X u hXu
    unfold lowFrequencyAmplitudeVerticalInteraction
    rw [low_frequency_amplitude_vertical_kernel_zero ell 0 A σ
      ((neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  · intro X u
    apply le_of_tendsto (low_frequency_amplitude_actual_vertical_interaction_tendsto ell hell hA hσ X u).norm
    filter_upwards [he] with ν hν
    obtain ⟨K,hK⟩ := hν
    rw [←hK]
    exact K.bound X u

theorem low_frequency_amplitude_zero_ratio_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Continuous (lowFrequencyAmplitudeVerticalZeroRatio ell A σ) := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have h := (low_frequency_amplitude_ordered_envelope_continuous K
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C)).comp continuous_neg
  simpa only [hK,lowFrequencyAmplitudeVerticalZeroRatio] using h

/-- The actual-derived zero comparison profile retains the outgoing unit
at vertical infinity. This rules out an identically zero ratio, and is an
input to the pending nonzero-anchor/static full-G argument. -/
theorem low_frequency_amplitude_zero_ratio_unit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (lowFrequencyAmplitudeVerticalZeroRatio ell A σ) atTop (𝓝 1) := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have h := (low_frequency_amplitude_ordered_unit K
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C)).comp tendsto_neg_atTop_atBot
  simpa only [hK,lowFrequencyAmplitudeVerticalZeroRatio,Function.comp_apply] using h

theorem low_frequency_amplitude_zero_ratio_equation (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ t = 1-
      ∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have h := low_frequency_amplitude_ordered_equation K
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C) (-t)
  rw [hK] at h
  change lowFrequencyAmplitudeVerticalZeroRatio ell A σ t = 1+∫ u,
    -lowFrequencyAmplitudeVerticalKernel ell 0 A σ (max (-(-t)) 0) (-u)*
      lowFrequencyAmplitudeVerticalR ell 0 A σ (-u)*
        lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ) u at h
  simp only [neg_neg,max_eq_left ht] at h
  have hn := integral_neg_eq_self (fun u : ℝ => -lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
    lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) volume
  simp only [lowFrequencyAmplitudeVerticalZeroRatio,neg_neg] at hn
  rw [hn] at h
  have hr : (∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) =
    ∫ u, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [low_frequency_amplitude_vertical_kernel_zero ell 0 A σ (le_of_not_gt hu)]; simp)
  rw [hr]
  simpa only [lowFrequencyAmplitudeVerticalZeroRatio,neg_mul,integral_neg,sub_eq_add_neg] using h

end RWZ
