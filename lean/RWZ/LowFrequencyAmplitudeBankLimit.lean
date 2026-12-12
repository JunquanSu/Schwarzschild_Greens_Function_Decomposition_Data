import RWZ.LowFrequencyAmplitudeBankFilter
import RWZ.LowFrequencyAmplitudeBankContinuity
import RWZ.LowFrequencyAmplitudeBankIdentification
import RWZ.LowFrequencyAmplitudeOriginZero

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_zero_interaction (ell : ℕ) (A σ : ℝ) :
    lowFrequencyAmplitudeAngularInteraction ell 0 A σ=
      lowFrequencyAmplitudeVerticalInteraction ell 0 A σ := by
  funext X u
  simp only [lowFrequencyAmplitudeAngularInteraction,lowFrequencyAmplitudeAngularPathKernel,
    lowFrequencyAmplitudeAngularKernel,lowFrequencyAmplitudeVerticalInteraction,
    lowFrequencyAmplitudeVerticalKernel,lowFrequencyAmplitudeVerticalR,Complex.ofReal_zero,neg_zero]
  ring

/-- Actual comparison ratio on the WHOLE closed compatible bank tends to
the same already constructed zero profile. The common L1 weight, actual
Volterra identity and factorial-series uniqueness are all derived inputs.
No frequency jet, first-difference interchange or amplitude premise occurs. -/
theorem low_frequency_amplitude_bank_actual_ratio_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => lowFrequencyAmplitudeAngularE ell s A σ t)
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)) := by
  classical
  letI := low_frequency_amplitude_bank_neBot σ
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_bank_actual_ordered_identification ell hell A hA
  have he' := low_frequency_amplitude_bank_eventually he σ
  obtain ⟨C0,hC0,Kold,hKold⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have hbound (X u : ℝ) : ‖Kold.kernel X u‖ ≤ ‖lowFrequencyAmplitudeVerticalWeight C u‖ := by
    have hc := (low_frequency_amplitude_bank_interaction_frequency_continuous ell A σ X u hA).tendsto.comp
      (low_frequency_amplitude_bank_frequency_zero σ)
    rw [low_frequency_amplitude_bank_zero_interaction ell A σ,←hKold] at hc
    apply le_of_tendsto hc.norm
    filter_upwards [he',self_mem_nhdsWithin] with s hs hbank
    obtain ⟨K,hK,hi⟩ := hs σ hσ hbank.2
    dsimp only [Function.comp_apply]
    rw [←hK]
    exact K.bound X u
  let K0 : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) := {
    kernel := Kold.kernel
    row := Kold.row
    column := Kold.column
    support := Kold.support
    bound := hbound }
  let good : ℂ → Prop := fun s =>
    ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
      K.kernel=lowFrequencyAmplitudeAngularInteraction ell s A σ ∧
      ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeAngularE ell s A σ t=
        lowFrequencyAmplitudeOrderedEnvelope K.kernel (-t)
  let K : ℂ → LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) :=
    fun s => if h : good s then Classical.choose h else K0
  have hg : ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ, good s := by
    filter_upwards [he',self_mem_nhdsWithin] with s hs hbank
    exact hs σ hσ hbank.2
  have hke : ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      (K s).kernel=lowFrequencyAmplitudeAngularInteraction ell s A σ ∧
        ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeAngularE ell s A σ t=
          lowFrequencyAmplitudeOrderedEnvelope (K s).kernel (-t) := by
    filter_upwards [hg] with s hs
    simpa only [K,dif_pos hs] using Classical.choose_spec hs
  have hklim (X u : ℝ) : Tendsto (fun s => (K s).kernel X u)
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (K0.kernel X u)) := by
    have hc := (low_frequency_amplitude_bank_interaction_frequency_continuous ell A σ X u hA).tendsto.comp
      (low_frequency_amplitude_bank_frequency_zero σ)
    rw [low_frequency_amplitude_bank_zero_interaction ell A σ,←hKold] at hc
    apply hc.congr'
    filter_upwards [hke] with s hs
    exact congrFun (congrFun hs.1 X) u |>.symm
  have h := low_frequency_amplitude_ordered_envelope_tendsto K K0
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C) hklim (-t)
  change Tendsto _ _ (𝓝 (lowFrequencyAmplitudeOrderedEnvelope Kold.kernel (-t))) at h
  rw [hKold] at h
  apply h.congr'
  filter_upwards [hke] with s hs
  exact (hs.2 t ht).symm

end RWZ
