import RWZ.LowFrequencyAmplitudeBankDensity

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Ordinary spatial flux has a whole-bank frequency-zero limit by a
common L1 density. This is not a frequency-differentiated Volterra limit. -/
theorem low_frequency_amplitude_bank_actual_G_profile_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => lowFrequencyAmplitudeAngularG ell s A σ t)
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (lowFrequencyAmplitudeVerticalZeroG ell A σ t)) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_bank_actual_density_majorant ell hell hA hσ
  have hmeas : ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      AEStronglyMeasurable (lowFrequencyAmplitudeBankDensity ell s A σ) (volume.restrict (Ioi t)) := by
    filter_upwards [low_frequency_amplitude_bank_eventually
      (low_frequency_amplitude_bank_actual_density_integrable ell hell A hA) σ,self_mem_nhdsWithin]
      with s hs hbank
    exact ((hs σ hσ hbank.2).mono_set (Ioi_subset_Ioi ht)).aestronglyMeasurable
  have hb : ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      ∀ᵐ u : ℝ ∂volume.restrict (Ioi t), ‖lowFrequencyAmplitudeBankDensity ell s A σ u‖ ≤ C/(1+u)^2 := by
    filter_upwards [he] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hs u (ht.trans hu.le)
  have hi : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi t) := by
    have hi0 : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi 0) := by
      simpa only [mul_one_div] using spherical_sheet_weight_integral.1.const_mul C
    exact hi0.mono_set (Ioi_subset_Ioi ht)
  have hl : ∀ᵐ u : ℝ ∂volume.restrict (Ioi t),
      Tendsto (fun s => lowFrequencyAmplitudeBankDensity ell s A σ u) (lowFrequencyAmplitudeBankFilter σ)
        (𝓝 (lowFrequencyAmplitudeVerticalZeroDensity ell A σ u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact low_frequency_amplitude_bank_actual_density_tendsto ell hell hA hσ (ht.trans hu.le)
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => C/(1+u)^2)
    hmeas hb hi hl
  apply h.congr'
  filter_upwards [low_frequency_amplitude_bank_eventually
    (low_frequency_amplitude_bank_actual_G_tail ell hell A hA) σ,self_mem_nhdsWithin] with s hs hbank
  exact (hs σ hσ hbank.2 t ht).symm

theorem low_frequency_amplitude_bank_actual_value_profile_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => s^ell*spatialJost .axial ell σ s (exteriorRayPoint A 0 σ t))
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (lowFrequencyAmplitudeVerticalZeroProfile ell A σ t)) := by
  have hm := ((low_frequency_amplitude_sheet_frequency_continuous ell (exteriorRayPoint A 0 σ t)).tendsto 0).comp
    (low_frequency_amplitude_bank_frequency_zero σ)
  have h := hm.mul (low_frequency_amplitude_bank_actual_ratio_limit ell hell hA hσ ht)
  simp only [lowFrequencyAmplitudeVerticalZeroProfile,lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero]
  apply h.congr'
  filter_upwards [low_frequency_amplitude_bank_eventually
    (low_frequency_amplitude_bank_actual_system ell hell A hA) σ,self_mem_nhdsWithin] with s hs hbank
  have hn := (hs σ hσ hbank.2 t ht).1
  dsimp [lowFrequencyAmplitudeAngularE,lowFrequencyAmplitudeSheetActualRatio,lowFrequencyAmplitudeAngularM] at hn ⊢
  exact mul_div_cancel₀ _ hn

theorem low_frequency_amplitude_bank_actual_first_profile_limit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => s^ell*deriv (spatialJost .axial ell σ s) (exteriorRayPoint A 0 σ t))
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (lowFrequencyAmplitudeVerticalZeroFirst ell A σ t)) := by
  have hm := ((low_frequency_amplitude_sheet_frequency_continuous ell (exteriorRayPoint A 0 σ t)).tendsto 0).comp
    (low_frequency_amplitude_bank_frequency_zero σ)
  have hj := ((low_frequency_amplitude_sheet_first_frequency_continuous ell (exteriorRayPoint A 0 σ t)).tendsto 0).comp
    (low_frequency_amplitude_bank_frequency_zero σ)
  have h := (((low_frequency_amplitude_bank_actual_G_profile_limit ell hell hA hσ ht).div_const (speed σ)).add
    ((low_frequency_amplitude_bank_actual_value_profile_limit ell hell hA hσ ht).mul hj)).div hm
      (by simpa only [lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero] using
        low_frequency_amplitude_vertical_M_zero_nonzero ell hA t)
  have hv : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  simp only [lowFrequencyAmplitudeVerticalZeroFirst,lowFrequencyAmplitudeVerticalM,Complex.ofReal_zero,neg_zero]
  apply h.congr'
  filter_upwards [low_frequency_amplitude_bank_eventually
    (low_frequency_amplitude_bank_actual_system ell hell A hA) σ,self_mem_nhdsWithin] with s hs hbank
  have hn := (hs σ hσ hbank.2 t ht).1
  dsimp [lowFrequencyAmplitudeAngularG,lowFrequencyAmplitudeSheetActualFlux,lowFrequencyAmplitudeAngularM] at hn ⊢
  field_simp [hn,hv]

end RWZ
