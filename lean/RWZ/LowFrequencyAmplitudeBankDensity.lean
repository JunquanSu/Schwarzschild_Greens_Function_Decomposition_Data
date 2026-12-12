import RWZ.LowFrequencyAmplitudeBankLimit

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_actual_M_uniform_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      ∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeAngularM ell s A σ t‖ ≤ D := by
  obtain ⟨C,hC,hRatio⟩ := low_frequency_amplitude_bank_actual_reference_ratio ell A hA
  let B := ‖lowFrequencyAmplitudeSheetReference ell 0 (exteriorRayPoint A 0 σ 0)‖+1
  have hB : 0<B := by dsimp [B]; positivity
  have hanchor : ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      ‖lowFrequencyAmplitudeAngularM ell s A σ 0‖ ≤ B := by
    have h := ((low_frequency_amplitude_sheet_frequency_continuous ell (exteriorRayPoint A 0 σ 0)).tendsto 0).norm.comp
      (low_frequency_amplitude_bank_frequency_zero σ)
    exact h.eventually (eventually_le_nhds (by dsimp [B]; linarith))
  refine ⟨C*B,mul_pos hC hB,?_⟩
  filter_upwards [low_frequency_amplitude_bank_eventually hRatio σ,hanchor,
    low_frequency_amplitude_bank_eventually (low_frequency_amplitude_bank_actual_system ell hell A hA) σ,
    self_mem_nhdsWithin] with s hr ha hs hbank t ht
  have hn := (hs σ hσ hbank.2 0 le_rfl).1
  have hb := mul_le_mul (hr σ hσ hbank.2 0 t le_rfl ht) ha (norm_nonneg _) hC.le
  change ‖lowFrequencyAmplitudeAngularM ell s A σ t/lowFrequencyAmplitudeAngularM ell s A σ 0‖*
    ‖lowFrequencyAmplitudeAngularM ell s A σ 0‖ ≤ C*B at hb
  rwa [←norm_mul,div_mul_cancel₀ _ hn] at hb

/-- A genuine frequency-independent density majorant on the WHOLE bank.
This controls ordinary spatial flux, without differentiating frequency. -/
theorem low_frequency_amplitude_bank_actual_density_majorant (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ s in lowFrequencyAmplitudeBankFilter σ,
      ∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeBankDensity ell s A σ t‖ ≤ D/(1+t)^2 := by
  obtain ⟨CR,hCR,hr⟩ := low_frequency_amplitude_bank_actual_residual_majorant ell A hA
  obtain ⟨CM,hCM,hm⟩ := low_frequency_amplitude_bank_actual_M_uniform_bound ell hell hA hσ
  obtain ⟨CE,hCE,he⟩ := low_frequency_amplitude_bank_actual_uniform_bound ell hell A hA
  refine ⟨CR*CM^2*CE,by positivity,?_⟩
  filter_upwards [low_frequency_amplitude_bank_eventually hr σ,hm,
    low_frequency_amplitude_bank_eventually he σ,self_mem_nhdsWithin] with s hR hM hE hbank t ht
  have hr' := hR σ hσ hbank.2 t ht
  have hnorm : ‖lowFrequencyAmplitudeAngularR ell s A σ t‖=
      ‖lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)‖ := by
    rcases hσ with rfl|rfl <;> simp [lowFrequencyAmplitudeAngularR,speed,mul_pow]
  rw [←hnorm] at hr'
  have hp : 0<1+t := by linarith
  rw [lowFrequencyAmplitudeBankDensity,norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ (CR/(1+t)^3)*CM^2*CE :=
      mul_le_mul (mul_le_mul hr' (pow_le_pow_left₀ (norm_nonneg _) (hM t ht) 2)
        (by positivity) (by positivity)) (hE σ hσ hbank.2 t ht) (norm_nonneg _) (by positivity)
    _ = (CR*CM^2*CE)/(1+t)^3 := by ring
    _ ≤ (CR*CM^2*CE)/(1+t)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (pow_pos hp 2)
      nlinarith [sq_nonneg (1+t)]

theorem low_frequency_amplitude_bank_actual_density_tendsto (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0≤t) :
    Tendsto (fun s : ℂ => lowFrequencyAmplitudeBankDensity ell s A σ t)
      (lowFrequencyAmplitudeBankFilter σ) (𝓝 (lowFrequencyAmplitudeVerticalZeroDensity ell A σ t)) := by
  have hR := ((low_frequency_amplitude_bank_residual_frequency_continuous ell (exteriorRayPoint A 0 σ t)).tendsto.comp
    (low_frequency_amplitude_bank_frequency_zero σ)).const_mul ((speed σ)^2)
  have hM := ((low_frequency_amplitude_sheet_frequency_continuous ell (exteriorRayPoint A 0 σ t)).tendsto 0).comp
    (low_frequency_amplitude_bank_frequency_zero σ)
  have h := (hR.mul (hM.pow 2)).mul (low_frequency_amplitude_bank_actual_ratio_limit ell hell hA hσ ht)
  simpa only [lowFrequencyAmplitudeBankDensity,lowFrequencyAmplitudeAngularR,lowFrequencyAmplitudeAngularM,
    lowFrequencyAmplitudeVerticalZeroDensity,lowFrequencyAmplitudeVerticalR,lowFrequencyAmplitudeVerticalM,
    Complex.ofReal_zero,neg_zero,Function.comp_apply] using h

end RWZ
