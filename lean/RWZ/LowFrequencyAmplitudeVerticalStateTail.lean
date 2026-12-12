import RWZ.LowFrequencyAmplitudeVerticalStateBound

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeVerticalZeroDensity (ell : ℕ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalR ell 0 A σ t*(lowFrequencyAmplitudeVerticalM ell 0 A σ t)^2*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ t

noncomputable def lowFrequencyAmplitudeVerticalZeroG (ell : ℕ) (A σ t : ℝ) : ℂ :=
  ∫ u in Ioi t, lowFrequencyAmplitudeVerticalZeroDensity ell A σ u

theorem low_frequency_amplitude_actual_vertical_density_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν => lowFrequencyAmplitudeVerticalDensity ell ν A σ t) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalZeroDensity ell A σ t)) := by
  have hR := (low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ t).tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hM := ((low_frequency_amplitude_vertical_M_frequency_continuous ell A σ t).tendsto 0).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  exact (hR.mul (hM.pow 2)).mul (low_frequency_amplitude_actual_vertical_ratio_limit ell hell hA hσ ht)

/-- The actual path flux has a derived frequency-zero limit on both banks.
The dominating density weight is common in frequency; it is not a separate
o(1) bound or an assumed first-parameter jet. -/
theorem low_frequency_amplitude_actual_vertical_G_profile_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν => lowFrequencyAmplitudeVerticalG ell ν A σ t) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalZeroG ell A σ t)) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_density_majorant ell hell hA hσ
  have hmeas : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (lowFrequencyAmplitudeVerticalDensity ell ν A σ) (volume.restrict (Ioi t)) := by
    filter_upwards [low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hreg
    exact ((hreg.2.2.1.mul ((low_frequency_amplitude_vertical_M_continuous ell ν hA).pow 2)).mul hreg.1).aestronglyMeasurable.restrict
  have hb : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᵐ u : ℝ ∂volume.restrict (Ioi t),
      ‖lowFrequencyAmplitudeVerticalDensity ell ν A σ u‖ ≤ C/(1+u)^2 := by
    filter_upwards [he] with ν hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hν u (ht.trans hu.le)
  have hi : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi t) := by
    have hi0 : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi 0) := by
      simpa only [mul_one_div] using spherical_sheet_weight_integral.1.const_mul C
    exact hi0.mono_set (Ioi_subset_Ioi ht)
  have hl : ∀ᵐ u : ℝ ∂volume.restrict (Ioi t),
      Tendsto (fun ν => lowFrequencyAmplitudeVerticalDensity ell ν A σ u) (𝓝[>] 0)
        (𝓝 (lowFrequencyAmplitudeVerticalZeroDensity ell A σ u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact low_frequency_amplitude_actual_vertical_density_tendsto ell hell hA hσ (ht.trans hu.le)
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => C/(1+u)^2)
    hmeas hb hi hl
  apply h.congr'
  filter_upwards [low_frequency_amplitude_actual_vertical_G_tail ell hell hA hσ] with ν hν
  exact (hν t ht).symm

end RWZ
