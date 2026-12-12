import RWZ.LowFrequencyAmplitudeVerticalBounds

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeVerticalDensity (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalR ell ν A σ t*(lowFrequencyAmplitudeVerticalM ell ν A σ t)^2*
    lowFrequencyAmplitudeVerticalE ell ν A σ t

/-- Integrability of the ACTUAL flux density, from the derived fixed-nu
E/M bounds and the separately sealed actual residual first moment. -/
theorem low_frequency_amplitude_actual_vertical_density_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      IntegrableOn (lowFrequencyAmplitudeVerticalDensity ell ν A σ) (Ioi 0) := by
  obtain ⟨K,hK,hRi⟩ := low_frequency_amplitude_vertical_actual_first_moment ell A hA
  filter_upwards [hRi,low_frequency_amplitude_actual_vertical_bounds ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hR hb hreg
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hb
  have hi : IntegrableOn (fun t : ℝ => (1+t)*‖lowFrequencyAmplitudeVerticalR ell ν A σ t‖) (Ioi 0) := by
    simpa only [low_frequency_amplitude_vertical_R_sign ell ν A _ hσ,norm_neg] using (hR σ hσ).1
  have hMi := low_frequency_amplitude_vertical_M_continuous ell ν (σ:=σ) hA
  have hd : Continuous (lowFrequencyAmplitudeVerticalDensity ell ν A σ) :=
    (hreg.2.2.1.mul (hMi.pow 2)).mul hreg.1
  apply (hi.const_mul (CM^2*CE)).mono' hd.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hm := pow_le_pow_left₀ (norm_nonneg _) (hMb t ht0.le) 2
  have he := hEb t ht0.le
  dsimp only [lowFrequencyAmplitudeVerticalDensity]
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ ‖lowFrequencyAmplitudeVerticalR ell ν A σ t‖*CM^2*CE :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) he (norm_nonneg _) (by positivity)
    _ = (CM^2*CE)*‖lowFrequencyAmplitudeVerticalR ell ν A σ t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      have hn := norm_nonneg (lowFrequencyAmplitudeVerticalR ell ν A σ t)
      nlinarith) (by positivity)

/-- Actual NIA path-flux tail identity. Its endpoint and integrable
density are derived physical inputs; neither is a caller premise. -/
theorem low_frequency_amplitude_actual_vertical_G_tail (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ B : ℝ, 0 ≤ B →
      lowFrequencyAmplitudeVerticalG ell ν A σ B =
        ∫ u in Ioi B, lowFrequencyAmplitudeVerticalDensity ell ν A σ u := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_vertical_system ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_density_integrable ell hell hA hσ] with ν hν hsys hdi B hB
  have hi := hdi.mono_set (Ioi_subset_Ioi hB)
  have hder (u : ℝ) : HasDerivAt (lowFrequencyAmplitudeVerticalG ell ν A σ)
      (-lowFrequencyAmplitudeVerticalDensity ell ν A σ u) u := by
    simpa only [lowFrequencyAmplitudeVerticalDensity,neg_mul] using (hsys u).2.2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hder u) hi.neg
    (low_frequency_amplitude_actual_vertical_G_zero ell hell hA hσ hν)
  rw [integral_neg,zero_sub] at h
  exact (neg_inj.mp h).symm

end RWZ
