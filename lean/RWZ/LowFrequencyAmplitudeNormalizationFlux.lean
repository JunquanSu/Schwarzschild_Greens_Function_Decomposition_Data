import RWZ.LowFrequencyAmplitudeNormalizationPowerTail

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Sharp decay of the ACTUAL-derived zero-frequency path flux on either
vertical bank. The physical density and its power majorant are derived. -/
theorem low_frequency_amplitude_normalization_zero_flux_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalZeroG ell A σ t‖ ≤ C/(1+t)^(2*ell+2) := by
  obtain ⟨D,hD,hb⟩ := low_frequency_amplitude_normalization_zero_density_bound ell hell hA hσ
  have hn : 0 < (2*ell+2:ℝ) := by positivity
  refine ⟨D/(2*ell+2:ℝ),div_pos hD hn,fun t ht => ?_⟩
  have hd : IntegrableOn (lowFrequencyAmplitudeVerticalZeroDensity ell A σ) (Ioi t) :=
    (low_frequency_amplitude_zero_density_integrable ell hell hA hσ).mono_set (Ioi_subset_Ioi ht)
  have hp := low_frequency_amplitude_inverse_power_tail (2*ell+1) ht
  have hi : IntegrableOn (fun u : ℝ => D/(1+u)^(2*ell+3)) (Ioi t) := by
    simpa only [Nat.add_assoc,mul_one_div] using hp.1.const_mul D
  unfold lowFrequencyAmplitudeVerticalZeroG
  calc
    _ ≤ ∫ u in Ioi t,‖lowFrequencyAmplitudeVerticalZeroDensity ell A σ u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ in Ioi t,D/(1+u)^(2*ell+3) := by
      apply integral_mono_ae hd.norm hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hb u (ht.trans hu.le)
    _ = _ := by
      simp_rw [←mul_one_div D]
      rw [integral_const_mul]
      simp only [Nat.add_assoc] at hp
      rw [hp.2]
      have hncast : (((2*ell+1:ℕ):ℝ)+1)=(2*ell+2:ℝ) := by push_cast; ring
      rw [hncast]
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring

/-- The precise flux term needed by the second Wronskian disappears:
rho^(2ell+1) times the actual zero path flux tends to zero. -/
theorem low_frequency_amplitude_normalization_weighted_flux_zero (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t => (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^(2*ell+1)*
      lowFrequencyAmplitudeVerticalZeroG ell A σ t) atTop (𝓝 0) := by
  obtain ⟨c,C,hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  obtain ⟨D,hD,hflux⟩ := low_frequency_amplitude_normalization_zero_flux_bound ell hell hA hσ
  have hlim : Tendsto (fun t : ℝ => (C^(2*ell+1)*D)/(1+t)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)).const_mul (C^(2*ell+1)*D)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hp : 0 < 1+t := by linarith
  have hg := (hgeom (SphericalSheetComparison.line A σ t) (SphericalSheetComparison.line_re _ _ _)).2
  rw [SphericalSheetComparison.line_abs_im A hσ ht,←low_frequency_amplitude_vertical_line_dictionary] at hg
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (C*(1+t))^(2*ell+1)*(D/(1+t)^(2*ell+2)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg _) (hflux t ht) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_pow,show 2*ell+2=(2*ell+1)+1 by omega,pow_succ]
      field_simp [hp.ne']
      simp only [pow_succ]
      ring

end RWZ
