import RWZ.LowFrequencyAmplitudeBankState

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_actual_first_moment (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      IntegrableOn (fun t : ℝ => (1+t)*‖lowFrequencyAmplitudeAngularR ell s A σ t‖) (Ioi 0)) := by
  obtain ⟨D,hD,he⟩ := low_frequency_amplitude_bank_actual_residual_majorant ell A hA
  apply (low_frequency_amplitude_bank_window_and he (low_frequency_amplitude_bank_actual_regular ell A hA)).mono
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hr := hp.1 σ hσ hd
  have hRg : Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularR ell s A σ (max t 0)) :=
    continuous_const.mul (hp.2 σ hσ hd).2.2.1
  have hi := spherical_sheet_weight_integral.1.const_mul D
  have hg : IntegrableOn (fun t : ℝ => (1+t)*‖lowFrequencyAmplitudeAngularR ell s A σ (max t 0)‖) (Ioi 0) := by
    apply hi.mono' ((continuous_const.add continuous_id).mul hRg.norm).aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have hpos : 0<1+t := by linarith
    have hnorm : ‖lowFrequencyAmplitudeAngularR ell s A σ t‖=
        ‖lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)‖ := by
      rcases hσ with rfl|rfl <;> simp [lowFrequencyAmplitudeAngularR,speed,mul_pow]
    have hrr := hr t ht0.le
    rw [←hnorm] at hrr
    dsimp only [id_eq]
    rw [max_eq_left ht0.le,Real.norm_eq_abs,abs_mul,abs_of_pos hpos,abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ (1+t)*(D/(1+t)^3) := mul_le_mul_of_nonneg_left hrr hpos.le
      _ = D*(1/(1+t)^2) := by field_simp [hpos.ne']; ring
  apply hg.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp only
  rw [max_eq_left (show (0:ℝ)≤t from (show 0<t from ht).le)]

noncomputable def lowFrequencyAmplitudeBankDensity (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeAngularR ell s A σ t*(lowFrequencyAmplitudeAngularM ell s A σ t)^2*
    lowFrequencyAmplitudeAngularE ell s A σ t

theorem low_frequency_amplitude_bank_actual_density_integrable (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      IntegrableOn (lowFrequencyAmplitudeBankDensity ell s A σ) (Ioi 0)) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_first_moment ell A hA)
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_fixed_bounds ell hell A hA)
      (low_frequency_amplitude_bank_actual_state_regular ell hell A hA))).mono
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hi := hp.1 σ hσ hd
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hp.2.1 σ hσ hd
  have hc := hp.2.2 σ hσ hd
  have hM : Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularM ell s A σ (max t 0)) :=
    (low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA).comp
      (continuous_id.max continuous_const)
  have hDg : Continuous (fun t : ℝ => lowFrequencyAmplitudeBankDensity ell s A σ (max t 0)) :=
    (hc.2.2.mul (hM.pow 2)).mul hc.1
  have hdm : AEStronglyMeasurable (lowFrequencyAmplitudeBankDensity ell s A σ) (volume.restrict (Ioi 0)) := by
    apply hDg.aestronglyMeasurable.restrict.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [max_eq_left (show (0:ℝ)≤t from (show 0<t from ht).le)]
  apply (hi.const_mul (CM^2*CE)).mono' hdm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  have hm := pow_le_pow_left₀ (norm_nonneg _) (hMb t ht0.le) 2
  have he := hEb t ht0.le
  dsimp only [lowFrequencyAmplitudeBankDensity]
  rw [norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ ‖lowFrequencyAmplitudeAngularR ell s A σ t‖*CM^2*CE :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) he (norm_nonneg _) (by positivity)
    _ = (CM^2*CE)*‖lowFrequencyAmplitudeAngularR ell s A σ t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (lowFrequencyAmplitudeAngularR ell s A σ t)]) (by positivity)

theorem low_frequency_amplitude_bank_actual_G_tail (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ B : ℝ, 0≤B → lowFrequencyAmplitudeAngularG ell s A σ B=
        ∫ u in Ioi B, lowFrequencyAmplitudeBankDensity ell s A σ u) := by
  filter_upwards [low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_system ell hell A hA)
    (low_frequency_amplitude_bank_actual_density_integrable ell hell A hA),self_mem_nhdsWithin]
    with ν hν hν0 s hsn σ hσ hd B hB
  change 0<ν at hν0
  have hs0 : s ≠ 0 := by intro hz; simp only [hz,norm_zero] at hsn; linarith
  have hp := hν s hsn
  have hsys := hp.1 σ hσ hd
  have hi := (hp.2 σ hσ hd).mono_set (Ioi_subset_Ioi hB)
  have hder (u : ℝ) (hu : u ∈ Ici B) : HasDerivAt (lowFrequencyAmplitudeAngularG ell s A σ)
      (-lowFrequencyAmplitudeBankDensity ell s A σ u) u := by
    simpa only [lowFrequencyAmplitudeBankDensity,neg_mul] using (hsys u (hB.trans hu)).2.2
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder hi.neg
    (low_frequency_amplitude_angular_actual_G_zero ell hell hA hσ hs0 hd)
  rw [integral_neg,zero_sub] at h
  exact (neg_inj.mp h).symm

end RWZ
