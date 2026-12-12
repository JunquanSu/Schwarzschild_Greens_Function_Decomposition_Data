import RWZ.LowFrequencyAmplitudeActualTail

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_perturbation_moment_integrable (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) :
    IntegrableOn (fun Y => Y*‖lowFrequencyAmplitudePerturbation ell s Y‖) (Ioi 0) := by
  have hc := continuous_id.mul (low_frequency_amplitude_perturbation_continuous ell hs).norm
  apply ((low_frequency_amplitude_residual_first_moment (a:=0) le_rfl).const_mul
    (2*lowFrequencyAmplitudeResidualConstant ell)).mono' hc.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  dsimp only [id_eq]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hY.le (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (low_frequency_amplitude_perturbation_bound ell hs Y) hY.le).trans_eq (by ring)

/-- A genuine L1 right-tail limit, with no pointwise rate assumed. -/
theorem low_frequency_amplitude_l1_tail_zero {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0)) :
    Tendsto (fun B : ℝ => ∫ Y in Ioi B, G Y) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℝ => ∫ Y in Ioi (0:ℝ), (Ioi B).indicator G Y) atTop (𝓝 0) := by
    have hd := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
      (F:=fun B Y : ℝ => (Ioi B).indicator G Y) (f:=fun _ => (0:ℝ)) (fun Y => ‖G Y‖)
      (Eventually.of_forall (fun B => hG.aestronglyMeasurable.indicator measurableSet_Ioi))
      (Eventually.of_forall (fun B => Eventually.of_forall (fun Y => norm_indicator_le_norm_self _ _))) hG.norm
      (Eventually.of_forall (fun Y => by
        have he : ∀ᶠ B : ℝ in atTop, (Ioi B).indicator G Y = 0 := by
          filter_upwards [eventually_ge_atTop Y] with B hBY
          exact Set.indicator_of_not_mem (not_lt_of_ge hBY) G
        exact tendsto_const_nhds.congr' (he.mono (fun _ h => h.symm))))
    simpa only [integral_zero] using hd
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (Ioi_subset_Ioi hB)]

/-- Actual terminal flux error bounded by a tail with a derived, frequency-
dependent coefficient. This is not a low-frequency matching estimate. -/
theorem low_frequency_amplitude_actual_terminal_bound (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {X : ℝ} (hX : 0 ≤ X) :
    ∃ A : ℝ, 0 < A ∧ ∀ B, X ≤ B →
      ‖lowFrequencyAmplitudeActualFlux ell σ s B*
        (lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)‖ ≤
        ∫ Y in Ioi B, (16*A)*Y*‖lowFrequencyAmplitudePerturbation ell s Y‖ := by
  obtain ⟨A,hA,hAb⟩ := low_frequency_amplitude_actual_ratio_bounded ell hell hσ hs hs0 hd
  refine ⟨A,hA,?_⟩
  intro B hXB
  have hB : 0 ≤ B := hX.trans hXB
  have hi := low_frequency_amplitude_actual_density_integrable ell hell hσ hs hs0 hd hB
  have hGi0 : IntegrableOn (fun Y => (16*A)*(Y*‖lowFrequencyAmplitudePerturbation ell s Y‖)) (Ioi 0) :=
    (low_frequency_amplitude_perturbation_moment_integrable ell hs).const_mul (16*A)
  have hGi := hGi0.mono_set (Ioi_subset_Ioi hB)
  rw [low_frequency_amplitude_actual_flux_tail ell hell hσ hs hs0 hd hB,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (hi.mul_const _).norm
    (by simpa only [mul_assoc] using hGi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with Y hY
  have hY0 : 0 ≤ Y := hB.trans hY.le
  calc
    _ = ‖lowFrequencyAmplitudePerturbation ell s Y‖*
        ‖(lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)*
          (lowFrequencyAmplitudeReference ell s Y)^2‖*‖lowFrequencyAmplitudeActualRatio ell σ s Y‖ := by
      dsimp only [lowFrequencyAmplitudeActualDensity]
      simp only [norm_mul]
      ring
    _ ≤ ‖lowFrequencyAmplitudePerturbation ell s Y‖*(16*Y)*A :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (low_frequency_amplitude_terminal_kernel_bound ell hs hX hXB hY.le) (norm_nonneg _))
        (hAb Y hY0) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem low_frequency_amplitude_actual_terminal_zero (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) {X : ℝ} (hX : 0 ≤ X) :
    Tendsto (fun B => lowFrequencyAmplitudeActualFlux ell σ s B*
      (lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hAb⟩ := low_frequency_amplitude_actual_terminal_bound ell hell hσ hs hs0 hd hX
  have hGi := (low_frequency_amplitude_perturbation_moment_integrable ell hs).const_mul (16*A)
  have ht := low_frequency_amplitude_l1_tail_zero hGi
  have hn := squeeze_zero' (Eventually.of_forall (fun B => norm_nonneg
    (lowFrequencyAmplitudeActualFlux ell σ s B*(lowFrequencyAmplitudePrimitive ell s B-lowFrequencyAmplitudePrimitive ell s X))))
    (by filter_upwards [eventually_ge_atTop X] with B hXB; simpa only [mul_assoc] using hAb B hXB) ht
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hn

end RWZ
