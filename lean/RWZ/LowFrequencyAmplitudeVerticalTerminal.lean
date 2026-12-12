import RWZ.LowFrequencyAmplitudeVerticalControl

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Actual terminal error bounded by the tail of the derived physical
first moment. Its coefficient is allowed to depend on the fixed nu. -/
theorem low_frequency_amplitude_actual_vertical_terminal_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → ∃ D : ℝ, 0 < D ∧
      ∀ B : ℝ, t ≤ B →
        ‖lowFrequencyAmplitudeVerticalG ell ν A σ B*
          (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)‖ ≤
          ∫ u in Ioi B, D*u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖ := by
  obtain ⟨T,hT,hTerminal⟩ := low_frequency_amplitude_actual_vertical_terminal_kernel ell hell hA hσ
  filter_upwards [hTerminal,low_frequency_amplitude_actual_vertical_G_tail ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_density_integrable ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_bounds ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_moment_integrable ell hell hA hσ]
    with ν hterminal htail hdi hb hmi t ht
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hb
  refine ⟨T*CE,mul_pos hT hCE,?_⟩
  intro B htB
  have hB := ht.trans htB
  let P := lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t
  have hi := (hdi.mono_set (Ioi_subset_Ioi hB)).mul_const P
  have hupper : IntegrableOn (fun u => (T*CE)*u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖) (Ioi B) := by
    simpa only [mul_assoc] using (hmi.mono_set (Ioi_subset_Ioi hB)).const_mul (T*CE)
  rw [htail B hB,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae hi.norm hupper
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hBu : B ≤ u := (show B < u from hu).le
  have hu0 := hB.trans hBu
  have htemp := hterminal t B u ht htB hBu
  have he := hEb u hu0
  have hid : lowFrequencyAmplitudeVerticalDensity ell ν A σ u*P =
      lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u*
        (P*(lowFrequencyAmplitudeVerticalM ell ν A σ u)^2) := by
    dsimp [lowFrequencyAmplitudeVerticalDensity]
    ring
  rw [hid,norm_mul,norm_mul]
  calc
    _ ≤ ‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖*CE*(T*u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) htemp (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Actual terminal-flux removal on BOTH NIA banks. The first-moment
tail is physical and integrable; no terminal limit is supplied as a premise. -/
theorem low_frequency_amplitude_actual_vertical_terminal_zero (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun B => lowFrequencyAmplitudeVerticalG ell ν A σ B*
        (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t))
        atTop (𝓝 0) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_terminal_bound ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_moment_integrable ell hell hA hσ]
    with ν hbound hmi t ht
  obtain ⟨D,hD,hB⟩ := hbound t ht
  have hi : IntegrableOn (fun u => D*u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖) (Ioi 0) := by
    simpa only [mul_assoc] using hmi.const_mul D
  have htail := low_frequency_amplitude_l1_tail_zero hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun B => norm_nonneg
    (lowFrequencyAmplitudeVerticalG ell ν A σ B*
      (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t))))
    _ htail
  filter_upwards [eventually_ge_atTop t] with B htB
  exact hB B htB

end RWZ
