import RWZ.LowFrequencyAmplitudeBankControl

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_actual_terminal_bound (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → ∃ D : ℝ, 0<D ∧ ∀ B : ℝ, t≤B →
        ‖lowFrequencyAmplitudeAngularG ell s A σ B*
          (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)‖ ≤
            ∫ u in Ioi B, D*u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖) := by
  obtain ⟨T,hT,heT⟩ := low_frequency_amplitude_bank_actual_terminal_kernel ell hell A hA
  apply (low_frequency_amplitude_bank_window_and heT
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_G_tail ell hell A hA)
      (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_density_integrable ell hell A hA)
        (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_fixed_bounds ell hell A hA)
          (low_frequency_amplitude_bank_actual_moment_integrable ell A hA))))).mono
  intro ν hν s hsn σ hσ hd t ht
  have hp := hν s hsn
  have hterminal := hp.1 σ hσ hd
  have htail := hp.2.1 σ hσ hd
  have hdi := hp.2.2.1 σ hσ hd
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hp.2.2.2.1 σ hσ hd
  have hmi := hp.2.2.2.2 σ hσ hd
  refine ⟨T*CE,mul_pos hT hCE,?_⟩
  intro B htB
  have hB := ht.trans htB
  let P := lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t
  have hi := (hdi.mono_set (Ioi_subset_Ioi hB)).mul_const P
  have hupper : IntegrableOn (fun u => (T*CE)*u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖) (Ioi B) := by
    simpa only [mul_assoc] using (hmi.mono_set (Ioi_subset_Ioi hB)).const_mul (T*CE)
  rw [htail B hB,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae hi.norm hupper
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hBu : B≤u := (show B<u from hu).le
  have hu0 := hB.trans hBu
  have htemp := hterminal t B u ht htB hBu
  have he := hEb u hu0
  have hid : lowFrequencyAmplitudeBankDensity ell s A σ u*P=
      lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u*
        (P*(lowFrequencyAmplitudeAngularM ell s A σ u)^2) := by
    dsimp [lowFrequencyAmplitudeBankDensity]
    ring
  rw [hid,norm_mul,norm_mul]
  calc
    _ ≤ ‖lowFrequencyAmplitudeAngularR ell s A σ u‖*CE*(T*u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (norm_nonneg _)) htemp (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Actual terminal removal for the whole compatible bank, including its
nondamped boundary. No angular amplitude/terminal estimate is a premise. -/
theorem low_frequency_amplitude_bank_actual_terminal_zero (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → Tendsto (fun B => lowFrequencyAmplitudeAngularG ell s A σ B*
        (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)) atTop (𝓝 0)) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_terminal_bound ell hell A hA)
    (low_frequency_amplitude_bank_actual_moment_integrable ell A hA)).mono
  intro ν hν s hsn σ hσ hd t ht
  have hp := hν s hsn
  obtain ⟨D,hD,hB⟩ := hp.1 σ hσ hd t ht
  have hmi := hp.2 σ hσ hd
  have hi : IntegrableOn (fun u => D*u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖) (Ioi 0) := by
    simpa only [mul_assoc] using hmi.const_mul D
  have htail := low_frequency_amplitude_l1_tail_zero hi
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun B => norm_nonneg
    (lowFrequencyAmplitudeAngularG ell s A σ B*
      (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)))) _ htail
  filter_upwards [eventually_ge_atTop t] with B htB
  exact hB B htB

end RWZ
