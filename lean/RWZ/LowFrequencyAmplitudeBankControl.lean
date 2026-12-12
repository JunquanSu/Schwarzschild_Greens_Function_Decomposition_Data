import RWZ.LowFrequencyAmplitudeBankFinite

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_actual_moment_integrable (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      IntegrableOn (fun u : ℝ => u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖) (Ioi 0)) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_first_moment ell A hA)
    (low_frequency_amplitude_bank_actual_regular ell A hA)).mono
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hi := hp.1 σ hσ hd
  have hc : Continuous (fun u : ℝ => lowFrequencyAmplitudeAngularR ell s A σ (max u 0)) :=
    continuous_const.mul (hp.2 σ hσ hd).2.2.1
  have hg : IntegrableOn (fun u : ℝ => u*‖lowFrequencyAmplitudeAngularR ell s A σ (max u 0)‖) (Ioi 0) := by
    apply hi.mono' ((continuous_id.mul hc.norm).aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0<u := hu
    dsimp only [id_eq]
    rw [max_eq_left hu0.le,Real.norm_eq_abs,abs_mul,abs_of_pos hu0,abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (lowFrequencyAmplitudeAngularR ell s A σ u)]
  apply hg.congr_fun _ measurableSet_Ioi
  intro u hu
  simp only [max_eq_left (show 0≤u from (show 0<u from hu).le)]

theorem low_frequency_amplitude_bank_actual_terminal_kernel (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    ∃ T : ℝ, 0<T ∧ LowFrequencyAmplitudeBankEventually (fun s =>
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re → ∀ t B u : ℝ, 0≤t → t≤B → B≤u →
        ‖(lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)*
          (lowFrequencyAmplitudeAngularM ell s A σ u)^2‖ ≤ T*u) := by
  obtain ⟨C,hC,heC⟩ := low_frequency_amplitude_bank_actual_reference_ratio ell A hA
  obtain ⟨K,hK,heK⟩ := low_frequency_amplitude_bank_actual_kernel_bound ell A hA
  have he := low_frequency_amplitude_bank_window_and heC (low_frequency_amplitude_bank_window_and heK
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_system ell hell A hA)
      (low_frequency_amplitude_bank_actual_kernel_primitive ell A hA)))
  refine ⟨K*C^2,mul_pos hK (pow_pos hC 2),he.mono ?_⟩
  intro ν hν s hsn σ hσ hd t B u ht htB hBu
  have hp := hν s hsn
  have hratio := hp.1 σ hσ hd
  have hkernel := hp.2.1 σ hσ hd
  have hsys := hp.2.2.1 σ hσ hd
  have hprimitive := hp.2.2.2 σ hσ hd
  have hB := ht.trans htB
  have hn := (hsys B hB).1
  have heq : (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)*
      (lowFrequencyAmplitudeAngularM ell s A σ u)^2=
      lowFrequencyAmplitudeAngularKernel ell s A σ t B*
        (lowFrequencyAmplitudeAngularM ell s A σ u/lowFrequencyAmplitudeAngularM ell s A σ B)^2 := by
    rw [hprimitive t ht B,max_eq_right htB]
    dsimp only [lowFrequencyAmplitudeAngularM] at hn ⊢
    field_simp [hn]
    ring
  rw [heq,norm_mul,norm_pow]
  have hk := (hkernel t B ht).1
  rw [max_eq_left (sub_nonneg.mpr htB)] at hk
  have hr := pow_le_pow_left₀ (norm_nonneg _) (hratio B u hB hBu) 2
  have hBt : 0≤B-t := sub_nonneg.mpr htB
  calc
    _ ≤ (K*(B-t))*C^2 := mul_le_mul hk hr (by positivity) (by positivity)
    _ ≤ (K*C^2)*u := by
      have h := mul_le_mul_of_nonneg_left (show B-t≤u by linarith) (show 0≤K*C^2 by positivity)
      nlinarith

end RWZ
