import RWZ.LowFrequencyAmplitudeBankTerminal

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_bank_actual_comparison_integrable (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → IntegrableOn (fun u => lowFrequencyAmplitudeAngularKernel ell s A σ t u*
        lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u) (Ioi t)) := by
  obtain ⟨K,hK,heK⟩ := low_frequency_amplitude_bank_actual_kernel_bound ell A hA
  apply (low_frequency_amplitude_bank_window_and heK
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_moment_integrable ell A hA)
      (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_fixed_bounds ell hell A hA)
        (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_state_regular ell hell A hA)
          (low_frequency_amplitude_bank_actual_kernel_regular ell A hA))))).mono
  intro ν hν s hsn σ hσ hd t ht
  have hp := hν s hsn
  have hk := hp.1 σ hσ hd
  have hmi := hp.2.1 σ hσ hd
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hp.2.2.1 σ hσ hd
  have hc := hp.2.2.2.1 σ hσ hd
  have hkc := (hp.2.2.2.2 σ hσ hd).1 t ht
  have hi : IntegrableOn (fun u => (K*CE)*(u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖)) (Ioi t) :=
    (hmi.mono_set (Ioi_subset_Ioi ht)).const_mul (K*CE)
  have hg : Continuous (fun u : ℝ => lowFrequencyAmplitudeAngularKernel ell s A σ t u*
      lowFrequencyAmplitudeAngularR ell s A σ (max u 0)*lowFrequencyAmplitudeAngularE ell s A σ (max u 0)) :=
    (hkc.mul hc.2.2).mul hc.1
  have hm : AEStronglyMeasurable (fun u => lowFrequencyAmplitudeAngularKernel ell s A σ t u*
      lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u) (volume.restrict (Ioi t)) := by
    apply hg.aestronglyMeasurable.restrict.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp only [max_eq_left (ht.trans (show t<u from hu).le)]
  apply hi.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have htu : t≤u := (show t<u from hu).le
  have hu0 := ht.trans htu
  have hut : 0≤u-t := sub_nonneg.mpr htu
  have hkb := (hk t u ht).1
  rw [max_eq_left hut] at hkb
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (K*(u-t))*‖lowFrequencyAmplitudeAngularR ell s A σ u‖*CE :=
      mul_le_mul (mul_le_mul_of_nonneg_right hkb (norm_nonneg _)) (hEb u hu0) (norm_nonneg _) (by positivity)
    _ ≤ (K*CE)*(u*‖lowFrequencyAmplitudeAngularR ell s A σ u‖) := by
      nlinarith [mul_le_mul_of_nonneg_left (show u-t≤u by linarith)
        (show 0≤K*CE*‖lowFrequencyAmplitudeAngularR ell s A σ u‖ by positivity)]

/-- The SAME actual selected UP ratio satisfies the true infinite Volterra
equation over ALL small angular directions in each compatible bank.
Actual units, Bochner L1 and terminal removal are derived conclusions. -/
theorem low_frequency_amplitude_bank_actual_volterra_equation (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeAngularE ell s A σ t=1-
        ∫ u in Ioi t, lowFrequencyAmplitudeAngularKernel ell s A σ t u*
          lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u) := by
  filter_upwards [low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_comparison_integrable ell hell A hA)
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_terminal_zero ell hell A hA)
      (low_frequency_amplitude_bank_actual_finite_identity ell hell A hA)),self_mem_nhdsWithin]
    with ν hν hν0 s hsn σ hσ hd t ht0
  change 0<ν at hν0
  have hs0 : s ≠ 0 := by intro hz; simp only [hz,norm_zero] at hsn; linarith
  have hp := hν s hsn
  have hi := hp.1 σ hσ hd
  have ht := hp.2.1 σ hσ hd
  have hf := hp.2.2 σ hσ hd
  have hu := low_frequency_amplitude_angular_actual_E_unit ell hell hA hσ hs0 hd
  have hL := (hu.sub (ht t ht0)).sub_const (lowFrequencyAmplitudeAngularE ell s A σ t)
  simp only [sub_zero] at hL
  have heq : (fun B => lowFrequencyAmplitudeAngularE ell s A σ B-
      lowFrequencyAmplitudeAngularG ell s A σ B*
        (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)-
      lowFrequencyAmplitudeAngularE ell s A σ t) =ᶠ[atTop]
      (fun B => ∫ u in t..B, lowFrequencyAmplitudeAngularKernel ell s A σ t u*
        lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u) := by
    filter_upwards [eventually_ge_atTop t] with B htB
    exact hf t B ht0 htB
  have hR := intervalIntegral_tendsto_integral_Ioi t (hi t ht0) tendsto_id
  have hEq := tendsto_nhds_unique (hL.congr' heq) hR
  linear_combination -hEq

end RWZ
