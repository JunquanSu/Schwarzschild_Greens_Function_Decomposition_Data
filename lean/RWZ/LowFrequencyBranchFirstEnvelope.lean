import RWZ.LowFrequencyBranchFirstFinite

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory ExteriorJost
open scoped Topology

theorem inverse_square_tail {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => 1/(1+u)^2) (Ioi t) ∧
      (∫ u : ℝ in Ioi t,1/(1+u)^2)=1/(1+t) := by
  have hd (u : ℝ) (hu : u ∈ Ici t) :
      HasDerivAt (fun v : ℝ => -(1+v)⁻¹) (1/(1+u)^2) u := by
    have hn : 1+u ≠ 0 := by have hh : t ≤ u := hu; linarith
    simpa only [zero_add,neg_div,neg_neg,one_div] using
      (((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)).inv hn).neg
  have hp (u : ℝ) (_hu : u ∈ Ioi t) : 0 ≤ 1/(1+u)^2 := by positivity
  have hlim : Tendsto (fun u : ℝ => -(1+u)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hlim,?_⟩
  simpa only [zero_sub,neg_neg,one_div] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim

/-- The SAME actual Jost ratio has a frequency-independent tail gain.
This is derived from its frozen true Volterra identity, not a new
solution assigned to the comparison equation. -/
theorem actual_ratio_tail_gain (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalE ell ν A σ t-1‖ ≤ C/(1+t) := by
  obtain ⟨B,hB,hkernel⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  obtain ⟨D,hD,hres⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨CE,hCE,hE⟩ := low_frequency_amplitude_actual_vertical_uniform_bound ell hell hA hσ
  refine ⟨B*D*CE,by positivity,?_⟩
  filter_upwards [hkernel,hres,hE,
    low_frequency_amplitude_actual_vertical_volterra_equation ell hell hA hσ] with ν hk hr he hEq t ht
  have hw : IntegrableOn (fun u : ℝ => (B*D*CE)/(1+u)^2) (Ioi t) := by
    simpa only [mul_one_div] using (inverse_square_tail ht).1.const_mul (B*D*CE)
  have hb : ∀ᵐ u : ℝ ∂volume.restrict (Ioi t),
      ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u‖ ≤
          (B*D*CE)/(1+u)^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have htu : t ≤ u := hu.le
    have hu0 : 0 ≤ u := ht.trans htu
    have hut : 0 ≤ u-t := sub_nonneg.mpr htu
    have hkb := hk σ hσ t u ht
    rw [max_eq_left (sub_nonneg.mpr htu)] at hkb
    rw [norm_mul,norm_mul]
    calc
      _ ≤ (B*(u-t))*(D/(1+u)^3)*CE :=
        mul_le_mul (mul_le_mul hkb (hr u hu0) (norm_nonneg _) (by positivity))
          (he u hu0) (norm_nonneg _) (by positivity)
      _ ≤ (B*(1+u))*(D/(1+u)^3)*CE :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : u-t ≤ 1+u) hB.le) (by positivity)) hCE.le
      _ = _ := by field_simp [show 1+u ≠ 0 by linarith]; ring
  calc
    _ = ‖∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u‖ := by
      rw [hEq t ht]
      simp only [sub_sub_cancel_left,norm_neg]
    _ ≤ ∫ u in Ioi t,(B*D*CE)/(1+u)^2 := norm_integral_le_of_norm_le hw hb
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [integral_const_mul]
      have hh := (inverse_square_tail ht).2
      simp only [one_div] at hh
      rw [hh]

/-- Inheritance by the actual limiting profile on each physical bank.
This is a limit of the SAME Jost ratios, not a free static ansatz. -/
theorem actual_zero_ratio_tail_gain (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-1‖ ≤ C/(1+t) := by
  obtain ⟨C,hC,he⟩ := actual_ratio_tail_gain ell hell hA hσ
  refine ⟨C,hC,?_⟩
  intro t ht
  apply le_of_tendsto ((low_frequency_amplitude_actual_vertical_ratio_limit ell hell hA hσ ht).sub_const (1:ℂ)).norm
  filter_upwards [he] with ν hν
  exact hν t ht

end RWZ.LowFrequencyBranchFirst
