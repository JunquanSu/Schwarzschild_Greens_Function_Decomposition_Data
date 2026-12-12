import RWZ.LowFrequencyBranchFirstFarWeights

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def actualErrorIntegrand (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  (lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u)*
    lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u

/-- Genuine nonzero-frequency physical Jost error integrand, not a
formal zero jet. All reference, residual and SAME-Jost amplitude bounds
are discharged from the frozen actual constructions. -/
theorem actual_weighted_error_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C0 C1 L : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t u : ℝ, 0 ≤ t → t ≤ u →
        ‖actualErrorIntegrand ell ν A σ t u‖ ≤ C0*(L+Real.log (1+u))/(1+u)^3+
          C1*ν*(L+Real.log (1+u))/(1+u)^2 := by
  obtain ⟨C0,C1,L,hC0,hC1,hL,hkernel⟩ := actual_kernel_error_bound ell A hA
  obtain ⟨D,hD,hR⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  obtain ⟨E,hE,hJost⟩ := low_frequency_amplitude_actual_vertical_uniform_bound ell hell hA hσ
  refine ⟨C0*D*E,C1*D*E,L+1,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hkernel,hR,hJost] with ν hν hk hr he
  intro t u ht htu
  have hν0 : 0 ≤ ν := le_of_lt hν
  have hu : 0 ≤ u := ht.trans htu
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  have hlogt : 0 ≤ Real.log (1+t) := Real.log_nonneg (by linarith)
  have hlogu : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
  have hcoarse : ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u-freeRayKernel ell (-(ν:ℂ)) A σ t u‖ ≤
      C0*(L+1+Real.log (1+u))+C1*ν*(1+u)*(L+1+Real.log (1+u)) := by
    apply (hk σ hσ t u ht htu).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (by linarith) hC0.le
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by linarith : u-t ≤ 1+u) (mul_nonneg hC1.le hν0)
      · linarith
      · positivity
      · positivity
  unfold actualErrorIntegrand
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (C0*(L+1+Real.log (1+u))+C1*ν*(1+u)*(L+1+Real.log (1+u)))*(D/(1+u)^3)*E :=
      mul_le_mul (mul_le_mul hcoarse (hr u hu) (norm_nonneg _) (by positivity))
        (he u hu) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [show 1+u ≠ 0 by linarith]; ring

theorem actual_error_integrand_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, Continuous (actualErrorIntegrand ell ν A σ t) := by
  filter_upwards [actual_kernel_error_row_continuous ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ] with ν hk hreg
  intro t
  exact ((hk t).mul hreg.2.2.1).mul hreg.1

/-- Actual NONZERO-frequency infinite tail error, including the SAME
canonical Jost ratio. This is an ordinary absolutely integrable error
term, not the undamped Frullani integral and not a zero-jet surrogate. -/
theorem actual_infinite_tail_error (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C0 C1 L : ℝ, 0 < C0 ∧ 0 < C1 ∧ 0 < L ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t T : ℝ, 0 ≤ t → t ≤ T →
        IntegrableOn (actualErrorIntegrand ell ν A σ t) (Ioi T) ∧
        ‖∫ u : ℝ in Ioi T,actualErrorIntegrand ell ν A σ t u‖ ≤
          C0*(L+Real.log (1+T)+1)/(1+T)^2+C1*ν*(L+Real.log (1+T)+1)/(1+T) := by
  obtain ⟨C0,C1,L,hC0,hC1,hL,hbound⟩ := actual_weighted_error_bound ell hell hA hσ
  refine ⟨C0,C1,L,hC0,hC1,hL,?_⟩
  filter_upwards [self_mem_nhdsWithin,hbound,actual_error_integrand_continuous ell hell hA hσ] with ν hν hb hc
  intro t T ht htT
  have hν0 : 0 ≤ ν := le_of_lt hν
  have hT : 0 ≤ T := ht.trans htT
  have hs := log_weight_square_tail hL.le hT
  have hq := log_weight_cube_tail hL.le hT
  let W := fun u : ℝ => C0*((L+Real.log (1+u))/(1+u)^3)+(C1*ν)*((L+Real.log (1+u))/(1+u)^2)
  have hw : IntegrableOn W (Ioi T) := (hq.1.const_mul C0).add (hs.1.const_mul (C1*ν))
  have hle : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T), ‖actualErrorIntegrand ell ν A σ t u‖ ≤ W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := hb t u ht (htT.trans hu.le)
    convert h using 1
    dsimp only [W]
    ring
  have hi := hw.mono' (hc t).aestronglyMeasurable.restrict hle
  refine ⟨hi,(norm_integral_le_of_norm_le hw hle).trans ?_⟩
  change (∫ u : ℝ in Ioi T,C0*((L+Real.log (1+u))/(1+u)^3)+(C1*ν)*((L+Real.log (1+u))/(1+u)^2)) ≤ _
  rw [MeasureTheory.integral_add (hq.1.const_mul C0) (hs.1.const_mul (C1*ν)),
    MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,hs.2]
  have hh := mul_le_mul_of_nonneg_left hq.2 hC0.le
  exact (add_le_add_right hh _).trans_eq (by ring)

end RWZ.LowFrequencyBranchFirst.Far
