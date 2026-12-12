import RWZ.LowFrequencyBranchFirstNearResidual

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

noncomputable def interaction (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  Frequency.finiteKernel ell s A σ t u*
    ((speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u))

/-- Genuine complex-frequency disk bound for the SAME finite true-kernel
interaction. The radius is derived and proportional to (1+u)^-1; the
interaction bound is proportional to (1+u)^-2. -/
theorem actual_near_interaction_bound (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ u : ℝ, 0 ≤ u → ∀ s : ℂ, ‖s‖ ≤ r/(1+u) → ∀ t ∈ Icc (0:ℝ) u,
        ‖interaction ell s A σ t u‖ ≤ C/(1+u)^2 := by
  obtain ⟨r1,B,hr1,hB,hM⟩ := actual_near_reference_bound ell hA
  obtain ⟨r2,D,hr2,hD,hR⟩ := actual_near_residual_bound ell hA
  refine ⟨min r1 r2,B^2*D,lt_min hr1 hr2,by positivity,?_⟩
  intro σ hσ u hu s hs t ht
  have hs1 : ‖s‖ ≤ r1/(1+u) := hs.trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs2 : ‖s‖ ≤ r2/(1+u) := hs.trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by linarith))
  have hK : ‖Frequency.finiteKernel ell s A σ t u‖ ≤ B^2*(u-t) := by
    have hb : ∀ a ∈ Ι t u,
        ‖(lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ a))^2‖ ≤ B^2 := by
      intro a ha
      rw [uIoc_of_le ht.2] at ha
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM σ hσ u hu s hs1 a ⟨ht.1.trans ha.1.le,ha.2⟩).2 2
    simpa only [Frequency.finiteKernel,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [interaction,norm_mul]
  calc
    _ ≤ (B^2*(u-t))*(D/(1+u)^3) := mul_le_mul hK (hR σ hσ u hu s hs2) (norm_nonneg _)
      (mul_nonneg (sq_nonneg B) (sub_nonneg.mpr ht.2))
    _ ≤ (B^2*(1+u))*(D/(1+u)^3) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (sq_nonneg B)) (by positivity)
    _ = _ := by field_simp [show 1+u ≠ 0 by linarith];ring

end RWZ.LowFrequencyBranchFirst.Near
