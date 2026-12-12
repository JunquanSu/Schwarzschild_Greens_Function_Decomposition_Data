import RWZ.LowFrequencyBranchFirstNearReference

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- The actual residual is inverse-cube bounded on a genuine COMPLEX
frequency disk, with automatic constants. This is stronger than the
frozen NIA-only real-parameter bound. -/
theorem actual_near_residual_bound (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      ∀ u : ℝ, 0 ≤ u → ∀ s : ℂ, ‖s‖ ≤ r/(1+u) →
        ‖(speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u)‖ ≤ D/(1+u)^3 := by
  obtain ⟨r,c,C,m,M,hr,_hr1,hc,_hC,hm,hM,hdata⟩ := actual_near_disk_data ell hA
  refine ⟨r,(1+1/c)*(M/m)/c^3,hr,by positivity,?_⟩
  intro σ hσ u hu s hs
  have hg := hdata σ hσ u hu s hs u ⟨hu,le_rfl⟩
  let ρ := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hρ : 0 < ‖ρ‖ := (by positivity : 0 < c*(1+u)).trans_le hg.1
  have hρc : c ≤ ‖ρ‖ := by
    have hh : c ≤ c*(1+u) := le_mul_of_one_le_right hc.le (by linarith)
    exact hh.trans hg.1
  have hF : ‖lowFrequencyAmplitudeF ρ‖ ≤ 1+1/c := by
    unfold lowFrequencyAmplitudeF
    calc
      _ ≤ 1+1/‖ρ‖ := by simpa only [norm_one,norm_div] using norm_sub_le (1:ℂ) (1/ρ)
      _ ≤ _ := add_le_add_left (one_div_le_one_div_of_le hc hρc) 1
  have hratio : ‖lowFrequencyAmplitudeResidualRatio ell (s*ρ)‖ ≤ M/m := by
    unfold lowFrequencyAmplitudeResidualRatio
    rw [norm_div]
    exact div_le_div₀ hM.le hg.2.2.2.2 hm hg.2.2.1
  have hspeed : ‖speed σ‖=1 := by
    rcases hσ with rfl|rfl <;> simp [speed,norm_mul]
  rw [norm_mul,norm_pow,hspeed,one_pow,one_mul]
  change ‖lowFrequencyAmplitudeF ρ/ρ^3*lowFrequencyAmplitudeResidualRatio ell (s*ρ)‖ ≤ _
  rw [norm_mul,norm_div,norm_pow]
  calc
    _ ≤ ((1+1/c)/(c*(1+u))^3)*(M/m) := mul_le_mul
      (div_le_div₀ (by positivity) hF (by positivity) (pow_le_pow_left₀ (by positivity) hg.1 3))
      hratio (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hc.ne',show 1+u ≠ 0 by linarith];ring

end RWZ.LowFrequencyBranchFirst.Near
