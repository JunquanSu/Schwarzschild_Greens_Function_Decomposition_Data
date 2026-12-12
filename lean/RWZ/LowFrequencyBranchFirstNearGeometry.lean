import RWZ.LowFrequencyBranchFirstNearPolynomial

namespace RWZ.LowFrequencyBranchFirst.Near
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- A quantitative automatic complex-frequency disk along the entire
finite ray segment. Its radius shrinks like (1+u)^-1. Polynomial and
radial bounds are derived, not assumptions on the physical solution. -/
theorem actual_near_disk_data (ell : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ r c C m M : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c ∧ 0 < C ∧ 0 < m ∧ 0 < M ∧
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ u : ℝ, 0 ≤ u → ∀ s : ℂ, ‖s‖ ≤ r/(1+u) →
        ∀ a ∈ Icc (0:ℝ) u,
          c*(1+a) ≤ ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ a)‖ ∧
          ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ a)‖ ≤ C*(1+a) ∧
          m ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval
            (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))‖ ∧
          ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval
            (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))‖ ≤ M ∧
          ‖((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval
            (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))‖ ≤ M := by
  obtain ⟨δ,m,M,hδ,hm,hM,hpoly⟩ := actual_polynomial_near_bounds ell
  obtain ⟨c,C,hc,hC,hrad⟩ := spherical_sheet_actual_radial_comparable A hA
  let r := min (δ/C) 1
  have hr : 0 < r := lt_min (div_pos hδ hC) (by norm_num)
  refine ⟨r,c,C,m,M,hr,min_le_right _ _,hc,hC,hm,hM,?_⟩
  intro σ hσ u hu s hs a ha
  have hline : (exteriorRayPoint A 0 σ a).re=A := by simp [exterior_ray_re]
  have him : |(exteriorRayPoint A 0 σ a).im|=a := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg ha.1]
  have hg := hrad _ hline
  rw [him] at hg
  have hscaled : ‖s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a)‖ ≤ δ := by
    rw [norm_mul]
    calc
      _ ≤ (r/(1+u))*(C*(1+a)) := mul_le_mul hs hg.2 (norm_nonneg _) (by positivity)
      _ ≤ (r/(1+u))*(C*(1+u)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left ha.2 1) hC.le) (by positivity)
      _ = r*C := by field_simp [show 1+u ≠ 0 by linarith];ring
      _ ≤ δ := (le_div_iff₀ hC).mp (min_le_left _ _)
  exact ⟨hg.1,hg.2,hpoly _ hscaled⟩

end RWZ.LowFrequencyBranchFirst.Near
