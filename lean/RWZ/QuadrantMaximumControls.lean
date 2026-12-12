import RWZ.QuadrantMaximumCircle

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem quadrant_barrier_lower_axis_sign : ((1-Complex.I)/(-Complex.I)).re=1 := by norm_num [Complex.div_re,Complex.normSq_apply]
theorem quadrant_barrier_real_axis_sign : ((1-Complex.I)/(1:ℂ)).re=1 := by norm_num [Complex.div_re,Complex.normSq_apply]
theorem quadrant_outer_barrier_lower_axis_sign : ((1+Complex.I)*(-Complex.I)).re=1 := by norm_num [Complex.div_re,Complex.normSq_apply]

theorem quadrant_wrong_reciprocal_sign_rejected : ((1+Complex.I)/(-Complex.I)).re<0 := by norm_num [Complex.div_re,Complex.normSq_apply]
theorem quadrant_wrong_linear_sign_rejected : ((1-Complex.I)*(-Complex.I)).re<0 := by norm_num [Complex.div_re,Complex.normSq_apply]

/-- An actual high-frequency rate, not a model assigned to the coefficient. -/
theorem quadrant_actual_RW2_rate :
    ∃ R0 C : ℝ, 1≤R0 ∧ 0<C ∧ ∀ k : ℂ, 0≤k.re → k.im≤0 → R0≤‖k‖ →
      ‖RegularizedIncidenceQuadrant.error .axial 2 (by decide) k‖≤C/(‖k‖^(1/3:ℝ)) :=
  actual_RW_quadrant_rate 2 (by decide)

/-- Includes the NIA endpoint and every sufficiently large common radius. -/
theorem quadrant_actual_RW7_circle :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℂ, 0≤k.re → k.im≤0 → ‖k‖=goodRadius n →
      1/4≤‖PhysicalIncidence.Ainc .axial 7 (by decide) 1 (-Complex.I*k)‖ ∧
      PhysicalIncidence.Ainc .axial 7 (by decide) 1 (-Complex.I*k)≠0 ∧
      ‖(PhysicalIncidence.Ainc .axial 7 (by decide) 1 (-Complex.I*k))⁻¹‖≤4 :=
  actual_RW_good_circle_separation 7 (by decide)

end RWZ
