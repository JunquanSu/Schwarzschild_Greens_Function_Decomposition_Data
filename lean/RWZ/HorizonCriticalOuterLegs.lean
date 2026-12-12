import RWZ.HorizonCriticalOuterLegsComposition

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Production import facade. Actual periodic physical outer-leg error
for every initial vector, uniformly in both state rows through the max norm.
There is no potential, mass, seed or matching error premise. -/
theorem horizon_critical_outer_legs_actual_action_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+1/Real.sqrt R) → ∀ T : ℝ,
      0 ≤ T → T ≤ Real.pi-1/Real.sqrt R → ∀ v : RadialState,
      ‖horizonCriticalOuterLegFlow p ell (1/R) α s T v-
          horizonCriticalOuterLegFree s T v‖ ≤ (C/Real.sqrt R)*‖v‖ := by
  obtain ⟨C,hC,hb⟩ := horizon_critical_outer_legs_actual_operator_error p ell hell a ha
  refine ⟨C,hC,?_⟩
  intro R α s hR hs hα T hT hTlen v
  exact ((horizonCriticalOuterLegFlow p ell (1/R) α s T-
      horizonCriticalOuterLegFree s T).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb R α s hR hs hα T hT hTlen) (norm_nonneg v))

end RWZ
