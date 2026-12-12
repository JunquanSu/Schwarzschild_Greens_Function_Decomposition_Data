import RWZ.SpectralContourRefinementOriginBoundShell

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Automatic FULL origin norm bound for EVERY actual refinement. There
is no caller choice of touching-grid rectangle or physical norm premise. -/
theorem actual_full_named_origin_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ ρ C : ℝ, 0<ρ ∧ 0<C ∧ ∀ {c η : ℝ} (P : ContourPlan ell hell c)
      (Q : Refinement P η), P.ε+2*Q.h<ρ →
        ‖namedOriginCycle P Q.n p T X Y‖≤C*(P.ε+Q.h) := by
  obtain ⟨ρ,C,hρ,hC,hb⟩ := actual_named_origin_cycle_bound p ell hell T X Y
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro c η P Q hs
  obtain ⟨G⟩ := actual_origin_grid_block Q
  exact hb G hs

end RWZ.SpectralContourRefinement
