import RWZ.SpectralContourCompletionLatticeGerm

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology

/-- Every positive non-AS Matsubara hole has zero actual full bank
circle integral at every sufficiently small positive radius. The filled
analytic quotient is used only to prove the integral of the original
punctured physical integrand. Its raw center is never declared analytic. -/
theorem actual_nonAS_lattice_circles (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N)
    (hAS : N≠removableASIndex ell) (T X Y : ℝ) :
    ∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      CircleIntegrable (ActualFiniteSpectralContour.integrand p ell hell σ T X Y) (latticeK N) r ∧
      (∮ k in C(latticeK N,r),ActualFiniteSpectralContour.integrand p ell hell σ T X Y k)=0 := by
  obtain ⟨ha,he⟩ := actual_nonAS_lattice_chart p ell hell hσ hN hAS T X Y
  exact regular_circle_from_extension ha he

/-- Finite-angle pieces of the same analytic bank chart. The final
two-bank consumer restricts these to their genuine right/left physical
semicircles. Outside that side this statement is about the fixed chart,
not an identification with the opposite physical bank. Nonlattice
ordinary full-W zeros are outside this statement. -/
theorem actual_nonAS_lattice_arcs (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {N : ℕ} (hN : 0<N)
    (hAS : N≠removableASIndex ell) (T X Y u v : ℝ) :
    (∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      IntervalIntegrable (fun θ => deriv (circleMap (latticeK N) r) θ •
        ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (latticeK N) r θ)) volume u v) ∧
    Tendsto (fun r : ℝ => ∫ θ in u..v,deriv (circleMap (latticeK N) r) θ •
      ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (latticeK N) r θ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ha,he⟩ := actual_nonAS_lattice_chart p ell hell hσ hN hAS T X Y
  exact regular_arc_from_extension ha he u v

end RWZ.SpectralContourCompletion
