import RWZ.SpectralContourRefinement

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem known_AS_retained (ell : ℕ) (hell : 2≤ell) {c η : ℝ}
    (P : ContourPlan ell hell c) (_Q : Refinement P η) :
    -I*(darbouxGamma (multipoleL ell):ℂ)∈P.F := actual_AS_in_finite_set ell hell P

theorem known_actual_ell2_fine_nonvacuous :
    ∃ (P : ContourPlan 2 (by norm_num) 1) (_Q : Refinement P (1/100:ℝ)),
      10<P.R ∧ P.ε<(1/100:ℝ) := by
  exact actual_refinement_exists 2 (by norm_num) 1 (by norm_num) 10 (1/100) (by norm_num)

/-- Exact elementary physical coordinate-grid control; no fitted cutoff. -/
theorem known_affine_grid_increment : affineGrid (-2) 1 5 3-affineGrid (-2) 1 5 2=(1/2:ℝ) := by
  norm_num [affineGrid]

/-- An internal vertical deletion edge has the mirrored sign on the
other physical bank. This is a finite weighted-mesh sign fixture only. -/
theorem known_mirrored_cell : cellBoundary (fun _ _ => (0:ℂ)) (fun i _ => (i:ℂ)) (-I) 0 0=I := by
  norm_num [cellBoundary]

end RWZ.SpectralContourRefinement
