import RWZ.SpectralContourRefinementBoundary

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem actual_fine_retained_horizontal_integrable {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) {i j : ℕ} (hi : i<n+1) (hj : j<n)
    (hn : meshWeight P.F P.ε σ (xFine P n) (yFine P n) i j-
      meshWeight P.F P.ε σ (xFine P n) (yFine P n) i (j+1)≠0) :
    IntervalIntegrable (fun r => integrand p ell hell σ T X Y (point σ r (yFine P n (j+1)))) volume
      (xFine P n i) (xFine P n (i+1)) := by
  rcases mesh_weight_binary P.F P.ε σ _ _ i j with ha|ha
  · rcases mesh_weight_binary P.F P.ε σ _ _ i (j+1) with hb|hb
    · exact False.elim (hn (by rw [ha,hb,sub_self]))
    · exact (actual_fine_cell_edges P n p hσ T X Y hi (by omega) hb).1
  · exact (actual_fine_cell_edges P n p hσ T X Y hi (by omega) ha).2.1

theorem actual_fine_retained_vertical_integrable {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) {i j : ℕ} (hi : i<n) (hj : j<n+1)
    (hn : meshWeight P.F P.ε σ (xFine P n) (yFine P n) (i+1) j-
      meshWeight P.F P.ε σ (xFine P n) (yFine P n) i j≠0) :
    IntervalIntegrable (fun t => integrand p ell hell σ T X Y (point σ (xFine P n (i+1)) t)) volume
      (yFine P n j) (yFine P n (j+1)) := by
  rcases mesh_weight_binary P.F P.ε σ _ _ (i+1) j with ha|ha
  · rcases mesh_weight_binary P.F P.ε σ _ _ i j with hb|hb
    · exact False.elim (hn (by rw [ha,hb,sub_self]))
    · exact (actual_fine_cell_edges P n p hσ T X Y (by omega) hj hb).2.2.2
  · exact (actual_fine_cell_edges P n p hσ T X Y (by omega) hj ha).2.2.1

end RWZ.SpectralContourRefinement
