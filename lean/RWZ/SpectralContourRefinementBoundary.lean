import RWZ.SpectralContourRefinementGeometry

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem fine_boundary_weights {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P η n)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    (∀ i<n+1,meshWeight P.F P.ε σ (xFine P n) (yFine P n) i n=1) ∧
    (∀ i<n+1,meshWeight P.F P.ε σ (xFine P n) (yFine P n) i 0=1) ∧
    (∀ j<n+1,meshWeight P.F P.ε σ (xFine P n) (yFine P n) n j=1) := by
  have hc {τ : ℝ} (hτ : τ=1 ∨ τ= -1) := fine_boundary_clean P hf hτ
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact clean_mesh_weight_one _ _ _ _ _ _ ((hc hσ).1 i hi)
      (fun _ => ⟨(hc (Or.inl rfl)).1 i hi,(hc (Or.inr rfl)).1 i hi⟩)
  · intro i hi
    exact clean_mesh_weight_one _ _ _ _ _ _ ((hc hσ).2.1 i hi)
      (fun _ => ⟨(hc (Or.inl rfl)).2.1 i hi,(hc (Or.inr rfl)).2.1 i hi⟩)
  · intro j hj
    apply clean_mesh_weight_one _ _ _ _ _ _ ((hc hσ).2.2 j hj)
    intro hn
    exact ⟨(hc (Or.inl rfl)).2.2 j hj,(hc (Or.inr rfl)).2.2 j hj⟩

/-- Actual arbitrary-fine finite bank Cauchy equation. Every physical
analyticity/source-W guard is discharged by the automatic actual plan. -/
theorem actual_fine_bank_identity {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P η n) (p : Parity)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let H := meshH (integrand p ell hell σ T X Y) σ (xFine P n) (yFine P n)
    let V := meshV (integrand p ell hell σ T X Y) σ (xFine P n) (yFine P n)
    (∑ i ∈ range (n+1),H i (n+1))-(∑ i ∈ range (n+1),H i 0)-
      ((σ:ℂ)*I)*(∑ j ∈ range (n+1),V (n+1) j)+
      ((σ:ℂ)*I)*(∑ j ∈ range (n+1),meshWeight P.F P.ε σ (xFine P n) (yFine P n) 0 j*V 0 j)+
      exclusionBoundary H V (meshWeight P.F P.ε σ (xFine P n) (yFine P n)) ((σ:ℂ)*I) n n=0 := by
  have hg := fine_bounds P n
  have hw := fine_boundary_weights P hf hσ
  exact actual_masked_bank_identity ell hell P.exact_set p hσ T X Y
    (xFine P n) (yFine P n) n n hg.1 hg.2 hw.1 hw.2.1 hw.2.2

/-- Genuine interval integrability for every retained fine cell edge. -/
theorem actual_fine_cell_edges {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {i j : ℕ}
    (hi : i<n+1) (hj : j<n+1)
    (hw : meshWeight P.F P.ε σ (xFine P n) (yFine P n) i j=1) :
    let f := integrand p ell hell σ T X Y
    IntervalIntegrable (fun r => f (point σ r (yFine P n j))) volume (xFine P n i) (xFine P n (i+1)) ∧
    IntervalIntegrable (fun r => f (point σ r (yFine P n (j+1)))) volume (xFine P n i) (xFine P n (i+1)) ∧
    IntervalIntegrable (fun t => f (point σ (xFine P n i) t)) volume (yFine P n j) (yFine P n (j+1)) ∧
    IntervalIntegrable (fun t => f (point σ (xFine P n (i+1)) t)) volume (yFine P n j) (yFine P n (j+1)) := by
  have hg := fine_bounds P n
  exact analytic_physical_edges hσ _ (hg.1 i hi).2.1 (hg.2 j hj).2.1
    (actual_clean_cell_analytic ell hell P.exact_set p hσ T X Y _ _ i j (hg.1 i hi) (hg.2 j hj)
      (mesh_weight_clean P.F P.ε hσ _ _ i j hw))

end RWZ.SpectralContourRefinement
