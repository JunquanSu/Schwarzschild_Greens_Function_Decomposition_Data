import RWZ.SpectralContourRefinementOriginGeometry

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- All THREE ordinary edges are genuinely Bochner-integrable. This
uses actual source regularity, not a hypothetical shell integrability. -/
theorem actual_origin_three_integrable {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let f := integrand p ell hell σ T X Y
    IntervalIntegrable (fun r => f (point σ r (yFine P Q.n G.bottom))) volume 0 (xFine P Q.n G.right) ∧
    IntervalIntegrable (fun r => f (point σ r (yFine P Q.n G.top))) volume 0 (xFine P Q.n G.right) ∧
    IntervalIntegrable (fun y => f (point σ (xFine P Q.n G.right) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  dsimp only
  have hx : 0 ≤ xFine P Q.n G.right := P.ε_pos.le.trans G.right_ge
  have hy := ((actual_grid_strict_mono Q).2 G.height_pos).le
  have hh (y : ℝ) (hym : y∈Set.Icc (yFine P Q.n G.bottom) (yFine P Q.n G.top))
      (hye : y=yFine P Q.n G.bottom ∨ y=yFine P Q.n G.top) :
      IntervalIntegrable (fun r => integrand p ell hell σ T X Y (point σ r y)) volume 0 (xFine P Q.n G.right) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    intro r hr
    have hp : point σ r y∈originBlockRegion G σ := point_mem_cell hσ hx hy hr hym
    have he : onOriginShell G (point σ r y) := by
      rcases hye with hB|hV
      · exact Or.inr (Or.inl (by simpa only [(point_components σ r y).2] using hB))
      · exact Or.inr (Or.inr (by simpa only [(point_components σ r y).2] using hV))
    exact ((actual_origin_shell_regular G p hσ T X Y hp he).continuousAt.comp
      (f:=fun r : ℝ => point σ r y) (by unfold point;fun_prop)).continuousWithinAt
  refine ⟨hh _ ⟨le_rfl,hy⟩ (Or.inl rfl),hh _ ⟨hy,le_rfl⟩ (Or.inr rfl),?_⟩
  apply ContinuousOn.intervalIntegrable_of_Icc hy
  intro y hym
  have hp : point σ (xFine P Q.n G.right) y∈originBlockRegion G σ :=
    point_mem_cell hσ hx hy ⟨hx,le_rfl⟩ hym
  have he : onOriginShell G (point σ (xFine P Q.n G.right) y) := by
    apply Or.inl
    rw [(point_components σ (xFine P Q.n G.right) y).1,abs_mul]
    have ha : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
    rw [ha,one_mul,abs_of_nonneg hx]
  exact ((actual_origin_shell_regular G p hσ T X Y hp he).continuousAt.comp
    (f:=fun y : ℝ => point σ (xFine P Q.n G.right) y) (by unfold point;fun_prop)).continuousWithinAt

end RWZ.SpectralContourRefinement
