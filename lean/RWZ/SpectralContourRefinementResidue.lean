import RWZ.SpectralContourRefinementResidueGeometry

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open SpectralContourCompletion SpectralContourRemoval
open scoped Topology BigOperators

/-- A finite clearing order selected from the ACTUAL isolated-rectangle
result. It is not assumed minimal, and no pole simplicity is asserted. -/
noncomputable def ordinaryOrder {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) (a : ℂ) : ℕ := by
  classical
  exact if h : a∈P.F ∧ 0 < σ*a.re then
    (SpectralResidueBlock.actual_isolated_rectangle p ell hell P hσ T X Y
      (Finset.mem_filter.mpr ⟨h.1,h.2.le⟩) h.2).choose else 0

/-- Literal derivative/factorial coefficient of the actual weighted full
Green function. A conservative possible point may have coefficient zero. -/
noncomputable def ordinaryCoefficient {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (σ : ℝ) (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) (a : ℂ) : ℂ :=
  let m := ordinaryOrder P p σ hσ T X Y a
  iteratedDeriv m (fun k => (k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(m.factorial:ℂ)

theorem actual_ordinary_order_spec {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) {a : ℂ} (ha : a∈P.F) (hs : 0 < σ*a.re) :
    AnalyticAt ℂ (fun k => (k-a)^(ordinaryOrder P p σ hσ T X Y a+1)*integrand p ell hell σ T X Y k) a ∧
      ∀ l r b t : ℝ,l < a.re→a.re < r→b < a.im→a.im < t→
        (Set.uIcc l r ×ℂ Set.uIcc b t)⊆bankRegion P σ→
        (∀ z∈Set.uIcc l r ×ℂ Set.uIcc b t,z∉(bankPoles P σ).erase a)→
        RectangleIntegrable (integrand p ell hell σ T X Y) l r b t ∧
        rectangleBoundary (integrand p ell hell σ T X Y) l r b t=
          (2*Real.pi:ℂ)*I*ordinaryCoefficient P p σ hσ T X Y a := by
  classical
  have h := (SpectralResidueBlock.actual_isolated_rectangle p ell hell P hσ T X Y
    (Finset.mem_filter.mpr ⟨ha,hs.le⟩) hs).choose_spec
  simpa only [ordinaryCoefficient,ordinaryOrder,dif_pos (And.intro ha hs)] using h

/-- Actual named strict-bank cycle evaluation on its full mesh rectangle.
No local radius, analytic remainder, desired W or matching premise remains. -/
theorem actual_named_strict_pole_residue {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ}
    (ha : a∈P.F) (hs : 0 < σ*a.re) :
    namedPoleCycle P Q.n a p T X Y=(2*Real.pi:ℂ)*I*ordinaryCoefficient P p σ hσ T X Y a := by
  obtain ⟨G⟩ := actual_strict_pole_block Q ha hσ hs
  have hc := strict_block_standard_center hσ G
  have hd := actual_standard_block_domain ha hσ hs G
  dsimp only at hd
  have hrect := (actual_ordinary_order_spec P p hσ T X Y ha hs).2
    (bankLeft σ (xFine P Q.n G.left) (xFine P Q.n G.right))
    (bankRight σ (xFine P Q.n G.left) (xFine P Q.n G.right))
    (yFine P Q.n G.bottom) (yFine P Q.n G.top) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hd.1 hd.2
  have hnamed := actual_named_strict_pole_period ha hσ hs G p T X Y
  rw [rectangular_period_standard _ hσ ((actual_grid_strict_mono Q).1 G.width_pos).le] at hnamed
  exact hnamed.trans hrect.2

end RWZ.SpectralContourRefinement
