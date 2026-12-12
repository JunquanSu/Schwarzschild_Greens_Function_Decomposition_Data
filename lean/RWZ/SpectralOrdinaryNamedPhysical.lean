import RWZ.SpectralOrdinaryNamedCoordinates

namespace RWZ.SpectralOrdinaryNamed
open Set Complex Finset MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement SpectralContourCompletion SpectralContourRemoval SpectralResidueBlock
open scoped Topology Interval

/-- Every actual named ordinary pole block has its exact physical
weighted derivative/factorial residue, at every allowed mesh scale.
No local radius, desired analytic, W or simple-pole premise is supplied. -/
theorem actual_named_ordinary_residue (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c σ : ℝ} (P : ContourPlan ell hell c) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {a : ℂ} (ha : a∈P.F) (hs : 0<σ*a.re) :
    ∃m : ℕ,AnalyticAt ℂ (fun k=>(k-a)^(m+1)*integrand p ell hell σ T X Y k) a ∧
      ∀ {η : ℝ} (Q : Refinement P η) (G : StrictPoleBlock Q a σ),
        namedPoleCycle P Q.n a p T X Y=
          (2*Real.pi:ℂ)*I*(iteratedDeriv m
            (fun k=>(k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(m.factorial:ℂ)) := by
  classical
  have ha' : a∈bankPoles P σ := mem_filter.mpr ⟨ha,hs.le⟩
  obtain ⟨m,hA,hR⟩ := actual_isolated_rectangle p ell hell P hσ T X Y ha' hs
  refine ⟨m,hA,?_⟩
  intro η Q G
  have hreg := actual_region_subset ha hσ hs G
  have hother := actual_no_other_centers ha hσ hs G
  have hperiod := actual_named_strict_pole_period ha hσ hs G p T X Y
  rcases hσ with rfl|rfl
  · have hset : (uIcc (xFine P Q.n G.left) (xFine P Q.n G.right) ×ℂ
        uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top))=strictBlockRegion G := by
      simp only [strictBlockRegion,cellRect,one_mul]
    have he := hR _ _ _ _ (by simpa only [one_mul] using G.real_left)
      (by simpa only [one_mul] using G.real_right) G.imag_bottom G.imag_top
      (by rw [hset];exact hreg) (by rw [hset];exact hother)
    rw [hperiod,positive_period_rectangle]
    exact he.2
  · have hset : (uIcc (-xFine P Q.n G.right) (-xFine P Q.n G.left) ×ℂ
        uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top))=strictBlockRegion G := by
      unfold strictBlockRegion cellRect
      simp only [neg_one_mul]
      rw [uIcc_comm (-xFine P Q.n G.right) (-xFine P Q.n G.left)]
    have hl : -xFine P Q.n G.right<a.re := by
      have h := G.real_right
      simp only [neg_one_mul] at h
      linarith
    have hr : a.re< -xFine P Q.n G.left := by
      have h := G.real_left
      simp only [neg_one_mul] at h
      linarith
    have he := hR _ _ _ _ hl hr G.imag_bottom G.imag_top
      (by rw [hset];exact hreg) (by rw [hset];exact hother)
    rw [hperiod,negative_period_rectangle]
    exact he.2

end RWZ.SpectralOrdinaryNamed
