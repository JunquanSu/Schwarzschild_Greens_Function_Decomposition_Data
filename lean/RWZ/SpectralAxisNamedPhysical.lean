import RWZ.SpectralAxisNamedGeometry

namespace RWZ.SpectralAxisNamed
open Set Filter Complex Metric Finset MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement SpectralAxisBlock SpectralContourCompletion
open scoped Topology BigOperators Interval

/-- An actual named axis cycle equals ONE actual residue plus the literal
missing NIA interval. The mesh threshold is DERIVED from physical inputs;
no desired analytic/L1/coefficient conclusion is a caller premise. -/
theorem actual_named_axis_restoration (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (T X Y : ℝ) :
    ∃ (β : ℂ) (δ : ℝ),0<δ ∧
      (v=darbouxGamma (multipoleL ell)→β=I*Complex.exp (-(v:ℂ)*(T:ℂ))*asResidueS p ell X Y) ∧
      (v≠darbouxGamma (multipoleL ell)→β=0) ∧
      ∀ {c η : ℝ} (P : ContourPlan ell hell c) (Q : Refinement P η),
        cutPoint v∈P.F→∀G : AxisPoleBlock Q (cutPoint v),Q.h<δ→
          IntervalIntegrable (cutJump p ell hell T X Y) volume
            (-(yFine P Q.n G.top)) (-(yFine P Q.n G.bottom)) ∧
          namedPoleCycle P Q.n (cutPoint v) p T X Y=
            (2*Real.pi:ℂ)*I*β+I*(∫ν in -(yFine P Q.n G.top)..-(yFine P Q.n G.bottom),
              cutJump p ell hell T X Y ν) := by
  obtain ⟨β,d,hd,hAS,hn,hR⟩ := actual_axis_block_restoration p ell hell hv T X Y
  refine ⟨β,d/3,by positivity,hAS,hn,?_⟩
  intro c η P Q hk G hh
  have hw := axis_width Q
  have hcp := cut_point_components v
  have hB : yFine P Q.n G.bottom< -v := by simpa only [hcp.2] using G.imag_bottom
  have hT : -v<yFine P Q.n G.top := by simpa only [hcp.2] using G.imag_top
  have hfit : (uIcc (-xFine P Q.n 1) (xFine P Q.n 1) ×ℂ
      uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top))⊆ball (cutPoint v) d :=
    (axis_block_in_ball hcp.1 G).trans (ball_subset_ball (by linarith))
  have h := hR _ _ _ hw.1 hB hT (axis_top_negative hv hk G) hfit
  refine ⟨h.2.2.1,?_⟩
  rw [namedPoleCycle,actual_right_named_shell G p T X Y h.1.2.2,
    actual_left_named_shell G p T X Y h.2.1.2.2]
  exact h.2.2.2

end RWZ.SpectralAxisNamed
