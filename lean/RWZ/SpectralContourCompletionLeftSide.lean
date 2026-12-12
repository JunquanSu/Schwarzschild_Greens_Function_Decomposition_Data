import RWZ.SpectralContourCompletionLeftCenter
import RWZ.SpectralContourCompletionLeftNotch

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

/-- Strictly left/right side cells contain no horizon lattice. All
analyticity and genuine edge integrability are derived for the actual D. -/
theorem actual_left_direct_side (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {l r b t : ℝ} (hlr : l≤r) (hbt : b≤t)
    (hside : r<0 ∨ 0<l) :
    RectangleIntegrable (leftDirectIntegrand p ell hell T X Y) l r b t ∧
      rectangleBoundary (leftDirectIntegrand p ell hell T X Y) l r b t=0 := by
  have ha : AnalyticOnNhd ℂ (leftDirectIntegrand p ell hell T X Y) (uIcc l r ×ℂ uIcc b t) := by
    intro k hk
    rw [uIcc_of_le hlr] at hk
    rcases hside with hr|hl
    · exact actual_left_direct_strict_analytic p ell hell T X Y
        (σ:= -1) (by nlinarith [hk.1.2])
    · exact actual_left_direct_strict_analytic p ell hell T X Y
        (σ:=1) (by nlinarith [hk.1.1])
  exact ⟨rectangle_analytic_integrable _ hlr hbt ha,
    rectangle_boundary_analytic_zero _ l r b t ha⟩

/-- The actual upper reflected extension is analytic on every non-axis
side cell in the closed UHP. No mass or source-W premise is supplied. -/
theorem actual_left_reflected_side (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {l r b t : ℝ} (hlr : l≤r) (hbt : b≤t)
    (hside : r<0 ∨ 0<l) (hb : 0≤b) :
    RectangleIntegrable (leftReflectedGerm p ell hell T X Y) l r b t ∧
      rectangleBoundary (leftReflectedGerm p ell hell T X Y) l r b t=0 := by
  have ha : AnalyticOnNhd ℂ (leftReflectedGerm p ell hell T X Y) (uIcc l r ×ℂ uIcc b t) := by
    intro k hk
    rw [uIcc_of_le hlr,uIcc_of_le hbt] at hk
    have hk0 : k≠0 := by
      intro he
      rcases hside with hr|hl
      · have hh := hk.1.2;rw [he,Complex.zero_re] at hh;linarith
      · have hh := hk.1.1;rw [he,Complex.zero_re] at hh;linarith
    have hD : AnalyticAt ℂ (leftDirectIntegrand p ell hell T X Y) k := by
      rcases hside with hr|hl
      · exact actual_left_direct_strict_analytic p ell hell T X Y
          (σ:= -1) (by nlinarith [hk.1.2])
      · exact actual_left_direct_strict_analytic p ell hell T X Y
          (σ:=1) (by nlinarith [hk.1.1])
    exact (actual_upper_boundary_analytic p ell hell T X Y (hb.trans hk.2.1) hk0).sub hD
  exact ⟨rectangle_analytic_integrable _ hlr hbt ha,
    rectangle_boundary_analytic_zero _ l r b t ha⟩

end RWZ.SpectralContourCompletion
