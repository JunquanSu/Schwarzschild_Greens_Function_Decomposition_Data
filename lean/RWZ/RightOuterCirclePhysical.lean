import RWZ.RightOuterCircleFields

namespace RWZ.RightOuterCircle
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open SpectralContourRefinement.RightMixed SpectralContourRefinement.RightOriginShape
open scoped Topology Interval

/-- ACTUAL upper reflection at EVERY positive outer radius, including
both cut endpoint traces. The old all-radius branch theorem is consumed
with radius R; no active generic corner proof or path premise is imported. -/
theorem actual_upper_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R X Y : ℝ} (hR : 0<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (circleDensity (upperReflected p ell hell 1 T X Y) R) volume 0 (Real.pi/2) ∧
    IntervalIntegrable (circleDensity (upperReflected p ell hell (-1) T X Y) R) volume (Real.pi/2) Real.pi ∧
    upperCircle p ell hell T X Y R=
      outerUpperBank (upperReflected p ell hell 1 T X Y) 1 R+
      outerUpperBank (upperReflected p ell hell (-1) T X Y) (-1) R := by
  have h:=SpectralContourRefinement.RightOriginShape.actual_upper_circle_rectangle p ell hell hR hX hY T
  refine ⟨h.2.1.symm,h.1.symm,?_⟩
  rw [upper_reverse,h.2.2,outer_upper_neg_origin,outer_upper_neg_origin]
  ring

/-- ACTUAL lower DIRECT circle, with clockwise direction derived from
literal integrals; no FULL-NIA time criterion or full-W premise is used. -/
theorem actual_lower_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R X Y : ℝ} (hR : 0<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    IntervalIntegrable (circleDensity (RightJost.directFrequencyIntegrand p ell 1 T X Y) R) volume 0 (-Real.pi/2) ∧
    IntervalIntegrable (circleDensity (RightJost.directFrequencyIntegrand p ell (-1) T X Y) R) volume (-Real.pi/2) (-Real.pi) ∧
    lowerCircle p ell T X Y R=
      outerLowerBank (RightJost.directFrequencyIntegrand p ell 1 T X Y) 1 R+
      outerLowerBank (RightJost.directFrequencyIntegrand p ell (-1) T X Y) (-1) R := by
  have h:=SpectralContourRefinement.RightOriginShape.actual_lower_circle_rectangle p ell hell hR hX hY T
  refine ⟨h.2.1.symm,h.1.symm,?_⟩
  rw [lower_reverse,h.2.2,outer_lower_neg_origin,outer_lower_neg_origin]
  ring

/-- The SAME actual mixed outer used by finite Cauchy equals the two
literal closing semicircles. No corner loop is silently dropped. -/
theorem actual_mixed_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {R X Y : ℝ} (hR : 0<R) (hX : 0<X) (hY : 0<Y) (T : ℝ) :
    mixedCircle p ell hell T X Y R=mixedOuter p ell hell T X Y R := by
  rw [mixedCircle,(actual_upper_circle_rectangle p ell hell hR hX hY T).2.2,
    (actual_lower_circle_rectangle p ell hell hR hX hY T).2.2]
  unfold mixedOuter
  ring

end RWZ.RightOuterCircle
