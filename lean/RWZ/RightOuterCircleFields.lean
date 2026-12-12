import RWZ.SpectralContourRefinementRightOriginShapeGlobal

namespace RWZ.RightOuterCircle
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open SpectralContourRefinement.RightMixed SpectralContourRefinement.RightOriginShape
open scoped Topology Interval

/-- Literal UPPER closing semicircle, theta 0 UP pi. Both branches
retain their own value at the cut endpoint i*R. -/
noncomputable def upperCircle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y R : ℝ) : ℂ :=
  (∫θ in (0:ℝ)..(Real.pi/2),circleDensity (upperReflected p ell hell 1 T X Y) R θ)+
  (∫θ in (Real.pi/2)..Real.pi,circleDensity (upperReflected p ell hell (-1) T X Y) R θ)

/-- Literal lower DIRECT closing semicircle, theta 0 DOWN -pi.
This is the direct component, not the FULL lower Green function. -/
noncomputable def lowerCircle (p : Parity) (ell : ℕ) (T X Y R : ℝ) : ℂ :=
  (∫θ in (0:ℝ)..(-Real.pi/2),circleDensity (RightJost.directFrequencyIntegrand p ell 1 T X Y) R θ)+
  (∫θ in (-Real.pi/2)..(-Real.pi),circleDensity (RightJost.directFrequencyIntegrand p ell (-1) T X Y) R θ)

noncomputable def mixedCircle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y R : ℝ) : ℂ := upperCircle p ell hell T X Y R+lowerCircle p ell T X Y R

/-- Pure orientation dictionary; no individual zero limit is asserted. -/
theorem upper_reverse (p : Parity) (ell : ℕ) (hell : 2≤ell) (T X Y R : ℝ) :
    upperCircle p ell hell T X Y R= -upperCircularOrigin p ell hell T X Y R := by
  unfold upperCircle upperCircularOrigin
  rw [intervalIntegral.integral_symm
    (f:=circleDensity (upperReflected p ell hell 1 T X Y) R) (Real.pi/2) 0,
    intervalIntegral.integral_symm
    (f:=circleDensity (upperReflected p ell hell (-1) T X Y) R) Real.pi (Real.pi/2)]
  ring

theorem lower_reverse (p : Parity) (ell : ℕ) (T X Y R : ℝ) :
    lowerCircle p ell T X Y R= -lowerCircularOrigin p ell T X Y R := by
  unfold lowerCircle lowerCircularOrigin
  rw [intervalIntegral.integral_symm
    (f:=circleDensity (RightJost.directFrequencyIntegrand p ell 1 T X Y) R) (-Real.pi/2) 0,
    intervalIntegral.integral_symm
    (f:=circleDensity (RightJost.directFrequencyIntegrand p ell (-1) T X Y) R) (-Real.pi) (-Real.pi/2)]
  ring

theorem outer_upper_neg_origin (f : ℂ→ℂ) (σ R : ℝ) :
    outerUpperBank f σ R= -originUpperBank f σ R := by
  unfold outerUpperBank originUpperBank
  ring

theorem outer_lower_neg_origin (f : ℂ→ℂ) (σ R : ℝ) :
    outerLowerBank f σ R= -originLowerBank f σ R := by
  unfold outerLowerBank originLowerBank
  ring

end RWZ.RightOuterCircle
