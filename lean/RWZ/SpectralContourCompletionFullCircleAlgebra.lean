import RWZ.SpectralContourCompletionCornerIntegral
import RWZ.SpectralContourCompletionRectangleOuter

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Literal clockwise lower semicircle, split into its actual two banks
at -iR. The second quarter is REVERSED; no bank values are merged at the
cut endpoint and no dk factor is suppressed. -/
noncomputable def fullLowerCircle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (m : ℕ) (T X Y : ℝ) : ℂ :=
  cornerArcIntegral (integrand p ell hell 1 T X Y) 1 (-1) (goodRadius m)-
    cornerArcIntegral (integrand p ell hell (-1) T X Y) (-1) (-1) (goodRadius m)

theorem full_lower_circle_rectangle_of_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (m : ℕ) (T X Y : ℝ)
    (haR : AnalyticOnNhd ℂ (integrand p ell hell 1 T X Y) (outerCorner 1 (-1) (goodRadius m)))
    (haL : AnalyticOnNhd ℂ (integrand p ell hell (-1) T X Y) (outerCorner (-1) (-1) (goodRadius m))) :
    fullLowerCircle p ell hell m T X Y=lowerRectangleBoundary p ell hell m T X Y := by
  have hR : 0≤goodRadius m := by unfold goodRadius;positivity
  have hright := corner_arc_path_equality (Or.inl rfl) (Or.inr rfl) hR haR
  have hleft := corner_arc_path_equality (Or.inr rfl) (Or.inr rfl) hR haL
  unfold fullLowerCircle
  rw [hright.2.2.2,hleft.2.2.2]
  let R := goodRadius m
  let fR := integrand p ell hell 1 T X Y
  let fL := integrand p ell hell (-1) T X Y
  have hH := intervalIntegral.integral_symm (μ:=volume) (f:=fun x=>fR (point 1 x (-R))) (a:=R) (b:=0)
  have hVR := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>fR (point 1 R y)) (a:=0) (b:= -R)
  have hVL := intervalIntegral.integral_symm (μ:=volume) (f:=fun y=>fL (point 1 (-R) y)) (a:=0) (b:= -R)
  have hNeg := intervalIntegral.integral_comp_neg (fun x=>fL (point 1 x (-R))) (a:=0) (b:=R)
  simp only [neg_zero] at hNeg
  have hp (x y : ℝ) : point (-1) x y=point 1 (-x) y := by simp only [point,neg_one_mul,one_mul]
  unfold cornerPathIntegral lowerRectangleBoundary
  simp only [one_mul,neg_one_mul]
  dsimp only [hEdge,vEdge]
  simp_rw [hp]
  linear_combination hH+I*hVR-I*hVL+hNeg

end RWZ.SpectralContourCompletion
