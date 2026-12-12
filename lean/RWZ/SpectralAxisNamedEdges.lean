import RWZ.SpectralAxisBlockPhysical
import RWZ.SpectralContourRefinementNamed

namespace RWZ.SpectralAxisNamed
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement SpectralAxisBlock
open scoped Topology BigOperators Interval

theorem negative_horizontal (f : ℂ→ℂ) (w y : ℝ) :
    (∫r in (0:ℝ)..w,f (point (-1) r y))=(∫x in -w..(0:ℝ),f (point 1 x y)) := by
  have he : (fun r : ℝ=>f (point (-1) r y))=(fun r : ℝ=>f (point 1 (-r) y)) := by
    funext r
    apply congrArg f
    simp [point]
  rw [he]
  simpa only [neg_zero] using (intervalIntegral.integral_comp_neg
    (f:=fun x : ℝ=>f (point 1 x y)) (a:=0) (b:=w))

/-- The actual right named half-cycle is the literal physical right
three-edge shell. Whole vertical integrability is supplied by the actual
axis restoration consumer, not by a desired cell-wise premise. -/
theorem actual_right_named_shell {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (G : AxisPoleBlock Q k) (p : Parity) (T X Y : ℝ)
    (hi : IntervalIntegrable
      (fun y=>integrand p ell hell 1 T X Y (point 1 (xFine P Q.n 1) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top)) :
    componentHalfCycle P Q.n (poleMark P Q.n k 1) p 1 T X Y=
      rightOpen (integrand p ell hell 1 T X Y) (xFine P Q.n 1)
        (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  have h := actual_axis_pole_discrete_shell G p (Or.inl rfl) T X Y
  dsimp only [meshH,meshV] at h
  simp only [hEdge,vEdge] at h
  rw [step_integral_join _ (actual_grid_strict_mono Q).2.monotone _ _ _
    G.height_pos.le (by have := G.top_le;omega) _ hi] at h
  have hz : xFine P Q.n 0=0 := by simp [xFine,affine_grid_zero]
  simpa only [hz,Nat.zero_add,Complex.ofReal_one,one_mul,rightOpen] using h

/-- The left horizontal negative-coordinate substitution and the -i
vertical tangent both retain their signs. -/
theorem actual_left_named_shell {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (G : AxisPoleBlock Q k) (p : Parity) (T X Y : ℝ)
    (hi : IntervalIntegrable
      (fun y=>integrand p ell hell (-1) T X Y (point 1 (-xFine P Q.n 1) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top)) :
    componentHalfCycle P Q.n (poleMark P Q.n k (-1)) p (-1) T X Y=
      leftOpen (integrand p ell hell (-1) T X Y) (xFine P Q.n 1)
        (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  have hv : IntervalIntegrable
      (fun y=>integrand p ell hell (-1) T X Y (point (-1) (xFine P Q.n 1) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by simpa [point] using hi
  have h := actual_axis_pole_discrete_shell G p (Or.inr rfl) T X Y
  dsimp only [meshH,meshV] at h
  simp only [hEdge,vEdge] at h
  rw [step_integral_join _ (actual_grid_strict_mono Q).2.monotone _ _ _
    G.height_pos.le (by have := G.top_le;omega) _ hv] at h
  have hz : xFine P Q.n 0=0 := by simp [xFine,affine_grid_zero]
  simp only [hz,Nat.zero_add,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,
    negative_horizontal] at h
  convert h using 1
  simp only [leftOpen,point,neg_one_mul,one_mul]
  ring

end RWZ.SpectralAxisNamed
