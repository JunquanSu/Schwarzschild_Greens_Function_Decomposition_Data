import RWZ.FullOuterCornerPhysical
import RWZ.SpectralContourCompletionCornerIntegral

namespace RWZ.FullOuterCorner
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- The ACTUAL full lower-bank quarter-circle equals its two literal
Cartesian edges after an automatic physical index. All three ordinary
integrability facts and both dk tangents are retained. -/
theorem actual_full_lower_corner_path_identity (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃N : ℕ,∀m : ℕ,N≤m → ∀σ : ℝ,σ=1 ∨ σ= -1 → ∀T X Y : ℝ,
      IntervalIntegrable (fun θ=>cornerArcDerivative σ (-1) (goodRadius m) θ•
        integrand p ell hell σ T X Y (cornerArc σ (-1) (goodRadius m) θ)) volume 0 (Real.pi/2) ∧
      IntervalIntegrable (fun y=>integrand p ell hell σ T X Y (point 1 (σ*goodRadius m) y)) volume 0 (-goodRadius m) ∧
      IntervalIntegrable (fun x=>integrand p ell hell σ T X Y (point 1 x (-goodRadius m))) volume (σ*goodRadius m) 0 ∧
      cornerArcIntegral (integrand p ell hell σ T X Y) σ (-1) (goodRadius m)=
        cornerPathIntegral (integrand p ell hell σ T X Y) σ (-1) (goodRadius m) := by
  obtain ⟨N,hN⟩ := actual_full_lower_outer_corner_analytic p ell hell
  refine ⟨N,?_⟩
  intro m hm σ hσ T X Y
  simpa only [neg_one_mul] using corner_arc_path_equality hσ (Or.inr rfl)
    (good_radius_positive m).le (hN m hm σ hσ T X Y)

end RWZ.FullOuterCorner
