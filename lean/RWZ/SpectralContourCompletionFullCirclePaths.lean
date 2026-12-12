import RWZ.SpectralContourCompletionFullCircleAlgebra
import RWZ.FullOuterCornerPath

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Actual FULL semicircle/rectangle identity, with both bank cut
endpoint values distinct. The physical automatic corner threshold and
all four genuine path integrability facts are derived, not premises. -/
theorem actual_full_lower_circle_paths (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃N : ℕ,∀m : ℕ,N≤m → ∀T X Y : ℝ,
      (∀σ : ℝ,σ=1 ∨ σ= -1 →
        IntervalIntegrable (fun θ=>cornerArcDerivative σ (-1) (goodRadius m) θ•
          integrand p ell hell σ T X Y (cornerArc σ (-1) (goodRadius m) θ)) volume 0 (Real.pi/2) ∧
        IntervalIntegrable (fun y=>integrand p ell hell σ T X Y (point σ (goodRadius m) y)) volume (-goodRadius m) 0) ∧
      fullLowerCircle p ell hell m T X Y=lowerRectangleBoundary p ell hell m T X Y := by
  obtain ⟨N,hN⟩ := FullOuterCorner.actual_full_lower_outer_corner_analytic p ell hell
  refine ⟨N,?_⟩
  intro m hm T X Y
  refine ⟨?_,full_lower_circle_rectangle_of_analytic p ell hell m T X Y
    (hN m hm 1 (Or.inl rfl) T X Y) (hN m hm (-1) (Or.inr rfl) T X Y)⟩
  intro σ hσ
  have hh := corner_arc_path_equality hσ (Or.inr rfl) (good_radius_positive m).le (hN m hm σ hσ T X Y)
  refine ⟨hh.1,?_⟩
  simpa only [point,one_mul,neg_one_mul] using hh.2.1.symm

theorem actual_full_lower_circle_vanishes (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hT : |X|+|Y|<T) :
    Tendsto (fun m : ℕ=>fullLowerCircle p ell hell m T X Y) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := actual_full_lower_circle_paths p ell hell
  apply (actual_lower_rectangle_vanishes p ell hell T X Y hT).2.congr'
  filter_upwards [eventually_ge_atTop N] with m hm
  exact (hN m hm T X Y).2.symm

/-- Same connected Bromwich ends as the actual finite Cartesian plan;
their signs are retained when its lower outer boundary becomes circular. -/
theorem actual_plan_full_circular_outer (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃N : ℕ,∀m : ℕ,N≤m → ∀ (c : ℝ) (_hc : 0<c) (P : ContourPlan ell hell c),
      P.R=goodRadius m → ∀T X Y : ℝ,
      outerBoundary ell hell P p T X Y=fullLowerCircle p ell hell m T X Y-
        upperEnd p ell hell 1 m c T X Y+upperEnd p ell hell (-1) m c T X Y := by
  obtain ⟨N,hN⟩ := actual_full_lower_circle_paths p ell hell
  refine ⟨N,?_⟩
  intro m hm c hc P hR T X Y
  rw [actual_plan_outer_at_good_radius p ell hell P m hR T X Y,
    rectangle_boundary_split p ell hell m c hc T X Y (fun σ hσ=>(hN m hm T X Y).1 σ hσ |>.2),
    ←(hN m hm T X Y).2]

end RWZ.SpectralContourCompletion
