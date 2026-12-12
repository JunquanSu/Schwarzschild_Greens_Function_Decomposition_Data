import RWZ.SpectralContourCompletionLeftCorner
import RWZ.SpectralContourCompletionCircleJoin

namespace RWZ.SpectralContourCompletion
open Real Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

/-- Exact literal LARGE semicircle/rectangle comparison for the actual
LEFT components at every prescribed radius. The corner region contains
no lattice pole; its primitive and both dk factors are derived. -/
theorem actual_left_circle_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (m : ℕ) :
    semicircleIntegral (leftDirectIntegrand p ell hell T X Y) (-1) (goodRadius m)=
      leftOuterLower (leftDirectIntegrand p ell hell T X Y) (goodRadius m) ∧
    semicircleIntegral (leftReflectedGerm p ell hell T X Y) 1 (goodRadius m)=
      leftOuterUpper (leftReflectedGerm p ell hell T X Y) (goodRadius m) := by
  have hR : 0≤goodRadius m := by unfold goodRadius;positivity
  have hDr := corner_arc_path_equality (Or.inl rfl) (Or.inr rfl) hR
    (actual_left_lower_corner p ell hell T X Y m 1)
  have hDl := corner_arc_path_equality (Or.inr rfl) (Or.inr rfl) hR
    (actual_left_lower_corner p ell hell T X Y m (-1))
  have hFr := corner_arc_path_equality (Or.inl rfl) (Or.inl rfl) hR
    (actual_left_upper_corner p ell hell T X Y m 1)
  have hFl := corner_arc_path_equality (Or.inr rfl) (Or.inl rfl) hR
    (actual_left_upper_corner p ell hell T X Y m (-1))
  constructor
  · rw [(semicircle_quarter_join _ _ _ hDr.1 hDl.1).2,hDr.2.2.2,hDl.2.2.2]
    exact corner_paths_lower _ _ (by simpa only [neg_one_mul] using hDl.2.2.1)
      (by simpa only [one_mul,neg_one_mul] using hDr.2.2.1)
  · rw [(semicircle_quarter_join _ _ _ hFr.1 hFl.1).2,hFr.2.2.2,hFl.2.2.2]
    exact corner_paths_upper _ _ (by simpa only [one_mul,neg_one_mul] using hFl.2.2.1)
      (by simpa only [one_mul] using hFr.2.2.1)

end RWZ.SpectralContourCompletion
