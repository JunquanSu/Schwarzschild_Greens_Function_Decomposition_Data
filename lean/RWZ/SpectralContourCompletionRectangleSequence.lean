import RWZ.SpectralContourCompletionRectanglePlan
import RWZ.SpectralContourCompletionRectangleOuter

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology

/-- A SAME actual contour family for the joint origin/infinity limit.
Its prescribed outer radii avoid every exceptional level, and its actual
full weighted outer boundaries vanish throughout the strict late domain. -/
theorem actual_late_rectangle_plan_sequence (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c),
      (∀ n : ℕ,(P n).R=goodRadius (N+n) ∧ (P n).ε<1/((n:ℝ)+1) ∧
        (P n).ε∉PhysicalContourRadii.badLevels ell hell) ∧
      Tendsto (fun n : ℕ => ((P n).R,(P n).ε)) atTop (atTop ×ˢ 𝓝[>] (0:ℝ)) ∧
      ∀ (p : Parity) (T X Y : ℝ), |X|+|Y|<T →
        Tendsto (fun n : ℕ => outerBoundary ell hell (P n) p T X Y) atTop (𝓝 0) := by
  obtain ⟨N,P,hP,hjoint⟩ := actual_good_radius_plan_sequence ell hell c hc
  refine ⟨N,P,hP,hjoint,?_⟩
  intro p T X Y hT
  have hindices : Tendsto (fun n : ℕ => N+n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_left n N)
  have hlim := (actual_full_rectangle_vanishes p ell hell c hc T X Y hT).comp hindices
  apply hlim.congr'
  exact Eventually.of_forall fun n =>
    (actual_plan_outer_at_good_radius p ell hell (P n) (N+n) (hP n).1 T X Y).symm

end RWZ.SpectralContourCompletion
