import RWZ.LeftOriginShapeBounds

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory Metric ActualFiniteSpectralContour
open scoped Topology Interval

/-- Local equality on the actual punctured contour transfers both its
three ordinary integrability facts and its literal oriented integral. -/
theorem rect_local_congr {η ε ρ : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (he : 2*ε≤ρ) {f g : ℂ→ℂ}
    (h : ∀z∈closedBall (0:ℂ) ρ,z≠0 → f z=g z) (hg : RectIntegrable g η ε) :
    RectIntegrable f η ε ∧ rectArc f η ε=rectArc g η ε := by
  have hl : EqOn (fun y : ℝ=>I*f (point 1 (-ε) y))
      (fun y=>I*g (point 1 (-ε) y)) (uIcc 0 (η*ε)) := by
    intro y hy
    dsimp only
    rw [h _ (vertical_mem_closedBall hη hε he (by simp [abs_of_pos hε]) hy)
      (vertical_point_nonzero (neg_ne_zero.mpr hε.ne') y)]
  have hh : EqOn (fun x : ℝ=>f (point 1 x (η*ε)))
      (fun x=>g (point 1 x (η*ε))) (uIcc (-ε) ε) := by
    intro x hx
    exact h _ (horizontal_mem_closedBall hη hε he hx) (horizontal_point_nonzero hη hε x)
  have hr : EqOn (fun y : ℝ=>I*f (point 1 ε y))
      (fun y=>I*g (point 1 ε y)) (uIcc (η*ε) 0) := by
    intro y hy
    dsimp only
    rw [h _ (vertical_mem_closedBall hη hε he (by simp [abs_of_pos hε])
      (by rwa [uIcc_comm] at hy)) (vertical_point_nonzero hε.ne' y)]
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · apply hg.1.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    exact (hl (uIoc_subset_uIcc hy)).symm
  · apply hg.2.1.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact (hh (uIoc_subset_uIcc hx)).symm
  · apply hg.2.2.congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    exact (hr (uIoc_subset_uIcc hy)).symm
  · unfold rectArc
    rw [intervalIntegral.integral_congr hl,intervalIntegral.integral_congr hh,
      intervalIntegral.integral_congr hr]

end RWZ.LeftOriginShape
