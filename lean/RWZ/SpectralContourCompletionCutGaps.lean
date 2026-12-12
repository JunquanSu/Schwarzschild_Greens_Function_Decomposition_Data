import RWZ.SpectralContourCompletionCutRows

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- Each actual axial point restores its WHOLE contiguous ordinary gap,
including both adjacent rows when the point lies on a grid line. -/
theorem actual_axis_gap_row_integral {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (G : AxisPoleBlock Q k) (p : Parity) (T X Y : ℝ) {B : ℕ}
    (hB : B≤Q.n+1) (hGB : G.top≤B) (hy : yFine P Q.n G.top<0) :
    (∑j∈range B,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j)=
      ∫v in -yFine P Q.n G.top..-yFine P Q.n G.bottom,cutJump p ell hell T X Y v := by
  classical
  have hm (j : ℕ) (hj : j∈range B) :
      poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j=
        if G.bottom≤j ∧ j<G.top then actualCutRow P Q.n p T X Y j else 0 := by
    rw [axis_pole_mark_eq_block G (Or.inl rfl) (by omega : 0<Q.n+1)
      (show j<Q.n+1 by have := Finset.mem_range.mp hj;omega)]
    simp [stepMark]
  have hs : (range B).filter (fun j => G.bottom≤j ∧ j<G.top)=Finset.Ico G.bottom G.top := by
    ext j
    simp only [mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  have hi (j : ℕ) (hj : j∈Finset.Ico G.bottom G.top) :
      IntervalIntegrable (cutJump p ell hell T X Y) volume
        (-yFine P Q.n j) (-yFine P Q.n (j+1)) := by
    have hj' := Finset.mem_Ico.mp hj
    have hstep := (actual_grid_strict_mono Q).2.monotone (show j+1≤G.top by omega)
    exact (actual_negative_fine_row_integrable P Q.n p T X Y (by omega) (hstep.trans_lt hy)).symm
  have hint := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a:=fun j : ℕ => -yFine P Q.n j) G.height_pos.le (fun j hj => hi j (Finset.mem_Ico.mpr hj))
  calc
    _=∑j∈range B,if G.bottom≤j ∧ j<G.top then actualCutRow P Q.n p T X Y j else 0 :=
      Finset.sum_congr rfl hm
    _=∑j∈Finset.Ico G.bottom G.top,actualCutRow P Q.n p T X Y j := by
      rw [←Finset.sum_filter,hs]
    _= -(∑j∈Finset.Ico G.bottom G.top,∫v in -yFine P Q.n j..-yFine P Q.n (j+1),cutJump p ell hell T X Y v) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact intervalIntegral.integral_symm _ _
    _= -(∫v in (-yFine P Q.n G.bottom)..(-yFine P Q.n G.top),cutJump p ell hell T X Y v) := by rw [hint]
    _=_ := by rw [←intervalIntegral.integral_symm]

end RWZ.SpectralContourCompletion
