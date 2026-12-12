import RWZ.SpectralContourCompletionCutAxisBelow

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- Derived ONE-dimensional lower endpoint for the actual full cut.
The frozen one/two-cell touching theorem selects its final adjacent cell;
no new two-dimensional origin construction is introduced here. -/
theorem actual_lower_cut_endpoint {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) :
    ∃ B : ℕ,B≤Q.n ∧ LowerOriginEndpoint P Q.n B ∧
      0< -yFine P Q.n B ∧ -yFine P Q.n B<P.ε+Q.h := by
  have hc : 0<c := P.ε_pos.trans P.ε_c
  obtain ⟨lo,up,hlu,hun,_hsize,_hlo,hu,htouch⟩ := strict_grid_touch_block
    (yFine P Q.n) (actual_grid_strict_mono Q).2 Q.n
    (show yFine P Q.n 0 < -P.ε by rw [yFine,affine_grid_zero];linarith [P.ε_R])
    (show -P.ε<yFine P Q.n (Q.n+1) by rw [yFine,affine_grid_end];linarith [P.ε_pos])
  have hlast := (htouch (up-1) (by omega)).mpr (show lo≤up-1 ∧ up-1<up by omega)
  have hup : up-1+1=up := by omega
  have he : LowerOriginEndpoint P Q.n (up-1) := ⟨hlast.1,by simpa only [hup] using hu⟩
  have hs := ((fine_steps P Q.fine).2 (up-1)).2
  refine ⟨up-1,by omega,he,?_,?_⟩
  · linarith [he.1,P.ε_pos]
  · linarith [he.2]

theorem actual_lower_cut_endpoint_unique {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {B C : ℕ}
    (hB : LowerOriginEndpoint P Q.n B) (hC : LowerOriginEndpoint P Q.n C) : B=C := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hm := (actual_grid_strict_mono Q).2.monotone (show B+1≤C by omega)
    linarith [hB.2,hC.1]
  · have hm := (actual_grid_strict_mono Q).2.monotone (show C+1≤B by omega)
    linarith [hC.2,hB.1]

end RWZ.SpectralContourCompletion
