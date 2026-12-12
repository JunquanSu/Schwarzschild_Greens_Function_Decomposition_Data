import RWZ.SpectralContourCompletionCutGeometry

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

theorem actual_axis_center_below_origin {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {k : ℂ}
    (hk : k∈P.F) (hr : k.re=0) : k.im≤ -P.ε-16*Q.h := by
  have hpossible := ((P.exact_set k).mp hk).2.2
  have hkim : k.im≤0 := le_of_not_gt (fun hi => all_possible_not_upper ell hell hi hpossible)
  have hg := Q.origin_gap k hk
  have he : boxRadius k= -k.im := by
    simp only [boxRadius,hr,abs_zero,abs_of_nonpos hkim,max_eq_right (neg_nonneg.mpr hkim)]
  rw [he] at hg
  linarith

/-- Every axial block is wholly below the actual lower origin endpoint.
The last touching cell is retained even for a center ON a gridline. -/
theorem actual_axis_block_below_endpoint {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (hk : k∈P.F) (hr : k.re=0) (G : AxisPoleBlock Q k) {B : ℕ}
    (he : LowerOriginEndpoint P Q.n B) : G.top≤B := by
  have htop := G.top_le
  have hheight := G.height_pos
  have hbottom := G.bottom_pos
  have hm := (G.touches 1 (Or.inl rfl) 0 (by omega) (G.top-1) (by omega)).mpr
    ⟨rfl,by omega,by omega⟩
  have hy : k.im∈uIcc (yFine P Q.n (G.top-1)) (yFine P Q.n (G.top-1+1)) := hm.2
  rw [uIcc_of_le ((fine_bounds P Q.n).2 (G.top-1) (by omega)).2.1] at hy
  have hs := ((fine_steps P Q.fine).2 (G.top-1)).2
  rw [show G.top-1+1=G.top by omega] at hs
  have hu : yFine P Q.n G.top<k.im+Q.h := by linarith [hy.1]
  have hneg := actual_axis_center_below_origin Q hk hr
  by_contra hn
  have hle : B+1≤G.top := by omega
  have hm' := (actual_grid_strict_mono Q).2.monotone hle
  linarith [he.2,Q.h_pos]

end RWZ.SpectralContourCompletion
