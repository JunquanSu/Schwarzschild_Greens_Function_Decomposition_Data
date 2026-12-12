import RWZ.SpectralAxisNamedEdges

namespace RWZ.SpectralAxisNamed
open Set Filter Complex Metric Finset MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement SpectralAxisBlock
open scoped Topology BigOperators Interval

theorem axis_width {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) :
    0<xFine P Q.n 1 ∧ xFine P Q.n 1<Q.h := by
  have h := (fine_steps P Q.fine).1 0
  have hz : xFine P Q.n 0=0 := by simp [xFine,affine_grid_zero]
  simpa only [Nat.zero_add,hz,sub_zero] using h

theorem axis_height {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} (G : AxisPoleBlock Q k) :
    yFine P Q.n G.top-yFine P Q.n G.bottom<2*Q.h := by
  have hm := (actual_grid_strict_mono Q).2.monotone G.height_two
  have h1 := ((fine_steps P Q.fine).2 G.bottom).2
  have h2 := ((fine_steps P Q.fine).2 (G.bottom+1)).2
  rw [show G.bottom+1+1=G.bottom+2 by omega] at h2
  linarith

theorem axis_top_negative {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {v : ℝ}
    (hv : 0<v) (hk : cutPoint v∈P.F) (G : AxisPoleBlock Q (cutPoint v)) :
    yFine P Q.n G.top<0 := by
  have hg := Q.origin_gap (cutPoint v) hk
  have hc := cut_point_components v
  have hr : boxRadius (cutPoint v)=v := by
    rw [boxRadius,hc.1,hc.2]
    simp only [abs_zero,abs_neg,abs_of_pos hv,max_eq_right hv.le]
  rw [hr] at hg
  have hheight := axis_height G
  have hb := G.imag_bottom
  rw [hc.2] at hb
  linarith [P.ε_pos,Q.h_pos]

/-- The complete paired block fits in a derived radius3h. This explicit
bound makes the local analytic-window selection automatic. -/
theorem axis_block_in_ball {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (hk : k.re=0) (G : AxisPoleBlock Q k) :
    (uIcc (-xFine P Q.n 1) (xFine P Q.n 1) ×ℂ
      uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top))⊆ball k (3*Q.h) := by
  have hw := axis_width Q
  have hheight := axis_height G
  have hy := (actual_grid_strict_mono Q).2 G.height_pos
  intro z hz
  change z.re∈uIcc (-xFine P Q.n 1) (xFine P Q.n 1) ∧
    z.im∈uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top) at hz
  rw [uIcc_of_le (by linarith [hw.1] : -xFine P Q.n 1≤xFine P Q.n 1),uIcc_of_le hy.le] at hz
  have hx : |(z-k).re|<Q.h := by
    rw [Complex.sub_re,hk,sub_zero]
    exact (abs_le.mpr hz.1).trans_lt hw.2
  have hiy : |(z-k).im|<2*Q.h := by
    rw [Complex.sub_im]
    apply (abs_le.mpr (show -(yFine P Q.n G.top-yFine P Q.n G.bottom)≤z.im-k.im ∧
      z.im-k.im≤yFine P Q.n G.top-yFine P Q.n G.bottom from
      ⟨by linarith [hz.2.1,G.imag_top],by linarith [hz.2.2,G.imag_bottom]⟩)).trans_lt hheight
  rw [mem_ball,dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

end RWZ.SpectralAxisNamed
