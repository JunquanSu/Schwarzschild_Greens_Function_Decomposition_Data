import RWZ.SpectralContourRefinementOriginTouch

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- ONLY automatic geometry of cells touching the OPEN original origin
box. Both physical banks use the SAME right/bottom/top grid indices. -/
structure OriginGridBlock {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) where
  right : ℕ
  bottom : ℕ
  top : ℕ
  right_pos : 0 < right
  right_le : right ≤ Q.n
  bottom_pos : 0 < bottom
  height_pos : bottom < top
  top_le : top ≤ Q.n
  right_ge : P.ε ≤ xFine P Q.n right
  right_lt : xFine P Q.n right < P.ε+Q.h
  bottom_le : yFine P Q.n bottom ≤ -P.ε
  bottom_gt : -P.ε-Q.h < yFine P Q.n bottom
  top_ge : P.ε ≤ yFine P Q.n top
  top_lt : yFine P Q.n top < P.ε+Q.h
  touches : ∀ σ : ℝ,σ=1 ∨ σ= -1 → ∀ i < Q.n+1,∀ j < Q.n+1,
    (originTouches P Q.n σ i j ↔ i < right ∧ bottom ≤ j ∧ j < top)

theorem actual_origin_grid_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) : Nonempty (OriginGridBlock Q) := by
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  obtain ⟨U,hUp,hUn,hUl,hUg⟩ := grid_upper_cell (xFine P Q.n) hx Q.n
    (show xFine P Q.n 0 < P.ε by simpa [xFine,affine_grid_zero] using P.ε_pos)
    (show P.ε ≤ xFine P Q.n (Q.n+1) by simpa [xFine,affine_grid_end] using P.ε_R.le)
  obtain ⟨B,V,hBV,hVn,hBl,hBr,hVl,hVr,hrows⟩ :=
    open_interval_grid_block (yFine P Q.n) hy Q.n
      (show yFine P Q.n 0 ≤ -P.ε by rw [yFine,affine_grid_zero];linarith [P.ε_R])
      (show -P.ε < P.ε by linarith [P.ε_pos])
      (show P.ε ≤ yFine P Q.n (Q.n+1) by simpa [yFine,affine_grid_end] using P.ε_c.le)
  have ht : ∀ σ : ℝ,σ=1 ∨ σ= -1 → ∀ i < Q.n+1,∀ j < Q.n+1,
      (originTouches P Q.n σ i j ↔ i < U ∧ B ≤ j ∧ j < V) := by
    intro σ hσ i hi j hj
    rw [actual_origin_touches_coordinates P Q.n hσ hi hj,
      strict_grid_below_upper (xFine P Q.n) hx hUp hUl hUg i,hrows j hj]
  have hUi : U ≤ Q.n := by
    by_contra hn
    have he : U=Q.n+1 := by omega
    have ho := (ht 1 (Or.inl rfl) Q.n (by omega) B (by omega)).mpr ⟨by omega,le_rfl,hBV⟩
    obtain ⟨z,hz,hzo⟩ := ho
    exact ((fine_boundary_clean P Q.fine (Or.inl rfl)).2.2 B (by omega) z hz).2 hzo
  have hBp : 0 < B := by
    by_contra hn
    have he : B=0 := by omega
    have ho := (ht 1 (Or.inl rfl) 0 (by omega) 0 (by omega)).mpr ⟨hUp,by omega,by omega⟩
    obtain ⟨z,hz,hzo⟩ := ho
    exact ((fine_boundary_clean P Q.fine (Or.inl rfl)).2.1 0 (by omega) z hz).2 hzo
  have hVi : V ≤ Q.n := by
    by_contra hn
    have he : V=Q.n+1 := by omega
    have ho := (ht 1 (Or.inl rfl) 0 (by omega) Q.n (by omega)).mpr ⟨hUp,by omega,by omega⟩
    obtain ⟨z,hz,hzo⟩ := ho
    exact ((fine_boundary_clean P Q.fine (Or.inl rfl)).1 0 (by omega) z hz).2 hzo
  have hUbound : xFine P Q.n U < P.ε+Q.h := by
    have hd := ((fine_steps P Q.fine).1 (U-1)).2
    rw [show U-1+1=U by omega] at hd
    linarith
  have hBbound : -P.ε-Q.h < yFine P Q.n B := by
    have hd := ((fine_steps P Q.fine).2 B).2
    linarith
  have hVbound : yFine P Q.n V < P.ε+Q.h := by
    have hd := ((fine_steps P Q.fine).2 (V-1)).2
    rw [show V-1+1=V by omega] at hd
    linarith
  exact ⟨⟨U,B,V,hUp,hUi,hBp,hBV,hVi,hUg,hUbound,hBl,hBbound,hVr,hVbound,ht⟩⟩

theorem origin_mark_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i < Q.n+1) (hj : j < Q.n+1) :
    originMark P Q.n σ i j=stepMark 0 G.right i*stepMark G.bottom G.top j := by
  classical
  unfold originMark stepMark
  rw [G.touches σ hσ i hi j hj]
  simp only [Nat.zero_le,true_and]
  split_ifs <;> first | tauto | norm_num

/-- Minimal common-axis dictionary for the external full-cut partition. -/
theorem actual_origin_axis_row {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {j : ℕ} (hj : j < Q.n+1) :
    originMark P Q.n σ 0 j=stepMark G.bottom G.top j := by
  rw [origin_mark_block G hσ (by omega : 0 < Q.n+1) hj]
  simp [stepMark,G.right_pos]

theorem actual_origin_bottom_cutoff {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q) :
    yFine P Q.n G.bottom < 0 ∧ 0 < yFine P Q.n G.top ∧
      0 < -(yFine P Q.n G.bottom) ∧ P.ε ≤ -(yFine P Q.n G.bottom) ∧
      -(yFine P Q.n G.bottom) < P.ε+Q.h ∧ -(yFine P Q.n G.bottom) ≤ P.ε+2*Q.h := by
  have hb := G.bottom_le
  have ht := G.top_ge
  have hbl := G.bottom_gt
  refine ⟨by linarith [P.ε_pos],by linarith [P.ε_pos],by linarith [P.ε_pos],
    by linarith,by linarith,by linarith [Q.h_pos]⟩

/-- Exact half-open lower endpoint, for identification with an externally
constructed full-cut partition cutoff. -/
theorem actual_origin_bottom_next {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q) :
    -P.ε < yFine P Q.n (G.bottom+1) := by
  have hi : 0 < Q.n+1 := by omega
  have hj : G.bottom < Q.n+1 := by have := G.height_pos;have := G.top_le;omega
  have ht := (G.touches 1 (Or.inl rfl) 0 hi G.bottom hj).mpr
    ⟨G.right_pos,le_rfl,G.height_pos⟩
  exact ((actual_origin_touches_coordinates P Q.n (Or.inl rfl) hi hj).mp ht).2.2

/-- No arbitrary lift of the origin cutoff: its lower grid endpoint is
uniquely fixed by the ORIGINAL epsilon and the SAME actual grid. -/
theorem actual_origin_bottom_unique {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {B : ℕ} (hb : yFine P Q.n B ≤ -P.ε) (hn : -P.ε < yFine P Q.n (B+1)) : B=G.bottom := by
  have hm := (actual_grid_strict_mono Q).2.monotone
  have hg := actual_origin_bottom_next G
  apply le_antisymm
  · by_contra h
    have ht := hm (show G.bottom+1 ≤ B by omega)
    linarith
  · by_contra h
    have ht := hm (show B+1 ≤ G.bottom by omega)
    linarith [G.bottom_le]

end RWZ.SpectralContourRefinement
