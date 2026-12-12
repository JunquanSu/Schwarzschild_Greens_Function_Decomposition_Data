import RWZ.SpectralContourRefinementRectangle
import RWZ.SpectralContourRefinementBlockBoundary

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Geometry only. No desired analytic or contour conclusion is a field. -/
structure StrictPoleBlock {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (k : ℂ) (σ : ℝ) where
  left : ℕ
  right : ℕ
  bottom : ℕ
  top : ℕ
  left_pos : 0 < left
  bottom_pos : 0 < bottom
  width_pos : left < right
  height_pos : bottom < top
  right_le : right ≤ Q.n
  top_le : top ≤ Q.n
  width_two : right ≤ left+2
  height_two : top ≤ bottom+2
  real_left : xFine P Q.n left < σ*k.re
  real_right : σ*k.re < xFine P Q.n right
  imag_bottom : yFine P Q.n bottom < k.im
  imag_top : k.im < yFine P Q.n top
  touches : ∀ i < Q.n+1,∀ j < Q.n+1,
    (k∈fineCell P Q.n σ i j ↔ (left ≤ i ∧ i < right) ∧ (bottom ≤ j ∧ j < top))

/-- Actual physical construction; grid-line poles keep the complete
1/2/4-cell block, strictly away from all external collars. -/
theorem actual_strict_pole_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {k : ℂ} (hk : k∈P.F) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re) :
    Nonempty (StrictPoleBlock Q k σ) := by
  obtain ⟨L,U,B,D,hLU,hUn,hU2,hBD,hDn,hD2,hL,hU,hB,hD,ht⟩ :=
    actual_strict_bank_touch_rectangle Q hk hσ hs
  have hLB : k∈fineCell P Q.n σ L B :=
    (ht L (by omega) B (by omega)).mpr ⟨⟨le_rfl,hLU⟩,le_rfl,hBD⟩
  have hLp : 0 < L := by
    by_contra hn
    have hz : L=0 := by omega
    subst L
    have he := actual_axis_pole_is_cut P Q.fine Q.h_pos Q.axis_gap hσ hk hLB
    simp [he] at hs
  have hBp : 0 < B := by
    by_contra hn
    have hz : B=0 := by omega
    subst B
    exact ((fine_boundary_clean P Q.fine hσ).2.1 L (by omega) k hLB).1 hk
  have hUi : U ≤ Q.n := by
    by_contra hn
    have he : U=Q.n+1 := by omega
    have hm : k∈fineCell P Q.n σ Q.n B :=
      (ht Q.n (by omega) B (by omega)).mpr ⟨⟨by omega,by omega⟩,le_rfl,hBD⟩
    exact ((fine_boundary_clean P Q.fine hσ).2.2 B (by omega) k hm).1 hk
  have hDi : D ≤ Q.n := by
    by_contra hn
    have he : D=Q.n+1 := by omega
    have hm : k∈fineCell P Q.n σ L Q.n :=
      (ht L (by omega) Q.n (by omega)).mpr ⟨⟨le_rfl,hLU⟩,by omega,by omega⟩
    exact ((fine_boundary_clean P Q.fine hσ).1 L (by omega) k hm).1 hk
  exact ⟨⟨L,U,B,D,hLp,hBp,hLU,hBD,hUi,hDi,hU2,hD2,hL,hU,hB,hD,ht⟩⟩

theorem pole_mark_eq_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (G : StrictPoleBlock Q k σ) {i j : ℕ} (hi : i < Q.n+1) (hj : j < Q.n+1) :
    poleMark P Q.n k σ i j=stepMark G.left G.right i*stepMark G.bottom G.top j := by
  classical
  unfold poleMark stepMark
  rw [G.touches i hi j hj]
  split_ifs <;> first | tauto | norm_num

/-- Named component = literal four rectangular boundary edge SUMS.
All internal grid edges cancel, including ones through a grid-line pole. -/
theorem actual_pole_block_discrete_cycle {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (G : StrictPoleBlock Q k σ) (p : Parity) (T X Y : ℝ) :
    let H := meshH (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    let V := meshV (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    componentHalfCycle P Q.n (poleMark P Q.n k σ) p σ T X Y=
      (∑ i∈range (Q.n+1),stepMark G.left G.right i*(H i G.bottom-H i G.top))+
      ((σ:ℂ)*I)*(∑ j∈range (Q.n+1),stepMark G.bottom G.top j*(V G.right j-V G.left j)) := by
  dsimp only
  unfold componentHalfCycle
  rw [exclusion_congr_cells _ _ _
    (fun i j => stepMark G.left G.right i*stepMark G.bottom G.top j) _ _ _
    (fun i hi j hj => pole_mark_eq_block G hi hj)]
  rw [block_exclusion_boundary _ _ _ _ _ _ _ _ G.width_pos G.right_le G.height_pos G.top_le]
  simp only [if_neg (Nat.ne_of_gt G.left_pos),if_neg (Nat.ne_of_gt G.bottom_pos)]

end RWZ.SpectralContourRefinement
