import RWZ.SpectralContourRefinementLiteralCut

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- A cut point has one first column on EACH bank and one or two rows. -/
structure AxisPoleBlock {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (k : ℂ) where
  bottom : ℕ
  top : ℕ
  bottom_pos : 0 < bottom
  height_pos : bottom < top
  top_le : top ≤ Q.n
  height_two : top ≤ bottom+2
  imag_bottom : yFine P Q.n bottom < k.im
  imag_top : k.im < yFine P Q.n top
  touches : ∀ σ : ℝ,σ=1 ∨ σ= -1 → ∀ i < Q.n+1,∀ j < Q.n+1,
    (k∈fineCell P Q.n σ i j ↔ i=0 ∧ (bottom ≤ j ∧ j < top))

/-- Actual automatic axial geometry. No equality of the two physical
bank germs is asserted at the cut point. -/
theorem actual_axis_pole_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {k : ℂ}
    (hk : k∈P.F) (hr : k.re=0) : Nonempty (AxisPoleBlock Q k) := by
  have hy := (actual_grid_strict_mono Q).2
  have hm := P.margin k hk
  have hy0 : yFine P Q.n 0 < k.im := by rw [yFine,affine_grid_zero];linarith [P.δ_pos]
  have hy1 : k.im < yFine P Q.n (Q.n+1) := by rw [yFine,affine_grid_end];linarith [P.δ_pos]
  obtain ⟨B,V,hBV,hVn,hV2,hB,hV,hjy⟩ := strict_grid_touch_block _ hy Q.n hy0 hy1
  have ht : ∀ σ : ℝ,σ=1 ∨ σ= -1 → ∀ i < Q.n+1,∀ j < Q.n+1,
      (k∈fineCell P Q.n σ i j ↔ i=0 ∧ (B ≤ j ∧ j < V)) := by
    intro σ hσ i hi j hj
    change k∈cellRect _ _ _ _ _ ↔ _
    rw [cell_signed_coordinates hσ ((fine_bounds P Q.n).1 i hi).2.1
      ((fine_bounds P Q.n).2 j hj).2.1,hjy j hj,hr,mul_zero]
    have he : (xFine P Q.n i ≤ 0 ∧ 0 ≤ xFine P Q.n (i+1)) ↔ i=0 := by
      constructor
      · intro hc
        have hh : xFine P Q.n i ≤ xFine P Q.n 0 := by simpa [xFine,affine_grid_zero] using hc.1
        have := (actual_grid_strict_mono Q).1.le_iff_le.mp hh
        omega
      · rintro rfl
        exact ⟨by simp [xFine,affine_grid_zero],
          ((fine_bounds P Q.n).1 0 (by omega)).1.trans ((fine_bounds P Q.n).1 0 (by omega)).2.1⟩
    rw [he]
  have hBp : 0 < B := by
    by_contra hn
    have hz : B=0 := by omega
    subst B
    have hc := (ht 1 (Or.inl rfl) 0 (by omega) 0 (by omega)).mpr ⟨rfl,le_rfl,hBV⟩
    exact ((fine_boundary_clean P Q.fine (Or.inl rfl)).2.1 0 (by omega) k hc).1 hk
  have hVi : V ≤ Q.n := by
    by_contra hn
    have hz : V=Q.n+1 := by omega
    have hc := (ht 1 (Or.inl rfl) 0 (by omega) Q.n (by omega)).mpr ⟨rfl,by omega,by omega⟩
    exact ((fine_boundary_clean P Q.fine (Or.inl rfl)).1 0 (by omega) k hc).1 hk
  exact ⟨⟨B,V,hBp,hBV,hVi,hV2,hB,hV,ht⟩⟩

theorem axis_pole_mark_eq_block {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (G : AxisPoleBlock Q k) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    {i j : ℕ} (hi : i < Q.n+1) (hj : j < Q.n+1) :
    poleMark P Q.n k σ i j=stepMark 0 1 i*stepMark G.bottom G.top j := by
  classical
  unfold poleMark stepMark
  rw [G.touches σ hσ i hi j hj]
  simp only [Nat.zero_le,true_and,Nat.lt_one_iff]
  split_ifs <;> first | tauto | norm_num

/-- Literal three-edge bank shell. The missing axial edge is NOT filled
with an assumed common trace; the two bank shells remain separate. -/
theorem actual_axis_pole_discrete_shell {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ}
    (G : AxisPoleBlock Q k) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let H := meshH (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    let V := meshV (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    componentHalfCycle P Q.n (poleMark P Q.n k σ) p σ T X Y=
      H 0 G.bottom-H 0 G.top+
      ((σ:ℂ)*I)*(∑ j∈range (Q.n+1),stepMark G.bottom G.top j*V 1 j) := by
  dsimp only
  unfold componentHalfCycle
  rw [exclusion_congr_cells _ _ _
    (fun i j => stepMark 0 1 i*stepMark G.bottom G.top j) _ _ _
    (fun i hi j hj => axis_pole_mark_eq_block G hσ hi hj)]
  have hn : 1 ≤ Q.n := by have := G.bottom_pos;have := G.height_pos;have := G.top_le;omega
  rw [block_exclusion_boundary _ _ _ _ 0 1 _ _ (by omega) hn G.height_pos G.top_le]
  simp [stepMark,Nat.ne_of_gt G.bottom_pos]

end RWZ.SpectralContourRefinement
