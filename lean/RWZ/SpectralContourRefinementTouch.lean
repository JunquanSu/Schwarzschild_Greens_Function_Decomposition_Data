import RWZ.SpectralContourRefinement

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def fineCell {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (σ : ℝ) (i j : ℕ) : Set ℂ :=
  cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1))

def originTouches {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (σ : ℝ) (i j : ℕ) : Prop :=
  ∃ z∈fineCell P n σ i j,z∈originBox P.ε

noncomputable def originMark {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (σ : ℝ) (i j : ℕ) : ℂ := by
  classical
  exact if originTouches P n σ i j then 1 else 0

noncomputable def poleMark {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (k : ℂ) (σ : ℝ) (i j : ℕ) : ℂ := by
  classical
  exact if k∈fineCell P n σ i j then 1 else 0

noncomputable def cleanMark {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (σ : ℝ) (i j : ℕ) : ℂ := by
  classical
  exact if cleanCell P.F P.ε σ (xFine P n) (yFine P n) i j then 1 else 0

/-- The common first-column mask is genuinely the same as either bank's
geometric cleanliness, because every actual finite point in it is axial. -/
theorem actual_first_column_clean_transfer {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ τ : ℝ} (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1)
    {j : ℕ} (hj : j<Q.n+1)
    (hc : cleanCell P.F P.ε σ (xFine P Q.n) (yFine P Q.n) 0 j) :
    cleanCell P.F P.ε τ (xFine P Q.n) (yFine P Q.n) 0 j := by
  intro k hk
  have hg := fine_bounds P Q.n
  have hy : k.im∈Icc (yFine P Q.n j) (yFine P Q.n (j+1)) := by
    have ht := (show k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _ from hk).2
    rwa [uIcc_of_le (hg.2 j hj).2.1] at ht
  have hz : point σ 0 k.im∈cellRect σ (xFine P Q.n 0) (xFine P Q.n 1)
      (yFine P Q.n j) (yFine P Q.n (j+1)) := by
    apply point_mem_cell hσ (hg.1 0 (by omega)).2.1 (hg.2 j hj).2.1
    · exact ⟨by simp [xFine,affine_grid_zero],(hg.1 0 (by omega)).1.trans (hg.1 0 (by omega)).2.1⟩
    · exact hy
  refine ⟨?_,?_⟩
  · intro hF
    have hzero := actual_axis_pole_is_cut P Q.fine Q.h_pos Q.axis_gap hτ hF hk
    have he : point σ 0 k.im=k := by apply Complex.ext <;> simp [point,hzero]
    apply (hc _ hz).1
    rw [he]
    exact hF
  · intro ho
    apply (hc _ hz).2
    simpa [originBox,point] using And.intro P.ε_pos ho.2

/-- Hence the actual bank weight has no hidden opposite-bank pole label. -/
theorem actual_mesh_weight_eq_clean {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hj : j<Q.n+1) :
    meshWeight P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j=
      cleanMark P Q.n σ i j := by
  classical
  unfold cleanMark
  by_cases hc : cleanCell P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j
  · rw [if_pos hc]
    apply clean_mesh_weight_one _ _ _ _ _ _ hc
    intro hi
    subst i
    exact ⟨actual_first_column_clean_transfer Q hσ (Or.inl rfl) hj hc,
      actual_first_column_clean_transfer Q hσ (Or.inr rfl) hj hc⟩
  · rw [if_neg hc]
    rcases mesh_weight_binary P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j with h|h
    · exact h
    · exact False.elim (hc (mesh_weight_clean _ _ hσ _ _ _ _ h))

theorem actual_touch_unique {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<Q.n+1) (hj : j<Q.n+1)
    {k l : ℂ} (hk : k∈P.F) (hl : l∈P.F)
    (hkt : k∈fineCell P Q.n σ i j) (hlt : l∈fineCell P Q.n σ i j) : k=l := by
  by_contra hne
  have hd := fine_cell_coordinate_span P Q.fine hσ hi hj hkt hlt
  have hb : boxDistance k l<Q.h := max_lt hd.1 hd.2
  have hp := Q.pole_gap k hk l hl hne
  linarith [Q.h_pos]

theorem actual_touch_not_origin {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<Q.n+1) (hj : j<Q.n+1)
    {k : ℂ} (hk : k∈P.F) (hkt : k∈fineCell P Q.n σ i j) :
    ¬originTouches P Q.n σ i j := by
  rintro ⟨z,hz,ho⟩
  have hd := fine_cell_coordinate_span P Q.fine hσ hi hj hkt hz
  have hb : boxDistance k z<Q.h := max_lt hd.1 hd.2
  have hr : boxRadius z<P.ε := max_lt ho.1 ho.2
  have ht := box_radius_compare k z
  have hg := Q.origin_gap k hk
  linarith [Q.h_pos]

end RWZ.SpectralContourRefinement
