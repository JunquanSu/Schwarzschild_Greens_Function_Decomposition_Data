import RWZ.SpectralContourRefinementTouch

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Exact indicator identity on the SAME actual fine grid. In particular
there is no overlap correction hidden in the named component sum. -/
theorem actual_mask_decomposition {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<Q.n+1) (hj : j<Q.n+1) :
    meshWeight P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j=
      1-originMark P Q.n σ i j-∑ k∈P.F,poleMark P Q.n k σ i j := by
  classical
  rw [actual_mesh_weight_eq_clean Q hσ hj]
  by_cases ho : originTouches P Q.n σ i j
  · have hs : (∑ k∈P.F,poleMark P Q.n k σ i j)=0 := by
      apply sum_eq_zero
      intro k hk
      have hn : k∉fineCell P Q.n σ i j := fun ht => actual_touch_not_origin Q hσ hi hj hk ht ho
      simp [poleMark,hn]
    have hn : ¬cleanCell P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j := by
      intro hc
      obtain ⟨z,hz,hzo⟩ := ho
      exact (hc z hz).2 hzo
    simp [cleanMark,originMark,ho,hn,hs]
  · by_cases hp : ∃ k∈P.F,k∈fineCell P Q.n σ i j
    · obtain ⟨k,hk,hkt⟩ := hp
      have hs : (∑ l∈P.F,poleMark P Q.n l σ i j)=1 := by
        rw [sum_eq_single k]
        · simp [poleMark,hkt]
        · intro l hl hne
          have hn : l∉fineCell P Q.n σ i j := by
            intro hlt
            exact hne (actual_touch_unique Q hσ hi hj hl hk hlt hkt)
          simp [poleMark,hn]
        · exact fun hn => False.elim (hn hk)
      have hn : ¬cleanCell P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j := by
        intro hc
        exact (hc k hkt).1 hk
      simp [cleanMark,originMark,ho,hn,hs]
    · have hs : (∑ k∈P.F,poleMark P Q.n k σ i j)=0 := by
        apply sum_eq_zero
        intro k hk
        have hn : k∉fineCell P Q.n σ i j := fun ht => hp ⟨k,hk,ht⟩
        simp [poleMark,hn]
      have hc : cleanCell P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j := by
        intro z hz
        exact ⟨fun hF => hp ⟨z,hF,hz⟩,fun hzo => ho ⟨z,hz,hzo⟩⟩
      simp [cleanMark,originMark,ho,hc,hs]

/-- Distinct actual points never label the same deleted fine cell. -/
theorem actual_pole_marks_disjoint {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<Q.n+1) (hj : j<Q.n+1)
    {k l : ℂ} (hk : k∈P.F) (hl : l∈P.F) (hne : k≠l) :
    poleMark P Q.n k σ i j*poleMark P Q.n l σ i j=0 := by
  classical
  by_cases ht : k∈fineCell P Q.n σ i j
  · have hn : l∉fineCell P Q.n σ i j := fun ht' => hne (actual_touch_unique Q hσ hi hj hk hl ht ht')
    simp [poleMark,hn]
  · simp [poleMark,ht]

end RWZ.SpectralContourRefinement
