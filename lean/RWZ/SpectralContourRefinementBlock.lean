import RWZ.SpectralContourRefinementTouch

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- A finite chain covers its endpoint interval. -/
theorem grid_cell_exists (x : ℕ→ℝ) (n : ℕ) {u : ℝ}
    (hu : x 0 ≤ u) (hv : u ≤ x (n+1)) :
    ∃ i < n+1,x i ≤ u ∧ u ≤ x (i+1) := by
  induction n with
  | zero => exact ⟨0,by omega,hu,hv⟩
  | succ n ih =>
    by_cases h : u ≤ x (n+1)
    · obtain ⟨i,hi,hl,hr⟩ := ih h
      exact ⟨i,by omega,hl,hr⟩
    · exact ⟨n+1,by omega,(le_of_not_ge h),hv⟩

/-- All closed cells touching an interior point form ONE block of one
or two consecutive intervals. Grid-line points retain BOTH neighbours. -/
theorem strict_grid_touch_block (x : ℕ→ℝ) (hx : StrictMono x) (n : ℕ) {u : ℝ}
    (hu : x 0 < u) (hv : u < x (n+1)) :
    ∃ (lo up : ℕ), lo < up ∧ up ≤ n+1 ∧ up ≤ lo+2 ∧ x lo < u ∧ u < x up ∧
      ∀ i < n+1,((x i ≤ u ∧ u ≤ x (i+1)) ↔ (lo ≤ i ∧ i < up)) := by
  obtain ⟨i,hi,hl,hr⟩ := grid_cell_exists x n hu.le hv.le
  by_cases he : u=x i
  · have hip : 0 < i := by
      by_contra hn
      have : i=0 := by omega
      subst i
      linarith
    have him : i-1 < i := by omega
    refine ⟨i-1,i+1,by omega,by omega,by omega,?_,?_,?_⟩
    · rw [he]
      exact hx him
    · rw [he]
      exact hx (by omega)
    · intro j hj
      rw [he]
      constructor
      · rintro ⟨h1,h2⟩
        have hji : j ≤ i := hx.le_iff_le.mp h1
        have hij : i ≤ j+1 := hx.le_iff_le.mp h2
        omega
      · rintro ⟨h1,h2⟩
        constructor <;> apply hx.monotone <;> omega
  · by_cases he' : u=x (i+1)
    · have hiu : i+1 < n+1 := hx.lt_iff_lt.mp (he' ▸ hv)
      refine ⟨i,i+2,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [he']
        exact hx (by omega)
      · rw [he']
        exact hx (by omega)
      · intro j hj
        rw [he']
        constructor
        · rintro ⟨h1,h2⟩
          have hji : j ≤ i+1 := hx.le_iff_le.mp h1
          have hij : i+1 ≤ j+1 := hx.le_iff_le.mp h2
          omega
        · rintro ⟨h1,h2⟩
          constructor <;> apply hx.monotone <;> omega
    · have hli : x i < u := lt_of_le_of_ne hl (Ne.symm he)
      have hri : u < x (i+1) := lt_of_le_of_ne hr he'
      refine ⟨i,i+1,by omega,by omega,by omega,hli,hri,?_⟩
      intro j hj
      constructor
      · rintro ⟨h1,h2⟩
        have hjl : i ≤ j := by
          by_contra hn
          have hm : x (j+1) ≤ x i := hx.monotone (by omega)
          linarith
        have hjr : j ≤ i := by
          by_contra hn
          have hm : x (i+1) ≤ x j := hx.monotone (by omega)
          linarith
        omega
      · rintro ⟨h1,h2⟩
        have : j=i := by omega
        subst j
        exact ⟨hl,hr⟩

end RWZ.SpectralContourRefinement
