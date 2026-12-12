import RWZ.SpectralContourRefinementNamed

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Half-open lower cell, retaining the cell on the RIGHT of a grid line. -/
theorem grid_lower_cell (x : ℕ→ℝ) (hx : StrictMono x) (n : ℕ) {u : ℝ}
    (hu : x 0 ≤ u) (hv : u < x (n+1)) :
    ∃ lo < n+1,x lo ≤ u ∧ u < x (lo+1) := by
  obtain ⟨i,hi,hl,hr⟩ := grid_cell_exists x n hu hv.le
  by_cases he : u=x (i+1)
  · have hin : i+1 < n+1 := hx.lt_iff_lt.mp (he ▸ hv)
    exact ⟨i+1,hin,by rw [he],by rw [he];exact hx (by omega)⟩
  · exact ⟨i,hi,hl,lt_of_le_of_ne hr he⟩

/-- Half-open upper cell; a boundary at a grid line keeps the LEFT cell. -/
theorem grid_upper_cell (x : ℕ→ℝ) (hx : StrictMono x) (n : ℕ) {u : ℝ}
    (hu : x 0 < u) (hv : u ≤ x (n+1)) :
    ∃ up : ℕ,0 < up ∧ up ≤ n+1 ∧ x (up-1) < u ∧ u ≤ x up := by
  obtain ⟨i,hi,hl,hr⟩ := grid_cell_exists x n hu.le hv
  by_cases he : u=x i
  · have hip : 0 < i := by
      by_contra hn
      have hz : i=0 := by omega
      subst i
      linarith
    refine ⟨i,hip,by omega,?_,?_⟩
    · rw [he];exact hx (by omega)
    · rw [he]
  · exact ⟨i+1,by omega,by omega,by simpa using lt_of_le_of_ne hl (Ne.symm he),hr⟩

/-- Closed cells intersecting ONE OPEN interval form a consecutive block.
Cells merely touching an excluded endpoint are correctly omitted. -/
theorem open_interval_grid_block (x : ℕ→ℝ) (hx : StrictMono x) (n : ℕ) {a b : ℝ}
    (ha : x 0 ≤ a) (hab : a < b) (hb : b ≤ x (n+1)) :
    ∃ lo up : ℕ,lo < up ∧ up ≤ n+1 ∧ x lo ≤ a ∧ a < x (lo+1) ∧
      x (up-1) < b ∧ b ≤ x up ∧
      ∀ j < n+1,(x j < b ∧ a < x (j+1) ↔ lo ≤ j ∧ j < up) := by
  obtain ⟨lo,hlo,hl,hr⟩ := grid_lower_cell x hx n ha (hab.trans_le hb)
  obtain ⟨up,hup,hun,hu,hv⟩ := grid_upper_cell x hx n (ha.trans_lt hab) hb
  have hlu : lo < up := hx.lt_iff_lt.mp (hl.trans_lt (hab.trans_le hv))
  refine ⟨lo,up,hlu,hun,hl,hr,hu,hv,?_⟩
  intro j hj
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · by_contra hn
      have hm := hx.monotone (show j+1 ≤ lo by omega)
      linarith
    · by_contra hn
      have hm := hx.monotone (show up ≤ j by omega)
      linarith
  · rintro ⟨h1,h2⟩
    constructor
    · exact (hx.monotone (show j ≤ up-1 by omega)).trans_lt hu
    · exact hr.trans_le (hx.monotone (by omega))

end RWZ.SpectralContourRefinement
