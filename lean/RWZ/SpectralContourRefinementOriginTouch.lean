import RWZ.SpectralContourRefinementOriginGrid

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem real_interval_meets_open {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    (∃ y∈Set.Icc a b,|y| < ε) ↔ a < ε ∧ -ε < b := by
  constructor
  · rintro ⟨y,hy,habs⟩
    exact ⟨hy.1.trans_lt (abs_lt.mp habs).2,(abs_lt.mp habs).1.trans_le hy.2⟩
  · rintro ⟨ha,hb⟩
    by_cases h0 : 0 ≤ a
    · exact ⟨a,⟨le_rfl,hab⟩,by simpa [abs_of_nonneg h0] using ha⟩
    · by_cases h1 : 0 ≤ b
      · exact ⟨0,⟨(le_of_not_ge h0),h1⟩,by simpa using hε⟩
      · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
        rw [abs_of_neg (lt_of_not_ge h1)]
        linarith

/-- Exact OPEN-origin mask. A cell touching only epsilon is not deleted;
this distinction fixes the actual origin grid edges without fitting. -/
theorem actual_origin_touches_coordinates {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    {i j : ℕ} (hi : i < n+1) (hj : j < n+1) :
    originTouches P n σ i j ↔ xFine P n i < P.ε ∧ yFine P n j < P.ε ∧ -P.ε < yFine P n (j+1) := by
  have hg := fine_bounds P n
  constructor
  · rintro ⟨z,hz,ho⟩
    have hr := (cell_abs_real hσ (hg.1 i hi).1 (hg.1 i hi).2.1 hz).1
    have hy := ((cell_signed_coordinates hσ (hg.1 i hi).2.1 (hg.2 j hj).2.1 z).mp hz).2
    exact ⟨hr.trans_lt ho.1,hy.1.trans_lt (abs_lt.mp ho.2).2,(abs_lt.mp ho.2).1.trans_le hy.2⟩
  · rintro ⟨hr,hy⟩
    obtain ⟨y,hym,hyo⟩ := (real_interval_meets_open (hg.2 j hj).2.1 P.ε_pos).mpr hy
    refine ⟨point σ (xFine P n i) y,point_mem_cell hσ (hg.1 i hi).2.1 (hg.2 j hj).2.1
      ⟨le_rfl,(hg.1 i hi).2.1⟩ hym,?_⟩
    change |(point σ (xFine P n i) y).re| < P.ε ∧ |(point σ (xFine P n i) y).im| < P.ε
    rw [(point_components σ (xFine P n i) y).1,(point_components σ (xFine P n i) y).2]
    have ha : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
    rw [abs_mul,ha,one_mul,abs_of_nonneg (hg.1 i hi).1]
    exact ⟨hr,hyo⟩

theorem strict_grid_below_upper (x : ℕ→ℝ) (hx : StrictMono x) {u : ℝ} {up : ℕ}
    (_hp : 0 < up) (hl : x (up-1) < u) (hr : u ≤ x up) (i : ℕ) :
    x i < u ↔ i < up := by
  constructor
  · intro hi
    by_contra hn
    have hm := hx.monotone (show up ≤ i by omega)
    linarith
  · intro hi
    exact (hx.monotone (show i ≤ up-1 by omega)).trans_lt hl

end RWZ.SpectralContourRefinement
