import RWZ.SpectralContourRefinementLocalization

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Points on opposite physical FIRST columns are still uniformly close.
This is precisely the geometry needed by the common two-bank axis mask. -/
theorem fine_axis_columns_close {ell : ℕ} {hell : 2≤ell} {c h : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P h n) (hh : 0<h)
    {σ τ : ℝ} (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1)
    {j : ℕ} (hj : j<n+1) {z w : ℂ}
    (hz : z∈cellRect σ (xFine P n 0) (xFine P n 1) (yFine P n j) (yFine P n (j+1)))
    (hw : w∈cellRect τ (xFine P n 0) (xFine P n 1) (yFine P n j) (yFine P n (j+1))) :
    boxDistance z w<2*h := by
  have hg := fine_bounds P n
  have hcol : xFine P n 1<h := by
    have hs := ((fine_steps P hf).1 0).2
    simpa only [xFine,affine_grid_zero,sub_zero] using hs
  have hrz := (cell_abs_real hσ (hg.1 0 (by omega)).1 (hg.1 0 (by omega)).2.1 hz).2.trans_lt hcol
  have hrw := (cell_abs_real hτ (hg.1 0 (by omega)).1 (hg.1 0 (by omega)).2.1 hw).2.trans_lt hcol
  have hr : |z.re-w.re|<2*h := by
    have he : |z.re-w.re|≤|z.re|+|w.re| := by simpa using abs_sub_le z.re 0 w.re
    linarith
  change z.re∈Set.uIcc _ _ ∧ z.im∈Set.uIcc _ _ at hz
  change w.re∈Set.uIcc _ _ ∧ w.im∈Set.uIcc _ _ at hw
  rw [Set.uIcc_of_le (hg.2 j hj).2.1] at hz hw
  have hi : |z.im-w.im|≤yFine P n (j+1)-yFine P n j := abs_le.mpr ⟨by linarith [hz.2.1,hw.2.2],by linarith [hz.2.2,hw.2.1]⟩
  exact max_lt hr ((hi.trans_lt ((fine_steps P hf).2 j).2).trans (by linarith))

/-- Every WHOLE deleted fine cell is supported either in the origin
window or in ONE local pole window. The subsequent disjointness theorem
therefore separates deleted components without discarding their edges. -/
theorem actual_deleted_cell_localization {ell : ℕ} {hell : 2≤ell} {c h : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P h n) (hh : 0<h)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<n+1) (hj : j<n+1)
    (hd : meshWeight P.F P.ε σ (xFine P n) (yFine P n) i j=0) :
    (∀ z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)),
      z∈originBox (P.ε+2*h)) ∨
    ∃ k∈P.F,∀ z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)),
      z∈poleWindow k h := by
  have finish (w : ℂ) (hb : w∈P.F ∨ w∈originBox P.ε)
      (hn : ∀ z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)),boxDistance z w<2*h) :
      (∀ z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)),z∈originBox (P.ε+2*h)) ∨
      ∃ k∈P.F,∀ z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)),z∈poleWindow k h := by
    rcases hb with hp|ho
    · exact Or.inr ⟨w,hp,hn⟩
    · left
      intro z hz
      have hw : boxRadius w<P.ε := max_lt ho.1 ho.2
      have hb := box_radius_compare z w
      have hnz := hn z hz
      have hrad : boxRadius z<P.ε+2*h := by linarith
      exact ⟨(le_max_left _ _).trans_lt hrad,(le_max_right _ _).trans_lt hrad⟩
  rcases deleted_cell_witness P.F P.ε (xFine P n) (yFine P n) hd with hs|ha
  · obtain ⟨w,hw,hb⟩ := hs
    apply finish w hb
    intro z hz
    have hs := fine_cell_coordinate_span P hf hσ hi hj hz hw
    exact (max_lt hs.1 hs.2).trans (by linarith)
  · obtain ⟨hi0,τ,hτ,w,hw,hb⟩ := ha
    subst i
    exact finish w hb (fun z hz => fine_axis_columns_close P hf hh hσ hτ hj hz hw)

/-- With the automatically derived axis clearance, a finite pole seen
by either first-column bank is genuinely ON the cut, never an opposite
strict-bank pole inadvertently paired by a coarse axis mask. -/
theorem actual_axis_pole_is_cut {ell : ℕ} {hell : 2≤ell} {c h : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P h n) (hh : 0<h)
    (ha : ∀ k∈P.F,k.re≠0→16*h≤|k.re|)
    {τ : ℝ} (hτ : τ=1 ∨ τ= -1) {j : ℕ} {k : ℂ} (hk : k∈P.F)
    (hm : k∈cellRect τ (xFine P n 0) (xFine P n 1) (yFine P n j) (yFine P n (j+1))) : k.re=0 := by
  by_contra hn
  have hcol : xFine P n 1<h := by
    have hs := ((fine_steps P hf).1 0).2
    simpa only [xFine,affine_grid_zero,sub_zero] using hs
  have hg := fine_bounds P n
  have hl := (cell_abs_real hτ (hg.1 0 (by omega)).1 (hg.1 0 (by omega)).2.1 hm).2.trans_lt hcol
  have hb := ha k hk hn
  linarith

end RWZ.SpectralContourRefinement
