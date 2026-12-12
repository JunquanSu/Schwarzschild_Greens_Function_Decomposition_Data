import RWZ.SpectralContourRefinementBoundary
import RWZ.SpectralContourRefinementSeparation

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem cell_coordinate_span {σ a b u v : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hab : a≤b) (huv : u≤v) {z w : ℂ}
    (hz : z∈cellRect σ a b u v) (hw : w∈cellRect σ a b u v) :
    |z.re-w.re|≤b-a ∧ |z.im-w.im|≤v-u := by
  change z.re∈Set.uIcc (σ*a) (σ*b) ∧ z.im∈Set.uIcc u v at hz
  change w.re∈Set.uIcc (σ*a) (σ*b) ∧ w.im∈Set.uIcc u v at hw
  rw [Set.uIcc_of_le huv] at hz hw
  rcases hσ with rfl|rfl
  · simp only [one_mul,Set.uIcc_of_le hab] at hz hw
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,hw.1.1,hw.1.2,hw.2.1,hw.2.2]
  · simp only [neg_one_mul,Set.uIcc_of_ge (neg_le_neg hab)] at hz hw
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith [hz.1.1,hz.1.2,hz.2.1,hz.2.2,hw.1.1,hw.1.2,hw.2.1,hw.2.2]

theorem fine_cell_coordinate_span {ell : ℕ} {hell : 2≤ell} {c h : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P h n)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {i j : ℕ} (hi : i<n+1) (hj : j<n+1)
    {z w : ℂ} (hz : z∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1)))
    (hw : w∈cellRect σ (xFine P n i) (xFine P n (i+1)) (yFine P n j) (yFine P n (j+1))) :
    |z.re-w.re|<h ∧ |z.im-w.im|<h := by
  have hg := fine_bounds P n
  have hd := cell_coordinate_span hσ (hg.1 i hi).2.1 (hg.2 j hj).2.1 hz hw
  exact ⟨hd.1.trans_lt ((fine_steps P hf).1 i).2,hd.2.trans_lt ((fine_steps P hf).2 j).2⟩

theorem unclean_witness (F : Finset ℂ) (ε σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ)
    (hn : ¬cleanCell F ε σ x y i j) :
    ∃ k∈cellRect σ (x i) (x (i+1)) (y j) (y (j+1)), k∈F ∨ k∈originBox ε := by
  classical
  unfold cleanCell at hn
  push_neg at hn
  obtain ⟨k,hk,hb⟩ := hn
  refine ⟨k,hk,?_⟩
  by_cases hF : k∈F
  · exact Or.inl hF
  · exact Or.inr (hb hF)

/-- Every actually deleted cell has a singularity or origin witness on
one of its physical sides. The common axis weight keeps BOTH banks. -/
theorem deleted_cell_witness (F : Finset ℂ) (ε : ℝ) {σ : ℝ}
    (x y : ℕ→ℝ) {i j : ℕ}
    (hz : meshWeight F ε σ x y i j=0) :
    (∃ k∈cellRect σ (x i) (x (i+1)) (y j) (y (j+1)), k∈F ∨ k∈originBox ε) ∨
    (i=0 ∧ ∃ τ : ℝ,(τ=1 ∨ τ= -1) ∧
      ∃ k∈cellRect τ (x 0) (x 1) (y j) (y (j+1)), k∈F ∨ k∈originBox ε) := by
  classical
  by_cases hi : i=0
  · right
    refine ⟨hi,?_⟩
    have hn : ¬(cleanCell F ε 1 x y 0 j ∧ cleanCell F ε (-1) x y 0 j) := by
      intro hc
      simp only [meshWeight,hi,ite_true,if_pos hc] at hz
      exact one_ne_zero hz
    rcases not_and_or.mp hn with hp|hm
    · exact ⟨1,Or.inl rfl,unclean_witness F ε 1 x y 0 j hp⟩
    · exact ⟨-1,Or.inr rfl,unclean_witness F ε (-1) x y 0 j hm⟩
  · left
    apply unclean_witness F ε σ x y i j
    intro hc
    have haxis : i=0→cleanCell F ε 1 x y i j ∧ cleanCell F ε (-1) x y i j := fun h => False.elim (hi h)
    have ho := clean_mesh_weight_one F ε x y i j hc haxis
    exact one_ne_zero (ho.symm.trans hz)

end RWZ.SpectralContourRefinement
