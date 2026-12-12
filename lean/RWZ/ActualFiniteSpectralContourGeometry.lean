import RWZ.ActualFiniteSpectralContourMasked

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex Finset
open scoped Topology

/-- Three mirrored columns and five rows. The outermost cells form a
derived pole-free collar; interior cells may contain ALL finite poles. -/
noncomputable def xGrid (ε R δ : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else if i=1 then ε else if i=2 then R-δ/2 else R
noncomputable def yGrid (ε R c δ : ℝ) (j : ℕ) : ℝ :=
  if j=0 then -R else if j=1 then -R+δ/2 else if j=2 then -ε else if j=3 then ε else if j=4 then c-δ/2 else c

theorem fixed_grid_bounds {ε R c δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hδR : δ<R-ε) (hδc : δ<c-ε) :
    (∀ i<3, 0≤xGrid ε R δ i ∧ xGrid ε R δ i≤xGrid ε R δ (i+1) ∧ xGrid ε R δ (i+1)≤R) ∧
    (∀ j<5, -R≤yGrid ε R c δ j ∧ yGrid ε R c δ j≤yGrid ε R c δ (j+1) ∧
      yGrid ε R c δ (j+1)≤c) := by
  constructor
  · intro i hi
    interval_cases i <;> norm_num [xGrid] <;> (repeat' constructor) <;> linarith
  · intro j hj
    interval_cases j <;> norm_num [yGrid] <;> (repeat' constructor) <;> linarith

theorem cell_abs_real {σ a b u v : ℝ} (hσ : σ=1 ∨ σ= -1)
    (ha : 0≤a) (hab : a≤b) {k : ℂ} (hk : k∈cellRect σ a b u v) : a≤|k.re| ∧ |k.re|≤b := by
  change k.re∈Set.uIcc (σ*a) (σ*b) ∧ k.im∈Set.uIcc u v at hk
  rcases hσ with rfl|rfl
  · simp only [one_mul,uIcc_of_le hab] at hk
    simpa only [abs_of_nonneg (ha.trans hk.1.1)] using hk.1
  · simp only [neg_one_mul,uIcc_of_ge (neg_le_neg hab)] at hk
    rw [abs_of_nonpos (by linarith [hk.1.2])]
    constructor <;> linarith [hk.1.1,hk.1.2]

/-- Every top/bottom/outer cell is clean by the finite-set MARGIN,
not by a caller's desired holomorphy or nonzero-W assertion. -/
theorem fixed_grid_boundary_clean (F : Finset ℂ) {ε R c δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hδR : δ<R-ε) (hδc : δ<c-ε)
    (hF : ∀ k∈F, |k.re|≤R-δ ∧ -R+δ≤k.im ∧ k.im≤c-δ)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    (∀ i<3, cleanCell F ε σ (xGrid ε R δ) (yGrid ε R c δ) i 4) ∧
    (∀ i<3, cleanCell F ε σ (xGrid ε R δ) (yGrid ε R c δ) i 0) ∧
    (∀ j<5, cleanCell F ε σ (xGrid ε R δ) (yGrid ε R c δ) 2 j) := by
  have hg := fixed_grid_bounds hε hδ hδR hδc
  refine ⟨?_,?_,?_⟩
  · intro i hi k hk
    change k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _ at hk
    rw [uIcc_of_le (hg.2 4 (by norm_num)).2.1] at hk
    have hlo : c-δ/2≤k.im := by simpa [yGrid] using hk.2.1
    refine ⟨?_,?_⟩
    · intro hf; have hp := (hF k hf).2.2; linarith
    · intro ho
      have hu := ho.2
      have hz : 0≤k.im := by linarith
      rw [abs_of_nonneg hz] at hu
      linarith
  · intro i hi k hk
    change k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _ at hk
    rw [uIcc_of_le (hg.2 0 (by norm_num)).2.1] at hk
    have hup : k.im≤ -R+δ/2 := by simpa [yGrid] using hk.2.2
    refine ⟨?_,?_⟩
    · intro hf; have hp := (hF k hf).2.1; linarith
    · intro ho
      have hu := ho.2
      have hz : k.im≤0 := by linarith
      rw [abs_of_nonpos hz] at hu
      linarith
  · intro j hj k hk
    have hh := cell_abs_real hσ (hg.1 2 (by norm_num)).1 (hg.1 2 (by norm_num)).2.1 hk
    have hlo : R-δ/2≤|k.re| := by simpa [xGrid] using hh.1
    refine ⟨?_,?_⟩
    · intro hf; have hp := (hF k hf).1; linarith
    · intro ho; have hp := ho.1; linarith

theorem fixed_grid_boundary_weights (F : Finset ℂ) {ε R c δ : ℝ} (hε : 0<ε) (hδ : 0<δ)
    (hδR : δ<R-ε) (hδc : δ<c-ε)
    (hF : ∀ k∈F, |k.re|≤R-δ ∧ -R+δ≤k.im ∧ k.im≤c-δ)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    (∀ i<3, meshWeight F ε σ (xGrid ε R δ) (yGrid ε R c δ) i 4=1) ∧
    (∀ i<3, meshWeight F ε σ (xGrid ε R δ) (yGrid ε R c δ) i 0=1) ∧
    (∀ j<5, meshWeight F ε σ (xGrid ε R δ) (yGrid ε R c δ) 2 j=1) := by
  have hall {τ : ℝ} (hτ : τ=1 ∨ τ= -1) :=
    fixed_grid_boundary_clean F hε hδ hδR hδc hF hτ
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact clean_mesh_weight_one F ε _ _ i 4 ((hall hσ).1 i hi)
      (fun _ => ⟨(hall (Or.inl rfl)).1 i hi,(hall (Or.inr rfl)).1 i hi⟩)
  · intro i hi
    exact clean_mesh_weight_one F ε _ _ i 0 ((hall hσ).2.1 i hi)
      (fun _ => ⟨(hall (Or.inl rfl)).2.1 i hi,(hall (Or.inr rfl)).2.1 i hi⟩)
  · intro j hj
    exact clean_mesh_weight_one F ε _ _ 2 j ((hall hσ).2.2 j hj) (by intro h; omega)

end RWZ.ActualFiniteSpectralContour
