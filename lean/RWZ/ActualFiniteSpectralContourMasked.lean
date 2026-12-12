import RWZ.ActualFiniteSpectralContourExclusions
import RWZ.ActualFiniteSpectralContourCells

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory Finset
open scoped Topology BigOperators

/-- Pure geometry: the closed cell meets neither the automatic finite
possible set nor the open origin cutout. No kernel regularity is input. -/
def cleanCell (F : Finset ℂ) (ε σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : Prop :=
  ∀ k∈cellRect σ (x i) (x (i+1)) (y j) (y (j+1)), k∉F ∧ k∉originBox ε

/-- A common axis deletion for the two physical banks; no conjugacy or
opposite-bank connection premise is used to make the deleted intervals
agree. Every other cell is selected by its actual geometric exclusion. -/
noncomputable def meshWeight (F : Finset ℂ) (ε σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : ℂ := by
  classical
  exact if i=0 then (if cleanCell F ε 1 x y i j ∧ cleanCell F ε (-1) x y i j then 1 else 0)
  else (if cleanCell F ε σ x y i j then 1 else 0)

theorem mesh_weight_binary (F : Finset ℂ) (ε σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) :
    meshWeight F ε σ x y i j=0 ∨ meshWeight F ε σ x y i j=1 := by
  classical
  unfold meshWeight
  split_ifs <;> simp

theorem mesh_weight_axis (F : Finset ℂ) (ε : ℝ) (x y : ℕ→ℝ) (j : ℕ) :
    meshWeight F ε 1 x y 0 j=meshWeight F ε (-1) x y 0 j := by simp [meshWeight]

theorem mesh_weight_clean (F : Finset ℂ) (ε : ℝ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (x y : ℕ→ℝ) (i j : ℕ) (hw : meshWeight F ε σ x y i j=1) : cleanCell F ε σ x y i j := by
  classical
  by_cases hi : i=0
  · rw [meshWeight,if_pos hi] at hw
    by_cases hc : cleanCell F ε 1 x y i j ∧ cleanCell F ε (-1) x y i j
    · rcases hσ with rfl|rfl
      · exact hc.1
      · exact hc.2
    · simp [hc] at hw
  · rw [meshWeight,if_neg hi] at hw
    by_cases hc : cleanCell F ε σ x y i j
    · exact hc
    · simp [hc] at hw

theorem clean_mesh_weight_one (F : Finset ℂ) (ε : ℝ) {σ : ℝ}
    (x y : ℕ→ℝ) (i j : ℕ) (hc : cleanCell F ε σ x y i j)
    (haxis : i=0 → cleanCell F ε 1 x y i j ∧ cleanCell F ε (-1) x y i j) :
    meshWeight F ε σ x y i j=1 := by
  classical
  by_cases hi : i=0
  · rw [meshWeight,if_pos hi,if_pos (haxis hi)]
  · rw [meshWeight,if_neg hi,if_pos hc]

theorem cell_inside_outer {σ a b u v R c : ℝ} (hσ : σ=1 ∨ σ= -1)
    (ha : 0≤a) (hab : a≤b) (hb : b≤R) (hu : -R≤u) (huv : u≤v) (hv : v≤c)
    {k : ℂ} (hk : k∈cellRect σ a b u v) : k∈outerBox R c ∧ 0≤σ*k.re := by
  have hR : 0≤R := ha.trans (hab.trans hb)
  change k.re∈uIcc (σ*a) (σ*b) ∧ k.im∈uIcc u v at hk
  rw [uIcc_of_le huv] at hk
  rcases hσ with rfl|rfl
  · simp only [one_mul,uIcc_of_le hab] at hk ⊢
    refine ⟨⟨⟨?_,hk.1.2.trans hb⟩,⟨hu.trans hk.2.1,hk.2.2.trans hv⟩⟩,ha.trans hk.1.1⟩
    linarith [hk.1.1]
  · simp only [neg_one_mul,uIcc_of_ge (neg_le_neg hab)] at hk ⊢
    refine ⟨⟨⟨?_,?_⟩,⟨hu.trans hk.2.1,hk.2.2.trans hv⟩⟩,?_⟩ <;> linarith [hk.1.1,hk.1.2]

noncomputable def meshH (f : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : ℂ :=
  hEdge f σ (x i) (x (i+1)) (y j)
noncomputable def meshV (f : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : ℂ :=
  vEdge f σ (x i) (y j) (y (j+1))

theorem actual_clean_cell_analytic (ell : ℕ) (hell : 2≤ell) {ε R c : ℝ} {F : Finset ℂ}
    (hF : ∀ k : ℂ, k∈F ↔ k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) (x y : ℕ→ℝ) (i j : ℕ)
    (hx : 0≤x i ∧ x i≤x (i+1) ∧ x (i+1)≤R)
    (hy : -R≤y j ∧ y j≤y (j+1) ∧ y (j+1)≤c)
    (hc : cleanCell F ε σ x y i j) :
    AnalyticOnNhd ℂ (integrand p ell hell σ T X Y)
      (cellRect σ (x i) (x (i+1)) (y j) (y (j+1))) := by
  intro k hk
  have ho := cell_inside_outer hσ hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 hk
  exact actual_integrand_analytic p ell hell hσ T X Y
    (actual_regular_off_finite_set ell hell hF p hσ ho.2 ho.1 (hc k hk).2 (hc k hk).1)

/-- Actual finite lower/upper bank mesh Cauchy identity. This is an
intermediate geometry interface: final physical choices discharge hF and
outer-cell cleanliness using the automatic finite set and actual radii.
There is no analytic/nonzero-W/Cauchy premise in this statement. -/
theorem actual_masked_bank_identity (ell : ℕ) (hell : 2≤ell) {ε R c : ℝ} {F : Finset ℂ}
    (hF : ∀ k : ℂ, k∈F ↔ k∈outerBox R c ∧ k∉originBox ε ∧ AllPossible ell hell k)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) (x y : ℕ→ℝ) (m n : ℕ)
    (hx : ∀ i<m+1, 0≤x i ∧ x i≤x (i+1) ∧ x (i+1)≤R)
    (hy : ∀ j<n+1, -R≤y j ∧ y j≤y (j+1) ∧ y (j+1)≤c)
    (htop : ∀ i<m+1, meshWeight F ε σ x y i n=1)
    (hbottom : ∀ i<m+1, meshWeight F ε σ x y i 0=1)
    (houter : ∀ j<n+1, meshWeight F ε σ x y m j=1) :
    let H := meshH (integrand p ell hell σ T X Y) σ x y
    let V := meshV (integrand p ell hell σ T X Y) σ x y
    (∑ i ∈ range (m+1), H i (n+1))-
      (∑ i ∈ range (m+1), H i 0)-((σ:ℂ)*I)*(∑ j ∈ range (n+1), V (m+1) j)+
      ((σ:ℂ)*I)*(∑ j ∈ range (n+1), meshWeight F ε σ x y 0 j*V 0 j)+
      exclusionBoundary H V (meshWeight F ε σ x y) ((σ:ℂ)*I) m n=0 := by
  dsimp only
  apply safe_mesh_identity _ _ _ _ m n htop hbottom houter
  intro i hi j hj
  rcases mesh_weight_binary F ε σ x y i j with hw|hw
  · rw [hw,zero_mul]
  · rw [hw,one_mul]
    exact analytic_physical_cell hσ _ _ _ _ _
      (actual_clean_cell_analytic ell hell hF p hσ T X Y x y i j (hx i hi) (hy j hj)
        (mesh_weight_clean F ε hσ x y i j hw))

end RWZ.ActualFiniteSpectralContour
