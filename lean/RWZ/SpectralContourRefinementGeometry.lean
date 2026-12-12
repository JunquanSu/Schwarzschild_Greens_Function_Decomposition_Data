import RWZ.SpectralContourRefinementGrid

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def xFine {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) : ℕ→ℝ := affineGrid 0 P.R n
noncomputable def yFine {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) : ℕ→ℝ := affineGrid (-P.R) c n

noncomputable def meshCap {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (η : ℝ) : ℝ :=
  min η (min (P.δ/2) (min (P.R-P.ε) (c-P.ε)))

def Fine {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (η : ℝ) (n : ℕ) : Prop :=
  P.R/(n+1)<meshCap P η ∧ (P.R+c)/(n+1)<meshCap P η

theorem actual_fine_exists {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) {η : ℝ} (hη : 0<η) : ∃ n : ℕ, Fine P η n := by
  have hc : 0<meshCap P η := lt_min hη (lt_min (half_pos P.δ_pos)
    (lt_min (sub_pos.mpr P.ε_R) (sub_pos.mpr P.ε_c)))
  exact fine_count_exists P.R c (meshCap P η) hc

theorem fine_steps {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P η n) :
    (∀ i : ℕ,0<xFine P n (i+1)-xFine P n i ∧ xFine P n (i+1)-xFine P n i<η) ∧
    (∀ j : ℕ,0<yFine P n (j+1)-yFine P n j ∧ yFine P n (j+1)-yFine P n j<η) := by
  have hc : 0<c := P.ε_pos.trans P.ε_c
  have hm : meshCap P η≤η := min_le_left _ _
  constructor
  · intro i
    rw [xFine,affine_grid_step,sub_zero]
    exact ⟨div_pos P.R_pos (by positivity),hf.1.trans_le hm⟩
  · intro j
    rw [yFine,affine_grid_step,sub_neg_eq_add]
    exact ⟨div_pos (by linarith [P.R_pos]) (by positivity),
      (by simpa only [add_comm] using hf.2.trans_le hm)⟩

theorem fine_bounds {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) :
    (∀ i<n+1,0≤xFine P n i ∧ xFine P n i≤xFine P n (i+1) ∧ xFine P n (i+1)≤P.R) ∧
    (∀ j<n+1,-P.R≤yFine P n j ∧ yFine P n j≤yFine P n (j+1) ∧ yFine P n (j+1)≤c) := by
  have hc : 0<c := P.ε_pos.trans P.ε_c
  exact ⟨fun _ hi => affine_grid_bounds 0 P.R P.R_pos.le n hi,
    fun _ hj => affine_grid_bounds (-P.R) c (by linarith [P.R_pos]) n hj⟩

/-- All three external collars stay genuinely clean on the actual fine
mesh. The finite-set margin discharges every pole/holomorphy guard. -/
theorem fine_boundary_clean {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P η n)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    (∀ i<n+1, cleanCell P.F P.ε σ (xFine P n) (yFine P n) i n) ∧
    (∀ i<n+1, cleanCell P.F P.ε σ (xFine P n) (yFine P n) i 0) ∧
    (∀ j<n+1, cleanCell P.F P.ε σ (xFine P n) (yFine P n) n j) := by
  have hg := fine_bounds P n
  have hxδ : P.R/(n+1)<P.δ/2 := hf.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hyδ : (P.R+c)/(n+1)<P.δ/2 := hf.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxR : P.R/(n+1)<P.R-P.ε := hf.1.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hyR : (P.R+c)/(n+1)<P.R-P.ε := hf.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hyc : (P.R+c)/(n+1)<c-P.ε := hf.2.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hxend : xFine P n (n+1)=P.R := affine_grid_end 0 P.R n
  have hyend : yFine P n (n+1)=c := affine_grid_end (-P.R) c n
  have hxstep : xFine P n (n+1)-xFine P n n=P.R/(n+1) := by
    simpa only [xFine,sub_zero] using affine_grid_step 0 P.R n n
  have hystep : yFine P n (n+1)-yFine P n n=(c+P.R)/(n+1) := by
    simpa only [yFine,sub_neg_eq_add] using affine_grid_step (-P.R) c n n
  have hyzero : yFine P n 0= -P.R := affine_grid_zero (-P.R) c n
  have hyfirst : yFine P n 1-yFine P n 0=(c+P.R)/(n+1) := by
    simpa only [yFine,sub_neg_eq_add] using affine_grid_step (-P.R) c n 0
  rw [hxend] at hxstep
  rw [hyend] at hystep
  rw [hyzero] at hyfirst
  have hxy : (c+P.R)/(n+1)=(P.R+c)/(n+1) := by ring
  rw [hxy] at hystep hyfirst
  refine ⟨?_,?_,?_⟩
  · intro i hi k hk
    change k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _ at hk
    rw [uIcc_of_le (hg.2 n (by omega)).2.1] at hk
    have hki := hk.2.1
    refine ⟨?_,?_⟩
    · intro hF
      have hm := (P.margin k hF).2.2
      linarith [P.δ_pos]
    · intro ho
      have hm := (abs_le.mp (le_of_lt ho.2)).2
      linarith
  · intro i hi k hk
    change k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _ at hk
    rw [uIcc_of_le (hg.2 0 (by omega)).2.1] at hk
    have hki := hk.2.2
    refine ⟨?_,?_⟩
    · intro hF
      have hm := (P.margin k hF).2.1
      linarith [P.δ_pos]
    · intro ho
      have hm := (abs_le.mp (le_of_lt ho.2)).1
      linarith
  · intro j hj k hk
    have hki := (cell_abs_real hσ (hg.1 n (by omega)).1 (hg.1 n (by omega)).2.1 hk).1
    refine ⟨?_,?_⟩
    · intro hF
      have hm := (P.margin k hF).1
      linarith [P.δ_pos]
    · intro ho
      have hm := ho.1
      linarith

end RWZ.SpectralContourRefinement
