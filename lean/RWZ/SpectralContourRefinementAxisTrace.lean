import RWZ.SpectralContourRefinementSignedPartition

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def axisTrace (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (T X Y y : ℝ) : ℂ :=
  integrand p ell hell 1 T X Y (point 1 0 y)-integrand p ell hell (-1) T X Y (point (-1) 0 y)

theorem actual_fine_axis_bank_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) {j : ℕ} (hj : j < n+1) (hw : fineAxisWeight P n j≠0) :
    IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ 0 y)) volume
      (yFine P n j) (yFine P n (j+1)) := by
  have hb : fineAxisWeight P n j=1 := (mesh_weight_binary P.F P.ε 1 _ _ 0 j).resolve_left hw
  have hs : meshWeight P.F P.ε σ (xFine P n) (yFine P n) 0 j=1 := by
    rcases hσ with rfl|rfl
    · exact hb
    · rw [←mesh_weight_axis];exact hb
  have hi := (actual_fine_cell_edges P n p hσ T X Y (by omega : 0 < n+1) hj hs).2.2.1
  simpa only [xFine,affine_grid_zero] using hi

theorem actual_coarse_axis_bank_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (T X Y : ℝ) {i : ℕ} (hi : i < 5) (hw : axisWeight ell hell P i≠0) :
    IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ 0 y)) volume
      (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) := by
  have hb : axisWeight ell hell P i=1 := (mesh_weight_binary P.F P.ε 1 _ _ 0 i).resolve_left hw
  have hs : meshWeight P.F P.ε σ (xGrid P.ε P.R P.δ) (yGrid P.ε P.R c P.δ) 0 i=1 := by
    rcases hσ with rfl|rfl
    · exact hb
    · rw [←mesh_weight_axis];exact hb
  have ht := (actual_plan_cell_edges ell hell P p hσ T X Y (by norm_num : 0 < 3) hi hs).2.2.1
  simpa only [xGrid,ite_true] using ht

theorem actual_fine_axis_trace_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ)
    {j : ℕ} (hj : j < n+1) (hw : fineAxisWeight P n j≠0) :
    IntervalIntegrable (axisTrace p ell hell T X Y) volume (yFine P n j) (yFine P n (j+1)) :=
  (actual_fine_axis_bank_integrable P n p (Or.inl rfl) T X Y hj hw).sub
    (actual_fine_axis_bank_integrable P n p (Or.inr rfl) T X Y hj hw)

theorem actual_coarse_axis_trace_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ)
    {i : ℕ} (hi : i < 5) (hw : axisWeight ell hell P i≠0) :
    IntervalIntegrable (axisTrace p ell hell T X Y) volume
      (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) :=
  (actual_coarse_axis_bank_integrable P p (Or.inl rfl) T X Y hi hw).sub
    (actual_coarse_axis_bank_integrable P p (Or.inr rfl) T X Y hi hw)

theorem actual_fine_axis_trace_sum {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) :
    (∑ j∈range (n+1),fineAxisWeight P n j*(∫ y in yFine P n j..yFine P n (j+1),axisTrace p ell hell T X Y y))=
      fineRemainingCut P n p T X Y := by
  rw [←fine_actual_axis_jump_sum ell hell P n p T X Y]
  apply sum_congr rfl
  intro j hj
  by_cases hw : fineAxisWeight P n j=0
  · simp [hw]
  · unfold axisTrace
    rw [intervalIntegral.integral_sub
      (actual_fine_axis_bank_integrable P n p (Or.inl rfl) T X Y (mem_range.mp hj) hw)
      (actual_fine_axis_bank_integrable P n p (Or.inr rfl) T X Y (mem_range.mp hj) hw)]
    rfl

theorem actual_coarse_axis_trace_sum {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) :
    (∑ i∈range 5,axisWeight ell hell P i*(∫ y in yGrid P.ε P.R c P.δ i..yGrid P.ε P.R c P.δ (i+1),axisTrace p ell hell T X Y y))=
      remainingCut ell hell P p T X Y := by
  rw [←actual_axis_jump_sum ell hell P p T X Y]
  apply sum_congr rfl
  intro i hi
  by_cases hw : axisWeight ell hell P i=0
  · simp [hw]
  · unfold axisTrace
    rw [intervalIntegral.integral_sub
      (actual_coarse_axis_bank_integrable P p (Or.inl rfl) T X Y (mem_range.mp hi) hw)
      (actual_coarse_axis_bank_integrable P p (Or.inr rfl) T X Y (mem_range.mp hi) hw)]
    rfl

end RWZ.SpectralContourRefinement
