import RWZ.SpectralContourRefinementBoundary

namespace RWZ.SpectralContourRefinement
open Set Filter Metric Complex MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology BigOperators Interval

noncomputable def fineAxisWeight {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n j : ℕ) : ℂ :=
  meshWeight P.F P.ε 1 (xFine P n) (yFine P n) 0 j

noncomputable def fineRemainingCut {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ := by
  classical
  exact ∑ j ∈ range (n+1), if fineAxisWeight P n j=1 ∧ yFine P n (j+1)<0 then
    (∫ ν in -(yFine P n (j+1))..-(yFine P n j),cutJump p ell hell T X Y ν) else 0

theorem fine_retained_axis_separation (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ)
    {j : ℕ} (hj : j<n+1) (hw : fineAxisWeight P n j=1) :
    0<yFine P n j ∨ yFine P n (j+1)<0 := by
  have hg := fine_bounds P n
  have hc := mesh_weight_clean P.F P.ε (Or.inl rfl) _ _ 0 j hw
  by_cases hp : 0<yFine P n j
  · exact Or.inl hp
  right
  by_contra hn
  have hz := point_mem_cell (Or.inl rfl) (hg.1 0 (by norm_num)).2.1 (hg.2 j hj).2.1
    (show (0:ℝ)∈Set.Icc (xFine P n 0) (xFine P n 1) by
      exact ⟨by simp [xFine,affine_grid_zero],
        (hg.1 0 (by omega)).1.trans (hg.1 0 (by omega)).2.1⟩)
    (show (0:ℝ)∈Set.Icc (yFine P n j) (yFine P n (j+1)) from
      ⟨le_of_not_gt hp,le_of_not_gt hn⟩)
  exact (hc _ hz).2 (by simp [originBox,point,P.ε_pos])


theorem fine_actual_cut_value_integrable (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {j : ℕ} (hj : j<n+1)
    (hw : fineAxisWeight P n j=1) (hv : yFine P n (j+1)<0) :
    IntervalIntegrable (cutValue p ell hell σ T X Y) volume
      (-(yFine P n (j+1))) (-(yFine P n j)) := by
  have hws : meshWeight P.F P.ε σ (xFine P n) (yFine P n) 0 j=1 := by
    rcases hσ with rfl|rfl
    · exact hw
    · rw [←mesh_weight_axis]; exact hw
  have hi := (actual_fine_cell_edges P n p hσ T X Y (by norm_num : 0<n+1) hj hws).2.2.1
  simp only [xFine,affine_grid_zero] at hi
  have hn := (IntervalIntegrable.iff_comp_neg.mp hi).symm
  apply hn.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with ν hν
  have hν' := Set.uIoc_subset_uIcc hν
  have hg := (fine_bounds P n).2 j hj
  rw [Set.uIcc_of_le (neg_le_neg hg.2.1)] at hν'
  have he : point σ 0 (-ν)= -I*(ν:ℂ) := by simp [point]; ring
  rw [he]
  exact actual_integrand_cut p ell hell hσ T X Y ((neg_pos.mpr hv).trans_le hν'.1)


theorem fine_actual_cut_edge_difference (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ)
    (p : Parity) (T X Y : ℝ) {j : ℕ} (hj : j<n+1) (hw : fineAxisWeight P n j=1)
    (hv : yFine P n (j+1)<0) :
    vEdge (integrand p ell hell 1 T X Y) 1 0 (yFine P n j) (yFine P n (j+1))-
      vEdge (integrand p ell hell (-1) T X Y) (-1) 0 (yFine P n j) (yFine P n (j+1))=
      ∫ ν in -(yFine P n (j+1))..-(yFine P n j), cutJump p ell hell T X Y ν := by
  have hg := (fine_bounds P n).2 j hj
  rw [negative_axis_edge p ell hell (Or.inl rfl) T X Y hg.2.1 hv,
    negative_axis_edge p ell hell (Or.inr rfl) T X Y hg.2.1 hv,
    ←intervalIntegral.integral_sub
      (fine_actual_cut_value_integrable ell hell P n p (Or.inl rfl) T X Y hj hw hv)
      (fine_actual_cut_value_integrable ell hell P n p (Or.inr rfl) T X Y hj hw hv)]
  apply intervalIntegral.integral_congr
  intro ν _
  unfold cutValue cutJump
  ring


theorem fine_actual_retained_cut_bounds (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ)
    {j : ℕ} (hj : j<n+1) (hw : fineAxisWeight P n j=1)
    (hv : yFine P n (j+1)<0) :
    P.ε≤ -(yFine P n (j+1)) ∧
      -(yFine P n (j+1))≤ -(yFine P n j) ∧
      -(yFine P n j)≤P.R := by
  have hg := fine_bounds P n
  have hc := mesh_weight_clean P.F P.ε (Or.inl rfl) _ _ 0 j hw
  refine ⟨?_,neg_le_neg (hg.2 j hj).2.1,by linarith [(hg.2 j hj).1]⟩
  by_contra he
  have hz := point_mem_cell (Or.inl rfl) (hg.1 0 (by norm_num)).2.1 (hg.2 j hj).2.1
    (show (0:ℝ)∈Set.Icc (xFine P n 0) (xFine P n 1) by
      exact ⟨by simp [xFine,affine_grid_zero],
        (hg.1 0 (by omega)).1.trans (hg.1 0 (by omega)).2.1⟩)
    (show yFine P n (j+1)∈Set.Icc (yFine P n j)
      (yFine P n (j+1)) from ⟨(hg.2 j hj).2.1,le_rfl⟩)
  apply (hc _ hz).2
  change |(point 1 0 (yFine P n (j+1))).re|<P.ε ∧
    |(point 1 0 (yFine P n (j+1))).im|<P.ε
  simp only [point,one_mul,Complex.ofReal_zero,zero_add,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,mul_one,add_zero,abs_zero]
  exact ⟨P.ε_pos,by rw [abs_of_neg hv]; exact lt_of_not_ge he⟩


theorem fine_actual_axis_jump_sum (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) (n : ℕ)
    (p : Parity) (T X Y : ℝ) :
    (∑ j ∈ range (n+1), fineAxisWeight P n j*
      (vEdge (integrand p ell hell 1 T X Y) 1 0 (yFine P n j) (yFine P n (j+1))-
       vEdge (integrand p ell hell (-1) T X Y) (-1) 0 (yFine P n j) (yFine P n (j+1))))=
      fineRemainingCut P n p T X Y := by
  classical
  unfold fineRemainingCut
  apply sum_congr rfl
  intro j hj
  rcases mesh_weight_binary P.F P.ε 1 _ _ 0 j with hw|hw
  · change fineAxisWeight P n j=0 at hw
    simp [hw]
  · change fineAxisWeight P n j=1 at hw
    by_cases hv : yFine P n (j+1)<0
    · simpa [hw,hv] using fine_actual_cut_edge_difference ell hell P n p T X Y (mem_range.mp hj) hw hv
    · have hu := (fine_retained_axis_separation ell hell P n (mem_range.mp hj) hw).resolve_right hv
      have he := positive_axis_edges_equal p ell hell T X Y hu
        ((fine_bounds P n).2 j (mem_range.mp hj)).2.1
      simp [hw,hv,he]


end RWZ.SpectralContourRefinement
