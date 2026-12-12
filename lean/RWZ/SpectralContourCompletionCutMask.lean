import RWZ.SpectralContourCompletionCutKernel

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- A strict-bank center cannot label any first-column cell. This
uses the actual nonaxis gap, not an assumed zero contribution. -/
theorem actual_first_column_pole_sum {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {j : ℕ} (_hj : j<Q.n+1) :
    (∑k∈P.F,poleMark P Q.n k 1 0 j)=
      ∑k∈retainedAxisPoints P,poleMark P Q.n k 1 0 j := by
  classical
  simp only [retainedAxisPoints,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hr : k.re=0
  · simp [hr]
  · have hn : k∉fineCell P Q.n 1 0 j := by
      intro ht
      exact hr (actual_axis_pole_is_cut P Q.fine Q.h_pos Q.axis_gap (Or.inl rfl) hk ht)
    simp [hr,poleMark,hn]

/-- Exact row partition on the SAME fine axis. Origin and every actual
axial center remain explicitly present, with no nested-grid hypothesis. -/
theorem actual_axis_row_partition {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {j : ℕ} (hj : j<Q.n+1) :
    fineAxisWeight P Q.n j+(∑k∈retainedAxisPoints P,poleMark P Q.n k 1 0 j)=
      1-originMark P Q.n 1 0 j := by
  have h := actual_mask_decomposition Q (Or.inl rfl) (by omega : 0<Q.n+1) hj
  change fineAxisWeight P Q.n j=1-originMark P Q.n 1 0 j-∑k∈P.F,poleMark P Q.n k 1 0 j at h
  rw [actual_first_column_pole_sum Q hj] at h
  linear_combination h

theorem actual_negative_fine_row_integrable {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ)
    {j : ℕ} (hj : j<n+1) (hy : yFine P n (j+1)<0) :
    IntervalIntegrable (cutJump p ell hell T X Y) volume
      (-yFine P n (j+1)) (-yFine P n j) := by
  have hm := (fine_bounds P n).2 j hj
  exact actual_full_cut_interval_integrable p ell hell T X Y (neg_nonneg.mpr hy.le)
    (neg_le_neg hm.2.1) (by linarith)

/-- True ordinary finite telescoping over ALL rows below a negative
grid endpoint. No removed cut segment is silently assigned zero. -/
theorem actual_lower_grid_cut_telescope {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ)
    {B : ℕ} (hB : B≤Q.n+1) (hyB : yFine P Q.n B<0) :
    (∑j∈range B,∫v in -yFine P Q.n (j+1)..-yFine P Q.n j,cutJump p ell hell T X Y v)=
      ∫v in -yFine P Q.n B..P.R,cutJump p ell hell T X Y v := by
  have hi (j : ℕ) (hj : j<B) : IntervalIntegrable (cutJump p ell hell T X Y) volume
      (-yFine P Q.n j) (-yFine P Q.n (j+1)) := by
    have hm := (actual_grid_strict_mono Q).2.monotone (show j+1≤B by omega)
    exact (actual_negative_fine_row_integrable P Q.n p T X Y (by omega) (hm.trans_lt hyB)).symm
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a:=fun j : ℕ => -yFine P Q.n j) hi
  calc
    _= -(∑j∈range B,∫v in -yFine P Q.n j..-yFine P Q.n (j+1),cutJump p ell hell T X Y v) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      exact intervalIntegral.integral_symm _ _
    _= -(∫v in (-yFine P Q.n 0)..(-yFine P Q.n B),cutJump p ell hell T X Y v) := by rw [hs]
    _=_ := by rw [←intervalIntegral.integral_symm];simp only [yFine,affine_grid_zero,neg_neg]

end RWZ.SpectralContourCompletion
