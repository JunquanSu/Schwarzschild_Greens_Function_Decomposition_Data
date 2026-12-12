import RWZ.SpectralContourCompletionCutEndpoint

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- Literal ordinary cut integral over the actual one/two-row axial gap.
The chosen object is only the already constructed geometric touching
block; no physical solution, residue or desired identity is chosen. -/
noncomputable def actualAxisGapCut {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ) (k : ℂ) : ℂ := by
  classical
  exact if hk : k∈retainedAxisPoints P then
    let h := Finset.mem_filter.mp hk
    let G := Classical.choice (actual_axis_pole_block Q h.1 h.2)
    ∫v in -yFine P Q.n G.top..-yFine P Q.n G.bottom,cutJump p ell hell T X Y v
  else 0

theorem actual_axis_gap_cut_rows {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ)
    {B : ℕ} (hB : B≤Q.n+1) (he : LowerOriginEndpoint P Q.n B) {k : ℂ}
    (hk : k∈retainedAxisPoints P) :
    actualAxisGapCut Q p T X Y k=
      ∑j∈range B,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j := by
  classical
  have h := Finset.mem_filter.mp hk
  let G := Classical.choice (actual_axis_pole_block Q h.1 h.2)
  have htop : G.top≤B := actual_axis_block_below_endpoint h.1 h.2 G he
  have hy : yFine P Q.n G.top<0 := by
    have hm := (actual_grid_strict_mono Q).2.monotone htop
    linarith [he.1,P.ε_pos]
  simpa only [actualAxisGapCut,dif_pos hk] using
    (actual_axis_gap_row_integral G p T X Y hB htop hy).symm

/-- ALL ordinary full-cut pieces are restored exactly, on the SAME
physical refinement. The selected lower endpoint is geometric and does
not suppress divergent split terms; only the FULL jump is used here. -/
theorem actual_full_fine_cut_restoration {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ)
    {B : ℕ} (hB : B≤Q.n+1) (he : LowerOriginEndpoint P Q.n B) :
    fineRemainingCut P Q.n p T X Y+(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)=
      ∫v in -yFine P Q.n B..P.R,cutJump p ell hell T X Y v := by
  classical
  have hy : yFine P Q.n B<0 := by linarith [he.1,P.ε_pos]
  have h := actual_full_cut_row_partition Q p T X Y hB hy
  have horigin : (∑j∈range B,originMark P Q.n 1 0 j*actualCutRow P Q.n p T X Y j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [actual_origin_mark_below_endpoint Q hB he (mem_range.mp hj),zero_mul]
  rw [horigin,add_zero,←actual_fine_cut_lower_rows Q p T X Y hB he] at h
  have hgap : (∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)=
      ∑k∈retainedAxisPoints P,∑j∈range B,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j :=
    Finset.sum_congr rfl (fun k hk => actual_axis_gap_cut_rows Q p T X Y hB he hk)
  rw [hgap]
  exact h

/-- Every actual refinement has a genuine complete finite cut with a
strict positive cutoff tending to zero as epsilon and mesh do. -/
theorem actual_complete_fine_cut {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ) :
    ∃ B : ℕ,B≤Q.n ∧ LowerOriginEndpoint P Q.n B ∧
      0< -yFine P Q.n B ∧ -yFine P Q.n B<P.ε+Q.h ∧
      fineRemainingCut P Q.n p T X Y+(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)=
        ∫v in -yFine P Q.n B..P.R,cutJump p ell hell T X Y v := by
  obtain ⟨B,hB,he,hpos,hsmall⟩ := actual_lower_cut_endpoint Q
  exact ⟨B,hB,he,hpos,hsmall,actual_full_fine_cut_restoration Q p T X Y (by omega) he⟩

end RWZ.SpectralContourCompletion
