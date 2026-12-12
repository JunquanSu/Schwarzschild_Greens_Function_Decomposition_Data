import RWZ.SpectralContourCompletionCutMask

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

noncomputable def actualCutRow {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) (j : ℕ) : ℂ :=
  ∫v in -yFine P n (j+1)..-yFine P n j,cutJump p ell hell T X Y v

/-- Finite full-cut restoration over every negative row: retained,
axial-gap and origin weights are an EXACT partition. The origin term is
explicit and is not dropped before its actual grid geometry is supplied. -/
theorem actual_full_cut_row_partition {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ)
    {B : ℕ} (hB : B≤Q.n+1) (hyB : yFine P Q.n B<0) :
    (∑j∈range B,fineAxisWeight P Q.n j*actualCutRow P Q.n p T X Y j)+
      (∑k∈retainedAxisPoints P,∑j∈range B,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j)+
      (∑j∈range B,originMark P Q.n 1 0 j*actualCutRow P Q.n p T X Y j)=
      ∫v in -yFine P Q.n B..P.R,cutJump p ell hell T X Y v := by
  classical
  have hrow (j : ℕ) (hj : j∈range B) :
      fineAxisWeight P Q.n j*actualCutRow P Q.n p T X Y j+
        (∑k∈retainedAxisPoints P,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j)+
        originMark P Q.n 1 0 j*actualCutRow P Q.n p T X Y j=actualCutRow P Q.n p T X Y j := by
    have h := actual_axis_row_partition Q (show j<Q.n+1 by have := mem_range.mp hj;omega)
    rw [←Finset.sum_mul]
    calc
      _=(fineAxisWeight P Q.n j+(∑k∈retainedAxisPoints P,poleMark P Q.n k 1 0 j)+
          originMark P Q.n 1 0 j)*actualCutRow P Q.n p T X Y j := by ring
      _=_ := by rw [h];ring
  calc
    _=∑j∈range B,(fineAxisWeight P Q.n j*actualCutRow P Q.n p T X Y j+
      (∑k∈retainedAxisPoints P,poleMark P Q.n k 1 0 j*actualCutRow P Q.n p T X Y j)+
      originMark P Q.n 1 0 j*actualCutRow P Q.n p T X Y j) := by
        rw [Finset.sum_comm (s:=retainedAxisPoints P)]
        simp only [Finset.sum_add_distrib]
    _=∑j∈range B,actualCutRow P Q.n p T X Y j := Finset.sum_congr rfl hrow
    _=_ := actual_lower_grid_cut_telescope Q p T X Y hB hyB

end RWZ.SpectralContourCompletion
