import RWZ.RightDirectContourCells

namespace RWZ.RightJost
open Set Complex MeasureTheory ActualFiniteSpectralContour
open scoped Interval

theorem positive_im_cell_avoids_zero (σ : ℝ) :
    (0:ℂ)∉cellRect σ 0 1 1 2 := by
  intro h
  have hi := h.2
  change (0:ℝ)∈uIcc 1 2 at hi
  norm_num at hi

theorem origin_crossing_cell_contains_zero :
    (0:ℂ)∈cellRect 1 0 1 (-1) 1 := by
  unfold cellRect
  simp only [one_mul]
  constructor
  · change (0:ℝ)∈uIcc 0 1
    norm_num
  · change (0:ℝ)∈uIcc (-1) 1
    norm_num

theorem actual_direct_closed_cell_known_right (p : Parity) (ell : ℕ) (hell : 2≤ell) (T : ℝ) :
    let f:=directFrequencyIntegrand p ell 1 T 3 2
    hEdge f 1 0 1 2-hEdge f 1 0 1 1+I*(vEdge f 1 0 1 2-vEdge f 1 1 1 2)=0 := by
  have h := actual_direct_closed_bank_cell p ell hell (Or.inl rfl)
    (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<2) T
    (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (1:ℝ)≤2) (positive_im_cell_avoids_zero 1)
  simpa only [Complex.ofReal_one,one_mul] using h.2.2.2.2

theorem actual_direct_closed_cell_known_left (p : Parity) (ell : ℕ) (hell : 2≤ell) (T : ℝ) :
    let f:=directFrequencyIntegrand p ell (-1) T 3 2
    hEdge f (-1) 0 1 2-hEdge f (-1) 0 1 1+
      (-I)*(vEdge f (-1) 0 1 2-vEdge f (-1) 1 1 2)=0 := by
  have h := actual_direct_closed_bank_cell p ell hell (Or.inr rfl)
    (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<2) T
    (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
    (by norm_num : (1:ℝ)≤2) (positive_im_cell_avoids_zero (-1))
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul] using h.2.2.2.2

/-- Scalar values are the exact f(k)=k affine-edge calibration in the
Notebook. The missing left-bank factor is mathematically nonzero. -/
theorem left_scalar_orientation_correct : (I:ℂ)+(-I)*1=0 := by ring

theorem left_scalar_orientation_missing_factor_nonzero : (I:ℂ)+I*1≠0 := by
  norm_num [Complex.ext_iff]

end RWZ.RightJost
