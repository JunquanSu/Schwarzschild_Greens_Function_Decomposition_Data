import RWZ.SpectralContourRefinementCommonPiece

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Common endpoint partition with the LITERAL SIGNED weight difference.
Only rows with nonzero weight need integrability; no total cut integral
through the removed singular intervals is introduced. -/
theorem signed_common_partition (f : ℝ→ℂ) (x y : ℕ→ℝ) (a b : ℕ→ℂ) (m n : ℕ)
    (hx : ∀ i < m,x i ≤ x (i+1) ∧ y 0 ≤ x i ∧ x (i+1) ≤ y n)
    (hy : ∀ j < n,y j ≤ y (j+1) ∧ x 0 ≤ y j ∧ y (j+1) ≤ x m)
    (hax : ∀ i < m,a i≠0→IntervalIntegrable f volume (x i) (x (i+1)))
    (hby : ∀ j < n,b j≠0→IntervalIntegrable f volume (y j) (y (j+1))) :
    (∑ j∈range n,b j*(∫ t in y j..y (j+1),f t))-
      (∑ i∈range m,a i*(∫ t in x i..x (i+1),f t))=
    ∑ i∈range m,∑ j∈range n,(b j-a i)*commonPiece f (x i) (x (i+1)) (y j) (y (j+1)) := by
  have hc : (∑ i∈range m,a i*(∫ t in x i..x (i+1),f t))=
      ∑ i∈range m,∑ j∈range n,a i*commonPiece f (x i) (x (i+1)) (y j) (y (j+1)) := by
    apply sum_congr rfl
    intro i hi
    by_cases ha : a i=0
    · simp [ha]
    · rw [←mul_sum,common_piece_split (hx i (mem_range.mp hi)).1
        (hax i (mem_range.mp hi) ha) y n (fun j hj => (hy j hj).1)
        (hx i (mem_range.mp hi)).2.1 (hx i (mem_range.mp hi)).2.2]
  have hf : (∑ j∈range n,b j*(∫ t in y j..y (j+1),f t))=
      ∑ i∈range m,∑ j∈range n,b j*commonPiece f (x i) (x (i+1)) (y j) (y (j+1)) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j hj
    by_cases hb : b j=0
    · simp [hb]
    · have he : (∑ i∈range m,commonPiece f (x i) (x (i+1)) (y j) (y (j+1)))=
          ∑ i∈range m,commonPiece f (y j) (y (j+1)) (x i) (x (i+1)) := by
        apply sum_congr rfl
        intro i hi
        exact common_piece_symm f (hx i (mem_range.mp hi)).1 (hy j (mem_range.mp hj)).1
      rw [←mul_sum,he,common_piece_split (hy j (mem_range.mp hj)).1
        (hby j (mem_range.mp hj) hb) x m (fun i hi => (hx i hi).1)
        (hy j (mem_range.mp hj)).2.1 (hy j (mem_range.mp hj)).2.2]
  rw [hc,hf]
  simp_rw [sub_mul,Finset.sum_sub_distrib]

theorem signed_common_piece_integrable (f : ℝ→ℂ) (x y : ℕ→ℝ) (a b : ℕ→ℂ)
    (m n : ℕ) (hx : ∀ i < m,x i ≤ x (i+1)) (hy : ∀ j < n,y j ≤ y (j+1))
    (hax : ∀ i < m,a i≠0→IntervalIntegrable f volume (x i) (x (i+1)))
    (hby : ∀ j < n,b j≠0→IntervalIntegrable f volume (y j) (y (j+1)))
    {i j : ℕ} (hi : i < m) (hj : j < n) (hn : b j-a i≠0) :
    IntervalIntegrable f volume (clip (x i) (x (i+1)) (y j))
      (clip (x i) (x (i+1)) (y (j+1))) := by
  by_cases ha : a i=0
  · have hb : b j≠0 := by simpa [ha] using hn
    exact common_piece_integrable_right (hx i hi) (hy j hj) (hby j hj hb)
  · exact common_piece_integrable (hx i hi) (hy j hj) (hax i hi ha)

end RWZ.SpectralContourRefinement
