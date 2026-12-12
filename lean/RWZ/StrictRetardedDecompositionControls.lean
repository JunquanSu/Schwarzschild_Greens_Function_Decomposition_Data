import RWZ.StrictRetardedDecomposition

namespace RWZ.StrictRetardedDecomposition
open Real Complex Set Filter Metric MeasureTheory SpectralContourCompletion
open scoped Topology Interval BigOperators

theorem cross_side_no_regionII_negpos {X Y : ℝ} (hX : X<0) (hY : 0<Y) :
    ¬∃T : ℝ,|X-Y|<T ∧ T < |X|+|Y| := by
  have he : |X-Y|=|X|+|Y| := by
    rw [abs_of_neg (by linarith : X-Y<0),abs_of_neg hX,abs_of_pos hY];ring
  rintro ⟨T,hd,hb⟩
  rw [he] at hd
  linarith

theorem cross_side_no_regionII_posneg {X Y : ℝ} (hX : 0<X) (hY : Y<0) :
    ¬∃T : ℝ,|X-Y|<T ∧ T < |X|+|Y| := by
  have he : |X-Y|=|X|+|Y| := by
    rw [abs_of_pos (by linarith : 0<X-Y),abs_of_pos hX,abs_of_neg hY];ring
  rintro ⟨T,hd,hb⟩
  rw [he] at hd
  linarith

/-- A physical falsification of deleting the nonzero static contact from
the actual left mode sum. This is stronger than a signature mismatch. -/
theorem actual_left_static_contact_required (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X<0) (hY : Y<0) (hd : |X-Y|<T) (hB : T < -(X+Y)) :
    RetardedInverseTime.timeKernel p ell hell X Y T≠
      (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y (-1) T)+
      (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y 1 T) := by
  intro hbad
  have he := (actual_left_regionII_inverse p ell hell T X Y hX hY hd hB).2.2
  have hz : HorizonOriginDirect.sourceProduct p ell X Y=0 := by
    linear_combination 2*he-2*hbad
  exact HorizonOriginDirect.actual_source_product_nonzero p ell hell X Y hz

end RWZ.StrictRetardedDecomposition
