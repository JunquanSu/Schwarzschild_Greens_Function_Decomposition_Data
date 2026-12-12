import RWZ.SpectralContourCompletionCutGaps

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- The actual lower origin endpoint lies in this half-open grid cell.
This is geometric data, not a cut-restoration or convergence premise. -/
def LowerOriginEndpoint {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n B : ℕ) : Prop :=
  yFine P n B≤ -P.ε ∧ -P.ε<yFine P n (B+1)

theorem actual_origin_mark_below_endpoint {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {B j : ℕ}
    (hB : B≤Q.n+1) (he : LowerOriginEndpoint P Q.n B) (hj : j<B) :
    originMark P Q.n 1 0 j=0 := by
  classical
  have hn : ¬originTouches P Q.n 1 0 j := by
    rintro ⟨z,hz,hzo⟩
    have hy : z.im∈uIcc (yFine P Q.n j) (yFine P Q.n (j+1)) := hz.2
    rw [uIcc_of_le ((fine_bounds P Q.n).2 j (by omega)).2.1] at hy
    have hm := (actual_grid_strict_mono Q).2.monotone (show j+1≤B by omega)
    have hzlo := (abs_lt.mp hzo.2).1
    linarith [he.1,hy.2]
  simp only [originMark,if_neg hn]

/-- Retained negative rows above the origin bottom are impossible.
Every lower retained row is kept with its literal coefficient and integral. -/
theorem actual_fine_cut_lower_rows {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ)
    {B : ℕ} (hB : B≤Q.n+1) (he : LowerOriginEndpoint P Q.n B) :
    fineRemainingCut P Q.n p T X Y=
      ∑j∈range B,fineAxisWeight P Q.n j*actualCutRow P Q.n p T X Y j := by
  classical
  let f := fun j : ℕ => if fineAxisWeight P Q.n j=1 ∧ yFine P Q.n (j+1)<0
    then actualCutRow P Q.n p T X Y j else 0
  have hs : (∑j∈range B,f j)=∑j∈range (Q.n+1),f j := by
    apply Finset.sum_subset (range_mono hB)
    intro j hj hjB
    have hBj : B≤j := Nat.le_of_not_gt (fun h => hjB (mem_range.mpr h))
    have hn : ¬(fineAxisWeight P Q.n j=1 ∧ yFine P Q.n (j+1)<0) := by
      rintro ⟨hw,hy⟩
      have hb := (fine_actual_retained_cut_bounds _ _ P Q.n (mem_range.mp hj) hw hy).1
      have hm := (actual_grid_strict_mono Q).2.monotone (Nat.add_le_add_right hBj 1)
      linarith [he.2]
    simp only [f,if_neg hn]
  change (∑j∈range (Q.n+1),f j)=_
  rw [←hs]
  apply Finset.sum_congr rfl
  intro j hj
  have hjB := mem_range.mp hj
  have hm := (actual_grid_strict_mono Q).2.monotone (show j+1≤B by omega)
  have hy : yFine P Q.n (j+1)<0 := by linarith [he.1,P.ε_pos]
  rcases mesh_weight_binary P.F P.ε 1 (xFine P Q.n) (yFine P Q.n) 0 j with hw|hw
  · change fineAxisWeight P Q.n j=0 at hw
    simp [f,hw]
  · change fineAxisWeight P Q.n j=1 at hw
    simp [f,hw,hy]

end RWZ.SpectralContourCompletion
