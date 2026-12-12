import RWZ.SpectralContourCompletionFullCircleSpectral
import RWZ.SpectralContourCompletionLeftGlobal
import RWZ.RightOuterCircleGlobal
import RWZ.RetardedInversePhysicalBridge

namespace RWZ.StrictRetardedDecomposition
open Real Complex Set Filter Metric MeasureTheory
open SpectralContourCompletion ActualFiniteSpectralContour PhysicalQNMZeros
open scoped Topology Interval BigOperators

/-- Every strict time case for the SAME actual RW/Z retarded kernel.
The spatial signs are derived, not prescribed. Time-front equalities are
explicitly excluded; no source-W, matching, contour or limit premise.
The height1 is auxiliary and internally selected, not a fitted parameter. -/
theorem actual_strict_time_decomposition (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hX : X≠0) (hY : Y≠0)
    (hdir : T ≠ |X-Y|) (href : T ≠ |X|+|Y|) :
    (T < |X-Y| ∧ RetardedInverseTime.timeKernel p ell hell X Y T=0) ∨
    (0<X ∧ 0<Y ∧ |X-Y|<T ∧ T<X+Y ∧
      Tendsto (SpectralContourRefinement.RightOriginShape.circularCommonInfinite p ell hell T X Y)
        (𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T))) ∨
    (X<0 ∧ Y<0 ∧ |X-Y|<T ∧ T < -(X+Y) ∧
      Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y (-1) T‖) ∧
      Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y 1 T‖) ∧
      RetardedInverseTime.timeKernel p ell hell X Y T=
        (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y (-1) T)+
        (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y 1 T)-
        HorizonOriginDirect.sourceProduct p ell X Y/2) ∨
    (|X|+|Y|<T ∧ ∃(N : ℕ) (P0 : ContourPlan ell hell 1) (C : ℝ),0<C ∧
      (∀n : ℕ,N≤n → PhysicalRootFacts ell hell n C) ∧ P0.R=goodRadius N ∧
      Summable (fun j : ℕ=>‖actualQNMPairedTerm p ell hell (N+j) X Y T‖) ∧
      RetardedInverseTime.timeKernel p ell hell X Y T=
        actualOrdinarySpectralSum P0 p T X Y+
        (∑'j : ℕ,actualQNMPairedTerm p ell hell (N+j) X Y T)+
        actualASSpectralTerm p ell T X Y+
        ∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T) := by
  by_cases ht : T < |X-Y|
  · exact Or.inl ⟨ht,RetardedInverseTime.actual_time_before_front p ell hell X Y T ht⟩
  have hd : |X-Y|<T := lt_of_le_of_ne (le_of_not_gt ht) hdir.symm
  by_cases hlate : |X|+|Y|<T
  · exact Or.inr (Or.inr (Or.inr ⟨hlate,
      actual_full_circular_QNM_spectral_identity p ell hell 1 (by norm_num) T X Y hX hY hlate⟩))
  have hb : T < |X|+|Y| := lt_of_le_of_ne (le_of_not_gt hlate) href
  rcases lt_or_gt_of_ne hX with hx|hx
  · rcases lt_or_gt_of_ne hY with hy|hy
    · have hB : T < -(X+Y) := by rw [abs_of_neg hx,abs_of_neg hy] at hb;linarith
      exact Or.inr (Or.inr (Or.inl ⟨hx,hy,hd,hB,actual_left_regionII_inverse p ell hell T X Y hx hy hd hB⟩))
    · have he : |X-Y|=|X|+|Y| := by rw [abs_of_neg (by linarith : X-Y<0),abs_of_neg hx,abs_of_pos hy];ring
      exact False.elim (not_lt_of_ge hb.le (he ▸ hd))
  · rcases lt_or_gt_of_ne hY with hy|hy
    · have he : |X-Y|=|X|+|Y| := by rw [abs_of_pos (by linarith : 0<X-Y),abs_of_pos hx,abs_of_neg hy];ring
      exact False.elim (not_lt_of_ge hb.le (he ▸ hd))
    · have hS : T<X+Y := by simpa only [abs_of_pos hx,abs_of_pos hy] using hb
      exact Or.inr (Or.inl ⟨hx,hy,hd,hS,
        (RightOuterCircle.actual_right_regionII_inverse p ell hell 1 (by norm_num) hx hy hd hS).2.2.2.2⟩)

end RWZ.StrictRetardedDecomposition
