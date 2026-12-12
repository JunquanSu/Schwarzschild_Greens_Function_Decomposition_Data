import RWZ.SpectralContourCompletionRectangleSequence
import RWZ.SpectralContourCompletionInverse

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology

/-- SAME actual plan sequence, SAME canonical retarded inverse, and
actual vanishing full outer boundary. Finite named pole/cut/origin terms
remain separate downstream obligations; no spectral identity is assumed. -/
theorem actual_late_inverse_contour_family (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) :
    ∃ (N : ℕ) (P : ℕ→ContourPlan ell hell c),
      (∀ n : ℕ,(P n).R=goodRadius (N+n) ∧ (P n).ε<1/((n:ℝ)+1) ∧
        (P n).ε∉PhysicalContourRadii.badLevels ell hell) ∧
      Tendsto (fun n : ℕ => ((P n).R,(P n).ε)) atTop (atTop ×ˢ 𝓝[>] (0:ℝ)) ∧
      ∀ (p : Parity) (T X Y : ℝ), |X|+|Y|<T →
        Tendsto (fun n : ℕ => finiteBromwich p ell hell c hc (P n).R T X Y) atTop
          (𝓝 (RetardedInverseTime.timeKernel p ell hell X Y T)) ∧
        Tendsto (fun n : ℕ => outerBoundary ell hell (P n) p T X Y) atTop (𝓝 0) := by
  obtain ⟨N,P,hP,hjoint,houter⟩ := actual_late_rectangle_plan_sequence ell hell c hc
  refine ⟨N,P,hP,hjoint,?_⟩
  intro p T X Y hT
  have hd : |X-Y|≤|X|+|Y| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le X (-Y)
  have hindices : Tendsto (fun n : ℕ => N+n) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hn.trans (Nat.le_add_left n N)
  have hR : Tendsto (fun n : ℕ => (P n).R) atTop atTop :=
    (good_radius_atTop.comp hindices).congr' (Eventually.of_forall (fun n => (hP n).1.symm))
  exact ⟨(actual_bromwich_inverse_limit p ell hell c hc T X Y (hd.trans_lt hT)).comp hR,
    houter p T X Y hT⟩

end RWZ.SpectralContourCompletion
