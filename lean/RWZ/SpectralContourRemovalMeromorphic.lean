import RWZ.SpectralContourRemovalFinite

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex Finset
open scoped Topology BigOperators

/-- Actual derivative/factorial principal part at a point of the chosen
finite set. The value outside that set is only a harmless zero default. -/
noncomputable def principalAt (f : ℂ→ℂ) (F : Finset ℂ)
    (hM : ∀ a∈F,MeromorphicAt f a) (a z : ℂ) : ℂ := by
  classical
  exact if ha : a∈F then (fromMeromorphic (hM a ha)).principal z else 0

noncomputable def regularAt (f : ℂ→ℂ) (F : Finset ℂ)
    (hM : ∀ a∈F,MeromorphicAt f a) (a z : ℂ) : ℂ := by
  classical
  exact if ha : a∈F then (fromMeromorphic (hM a ha)).regular z else 0

/-- Finite principal subtraction with a DERIVED analytic filled residual.
Only original meromorphy and off-set analyticity are premises. In the
physical consumer both follow from the actual source/bank framework. -/
theorem finite_meromorphic_removal (f : ℂ→ℂ) (F : Finset ℂ) (Ω : Set ℂ)
    (hM : ∀ a∈F,MeromorphicAt f a)
    (hA : ∀ z∈Ω,z∉F → AnalyticAt ℂ f z) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g Ω ∧
      ∀ z : ℂ,z∉F → g z=f z-∑ a∈F,principalAt f F hM a z := by
  classical
  apply finite_analytic_removal f F Ω (principalAt f F hM) (regularAt f F hM)
  · intro a ha
    have hr : regularAt f F hM a=(fromMeromorphic (hM a ha)).regular := by
      funext z
      simp only [regularAt,dif_pos ha]
    rw [hr]
    exact (fromMeromorphic (hM a ha)).regular_analytic
  · intro a ha z hz
    have hp : principalAt f F hM a=(fromMeromorphic (hM a ha)).principal := by
      funext w
      simp only [principalAt,dif_pos ha]
    rw [hp]
    exact (fromMeromorphic (hM a ha)).principal_analytic_away hz
  · intro a ha z hz
    simpa only [principalAt,regularAt,dif_pos ha] using (fromMeromorphic (hM a ha)).identity_off hz
  · exact hA

end RWZ.SpectralContourRemoval
