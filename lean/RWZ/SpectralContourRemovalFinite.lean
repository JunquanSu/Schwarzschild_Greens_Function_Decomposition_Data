import RWZ.SpectralContourRemovalExpansion

namespace RWZ.SpectralContourRemoval
open Set Filter Metric Complex Finset
open scoped Topology BigOperators

/-- Finite removal instrument. The analytic germs and identities in this
lemma are subsequently derived from actual physical meromorphy. The
filled residual agrees with the literal subtraction away from the set. -/
theorem finite_analytic_removal (f : ℂ→ℂ) (F : Finset ℂ) (Ω : Set ℂ)
    (P H : ℂ→ℂ→ℂ)
    (hH : ∀ a∈F,AnalyticAt ℂ (H a) a)
    (hP : ∀ a∈F,∀ z : ℂ,z≠a → AnalyticAt ℂ (P a) z)
    (he : ∀ a∈F,∀ z : ℂ,z≠a → f z=P a z+H a z)
    (hA : ∀ z∈Ω,z∉F → AnalyticAt ℂ f z) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g Ω ∧
      ∀ z : ℂ,z∉F → g z=f z-∑ a∈F,P a z := by
  classical
  let g : ℂ→ℂ := fun z=>if z∈F then H z z-∑ b∈F.erase z,P b z else f z-∑ a∈F,P a z
  have hlocal (a : ℂ) (ha : a∈F) :
      AnalyticAt ℂ (fun z=>H a z-∑ b∈F.erase a,P b z) a := by
    apply (hH a ha).sub
    apply Finset.analyticAt_sum
    intro b hb
    exact hP b (mem_of_mem_erase hb) a (Ne.symm (mem_erase.mp hb).1)
  have halgebra (a : ℂ) (ha : a∈F) (z : ℂ) (hz : z≠a) :
      f z-∑ b∈F,P b z=H a z-∑ b∈F.erase a,P b z := by
    have hf := he a ha z hz
    have hs := Finset.sum_erase_add F (fun b=>P b z) ha
    linear_combination hf+hs
  have hat (a : ℂ) (ha : a∈F) : AnalyticAt ℂ g a := by
    have hc : IsClosed (↑(F.erase a) : Set ℂ) := (F.erase a).finite_toSet.isClosed
    have hn := hc.isOpen_compl.mem_nhds (show a∈(↑(F.erase a) : Set ℂ)ᶜ by simp)
    apply (hlocal a ha).congr
    filter_upwards [hn] with z hz
    by_cases hza : z=a
    · subst z
      simp [g,ha]
    · have hzF : z∉F := by
        intro hh
        exact hz (mem_erase.mpr ⟨hza,hh⟩)
      simp only [g,if_neg hzF]
      exact (halgebra a ha z hza).symm
  refine ⟨g,?_,fun z hz=>by simp only [g,if_neg hz]⟩
  intro z hz
  by_cases hzF : z∈F
  · exact hat z hzF
  · have hc : IsClosed (↑F : Set ℂ) := F.finite_toSet.isClosed
    have hn := hc.isOpen_compl.mem_nhds (show z∈(↑F : Set ℂ)ᶜ from hzF)
    have hb : AnalyticAt ℂ (fun w=>f w-∑ a∈F,P a w) z := by
      apply (hA z hz hzF).sub
      apply Finset.analyticAt_sum
      intro a ha
      apply hP a ha z
      intro heq
      exact hzF (heq.symm ▸ ha)
    apply hb.congr
    filter_upwards [hn] with w hw
    change w∉F at hw
    simp only [g,if_neg hw]

end RWZ.SpectralContourRemoval
