import RWZ.SpectralContourRemovalPhysical

namespace RWZ.SpectralResidueBlock
open Set Filter Complex Finset SpectralContourRemoval ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Simultaneous finite subtraction supplies a remainder analytic up to
all boundaries except the OTHER centers. Its radius does not depend on a
new local Taylor choice. -/
theorem isolated_regular_remainder (f : ℂ→ℂ) (F : Finset ℂ) (Ω : Set ℂ)
    (hM : ∀ a∈F,MeromorphicAt f a) (hA : ∀ z∈Ω,z∉F→AnalyticAt ℂ f z)
    {a : ℂ} (ha : a∈F) :
    ∃H : ℂ→ℂ,AnalyticOnNhd ℂ H {z | z∈Ω ∧ z∉F.erase a} ∧
      ∀z : ℂ,z∉F→f z=principalAt f F hM a z+H z := by
  classical
  obtain ⟨g,hg,he⟩ := finite_meromorphic_removal f F Ω hM hA
  let H : ℂ→ℂ := fun z=>g z+∑b∈F.erase a,principalAt f F hM b z
  refine ⟨H,?_,?_⟩
  · intro z hz
    apply (hg z hz.1).add
    apply Finset.analyticAt_sum
    intro b hb
    have hbf : b∈F := (mem_erase.mp hb).2
    have hzb : z≠b := by intro he;subst z;exact hz.2 hb
    have hp : principalAt f F hM b=(fromMeromorphic (hM b hbf)).principal := by
      funext w
      simp only [principalAt,dif_pos hbf]
    rw [hp]
    exact (fromMeromorphic (hM b hbf)).principal_analytic_away hzb
  · intro z hz
    have h := he z hz
    rw [←Finset.sum_erase_add F (fun b=>principalAt f F hM b z) ha] at h
    dsimp [H]
    linear_combination -h

/-- Actual closed-bank finite source dictionary; no analytic remainder
or pole order is a physical caller premise. Geometry can choose ANY
isolating block inside this set. -/
theorem actual_plan_isolated_remainder (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c σ : ℝ} (P : ContourPlan ell hell c) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {a : ℂ} (ha : a∈bankPoles P σ) :
    ∃H : ℂ→ℂ,AnalyticOnNhd ℂ H {z | z∈bankRegion P σ ∧ z∉(bankPoles P σ).erase a} ∧
      ∀z : ℂ,z∉bankPoles P σ→integrand p ell hell σ T X Y z=
        principalAt (integrand p ell hell σ T X Y) (bankPoles P σ)
          (actual_pole_set_meromorphic p ell hell P hσ T X Y) a z+H z := by
  apply isolated_regular_remainder _ _ _ _ _ ha
  intro z hz hn
  have hF : z∉P.F := fun h=>hn (mem_filter.mpr ⟨h,hz.2.2⟩)
  exact actual_integrand_analytic p ell hell hσ T X Y
    (actual_regular_off_finite_set ell hell P.exact_set p hσ hz.2.2 hz.1 hz.2.1 hF)

end RWZ.SpectralResidueBlock
