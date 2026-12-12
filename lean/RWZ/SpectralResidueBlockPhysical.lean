import RWZ.SpectralResidueBlockRemainder
import RWZ.SpectralResidueBlockEdges

namespace RWZ.SpectralResidueBlock
open Set Filter Complex Finset MeasureTheory SpectralContourRemoval SpectralContourCompletion ActualFiniteSpectralContour
open scoped Topology BigOperators Interval

/-- A named ordinary pole block may have ANY size allowed by the actual
finite bank region and isolation geometry. The residue formula does not
ask for a source-dependent local Taylor radius, simple pole, nonzero W,
analytic remainder or desired contour identity. -/
theorem actual_isolated_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {c σ : ℝ} (P : ContourPlan ell hell c) (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ)
    {a : ℂ} (ha : a∈bankPoles P σ) (_hs : 0<σ*a.re) :
    ∃m : ℕ,AnalyticAt ℂ (fun k=>(k-a)^(m+1)*integrand p ell hell σ T X Y k) a ∧
      ∀ l r b t : ℝ,l<a.re→a.re<r→b<a.im→a.im<t→
        (uIcc l r ×ℂ uIcc b t)⊆bankRegion P σ→
        (∀z∈uIcc l r ×ℂ uIcc b t,z∉(bankPoles P σ).erase a)→
        RectangleIntegrable (integrand p ell hell σ T X Y) l r b t ∧
        rectangleBoundary (integrand p ell hell σ T X Y) l r b t=
          (2*Real.pi:ℂ)*I*(iteratedDeriv m
            (fun k=>(k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(m.factorial:ℂ)) := by
  classical
  let f := integrand p ell hell σ T X Y
  let F := bankPoles P σ
  let hM := actual_pole_set_meromorphic p ell hell P hσ T X Y
  let e := fromMeromorphic (hM a ha)
  have hp : principalAt f F hM a=e.principal := by
    funext z
    simp only [principalAt,dif_pos (show a∈F from ha)]
    rfl
  obtain ⟨H,hH,hE⟩ := actual_plan_isolated_remainder p ell hell P hσ T X Y ha
  refine ⟨e.order,e.numerator_analytic,?_⟩
  intro l r b t hl hr hb ht hregion hother
  have hHA : AnalyticOnNhd ℂ H (uIcc l r ×ℂ uIcc b t) := by
    intro z hz
    exact hH z ⟨hregion hz,hother z hz⟩
  have hHI := rectangle_analytic_integrable H (hl.trans hr).le (hb.trans ht).le hHA
  let coeff : ℕ→ℂ := fun j=>iteratedDeriv j (fun k=>(k-a)^(e.order+1)*f k) a/(j.factorial:ℂ)
  have hP := rectangle_finite_laurent_sum a e.order coeff hl hr hb ht
  change RectangleIntegrable e.principal l r b t ∧
    rectangleBoundary e.principal l r b t=(2*Real.pi:ℂ)*I*coeff e.order at hP
  have hcong := rectangle_congr_on_punctured (f:=f) (g:=fun z=>e.principal z+H z) hl hr hb ht (by
    intro z hz hza
    have hzF : z∉F := by
      intro hzF
      exact hother z hz (mem_erase.mpr ⟨hza,hzF⟩)
    have he := hE z hzF
    rw [hp] at he
    exact he)
  refine ⟨hcong.1.mpr (rectangle_integrable_add hP.1 hHI),?_⟩
  rw [hcong.2,rectangle_boundary_add hP.1 hHI,hP.2,rectangle_boundary_analytic_zero H l r b t hHA,add_zero]

end RWZ.SpectralResidueBlock
