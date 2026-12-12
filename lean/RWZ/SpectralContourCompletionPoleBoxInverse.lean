import RWZ.SpectralContourCompletionPoleBoxFTC

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem horizontal_difference_ne_zero (a : ℂ) {y : ℝ} (hy : y≠a.im) (x : ℝ) :
    point 1 x y-a≠0 := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.sub_im,(point_components 1 x y).2,Complex.zero_im] at hi
  exact hy (sub_eq_zero.mp hi)

theorem vertical_difference_ne_zero (a : ℂ) {x : ℝ} (hx : x≠a.re) (y : ℝ) :
    point 1 x y-a≠0 := by
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re,(point_components 1 x y).1,one_mul,Complex.zero_re] at hr
  exact hx (sub_eq_zero.mp hr)

theorem horizontal_inverse_continuous (a : ℂ) {y : ℝ} (hy : y≠a.im) :
    Continuous (fun x : ℝ => (point 1 x y-a)⁻¹) :=
  (by unfold point;fun_prop : Continuous (fun x : ℝ => point 1 x y-a)).inv₀
    (horizontal_difference_ne_zero a hy)

theorem vertical_inverse_continuous (a : ℂ) {x : ℝ} (hx : x≠a.re) :
    Continuous (fun y : ℝ => (point 1 x y-a)⁻¹) :=
  (by unfold point;fun_prop : Continuous (fun y : ℝ => point 1 x y-a)).inv₀
    (vertical_difference_ne_zero a hx)

theorem difference_log_derivative (a z : ℂ) (hz : z-a∈slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (w-a)) ((z-a)⁻¹) z := by
  simpa only [one_div] using ((hasDerivAt_id z).sub_const a).clog hz

theorem reversed_difference_log_derivative (a z : ℂ) (hz : a-z∈slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (a-w)) ((z-a)⁻¹) z := by
  have he : a-z=-(z-a) := by ring
  simpa only [id_eq,he,div_neg,neg_div,neg_neg,one_div] using
    ((hasDerivAt_id z).const_sub a).clog hz

/-- Exact rectangle winding of a simple rational principal part.
Three sides use Log(k-a); the left side uses Log(a-k). The corner
transitions, not an assumed winding number, produce +2pi*i. -/
theorem rectangle_inverse (a : ℂ) {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t) :
    RectangleIntegrable (fun z => (z-a)⁻¹) l r b t ∧
      rectangleBoundary (fun z => (z-a)⁻¹) l r b t=(2*Real.pi:ℂ)*I := by
  have hcB := horizontal_inverse_continuous a hb.ne
  have hcT := horizontal_inverse_continuous a ht.ne'
  have hcR := vertical_inverse_continuous a hr.ne'
  have hcL := vertical_inverse_continuous a hl.ne
  have hB := horizontal_primitive_integral (fun z => (z-a)⁻¹)
    (fun z => Complex.log (z-a)) l r b hcB.continuousOn (by
      intro x _
      apply difference_log_derivative
      apply Or.inr
      simpa [point,Complex.sub_im,Complex.mul_im] using sub_ne_zero.mpr hb.ne)
  have hT := horizontal_primitive_integral (fun z => (z-a)⁻¹)
    (fun z => Complex.log (z-a)) l r t hcT.continuousOn (by
      intro x _
      apply difference_log_derivative
      apply Or.inr
      simpa [point,Complex.sub_im,Complex.mul_im] using sub_ne_zero.mpr ht.ne')
  have hR := vertical_primitive_integral (fun z => (z-a)⁻¹)
    (fun z => Complex.log (z-a)) b t r hcR.continuousOn (by
      intro y _
      apply difference_log_derivative
      apply Or.inl
      simpa [point,Complex.sub_re,Complex.mul_re] using sub_pos.mpr hr)
  have hL := vertical_primitive_integral (fun z => (z-a)⁻¹)
    (fun z => Complex.log (a-z)) b t l hcL.continuousOn (by
      intro y _
      apply reversed_difference_log_derivative
      apply Or.inl
      simpa [point,Complex.sub_re,Complex.mul_re] using sub_pos.mpr hl)
  dsimp only at hB hT hR hL
  have hup : 0<(point 1 l t-a).im := by simpa [point,Complex.sub_im,Complex.mul_im] using sub_pos.mpr ht
  have hlo : (point 1 l b-a).im<0 := by simpa [point,Complex.sub_im,Complex.mul_im] using sub_neg.mpr hb
  have hnegT : a-point 1 l t=-(point 1 l t-a) := by ring
  have hnegB : a-point 1 l b=-(point 1 l b-a) := by ring
  rw [hnegT,hnegB,log_neg_upper hup,log_neg_lower hlo] at hL
  refine ⟨⟨hcB.continuousOn.intervalIntegrable,hcT.continuousOn.intervalIntegrable,hcR.continuousOn.intervalIntegrable,hcL.continuousOn.intervalIntegrable⟩,?_⟩
  unfold rectangleBoundary
  rw [hB,hT,hR,hL]
  ring

end RWZ.SpectralContourCompletion
