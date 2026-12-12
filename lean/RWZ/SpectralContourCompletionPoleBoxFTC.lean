import RWZ.SpectralContourPolePhysical
import RWZ.ActualFiniteSpectralContourCells
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- Literal COUNTERCLOCKWISE rectangle. No pole or bank is implicit. -/
noncomputable def rectangleBoundary (f : ℂ→ℂ) (l r b t : ℝ) : ℂ :=
  (∫ x in l..r,f (point 1 x b))-(∫ x in l..r,f (point 1 x t))+
    I*(∫ y in b..t,f (point 1 r y))-I*(∫ y in b..t,f (point 1 l y))

def RectangleIntegrable (f : ℂ→ℂ) (l r b t : ℝ) : Prop :=
  IntervalIntegrable (fun x => f (point 1 x b)) volume l r ∧
  IntervalIntegrable (fun x => f (point 1 x t)) volume l r ∧
  IntervalIntegrable (fun y => f (point 1 r y)) volume b t ∧
  IntervalIntegrable (fun y => f (point 1 l y)) volume b t

theorem horizontal_primitive_integral (f P : ℂ→ℂ) (l r y : ℝ)
    (hc : ContinuousOn (fun x => f (point 1 x y)) (uIcc l r))
    (hd : ∀ x∈uIcc l r,HasDerivAt P (f (point 1 x y)) (point 1 x y)) :
    (∫ x in l..r,f (point 1 x y))=P (point 1 r y)-P (point 1 l y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
  intro x hx
  simpa only [Complex.ofReal_one,one_smul] using
    (hd x hx).scomp x (point_horizontal_derivative 1 y x)

theorem vertical_primitive_integral (f P : ℂ→ℂ) (b t x : ℝ)
    (hc : ContinuousOn (fun y => f (point 1 x y)) (uIcc b t))
    (hd : ∀ y∈uIcc b t,HasDerivAt P (f (point 1 x y)) (point 1 x y)) :
    I*(∫ y in b..t,f (point 1 x y))=P (point 1 x t)-P (point 1 x b) := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (continuousOn_const.mul hc).intervalIntegrable
  intro y hy
  simpa only [smul_eq_mul] using (hd y hy).scomp y (point_vertical_derivative 1 x y)

theorem rectangle_boundary_analytic_zero (f : ℂ→ℂ) (l r b t : ℝ)
    (hf : AnalyticOnNhd ℂ f (uIcc l r ×ℂ uIcc b t)) :
    rectangleBoundary f l r b t=0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((l:ℂ)+(b:ℂ)*I) ((r:ℂ)+(t:ℂ)*I) (by
      simpa [Complex.mul_re,Complex.mul_im] using hf.differentiableOn)
  simpa [rectangleBoundary,point,Complex.mul_re,Complex.mul_im,smul_eq_mul] using h

theorem log_neg_upper {z : ℂ} (hz : 0<z.im) :
    Complex.log (-z)=Complex.log z-(Real.pi:ℂ)*I := by
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,Complex.ofReal_sub]
  ring

theorem log_neg_lower {z : ℂ} (hz : z.im<0) :
    Complex.log (-z)=Complex.log z+(Real.pi:ℂ)*I := by
  simp only [Complex.log,norm_neg,Complex.arg_neg_eq_arg_add_pi_of_im_neg hz,Complex.ofReal_add]
  ring

end RWZ.SpectralContourCompletion
