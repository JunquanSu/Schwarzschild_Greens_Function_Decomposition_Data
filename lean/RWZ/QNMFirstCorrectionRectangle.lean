import RWZ.QNMFirstCorrectionRegularExtension
import RWZ.QNMFirstCorrectionUnitBounds
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem regular_rectangle_identity {T : ℝ} (hT : 0≤T) :
    I*(∫y in (-T)..T,regularSquareKernel (1+(y:ℂ)*I))-
      I*(∫y in (-T)..T,regularSquareKernel ((y:ℂ)*I))=
    (∫x : ℝ in (0:ℝ)..1,regularSquareKernel ((x:ℂ)+(T:ℂ)*I))-
      (∫x : ℝ in (0:ℝ)..1,regularSquareKernel ((x:ℂ)+(-T:ℂ)*I)) := by
  have hc : ContinuousOn regularSquareKernel
      ((uIcc (0:ℝ) 1) ×ℂ (uIcc (-T) T)) := by
    apply regular_square_continuous_closed_right.mono
    intro z hz
    have hr : z.re∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hz.1
    exact hr.1
  have hd : DifferentiableOn ℂ regularSquareKernel
      ((Ioo (0:ℝ) 1) ×ℂ (Ioo (-T) T)) := by
    intro z hz
    exact (regular_square_differentiable_right hz.1.1).differentiableWithinAt
  have hneg : -T≤T := by linarith only [hT]
  have he := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    regularSquareKernel (⟨0,-T⟩:ℂ) (⟨1,T⟩:ℂ) hc (by simpa [min_eq_left hneg, max_eq_right hneg] using hd)
  simp only [Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,zero_add,smul_eq_mul] at he
  linear_combination he

theorem regular_horizontal_bound {T : ℝ} (hT : 1≤T) (upper : Bool) :
    ‖∫x : ℝ in (0:ℝ)..1,regularSquareKernel ((x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I)‖≤
      (2*unitBound*Real.exp 1)^2/(T*sqrt T) := by
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hpoint (x : ℝ) (hx : x∈uIoc (0:ℝ) 1) :
      ‖regularSquareKernel ((x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I)‖≤
        (2*unitBound*Real.exp 1)^2/(T*sqrt T) := by
    have hx' : x∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hx
    let z : ℂ := (x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I
    have hre : z.re=x := by cases upper <;> simp [z]
    have him : |z.im|=T := by cases upper <;> simp [z,abs_of_pos hTp]
    have hi : z.im≠0 := by intro hh;rw [hh,abs_zero] at him;linarith
    have hn : T≤‖z‖ := him.symm.trans_le (Complex.abs_im_le_norm z)
    have hb := regular_square_strip_bound hi (by rw [hre];exact hx'.1.le)
      (by rw [hre];exact hx'.2) (hT.trans hn)
    exact hb.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul hn (sqrt_le_sqrt hn) (sqrt_nonneg _) (norm_nonneg _)))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa using hh

/-- Quantitative contour shift; the origin is handled by the ACTUAL regular
kernel's continuous extension, not by ignoring a boundary singularity. -/
theorem regular_vertical_shift_bound {T : ℝ} (hT : 1≤T) :
    ‖I*(∫y in (-T)..T,regularSquareKernel (1+(y:ℂ)*I))-
      I*(∫y in (-T)..T,regularSquareKernel ((y:ℂ)*I))‖≤
      2*(2*unitBound*Real.exp 1)^2/(T*sqrt T) := by
  rw [regular_rectangle_identity (zero_le_one.trans hT)]
  exact (norm_sub_le _ _).trans ((add_le_add (regular_horizontal_bound hT true)
    (regular_horizontal_bound hT false)).trans_eq (by ring))

end RWZ.QNMFirstCorrection
