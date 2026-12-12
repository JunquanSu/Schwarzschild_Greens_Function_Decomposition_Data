import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Genuine finite rectangles and the exact s=c-i*xi coordinate.
No active Phase1 or source-inverse module is imported. -/
namespace RWZ.RetardedInverseTime
open Set Filter Complex MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 1200000

noncomputable def lineS (c ξ : ℝ) : ℂ := (c:ℂ)-I*(ξ:ℂ)
noncomputable def vertical (f : ℂ → ℂ) (c R : ℝ) : ℂ :=
  ∫ ξ in -R..R, f (lineS c ξ)
noncomputable def horizontal (f : ℂ → ℂ) (c b y : ℝ) : ℂ :=
  ∫ x in c..b, f ((x:ℂ)+(y:ℂ)*I)

theorem line_derivative (c ξ : ℝ) : HasDerivAt (lineS c) (-I) ξ := by
  unfold lineS
  convert ((Complex.ofRealCLM.hasDerivAt (x:=ξ)).const_mul (-I)).const_add (c:ℂ) using 1 <;> simp [Complex.ofRealCLM_apply] <;> ring

/-- Upward real-y integrals equal the xi integrals on symmetric cutoffs;
the path differential for increasing xi is nevertheless -i dxi. -/
theorem vertical_up (f : ℂ → ℂ) (c R : ℝ) :
    vertical f c R = ∫ y in -R..R, f ((c:ℂ)+(y:ℂ)*I) := by
  have he : (fun ξ:ℝ => f (lineS c ξ)) =
      (fun ξ:ℝ => (fun y:ℝ => f ((c:ℂ)+(y:ℂ)*I)) (-ξ)) := by
    funext ξ
    congr 1
    simp [lineS]
    ring
  unfold vertical
  rw [he]
  simpa only [neg_neg] using (intervalIntegral.integral_comp_neg
    (f:=fun y:ℝ => f ((c:ℂ)+(y:ℂ)*I)) (a:= -R) (b:=R))

/-- Actual finite Cauchy rectangle. c,b,R are not angular proxies.
The sign follows from bottom - top + i(right-up - left-up)=0. -/
theorem rectangle_identity (f : ℂ → ℂ) (c b R : ℝ)
    (hf : DifferentiableOn ℂ f (uIcc c b ×ℂ uIcc (-R) R)) :
    vertical f b R-vertical f c R =
      I*(horizontal f c b (-R)-horizontal f c b R) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((c:ℂ)-(R:ℂ)*I) ((b:ℂ)+(R:ℂ)*I)
    (by simpa [Complex.mul_re,Complex.mul_im] using hf)
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,
    zero_add,Complex.sub_im,Complex.add_im,Complex.mul_im,one_mul,mul_one,
    zero_sub,smul_eq_mul] at h
  simp only [add_zero] at h
  rw [vertical_up,vertical_up]
  dsimp [horizontal]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [←mul_assoc,←pow_two,Complex.I_sq]
  linear_combination h

end RWZ.RetardedInverseTime
