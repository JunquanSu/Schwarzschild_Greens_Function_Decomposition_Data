import RWZ.SpectralContourPolePhysical
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace RWZ.SpectralContourPole
open Set Filter Metric Complex
open scoped Topology

theorem exponential_circle (c a : ℂ) {r : ℝ} (hr : 0<r) (n : ℕ) :
    (∮ z in C(a,r),Complex.exp (c*z)/(z-a)^(n+1))=
      (2*Real.pi*I)*(c^n*Complex.exp (c*a)/(n.factorial:ℂ)) := by
  have hg : AnalyticOnNhd ℂ (fun z : ℂ=>Complex.exp (c*z)) (closedBall a r) :=
    fun _ _ => by fun_prop
  simpa only [iteratedDeriv_cexp_const_mul] using local_high_cauchy hr hg n

theorem actual_third_pole_control :
    (∮ z in C((0:ℂ),(1:ℝ)),Complex.exp z/z^3)=(Real.pi:ℂ)*I := by
  have h := exponential_circle (1:ℂ) 0 (by norm_num : (0:ℝ)<1) 2
  norm_num at h
  convert h using 1
  ring

theorem third_pole_missing_factorial_false :
    (Real.pi:ℂ)*I≠2*(Real.pi:ℂ)*I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_im,Complex.mul_re] at hi
  linarith [Real.pi_pos]

end RWZ.SpectralContourPole
