import RWZ.ExteriorCriticalTailRadial
import RWZ.Jordan

/-! Actual right-exterior return leg below the first critical height.
No desired state, matching or integral estimate is a premise. -/
namespace RWZ
open Real Complex Set
open scoped Topology

/-- Rotating the complex exponential by half its spatial angle keeps a
positive real component. The complete closed height interval is allowed. -/
theorem exterior_critical_return_exp_height {h y : ℝ}
    (hh : 0 ≤ h) (hy : 0 ≤ y) (hyπ : y ≤ Real.pi) :
    (2/Real.pi)*(Real.pi-y) ≤
      ‖1+Complex.exp (exteriorCriticalTailPoint h y)‖ := by
  let z : ℂ := Complex.I*((y/2:ℝ):ℂ)
  have hn : ‖Complex.exp (-z)‖ = 1 := by
    simp [z,Complex.norm_exp,Complex.mul_re]
  have he : (1+Complex.exp (exteriorCriticalTailPoint h y))*Complex.exp (-z) =
      Complex.exp (-z)+Complex.exp ((h:ℂ)+z) := by
    rw [add_mul,one_mul,←Complex.exp_add]
    congr 2
    dsimp [exteriorCriticalTailPoint,z]
    push_cast
    ring
  have hre : ((1+Complex.exp (exteriorCriticalTailPoint h y))*Complex.exp (-z)).re =
      (1+Real.exp h)*Real.cos (y/2) := by
    rw [he]
    simp [z,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
    ring
  have hc : 0 ≤ Real.cos (y/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  have hc2 : (2/Real.pi)*(Real.pi-y) ≤ 2*Real.cos (y/2) := by
    have ht := sine_chord_left (Real.pi/2-y/2) (by linarith) (by linarith)
    rw [Real.sin_pi_div_two_sub] at ht
    nlinarith
  have hex : 1 ≤ Real.exp h := Real.one_le_exp hh
  have hr := Complex.re_le_norm
    ((1+Complex.exp (exteriorCriticalTailPoint h y))*Complex.exp (-z))
  rw [hre,norm_mul,hn,mul_one] at hr
  exact hc2.trans ((mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ 1+Real.exp h) hc).trans hr)

/-- This identity is applied only to the already selected actual principal
inverse. It is not used to select a sheet by exponentials alone. -/
theorem exterior_critical_return_actual_source {h : ℝ} (hh : 0 < h) (y : ℝ) :
    criticalSourceZ (exteriorComplexRho (exteriorCriticalTailPoint h y)) =
      -Complex.exp (exteriorCriticalTailPoint h y) := by
  have hp : 0 < (exteriorCriticalTailPoint h y).re := by
    simpa only [exterior_critical_tail_point_re] using hh
  have he := exterior_complex_exp_inverse (exteriorCriticalTailPoint h y) hp
  unfold criticalSourceZ
  linear_combination -he

/-- The actual small-rho branch gives a uniform quadratic radial clearance
from EVERY lower height, without imaginary-axis extension or periodicity. -/
theorem exterior_critical_return_small_radial {h y : ℝ}
    (hh : 0 < h) (hy : 0 ≤ y) (hyπ : y ≤ Real.pi)
    (hr : ‖exteriorComplexRho (exteriorCriticalTailPoint h y)‖ ≤ 1/8) :
    Real.pi-y ≤ Real.pi*‖exteriorComplexRho (exteriorCriticalTailPoint h y)‖^2 := by
  have hb := (lambert_quadratic_norm_comparison _ _ hr
    (exterior_critical_return_actual_source hh y)).2
  have hl := exterior_critical_return_exp_height hh.le hy hyπ
  simp only [sub_neg_eq_add] at hb
  have hn : (2/Real.pi)*(Real.pi-y) ≤
      ‖exteriorComplexRho (exteriorCriticalTailPoint h y)‖^2 := by
    linarith [sq_nonneg ‖exteriorComplexRho (exteriorCriticalTailPoint h y)‖]
  have ht := mul_le_mul_of_nonneg_left hn Real.pi_pos.le
  have he : Real.pi*((2/Real.pi)*(Real.pi-y)) = 2*(Real.pi-y) := by
    field_simp
  rw [he] at ht
  linarith

end RWZ
