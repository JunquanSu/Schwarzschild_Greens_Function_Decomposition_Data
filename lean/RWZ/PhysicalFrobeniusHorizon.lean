import RWZ.PhysicalFrobeniusODE
import Mathlib.Analysis.Complex.RealDeriv

namespace RWZ
open Complex Filter
open scoped Topology
set_option maxHeartbeats 800000

noncomputable def physicalFrobeniusHorizon (w : ℕ → ℂ) (s X : ℂ) : ℂ :=
  Complex.exp (s*X)*physicalFrobeniusEulerSum w s 0 (-Complex.exp X)

noncomputable def physicalFrobeniusHorizonState (w : ℕ → ℂ) (s X : ℂ) : ℂ :=
  Complex.exp (s*X)*(s*physicalFrobeniusEulerSum w s 0 (-Complex.exp X)+
    physicalFrobeniusEulerSum w s 1 (-Complex.exp X))

theorem physical_frobenius_horizon_derivative (w : ℕ → ℂ) (s X : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hX : R*‖-Complex.exp X‖ < 1) :
    HasDerivAt (physicalFrobeniusHorizon w s) (physicalFrobeniusHorizonState w s X) X := by
  have hq := (Complex.hasDerivAt_exp X).neg
  have hF := (physical_frobenius_euler_differentiable w s hC hR hw 0 hX).hasDerivAt.comp X hq
  have hp := (Complex.hasDerivAt_exp (s*X)).comp X ((hasDerivAt_id X).const_mul s)
  have he := physical_frobenius_euler_derivative w s hC hR hw 0 hX
  have h := hp.mul hF
  convert h using 1
  unfold physicalFrobeniusHorizonState
  simp only [Function.comp_apply]
  linear_combination -Complex.exp (s*X)*he

theorem physical_frobenius_horizon_state_derivative (w : ℕ → ℂ) (s X : ℂ)
    (hw0 : w 0 = 0) (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j)
    (hX : R*‖-Complex.exp X‖ < 1) :
    HasDerivAt (physicalFrobeniusHorizonState w s)
      ((s^2+(∑' j, w j*(-Complex.exp X)^j))*physicalFrobeniusHorizon w s X) X := by
  have hq := (Complex.hasDerivAt_exp X).neg
  have hF := (physical_frobenius_euler_differentiable w s hC hR hw 0 hX).hasDerivAt.comp X hq
  have hG := (physical_frobenius_euler_differentiable w s hC hR hw 1 hX).hasDerivAt.comp X hq
  have hp := (Complex.hasDerivAt_exp (s*X)).comp X ((hasDerivAt_id X).const_mul s)
  have he := physical_frobenius_classical_system w s hw0 hs hC hR hw hX
  have h := hp.mul ((hF.const_mul s).add hG)
  convert h using 1
  unfold physicalFrobeniusHorizon
  simp only [Function.comp_apply]
  have hzero : physicalFrobeniusEulerSum w s 0 (-Complex.exp X) =
      ∑' m, physicalFrobeniusCoeff w s m*(-Complex.exp X)^m := by simp [physicalFrobeniusEulerSum]
  simp only [physicalFrobeniusSum] at he
  rw [←hzero] at he
  linear_combination -Complex.exp (s*X)*s*he.1-Complex.exp (s*X)*he.2

theorem physical_frobenius_horizon_unit (w : ℕ → ℂ) (s : ℂ)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    Tendsto (fun X : ℝ => physicalFrobeniusHorizon w s X/Complex.exp (s*(X:ℂ)))
      atBot (𝓝 1) := by
  have hq : Tendsto (fun X : ℝ => -Complex.exp (X:ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_apply,Complex.ofReal_exp,Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp Real.tendsto_exp_atBot).neg
  have hF := (physical_frobenius_euler_differentiable w s hC hR hw 0
    (z := 0) (by simp)).continuousAt.tendsto.comp hq
  rw [(physical_frobenius_unit_state w s).1] at hF
  convert hF using 1
  ext X
  unfold physicalFrobeniusHorizon
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

theorem physical_frobenius_horizon_state_unit (w : ℕ → ℂ) (s : ℂ) (hs : s ≠ 0)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hw : ∀ j, ‖w j‖ ≤ C*R^j) :
    Tendsto (fun X : ℝ => physicalFrobeniusHorizonState w s X/(s*Complex.exp (s*(X:ℂ))))
      atBot (𝓝 1) := by
  have hq : Tendsto (fun X : ℝ => -Complex.exp (X:ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_apply,Complex.ofReal_exp,Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp Real.tendsto_exp_atBot).neg
  have hF := (physical_frobenius_euler_differentiable w s hC hR hw 0
    (z := 0) (by simp)).continuousAt.tendsto.comp hq
  have hG := (physical_frobenius_euler_differentiable w s hC hR hw 1
    (z := 0) (by simp)).continuousAt.tendsto.comp hq
  rw [(physical_frobenius_unit_state w s).1] at hF
  rw [(physical_frobenius_unit_state w s).2] at hG
  have ht := (hF.add (hG.div_const s))
  simp only [zero_div,add_zero] at ht
  convert ht using 1
  ext X
  unfold physicalFrobeniusHorizonState
  field_simp [hs,Complex.exp_ne_zero]
  <;> ring

end RWZ
