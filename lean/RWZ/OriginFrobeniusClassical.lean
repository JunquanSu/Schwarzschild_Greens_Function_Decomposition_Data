import RWZ.OriginFrobeniusEquation

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_euler_zero (L : ℝ) (ν ρ : ℂ) :
    originEulerSum L ν 0 ρ = originRegularSum L ν ρ := by
  simp only [originEulerSum,originRegularSum,pow_zero,one_mul]

theorem origin_euler_first (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    originEulerSum L ν 1 ρ = ρ*deriv (originRegularSum L ν) ρ := by
  have he : originEulerSum L ν 0 = originRegularSum L ν := funext (origin_euler_zero L ν)
  simpa only [he,zero_add] using (origin_euler_derivative L ν 0 ρ hρ).symm

theorem origin_euler_second (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    originEulerSum L ν 2 ρ = ρ*deriv (originRegularSum L ν) ρ+
      ρ^2*deriv (deriv (originRegularSum L ν)) ρ := by
  have ha := origin_regular_sum_analytic L ν ρ hρ
  have hd := (hasDerivAt_id ρ).mul ha.deriv.differentiableAt.hasDerivAt
  have he : originEulerSum L ν 1 =ᶠ[𝓝 ρ]
      (fun z => z*deriv (originRegularSum L ν) z) := by
    have hc : ContinuousAt (fun z : ℂ => originCoefficientScale L ν*‖z‖) ρ := by fun_prop
    filter_upwards [hc.eventually_lt_const hρ] with z hz
    exact origin_euler_first L ν z hz
  have he' := hd.congr_of_eventuallyEq he
  have ht := origin_euler_derivative L ν 1 ρ hρ
  rw [he'.deriv] at ht
  norm_num only [Nat.reduceAdd,id_eq,one_mul] at ht
  rw [←ht]
  ring

theorem origin_regular_classical_equation (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) (h0 : ρ ≠ 0) :
    originRegularResidual L ν ρ (originRegularSum L ν ρ)
      (deriv (originRegularSum L ν) ρ) (deriv (deriv (originRegularSum L ν)) ρ) = 0 := by
  have he := origin_regular_euler_equation L ν ρ hρ
  rw [origin_euler_first L ν ρ hρ,origin_euler_second L ν ρ hρ] at he
  apply (mul_eq_zero.mp (show ρ*originRegularResidual L ν ρ (originRegularSum L ν ρ)
      (deriv (originRegularSum L ν) ρ) (deriv (deriv (originRegularSum L ν)) ρ)=0 from ?_)).resolve_left h0
  unfold originRegularResidual
  linear_combination he

/-- The actual convergent radial regular solution, not a supplied ODE solution. -/
noncomputable def originRegularPhysical (L : ℝ) (ν ρ : ℂ) : ℂ :=
  ρ^3*originRegularSum L ν ρ

theorem origin_regular_physical_analytic (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    AnalyticAt ℂ (originRegularPhysical L ν) ρ := by
  exact (analyticAt_id.pow 3).mul (origin_regular_sum_analytic L ν ρ hρ)

theorem origin_regular_physical_deriv (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    deriv (originRegularPhysical L ν) ρ =
      3*ρ^2*originRegularSum L ν ρ+ρ^3*deriv (originRegularSum L ν) ρ := by
  simpa only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one,originRegularPhysical] using
    ((hasDerivAt_id ρ).pow 3 |>.mul
      (origin_regular_sum_analytic L ν ρ hρ).differentiableAt.hasDerivAt).deriv

theorem origin_regular_physical_second (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    deriv (deriv (originRegularPhysical L ν)) ρ =
      6*ρ*originRegularSum L ν ρ+6*ρ^2*deriv (originRegularSum L ν) ρ+
      ρ^3*deriv (deriv (originRegularSum L ν)) ρ := by
  have ha := origin_regular_sum_analytic L ν ρ hρ
  have he : deriv (originRegularPhysical L ν) =ᶠ[𝓝 ρ]
      (fun z => 3*z^2*originRegularSum L ν z+z^3*deriv (originRegularSum L ν) z) := by
    have hc : ContinuousAt (fun z : ℂ => originCoefficientScale L ν*‖z‖) ρ := by fun_prop
    filter_upwards [hc.eventually_lt_const hρ] with z hz
    exact origin_regular_physical_deriv L ν z hz
  have hd := (((hasDerivAt_id ρ).pow 2).const_mul 3 |>.mul ha.differentiableAt.hasDerivAt).add
    (((hasDerivAt_id ρ).pow 3).mul ha.deriv.differentiableAt.hasDerivAt)
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,mul_one,pow_one] at hd
  rw [he.deriv_eq,hd.deriv]
  ring

theorem origin_regular_physical_radial_ode (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) (h0 : ρ ≠ 0) :
    originRWClearedResidual L ν ρ (originRegularPhysical L ν ρ)
      (deriv (originRegularPhysical L ν) ρ)
      (deriv (deriv (originRegularPhysical L ν)) ρ) = 0 := by
  rw [origin_regular_physical_deriv L ν ρ hρ,origin_regular_physical_second L ν ρ hρ,
    originRegularPhysical,origin_regular_residual_identity,
    origin_regular_classical_equation L ν ρ hρ h0,mul_zero]

end RWZ
