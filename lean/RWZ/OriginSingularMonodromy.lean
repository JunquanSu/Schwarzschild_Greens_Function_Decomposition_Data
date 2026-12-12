import RWZ.OriginSingularCoefficientValue

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual log-radial lift with all principal logarithms cancelled. -/
noncomputable def originSingularLogLift (L : ℝ) (ν w : ℂ) : ℂ :=
  let z := Complex.exp w
  4*(originRegularPhysical L ν z*(z⁻¹^4/4-originSingularCoefficient L ν 1*z⁻¹^3/3-
    originSingularCoefficient L ν 2*z⁻¹^2/2-originSingularCoefficient L ν 3*z⁻¹+
    originSingularCoefficient L ν 4*w+originSingularAnalyticPrimitive L ν z))

noncomputable def originSingularLogLiftXState (L : ℝ) (ν w : ℂ) : ℂ :=
  (Complex.exp w-1)/(Complex.exp w)^2*deriv (originSingularLogLift L ν) w

theorem origin_singular_lift_principal (L : ℝ) (ν z : ℂ) (h0 : z ≠ 0) :
    originSingularLogLift L ν (Complex.log z) = originSingularPhysical L ν z := by
  simp only [originSingularLogLift,Complex.exp_log h0,originSingularPhysical,originSingularReduction]

theorem origin_singular_lift_analytic (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ w : ℂ, Complex.exp w = z →
      AnalyticAt ℂ (originSingularLogLift L ν) w := by
  filter_upwards [(origin_regular_physical_analytic L ν 0 (by simp)).eventually_analyticAt,
    (origin_singular_primitive_analytic L ν).eventually_analyticAt] with z hF hP
  intro w hw
  rw [←hw] at hF hP
  have he : AnalyticAt ℂ Complex.exp w := by fun_prop
  have hi : AnalyticAt ℂ (fun v => (Complex.exp v)⁻¹) w := he.inv (Complex.exp_ne_zero w)
  have hf := hF.comp he
  have hp := hP.comp he
  unfold originSingularLogLift
  dsimp only
  apply analyticAt_const.mul
  apply hf.mul
  exact ((((((hi.pow 4).div analyticAt_const (by norm_num : (4:ℂ)≠0)).sub
    ((analyticAt_const.mul (hi.pow 3)).div analyticAt_const (by norm_num : (3:ℂ)≠0))).sub
    ((analyticAt_const.mul (hi.pow 2)).div analyticAt_const (by norm_num : (2:ℂ)≠0))).sub
    (analyticAt_const.mul hi)).add (analyticAt_const.mul analyticAt_id)).add hp

theorem origin_singular_lift_full_turn (L : ℝ) (ν w : ℂ) :
    originSingularLogLift L ν (w+2*π*Complex.I) = originSingularLogLift L ν w+
      ((π:ℂ)*Complex.I/2*(ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2))*
        originRegularPhysical L ν (Complex.exp w) := by
  have he : Complex.exp (w+2*π*Complex.I) = Complex.exp w := by
    rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold originSingularLogLift
  rw [he,origin_singular_coefficient_four]
  ring

theorem origin_singular_lift_full_turn_xstate (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ w : ℂ, Complex.exp w = z →
      originSingularLogLiftXState L ν (w+2*π*Complex.I) = originSingularLogLiftXState L ν w+
        ((π:ℂ)*Complex.I/2*(ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2))*originRegularXState L ν z := by
  filter_upwards [origin_singular_lift_analytic L ν,
    (origin_regular_physical_analytic L ν 0 (by simp)).eventually_analyticAt] with z hLift hF
  intro w hw
  have hL := (hLift w hw).differentiableAt.hasDerivAt
  have hf := hF.differentiableAt.hasDerivAt.comp_of_eq w (Complex.hasDerivAt_exp w) hw.symm
  let C := (π:ℂ)*Complex.I/2*(ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2)
  have hid : (fun v => originSingularLogLift L ν (v+2*π*Complex.I)) =
      (fun v => originSingularLogLift L ν v+C*originRegularPhysical L ν (Complex.exp v)) :=
    funext (origin_singular_lift_full_turn L ν)
  have hd := hL.add (hf.const_mul C)
  dsimp only [Function.comp_apply] at hd
  rw [←hid] at hd
  have hd' := hd.deriv
  rw [deriv_comp_add_const] at hd'
  have he : Complex.exp (w+2*π*Complex.I) = Complex.exp w := by
    rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold originSingularLogLiftXState originRegularXState
  rw [he,hd']
  rw [←hw]
  dsimp only [C]
  field_simp [Complex.exp_ne_zero w]
  ring

theorem origin_singular_lift_exceptional_periodic (L : ℝ) (w : ℂ) :
    originSingularLogLift L ((L:ℂ)*((L:ℂ)-2)/6) (w+2*π*Complex.I) =
      originSingularLogLift L ((L:ℂ)*((L:ℂ)-2)/6) w := by
  rw [origin_singular_lift_full_turn]
  ring

end RWZ
