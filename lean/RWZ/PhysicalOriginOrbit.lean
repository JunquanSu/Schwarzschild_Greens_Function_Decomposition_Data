import RWZ.PhysicalOriginFrequencyState

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginLiftReduction (L : ℝ) (ν w : ℂ) : ℂ :=
  let z := Complex.exp w
  z⁻¹^4/4-originSingularCoefficient L ν 1*z⁻¹^3/3-
    originSingularCoefficient L ν 2*z⁻¹^2/2-originSingularCoefficient L ν 3*z⁻¹+
    originSingularCoefficient L ν 4*w+originSingularAnalyticPrimitive L ν z

noncomputable def physicalOriginRegularLift (L : ℝ) (ν w : ℂ) : ℂ :=
  originRegularPhysical L ν (Complex.exp w)

noncomputable def physicalOriginRegularLiftXState (L : ℝ) (ν w : ℂ) : ℂ :=
  originRegularXState L ν (Complex.exp w)

noncomputable def physicalOriginLogSpeed (w : ℂ) : ℂ :=
  (Complex.exp w)^2/(Complex.exp w-1)

theorem physical_origin_orbit_domain (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    originCoefficientScale L ζ*‖Complex.exp w‖ < 1 ∧ Complex.exp w-1 ≠ 0 ∧
      originRegularPhysical L ζ (Complex.exp w) ≠ 0 := by
  have hc := physical_origin_frequency_radius_small L ν0 (Complex.exp w) A hw.le
  have hK := physical_origin_frequency_scale_bound L ν0 ζ A hA hζ
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  have hr : ‖Complex.exp w‖ < 1/4 := by nlinarith [norm_nonneg (Complex.exp w)]
  have h1 : Complex.exp w-1 ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh,norm_one] at hr
    norm_num at hr
  exact ⟨(mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_lt (by linarith), h1,
    mul_ne_zero (pow_ne_zero 3 (Complex.exp_ne_zero w))
      (physical_origin_frequency_regular_nonzero L ν0 ζ _ A hA hζ hc).2⟩

theorem physical_origin_orbit_reduction_analytic (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticAt ℂ (physicalOriginLiftReduction L ζ) w := by
  have he : AnalyticAt ℂ Complex.exp w := by fun_prop
  have hi := he.inv (Complex.exp_ne_zero w)
  have hP := (physical_origin_frequency_primitive_spatial L ν0 ζ A hA hζ _
    (mem_ball_zero_iff.mpr hw)).comp he
  unfold physicalOriginLiftReduction
  dsimp only
  exact ((((((hi.pow 4).div analyticAt_const (by norm_num : (4:ℂ)≠0)).sub
    ((analyticAt_const.mul (hi.pow 3)).div analyticAt_const (by norm_num : (3:ℂ)≠0))).sub
    ((analyticAt_const.mul (hi.pow 2)).div analyticAt_const (by norm_num : (2:ℂ)≠0))).sub
    (analyticAt_const.mul hi)).add (analyticAt_const.mul analyticAt_id)).add hP

theorem physical_origin_orbit_reduction_derivative (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (physicalOriginLiftReduction L ζ)
      (originSingularFactor L ζ (Complex.exp w)/(Complex.exp w)^4) w := by
  have h0 := Complex.exp_ne_zero w
  have he := Complex.hasDerivAt_exp w
  have hi := he.inv h0
  have hP := (physical_origin_frequency_primitive_derivative L ν0 ζ _ A hA hζ hw).comp w he
  have hh := ((((((hi.pow 4).div_const 4).sub
    (((hi.pow 3).const_mul (originSingularCoefficient L ζ 1)).div_const 3)).sub
    (((hi.pow 2).const_mul (originSingularCoefficient L ζ 2)).div_const 2)).sub
    (hi.const_mul (originSingularCoefficient L ζ 3))).add
    ((hasDerivAt_id w).const_mul (originSingularCoefficient L ζ 4))).add hP
  apply hh.congr_deriv
  rw [origin_singular_factor_taylor_identity]
  ring_nf
  field_simp [h0]
  ring

theorem physical_origin_orbit_regular_analytic (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticAt ℂ (physicalOriginRegularLift L ζ) w :=
  (origin_regular_physical_analytic L ζ _
    (physical_origin_orbit_domain L ν0 ζ w A hA hζ hw).1).comp (by fun_prop)

theorem physical_origin_orbit_singular_analytic (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticAt ℂ (originSingularLogLift L ζ) w :=
  analyticAt_const.mul ((physical_origin_orbit_regular_analytic L ν0 ζ w A hA hζ hw).mul
    (physical_origin_orbit_reduction_analytic L ν0 ζ w A hA hζ hw))

theorem physical_origin_orbit_singular_derivative (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (originSingularLogLift L ζ)
      (4*(deriv (originRegularPhysical L ζ) (Complex.exp w)*Complex.exp w*
        physicalOriginLiftReduction L ζ w+originRegularPhysical L ζ (Complex.exp w)*
        (originSingularFactor L ζ (Complex.exp w)/(Complex.exp w)^4))) w := by
  have hF := (origin_regular_physical_analytic L ζ _
    (physical_origin_orbit_domain L ν0 ζ w A hA hζ hw).1).differentiableAt.hasDerivAt.comp w
      (Complex.hasDerivAt_exp w)
  exact (hF.mul (physical_origin_orbit_reduction_derivative L ν0 ζ w A hA hζ hw)).const_mul 4

end RWZ
