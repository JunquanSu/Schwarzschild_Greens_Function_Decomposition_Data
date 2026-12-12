import RWZ.PhysicalOriginOrbit

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_orbit_regular_state_analytic (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticAt ℂ (physicalOriginRegularLiftXState L ζ) w := by
  have hF := origin_regular_physical_analytic L ζ _
    (physical_origin_orbit_domain L ν0 ζ w A hA hζ hw).1
  have hi : AnalyticAt ℂ (fun z : ℂ => (z-1)/z) (Complex.exp w) :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_id (Complex.exp_ne_zero w)
  exact (hi.mul hF.deriv).comp (by fun_prop)

theorem physical_origin_orbit_singular_state_analytic (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    AnalyticAt ℂ (originSingularLogLiftXState L ζ) w := by
  have he : AnalyticAt ℂ Complex.exp w := by fun_prop
  have hi : AnalyticAt ℂ (fun v : ℂ => (Complex.exp v-1)/(Complex.exp v)^2) w :=
    (he.sub analyticAt_const).div (he.pow 2)
    (pow_ne_zero 2 (Complex.exp_ne_zero w))
  exact hi.mul (physical_origin_orbit_singular_analytic L ν0 ζ w A hA hζ hw).deriv

theorem physical_origin_orbit_regular_first (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (physicalOriginRegularLift L ζ)
      (physicalOriginLogSpeed w*physicalOriginRegularLiftXState L ζ w) w := by
  have hdom := physical_origin_orbit_domain L ν0 ζ w A hA hζ hw
  have hd := (origin_regular_physical_analytic L ζ _ hdom.1).differentiableAt.hasDerivAt.comp w
    (Complex.hasDerivAt_exp w)
  apply hd.congr_deriv
  unfold physicalOriginLogSpeed physicalOriginRegularLiftXState originRegularXState
  field_simp [Complex.exp_ne_zero w,hdom.2.1]
  ring

theorem physical_origin_orbit_regular_second (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (physicalOriginRegularLiftXState L ζ)
      (physicalOriginLogSpeed w*(ζ^2+complexRWPotential L (Complex.exp w))*
        physicalOriginRegularLift L ζ w) w := by
  have hdom := physical_origin_orbit_domain L ν0 ζ w A hA hζ hw
  have hF := origin_regular_physical_analytic L ζ _ hdom.1
  have hi : AnalyticAt ℂ (fun z : ℂ => (z-1)/z) (Complex.exp w) :=
    (analyticAt_id.sub analyticAt_const).div analyticAt_id (Complex.exp_ne_zero w)
  have hd := (hi.mul hF.deriv).differentiableAt.hasDerivAt.comp w (Complex.hasDerivAt_exp w)
  change HasDerivAt (physicalOriginRegularLiftXState L ζ)
    (deriv (originRegularXState L ζ) (Complex.exp w)*Complex.exp w) w at hd
  apply hd.congr_deriv
  have ho := origin_regular_physical_x_ode L ζ _ hdom.1 (Complex.exp_ne_zero w)
  calc
    _ = physicalOriginLogSpeed w*((Complex.exp w-1)/Complex.exp w*
        deriv (originRegularXState L ζ) (Complex.exp w)) := by
      unfold physicalOriginLogSpeed
      field_simp [Complex.exp_ne_zero w,hdom.2.1]
      ring
    _ = _ := by rw [ho]; simp only [physicalOriginRegularLift,mul_assoc]

theorem physical_origin_orbit_singular_first (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (originSingularLogLift L ζ)
      (physicalOriginLogSpeed w*originSingularLogLiftXState L ζ w) w := by
  have hd := (physical_origin_orbit_singular_analytic L ν0 ζ w A hA hζ hw).differentiableAt.hasDerivAt
  have hdom := physical_origin_orbit_domain L ν0 ζ w A hA hζ hw
  apply hd.congr_deriv
  unfold physicalOriginLogSpeed originSingularLogLiftXState
  field_simp [Complex.exp_ne_zero w,hdom.2.1]
  ring

/-- The actual lifted basis has W_X=4 for EVERY log coordinate in the
small radial disk, including values over the principal radial cut. -/
theorem physical_origin_orbit_wronskian (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    wronskian (physicalOriginRegularLift L ζ w) (physicalOriginRegularLiftXState L ζ w)
      (originSingularLogLift L ζ w) (originSingularLogLiftXState L ζ w) = 4 := by
  have h0 := Complex.exp_ne_zero w
  have hdom := physical_origin_orbit_domain L ν0 ζ w A hA hζ hw
  have hg := (physical_origin_frequency_regular_nonzero L ν0 ζ (Complex.exp w) A hA hζ
    (physical_origin_frequency_radius_small L ν0 _ A hw.le)).2
  have hS := physical_origin_orbit_singular_derivative L ν0 ζ w A hA hζ hw
  have he : wronskian (physicalOriginRegularLift L ζ w) (physicalOriginRegularLiftXState L ζ w)
      (originSingularLogLift L ζ w) (originSingularLogLiftXState L ζ w) =
      4*((Complex.exp w-1)/(Complex.exp w)^2)*
        (originRegularPhysical L ζ (Complex.exp w))^2*
        (originSingularFactor L ζ (Complex.exp w)/(Complex.exp w)^4) := by
    unfold wronskian originSingularLogLiftXState physicalOriginRegularLift physicalOriginRegularLiftXState
      originRegularXState
    rw [hS.deriv]
    change _ - (4*(originRegularPhysical L ζ (Complex.exp w)*physicalOriginLiftReduction L ζ w))*_ = _
    field_simp [h0]
    ring
  rw [he]
  unfold originRegularPhysical originSingularFactor
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,←inv_pow]
  have hzpow : (Complex.exp w)^6*((Complex.exp w)⁻¹)^6 = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ h0,one_pow]
  have hgpow : (originRegularSum L ζ (Complex.exp w))^2*
      ((originRegularSum L ζ (Complex.exp w))⁻¹)^2 = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ hg,one_pow]
  calc
    _ = 4*((Complex.exp w)^6*((Complex.exp w)⁻¹)^6)*((Complex.exp w-1)*(Complex.exp w-1)⁻¹)*
        ((originRegularSum L ζ (Complex.exp w))^2*((originRegularSum L ζ (Complex.exp w))⁻¹)^2) := by ring
    _ = 4 := by rw [hzpow,mul_inv_cancel₀ hdom.2.1,hgpow]; ring

/-- Actual BOTH-row RW state equation on the log-radial cover. The second
row follows from the differentiated ACTUAL W and the actual regular ODE. -/
theorem physical_origin_orbit_singular_second (L : ℝ) (ν0 ζ w : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hw : ‖Complex.exp w‖ < physicalOriginFrequencyRadius L ν0 A) :
    HasDerivAt (originSingularLogLiftXState L ζ)
      (physicalOriginLogSpeed w*(ζ^2+complexRWPotential L (Complex.exp w))*
        originSingularLogLift L ζ w) w := by
  have hF := physical_origin_orbit_regular_first L ν0 ζ w A hA hζ hw
  have hX := physical_origin_orbit_regular_second L ν0 ζ w A hA hζ hw
  have hS := physical_origin_orbit_singular_first L ν0 ζ w A hA hζ hw
  have hSX := (physical_origin_orbit_singular_state_analytic L ν0 ζ w A hA hζ hw).differentiableAt.hasDerivAt
  have hd := (hF.mul hSX).sub (hS.mul hX)
  have he : (fun v => physicalOriginRegularLift L ζ v*originSingularLogLiftXState L ζ v-
      originSingularLogLift L ζ v*physicalOriginRegularLiftXState L ζ v) =ᶠ[𝓝 w] (fun _ => (4:ℂ)) := by
    have hc : ContinuousAt (fun v : ℂ => ‖Complex.exp v‖) w := by fun_prop
    filter_upwards [hc.eventually_lt_const hw] with v hv
    exact physical_origin_orbit_wronskian L ν0 ζ v A hA hζ hv
  have ht := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const w (4:ℂ))
  have hz : physicalOriginRegularLift L ζ w*
      (deriv (originSingularLogLiftXState L ζ) w-
        physicalOriginLogSpeed w*(ζ^2+complexRWPotential L (Complex.exp w))*originSingularLogLift L ζ w) = 0 := by
    linear_combination ht
  have hn := (physical_origin_orbit_domain L ν0 ζ w A hA hζ hw).2.2
  have hh := (mul_eq_zero.mp hz).resolve_left hn
  exact hSX.congr_deriv (sub_eq_zero.mp hh)

end RWZ
