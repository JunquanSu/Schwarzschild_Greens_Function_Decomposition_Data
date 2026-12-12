import RWZ.PIAExteriorDivergence

namespace RWZ.RightJost
open Real Set

theorem pia_exterior_control_actual_time_factor :
    piaCutDensity .axial 2 1 2 3 6=Complex.exp 1*piaCutDensity .axial 2 1 2 3 5 := by
  convert pia_exterior_density_time_factor .axial 2 1 2 3 1 using 1 <;> norm_num

theorem pia_exterior_control_positive_moment : 0<piaExteriorMoment 1 :=
  pia_exterior_moment_positive (by norm_num)

theorem pia_exterior_control_not_zero_RW :
    2*Complex.I*(piaExteriorMoment 1:ℂ)≠0 := by
  simpa only [piaEndpointParityPhase,Complex.ofReal_one,mul_one] using
    pia_exterior_window_limit_nonzero .axial (by norm_num : 0<(1:ℝ))

theorem pia_exterior_control_not_zero_Z :
    -2*Complex.I*(piaExteriorMoment 1:ℂ)≠0 := by
  simpa only [piaEndpointParityPhase,Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,
    neg_mul] using pia_exterior_window_limit_nonzero .polar (by norm_num : 0<(1:ℝ))

theorem pia_exterior_control_wrong_front_extension : piaExteriorMoment 0=0 := by
  norm_num [piaExteriorMoment]

end RWZ.RightJost
