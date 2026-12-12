import RWZ.HorizonPeriod

namespace RWZ
open Real Complex

theorem horizon_period_control_half_zero :
    horizonPeriodMajorant (Real.log 2) 0 = 4/9 := by
  norm_num [horizonPeriodMajorant,circleMap,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2),norm_div]

theorem horizon_period_control_half_pi :
    horizonPeriodMajorant (Real.log 2) Real.pi = 4 := by
  norm_num [horizonPeriodMajorant,circleMap,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2),Complex.exp_pi_mul_I,norm_div]

theorem horizon_period_control_missing_radius_rejected :
    horizonPeriodMajorant (Real.log 2) Real.pi ≠ 1 := by
  rw [horizon_period_control_half_pi]
  norm_num

end RWZ
