import RWZ.ExteriorCriticalReturn

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set

theorem control_actual_ell_two_constant :
    exteriorCriticalReturnConstant 2 = 17298*Real.pi^2 := by
  rw [exterior_critical_return_constant_eq]
  norm_num [multipoleL]

theorem control_actual_source_sign : criticalSourceZ (0:ℂ) = 1 := by
  norm_num [criticalSourceZ]

theorem control_return_generator : returnK (-81+Complex.I/3) = (1/3:ℂ)+81*Complex.I := by
  apply Complex.ext <;> norm_num [returnK,Complex.mul_re,Complex.mul_im]

theorem control_wrong_return_generator : returnK (-81+Complex.I/3) ≠
    Complex.I*(-81+Complex.I/3) := by
  intro he
  have hi := congrArg Complex.im he
  norm_num [returnK,Complex.mul_re,Complex.mul_im] at hi

theorem control_endpoint_point (h δ : ℝ) : returnPoint h δ (Real.pi-δ) = (h:ℂ) := by
  simp [returnPoint,exteriorCriticalTailPoint]

theorem control_endpoint_time (B δ : ℝ) : returnTime B δ (Real.pi-δ) = B := by
  unfold returnTime
  ring

theorem control_both_model_coordinates : planeCoordinates 0 (1+2*Complex.I,-1+2*Complex.I) = (1,2*Complex.I) := by
  simpa only [actualUPCriticalPlaneState,neg_zero,Complex.exp_zero,mul_one] using plane_coordinates_model 0

theorem control_incoming_not_removed : (planeCoordinates 0 (1+2*Complex.I,-1+2*Complex.I)).2 ≠ 0 := by
  rw [control_both_model_coordinates]
  norm_num

end RWZ.ExteriorCriticalReturn
