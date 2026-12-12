import RWZ.PIAEndpointConsumerIntegral

namespace RWZ.RightJost
open Set Complex MeasureTheory

theorem pia_endpoint_control_phases :
    piaEndpointParityPhase .axial=1 ∧ piaEndpointParityPhase .polar= -1 := by
  constructor <;> rfl

theorem pia_endpoint_control_model_at_one :
    piaEndpointLeading .axial 1=2*Complex.I ∧
      piaEndpointLeading .polar 1= -2*Complex.I := by
  norm_num [piaEndpointLeading,piaEndpointParityPhase,Real.cos_two_pi]

theorem pia_endpoint_control_wrong_half_rejected :
    piaEndpointLeading .axial 1 ≠ Complex.I := by
  rw [pia_endpoint_control_model_at_one.1]
  norm_num [Complex.ext_iff]

theorem pia_endpoint_control_wrong_parity_rejected :
    piaEndpointLeading .polar 1 ≠ 2*Complex.I := by
  rw [pia_endpoint_control_model_at_one.2]
  norm_num [Complex.ext_iff]

theorem pia_endpoint_control_remainder_integrable :
    IntegrableOn (fun ν : ℝ => 1/(ν*Real.sqrt ν)) (Ioi 1) :=
  pia_endpoint_inverse_sqrt_integrable (by norm_num)

theorem pia_endpoint_control_error_power_at_four :
    (1:ℝ)/(4*Real.sqrt 4)=1/8 ∧ (1:ℝ)/(4*Real.sqrt 4) ≠ 1/4 := by
  rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq_eq_abs]
  norm_num

end RWZ.RightJost
