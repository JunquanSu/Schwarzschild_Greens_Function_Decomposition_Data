import RWZ.RightPIAStrengthConvergence

namespace RWZ.RightJost
open Complex MeasureTheory Set

theorem pia_control_scalar_frame :
    RWZ.wronskian (1/2:ℂ) (1/2) (1/2+6*Complex.I) (1/2-6*Complex.I)/(-2) = 3*Complex.I := by
  norm_num [RWZ.wronskian]
  ring

theorem pia_control_wrong_sign :
    RWZ.wronskian (1/2:ℂ) (1/2) (1/2+6*Complex.I) (1/2-6*Complex.I)/(-2) ≠ -3*Complex.I := by
  rw [pia_control_scalar_frame]
  intro h
  have := congrArg Complex.im h
  norm_num at this

theorem pia_control_normalized_pair_sharp :
    ‖RWZ.wronskian (1:ℂ) 1 1 (-1)/(-2)‖ = 1 ∧
      ¬‖RWZ.wronskian (1:ℂ) 1 1 (-1)/(-2)‖ ≤ (1/2:ℝ) := by
  norm_num [RWZ.wronskian]

theorem pia_control_actual_RW_high_cut :
    IntegrableOn (fun ν => piaCutDensity .axial 2 ν 2 1 2) (Ioi 1) :=
  pia_high_integrable .axial 2 (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem pia_control_actual_Z_high_cut :
    IntegrableOn (fun ν => piaCutDensity .polar 3 ν 1 4 4) (Ioi 1) :=
  pia_high_integrable .polar 3 (by decide) (by norm_num) (by norm_num) (by norm_num)

end RWZ.RightJost

#print axioms RWZ.RightJost.pia_control_actual_RW_high_cut
#print axioms RWZ.RightJost.pia_control_actual_Z_high_cut
