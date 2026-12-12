import RWZ.HorizonCriticalCollar
import RWZ.HorizonFloquetControls

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_critical_collar_control_left_not_right :
    (horizonCriticalCollarPoint 1 0).re= -1 ∧
      (besselAffineFramePhysicalX 1 0).re=1 ∧
      horizonCriticalCollarPoint 1 0 ≠ besselAffineFramePhysicalX 1 0 := by
  constructor
  · norm_num [horizon_critical_collar_point_re]
  · constructor
    · norm_num [besselAffineFramePhysicalX]
    · intro he;have hr := congrArg Complex.re he;norm_num [horizon_critical_collar_point_re,besselAffineFramePhysicalX] at hr

theorem horizon_critical_collar_control_coordinate (s : ℂ) (R t : ℝ) :
    -s*(horizonCriticalCollarPoint R t-horizonCriticalPoint)=
      (s/(R:ℂ))*(1-Complex.I*(t:ℂ)) := by
  exact horizon_critical_collar_affine s R t

theorem horizon_critical_collar_control_wrong_jacobian :
    besselAffineFrameDiskTangent (1:ℂ) 1 ≠ Complex.I := by
  norm_num [besselAffineFrameDiskTangent,Complex.ext_iff]

theorem horizon_critical_collar_control_wrong_second_row :
    ((1:ℂ)/(-1)) ≠ (1:ℂ) := by norm_num

theorem horizon_critical_collar_control_quarter_winding :
    horizonFloquetMultiplier (1/4:ℂ)=Complex.I ∧ horizonFloquetMultiplier (1/4:ℂ) ≠ 1 := by
  rw [horizon_floquet_control_quarter_phase]
  exact ⟨rfl,by norm_num [Complex.ext_iff]⟩
theorem horizon_critical_collar_control_wrong_loop :
    horizonFloquetMultiplier (1/4:ℂ) ≠ -Complex.I := by
  rw [horizon_floquet_control_quarter_phase]
  norm_num [Complex.ext_iff]

theorem horizon_critical_collar_control_actual_ell2_constant : criticalBesselConstant 2=582 := by
  norm_num [criticalBesselConstant,multipoleL]

theorem horizon_critical_collar_control_scaled_sign (s w : ℂ) :
    (-s*w)^2=(s*w)^2 ∧ (-s)^2=s^2 := by constructor <;> ring

end RWZ
