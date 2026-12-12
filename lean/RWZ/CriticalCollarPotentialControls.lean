import RWZ.CriticalCollarPotentialODE

namespace RWZ
open Complex Real

theorem critical_collar_control_ell_two : criticalBesselConstant 2 = 582 := by
  norm_num [criticalBesselConstant,multipoleL]

theorem critical_collar_control_fixed_spatial_re (R t : ℝ) :
    (criticalCollarPoint R t).re=1/R := critical_collar_point_re R t

theorem critical_collar_control_disk_center (R t : ℝ) (hR : R ≠ 0) :
    criticalCollarScaled (-(R:ℂ)) R t = -1+Complex.I*(t:ℂ) := by
  unfold criticalCollarScaled
  field_simp [Complex.ofReal_ne_zero.mpr hR]
  ring

theorem critical_collar_control_actual_spatial_radius :
    (criticalCollarPoint 16 0).re=1/16 := by
  rw [critical_collar_point_re]

theorem critical_collar_control_cutoff (R : ℝ)
    (hR : criticalCollarRadiusCutoff (1/2) 1 ≤ R) :
    0<R ∧ 2≤R ∧ (1+sqrt R)/R<1/2 := by
  simpa only [mul_one] using critical_collar_radius_cutoff (by norm_num) hR

theorem critical_collar_control_zero_frequency_requires_cutoff :
    ‖(0:ℂ)+(1:ℂ)‖≤1 ∧ criticalCollarScaled 0 1 0=0 := by
  norm_num [criticalCollarScaled]

theorem critical_collar_control_wrong_spatial_row_factor :
    (-Complex.I*(-16:ℂ)/16) ≠ -Complex.I/16 := by
  intro hh
  have he := congrArg Complex.im hh
  norm_num at he

theorem critical_collar_control_wrong_RW_coefficient : (3/4:ℝ)≠-(1/4) := by
  norm_num

end RWZ
