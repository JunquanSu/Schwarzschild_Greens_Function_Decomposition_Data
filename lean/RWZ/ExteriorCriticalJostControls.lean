import RWZ.ExteriorCriticalJostEndpoint

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem critical_tail_control_local_constant : exteriorCriticalTailLocalConstant 2 = 2331/4 := by
  norm_num [exteriorCriticalTailLocalConstant,multipoleL]

theorem critical_tail_control_radial_constant : exteriorCriticalTailRadialConstant 6 1 = 18 := by
  norm_num [exteriorCriticalTailRadialConstant]

theorem critical_tail_control_actual_radial : complexRWPotential 6 2 = (9/16:ℂ) := by
  norm_num [complexRWPotential]

theorem critical_tail_control_later_height {h : ℝ} (hh : 0 < h) :
    2*Real.pi ≤ ‖exteriorComplexRho (exteriorCriticalTailPoint h (3*Real.pi))‖ := by
  have hi := exterior_critical_tail_rho_lower
    (X:=exteriorCriticalTailPoint h (3*Real.pi))
    (by rwa [exterior_critical_tail_point_re])
  rw [exterior_critical_tail_point_im] at hi
  linarith only [hi]

theorem critical_tail_control_wrong_periodic_limit {h : ℝ} (hh : 0 < h) :
    exteriorComplexRho (exteriorCriticalTailPoint h (3*Real.pi)) ≠ 0 := by
  intro he
  have hn := critical_tail_control_later_height hh
  rw [he,norm_zero] at hn
  linarith [Real.pi_pos]

end RWZ

namespace RWZ.ExteriorJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Exact locality control for any actual integrable complex potential:
zero PAST mass makes the actual field free, even if future mass is nonzero. -/
theorem critical_jost_control_zero_past {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W)
    (X : ℝ) (hM : pastMass W X = 0) : envelope W z X = 1 ∧ flux W z X = 0 := by
  have hv := point_envelope_error hz hz0 hW hc X
  have hp := point_flux_bound hz hz0 hW hc X
  rw [hM,mul_zero] at hv hp
  constructor
  · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
  · exact norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))

theorem critical_jost_control_wrong_sqrt_rate : (1/(Real.sqrt 16):ℝ) ≠ 1/16 := by
  have hs : Real.sqrt (16:ℝ) = 4 := by
    rw [show (16:ℝ)=(4:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
    norm_num
  rw [hs]
  norm_num

end RWZ.ExteriorJost

#print axioms RWZ.exterior_critical_tail_actual_integral
#print axioms RWZ.ExteriorJost.critical_actual_sqrt_error
#print axioms RWZ.ExteriorJost.critical_jost_control_zero_past
