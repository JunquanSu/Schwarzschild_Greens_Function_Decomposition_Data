import RWZ.RightReflectedArc

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem right_reflected_arc_control_anchor : rightReflectedArcAnchor 4 2 5 = 3/4 ∧
    2+5-4-2*rightReflectedArcAnchor 4 2 5 = 3/2 := by norm_num [rightReflectedArcAnchor]

theorem right_reflected_arc_control_equality_excluded : ¬0 < 2+5-7-2*rightReflectedArcAnchor 7 2 5 := by
  norm_num [rightReflectedArcAnchor]

theorem right_reflected_arc_control_A (A : ℂ) (h : ‖A-1‖ ≤ (1/2:ℝ)) : (1/2:ℝ) ≤ ‖A‖ ∧ A ≠ 0 :=
  right_reflected_arc_A_lower (R := 1) (L := 1/2) (by norm_num) (by norm_num) (by simpa using h)

theorem right_reflected_arc_control_zero_A_rejected : ¬ ‖(0:ℂ)-1‖ ≤ (1/2:ℝ) := by norm_num

/-- With zero perturbation, the finite normalized rows give A=1 and B=0. -/
theorem right_reflected_arc_control_free_coefficients (s a : ℂ) :
    ((1:ℂ)*1+1*1)/2 = 1 ∧ -(1/2:ℂ)*Complex.exp (2*s*a)*((1:ℂ)*1-1*1) = 0 := by norm_num

theorem right_reflected_arc_control_phase (r T X Y a : ℝ) :
    r*(T-X-Y)+2*r*a = -(X+Y-T-2*a)*r := by ring

theorem right_reflected_arc_control_wrong_unshifted_gap :
    ¬ ((2:ℝ)+5-4) = 2+5-4-2*rightReflectedArcAnchor 4 2 5 := by
  norm_num [rightReflectedArcAnchor]

end RWZ
