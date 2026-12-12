import RWZ.SpecialFrequencyStrengthContourCircleMatch
import RWZ.SpecialFrequencyStrengthContourPrimitiveLimits

/-! Actual ell2 RW Stokes derivative. The physical fixed-geometry
frequency family, its far endpoint, the nonperiodic radial paths, finite
vertical descent, and actual circle integral are all proved inputs. -/
namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1600000

/-- The ACTUAL physical bank derivative equals the ACTUAL radial
circle period. No article assertion, residue/Stokes value, desired path
identification or endpoint derivative is a caller premise. -/
theorem strength_contour_actual_stokes :
    Complex.I*(strengthDerivativeActual:ℂ)=
      2*Real.pi*Complex.I*(strengthContourLog0+Complex.exp 8*strengthContourLog1) := by
  have hh := (strength_contour_actual_primitive_limit (Or.inl rfl)).sub
    (strength_contour_actual_primitive_limit (Or.inr rfl))
  rw [strength_contour_actual_q_primitive] at hh
  exact tendsto_nhds_unique hh strength_contour_actual_radial_difference_limit

theorem strength_contour_actual_qprime_value :
    strengthDerivativeActual=2*Real.pi*strengthContourResidueSum := by
  have hh := strength_contour_actual_stokes
  rw [strength_contour_residue_sum_cast] at hh
  have hi := congrArg Complex.im hh
  simpa [Complex.mul_im,Complex.mul_re] using hi

theorem strength_contour_actual_qprime_exact :
    deriv (niaStrengthReal .axial 2) 4 =
      -45*Real.pi*(30148389005+2100027*Real.exp 8)/137438953472 := by
  rw [strength_derivative_actual_deriv,strength_contour_actual_qprime_value]
  dsimp [strengthContourResidueSum]
  ring

theorem strength_contour_actual_qprime_negative : deriv (niaStrengthReal .axial 2) 4<0 := by
  rw [strength_derivative_actual_deriv,strength_contour_actual_qprime_value]
  exact mul_neg_of_pos_of_neg (by positivity) strength_contour_residue_sum_negative

theorem strength_contour_actual_qprime_nonzero : deriv (niaStrengthReal .axial 2) 4≠0 :=
  strength_contour_actual_qprime_negative.ne

end RWZ
