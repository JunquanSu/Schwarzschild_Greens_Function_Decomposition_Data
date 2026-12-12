import RWZ.BesselMatch
import RWZ.PhysicalFrobeniusPropagationFlow

/-! Actual two-column frame on a left-half-plane logarithmic chart.
The reflected point -z stays in RHP, including at the negative-real crossing.
Frozen Bessel columns and half-circuit identities fix all normalizations. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

noncomputable def besselFramePerturbationPoint (a t : ℝ) : ℂ := -(a : ℂ) + Complex.I * (t : ℂ)

noncomputable def besselFramePerturbationColumn (recessive : Bool) (z : ℂ) : ℂ :=
  if recessive then besselMatchColumn false (-z) - Complex.I * besselMatchColumn true (-z)
  else -Complex.I * besselMatchColumn false (-z)

noncomputable def besselFramePerturbationFirst (recessive : Bool) (z : ℂ) : ℂ :=
  if recessive then -deriv (besselMatchColumn false) (-z) + Complex.I * deriv (besselMatchColumn true) (-z)
  else Complex.I * deriv (besselMatchColumn false) (-z)

theorem bessel_frame_perturbation_point_reflected_slit {a : ℝ} (ha : 0 < a) (t : ℝ) :
    -besselFramePerturbationPoint a t ∈ Complex.slitPlane := by
  apply Or.inl
  simpa [besselFramePerturbationPoint] using ha

theorem bessel_frame_perturbation_column_hasDerivAt (b : Bool) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt (besselFramePerturbationColumn b) (besselFramePerturbationFirst b z) z := by
  have hP := ((bessel_match_column_analytic false (-z) hz).differentiableAt.hasDerivAt).comp z (hasDerivAt_id z).neg
  have hU := ((bessel_match_column_analytic true (-z) hz).differentiableAt.hasDerivAt).comp z (hasDerivAt_id z).neg
  cases b
  · convert hP.const_mul (-Complex.I) using 1
    simp [besselFramePerturbationColumn, besselFramePerturbationFirst]
  · convert hP.sub (hU.const_mul Complex.I) using 1
    simp [besselFramePerturbationColumn, besselFramePerturbationFirst]

theorem bessel_frame_perturbation_first_hasDerivAt (b : Bool) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt (besselFramePerturbationFirst b)
      ((1 + 3 / (4 * z ^ 2)) * besselFramePerturbationColumn b z) z := by
  have hP := (((bessel_match_column_analytic false).deriv (-z) hz).differentiableAt.hasDerivAt).comp z (hasDerivAt_id z).neg
  have hU := (((bessel_match_column_analytic true).deriv (-z) hz).differentiableAt.hasDerivAt).comp z (hasDerivAt_id z).neg
  rw [bessel_match_column_ode false hz] at hP
  rw [bessel_match_column_ode true hz] at hU
  cases b
  · convert hP.const_mul Complex.I using 1
    simp [besselFramePerturbationColumn, besselFramePerturbationFirst]
    ring
  · convert hP.neg.add (hU.const_mul Complex.I) using 1
    simp [besselFramePerturbationColumn, besselFramePerturbationFirst]
    ring

theorem bessel_frame_perturbation_actual_wronskian {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    besselFramePerturbationColumn false z * besselFramePerturbationFirst true z -
      besselFramePerturbationFirst false z * besselFramePerturbationColumn true z = -2 := by
  have hW := bessel_match_actual_wronskian hz
  simp only [besselFramePerturbationColumn, besselFramePerturbationFirst, if_true, Bool.false_eq_true, if_false]
  calc
    _ = -(Complex.I ^ 2) * (besselMatchColumn false (-z) * deriv (besselMatchColumn true) (-z) -
      deriv (besselMatchColumn false) (-z) * besselMatchColumn true (-z)) := by ring
    _ = -2 := by rw [Complex.I_sq, neg_neg, one_mul, hW]

theorem bessel_frame_perturbation_unit_square :
    besselSecondUnitConstant ^ 2 = (Real.pi : ℂ) / 2 := by
  unfold besselSecondUnitConstant
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- The lifted recessive column is the ACTUAL proved positive half-circuit. -/
theorem bessel_frame_perturbation_half_identity {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    besselFramePerturbationColumn true z =
      besselSecondUnitConstant⁻¹ * besselBoundsHalfPhysicalState true z := by
  have hp : (Real.pi : ℂ) = 2 * besselSecondUnitConstant ^ 2 := by
    rw [bessel_frame_perturbation_unit_square]; ring
  change besselMatchColumn false (-z) - Complex.I * besselMatchColumn true (-z) = _
  rw [bessel_match_column_eq false, bessel_match_column_eq true]
  unfold besselBoundsHalfPhysicalState
  rw [bessel_bounds_half_state_identity true hz]
  simp only [besselBoundsHalfSign, if_true, besselMatchScale, Bool.false_eq_true, if_false, hp]
  field_simp [bessel_second_unit_constant_ne_zero]
  ring

end RWZ
