import RWZ.BesselFramePerturbationBounds

/-! Actual logarithmic realization of the collar frame. Both sqrt-state
columns transform; principal K is never reset at the negative-real crossing.
Primary locator: DLMF10.34.5, with the frozen actual lift identities. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselFramePerturbationLog (z : ℂ) : ℂ := Complex.log (-z) + Real.pi * Complex.I

noncomputable def besselFramePerturbationLift (recessive : Bool) (w : ℂ) : ℂ :=
  if recessive then besselSecondUnitConstant⁻¹ * (Complex.exp (w / 2) * besselK1CanonicalLogLift w)
  else (2 * besselSecondUnitConstant) * (Complex.exp (w / 2) * besselI1 (Complex.exp w))

theorem bessel_frame_perturbation_log_exp {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    Complex.exp (besselFramePerturbationLog z) = z := by
  rw [besselFramePerturbationLog, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hz),
    Complex.exp_pi_mul_I, mul_neg_one, neg_neg]

theorem bessel_frame_perturbation_log_hasDerivAt {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt besselFramePerturbationLog (1 / z) z := by
  have h := ((Complex.hasDerivAt_log hz).comp z (hasDerivAt_id z).neg).add_const (Real.pi * Complex.I)
  change HasDerivAt (fun w : ℂ => Complex.log (-w) + Real.pi * Complex.I) (1 / z) z
  convert h using 1
  simp [one_div]

theorem bessel_frame_perturbation_lift_identity (b : Bool) {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    besselFramePerturbationColumn b z = besselFramePerturbationLift b (besselFramePerturbationLog z) := by
  cases b
  · have he : Complex.exp (besselFramePerturbationLog z) = -(-z) := by
      simpa using bessel_frame_perturbation_log_exp hz
    have hs : Complex.exp (besselFramePerturbationLog z / 2) = besselSecondSqrt (-z) * Complex.I := by
      rw [besselFramePerturbationLog, add_div, Complex.exp_add,
        show ((Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
      rfl
    simp only [besselFramePerturbationLift, Bool.false_eq_true, if_false, he, hs,
      bessel_second_I1_odd]
    dsimp [besselFramePerturbationColumn, besselMatchColumn, besselSecondScaledRegularState,
      besselSecondRegularState]
    rw [show besselI1 z = -besselI1 (-z) by simpa only [neg_neg] using bessel_second_I1_odd (-z)]
    ring
  · exact bessel_frame_perturbation_half_identity hz

theorem bessel_frame_perturbation_regular_full_deck (w : ℂ) :
    besselFramePerturbationLift false (w + 2 * Real.pi * Complex.I) =
      -besselFramePerturbationLift false w := by
  have he : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hs : Complex.exp ((w + 2 * Real.pi * Complex.I) / 2) = -Complex.exp (w / 2) := by
    rw [add_div, show (2 * (Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  simp [besselFramePerturbationLift, he, hs]

theorem bessel_frame_perturbation_recessive_full_deck (w : ℂ) :
    besselFramePerturbationLift true (w + 2 * Real.pi * Complex.I) =
      -besselFramePerturbationLift true w - 2 * Complex.I * besselFramePerturbationLift false w := by
  have hs : Complex.exp ((w + 2 * Real.pi * Complex.I) / 2) = -Complex.exp (w / 2) := by
    rw [add_div, show (2 * (Real.pi : ℂ) * Complex.I) / 2 = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hp : (Real.pi : ℂ) = 2 * besselSecondUnitConstant ^ 2 := by
    rw [bessel_frame_perturbation_unit_square]; ring
  simp only [besselFramePerturbationLift, if_true, Bool.false_eq_true, if_false, hs,
    bessel_K1_canonical_full_jump]
  rw [hp]
  field_simp [bessel_second_unit_constant_ne_zero]
  ring

end RWZ
