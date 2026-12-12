import RWZ.BesselUnitConnection

/-! Explicit actual regular-column two-exponential errors.
All constants come from the frozen canonical K estimates. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

/-- Transfer a scaled error to the actual unscaled row. -/
theorem bessel_unit_connection_unscale {z f a : ℂ} {ε : ℝ}
    (h : ‖Complex.exp z * f - a‖ ≤ ε) :
    ‖f - Complex.exp (-z) * a‖ ≤ Real.exp (-z.re) * ε := by
  have he : f - Complex.exp (-z) * a =
      Complex.exp (-z) * (Complex.exp z * f - a) := by
    rw [mul_sub, ← mul_assoc, ← Complex.exp_add]
    simp
  rw [he, norm_mul, Complex.norm_exp, Complex.neg_re]
  exact mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos _))

theorem bessel_unit_connection_K_rows {z : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hz : z ∈ Complex.slitPlane)
    (hsector : 0 ≤ z.re ∨ η * ‖z‖ ≤ |z.im|) :
    ‖besselK1UnitRecessiveState z - Complex.exp (-z)‖ ≤
      Real.exp (-z.re) * (‖besselSecondUnitConstant⁻¹‖ * (3 / ‖z‖)) ∧
    ‖deriv besselK1UnitRecessiveState z + Complex.exp (-z)‖ ≤
      Real.exp (-z.re) * (‖besselSecondUnitConstant⁻¹‖ *
        (12 / (η * ‖z‖ ^ 2) + 3 / ‖z‖)) := by
  have hh := bessel_bounds_complex_sector_unit_rows_error hη hη1 hz hsector
  exact ⟨by simpa using bessel_unit_connection_unscale hh.1,
    by simpa using bessel_unit_connection_unscale (a := -1) (by simpa using hh.2)⟩

noncomputable def besselUnitConnectionLeading (upper : Bool) (z : ℂ) : ℂ :=
  Complex.exp z - besselUnitConnectionPhase upper * Complex.exp (-z)

noncomputable def besselUnitConnectionLeadingDeriv (upper : Bool) (z : ℂ) : ℂ :=
  Complex.exp z + besselUnitConnectionPhase upper * Complex.exp (-z)

noncomputable def besselUnitConnectionValueError (z : ℂ) : ℝ :=
  (Real.exp z.re + Real.exp (-z.re)) * ‖besselSecondUnitConstant⁻¹‖ * (3 / ‖z‖)

noncomputable def besselUnitConnectionDerivError (η : ℝ) (z : ℂ) : ℝ :=
  (Real.exp z.re + Real.exp (-z.re)) * ‖besselSecondUnitConstant⁻¹‖ *
    (12 / (η * ‖z‖ ^ 2) + 3 / ‖z‖)

/-- Uniform two-row theorem for the actual regular I column on either half-sector. -/
theorem bessel_unit_connection_sector_rows (upper : Bool) {z : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hz : BesselUnitConnectionHalf upper z)
    (hsector : η * ‖z‖ ≤ |z.im|) :
    ‖besselSecondScaledRegularState z - besselUnitConnectionLeading upper z‖ ≤
      besselUnitConnectionValueError z ∧
    ‖deriv besselSecondScaledRegularState z - besselUnitConnectionLeadingDeriv upper z‖ ≤
      besselUnitConnectionDerivError η z := by
  have hs := bessel_unit_connection_half_slit upper hz
  have hp := bessel_unit_connection_K_rows hη hη1 hs.1 (Or.inr hsector)
  have hm := bessel_unit_connection_K_rows hη hη1 hs.2
    (Or.inr (by simpa using hsector))
  simp only [neg_neg, Complex.neg_re, norm_neg, Complex.neg_im, abs_neg] at hm
  have hphase := bessel_unit_connection_phase_norm upper
  constructor
  · rw [bessel_unit_connection_exact upper hz]
    have he : besselK1UnitRecessiveState (-z) -
        besselUnitConnectionPhase upper * besselK1UnitRecessiveState z -
        besselUnitConnectionLeading upper z =
        (besselK1UnitRecessiveState (-z) - Complex.exp z) -
        besselUnitConnectionPhase upper * (besselK1UnitRecessiveState z - Complex.exp (-z)) := by
      unfold besselUnitConnectionLeading
      ring
    rw [he]
    calc
      _ ≤ ‖besselK1UnitRecessiveState (-z) - Complex.exp z‖ +
          ‖besselUnitConnectionPhase upper *
            (besselK1UnitRecessiveState z - Complex.exp (-z))‖ := norm_sub_le _ _
      _ = ‖besselK1UnitRecessiveState (-z) - Complex.exp z‖ +
          ‖besselK1UnitRecessiveState z - Complex.exp (-z)‖ := by rw [norm_mul, hphase, one_mul]
      _ ≤ _ := add_le_add hm.1 hp.1
      _ = besselUnitConnectionValueError z := by unfold besselUnitConnectionValueError; ring
  · rw [bessel_unit_connection_deriv upper hz]
    have he : -deriv besselK1UnitRecessiveState (-z) -
        besselUnitConnectionPhase upper * deriv besselK1UnitRecessiveState z -
        besselUnitConnectionLeadingDeriv upper z =
        -(deriv besselK1UnitRecessiveState (-z) + Complex.exp z) -
        besselUnitConnectionPhase upper * (deriv besselK1UnitRecessiveState z + Complex.exp (-z)) := by
      unfold besselUnitConnectionLeadingDeriv
      ring
    rw [he]
    calc
      _ ≤ ‖-(deriv besselK1UnitRecessiveState (-z) + Complex.exp z)‖ +
          ‖besselUnitConnectionPhase upper *
            (deriv besselK1UnitRecessiveState z + Complex.exp (-z))‖ := norm_sub_le _ _
      _ = ‖deriv besselK1UnitRecessiveState (-z) + Complex.exp z‖ +
          ‖deriv besselK1UnitRecessiveState z + Complex.exp (-z)‖ := by
        rw [norm_neg, norm_mul, hphase, one_mul]
      _ ≤ _ := add_le_add hm.2 hp.2
      _ = besselUnitConnectionDerivError η z := by unfold besselUnitConnectionDerivError; ring

end RWZ
