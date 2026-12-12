import RWZ.BesselBoundsSheets
import RWZ.BesselBoundsComplexSectors

/-! Exact principal half-turn connection of the ACTUAL scaled regular column.
The canonical K lift, not an assumed I infinity constant, fixes both phases. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_unit_connection_constant_sq :
    besselSecondUnitConstant ^ 2 = (Real.pi : ℂ) / 2 := by
  unfold besselSecondUnitConstant
  norm_cast
  exact Real.sq_sqrt (by positivity)

theorem bessel_unit_connection_log_neg_upper {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz]

theorem bessel_unit_connection_log_neg_lower {z : ℂ} (hz : z.im < 0) :
    Complex.log (-z) = Complex.log z + (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hz]

theorem bessel_unit_connection_upper {z : ℂ} (hz : 0 < z.im) :
    besselSecondScaledRegularState z =
      besselK1UnitRecessiveState (-z) - Complex.I * besselK1UnitRecessiveState z := by
  have hs : z ∈ Complex.slitPlane := Or.inr (ne_of_gt hz)
  have hn : -z ∈ Complex.slitPlane := Or.inr (by simpa using ne_of_gt hz)
  have hh := bessel_bounds_half_state_identity false hs
  have he : besselBoundsHalfState false z = besselK1CanonicalState (-z) := by
    unfold besselBoundsHalfState besselBoundsHalfOffset
    simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg,
      ← bessel_unit_connection_log_neg_upper hz]
    rw [bessel_K1_canonical_lift_principal hn]
    rfl
  rw [he] at hh
  change besselK1CanonicalState (-z) = Complex.I * besselK1CanonicalState z +
    (Real.pi : ℂ) * besselSecondRegularState z at hh
  unfold besselSecondScaledRegularState besselK1UnitRecessiveState
  rw [hh, ← show 2 * besselSecondUnitConstant ^ 2 = (Real.pi : ℂ) by
    rw [bessel_unit_connection_constant_sq]; ring]
  field_simp [bessel_second_unit_constant_ne_zero]
  ring

theorem bessel_unit_connection_lower {z : ℂ} (hz : z.im < 0) :
    besselSecondScaledRegularState z =
      besselK1UnitRecessiveState (-z) + Complex.I * besselK1UnitRecessiveState z := by
  have hs : z ∈ Complex.slitPlane := Or.inr (ne_of_lt hz)
  have hn : -z ∈ Complex.slitPlane := Or.inr (by simpa using ne_of_lt hz)
  have hh := bessel_bounds_half_state_identity true hs
  have he : besselBoundsHalfState true z = besselK1CanonicalState (-z) := by
    unfold besselBoundsHalfState besselBoundsHalfOffset
    simp only [↓reduceIte, ← bessel_unit_connection_log_neg_lower hz]
    rw [bessel_K1_canonical_lift_principal hn]
    rfl
  rw [he] at hh
  change besselK1CanonicalState (-z) = -Complex.I * besselK1CanonicalState z +
    (Real.pi : ℂ) * besselSecondRegularState z at hh
  unfold besselSecondScaledRegularState besselK1UnitRecessiveState
  rw [hh, ← show 2 * besselSecondUnitConstant ^ 2 = (Real.pi : ℂ) by
    rw [bessel_unit_connection_constant_sq]; ring]
  field_simp [bessel_second_unit_constant_ne_zero]
  ring

/-- The phase is +i above and -i below; the value row subtracts this phase. -/
noncomputable def besselUnitConnectionPhase (upper : Bool) : ℂ :=
  if upper then Complex.I else -Complex.I

def BesselUnitConnectionHalf (upper : Bool) (z : ℂ) : Prop :=
  if upper then 0 < z.im else z.im < 0

theorem bessel_unit_connection_phase_norm (upper : Bool) :
    ‖besselUnitConnectionPhase upper‖ = 1 := by
  cases upper <;> simp [besselUnitConnectionPhase]

theorem bessel_unit_connection_exact (upper : Bool) {z : ℂ}
    (hz : BesselUnitConnectionHalf upper z) :
    besselSecondScaledRegularState z = besselK1UnitRecessiveState (-z) -
      besselUnitConnectionPhase upper * besselK1UnitRecessiveState z := by
  cases upper
  · simpa [besselUnitConnectionPhase, sub_eq_add_neg] using bessel_unit_connection_lower hz
  · exact bessel_unit_connection_upper hz

theorem bessel_unit_connection_unit_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt besselK1UnitRecessiveState (deriv besselK1UnitRecessiveState z) z := by
  exact (((bessel_second_sqrt_hasDerivAt hz).differentiableAt.mul
    (bessel_K1_canonical_analytic z hz).differentiableAt).const_mul
    besselSecondUnitConstant⁻¹).hasDerivAt

theorem bessel_unit_connection_half_slit (upper : Bool) {z : ℂ}
    (hz : BesselUnitConnectionHalf upper z) :
    z ∈ Complex.slitPlane ∧ -z ∈ Complex.slitPlane := by
  have hi : z.im ≠ 0 := by
    cases upper
    · exact ne_of_lt hz
    · exact ne_of_gt hz
  exact ⟨Or.inr hi, Or.inr (by simpa using hi)⟩

/-- Differentiate an exact identity on an open half-plane, never an error bound. -/
theorem bessel_unit_connection_deriv (upper : Bool) {z : ℂ}
    (hz : BesselUnitConnectionHalf upper z) :
    deriv besselSecondScaledRegularState z = -deriv besselK1UnitRecessiveState (-z) -
      besselUnitConnectionPhase upper * deriv besselK1UnitRecessiveState z := by
  have hs := bessel_unit_connection_half_slit upper hz
  have hd := ((bessel_unit_connection_unit_hasDerivAt hs.2).comp z
    (hasDerivAt_id z).neg).sub
    ((bessel_unit_connection_unit_hasDerivAt hs.1).const_mul (besselUnitConnectionPhase upper))
  have hopen : IsOpen {w : ℂ | BesselUnitConnectionHalf upper w} := by
    cases upper
    · exact isOpen_lt continuous_im continuous_const
    · exact isOpen_lt continuous_const continuous_im
  have he : besselSecondScaledRegularState =ᶠ[𝓝 z]
      (fun w => besselK1UnitRecessiveState (-w) -
        besselUnitConnectionPhase upper * besselK1UnitRecessiveState w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact bessel_unit_connection_exact upper hw
  simpa only [mul_neg_one] using (hd.congr_of_eventuallyEq he).deriv

end RWZ
