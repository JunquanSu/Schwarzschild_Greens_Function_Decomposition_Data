import RWZ.BesselUnitConnectionErrors

/-! Exact frame/phase controls. W alone cannot distinguish the two phases;
the swapped-phase value control is therefore separately required. -/
namespace RWZ
open Complex

theorem bessel_unit_connection_leading_hasDerivAt (upper : Bool) (z : ℂ) :
    HasDerivAt (besselUnitConnectionLeading upper)
      (besselUnitConnectionLeadingDeriv upper z) z := by
  have hd := (Complex.hasDerivAt_exp z).sub
    (((Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg).const_mul
      (besselUnitConnectionPhase upper))
  convert hd using 1
  dsimp [besselUnitConnectionLeading, besselUnitConnectionLeadingDeriv]
  ring

theorem bessel_unit_connection_recessive_leading_hasDerivAt (z : ℂ) :
    HasDerivAt (fun w => Complex.exp (-w)) (-Complex.exp (-z)) z := by
  simpa using (Complex.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg

theorem bessel_unit_connection_free_wronskian (upper : Bool) (z : ℂ) :
    besselSecondWronskian (besselUnitConnectionLeading upper)
      (fun w => Complex.exp (-w)) z = -2 := by
  unfold besselSecondWronskian
  rw [(bessel_unit_connection_leading_hasDerivAt upper z).deriv,
    (bessel_unit_connection_recessive_leading_hasDerivAt z).deriv]
  unfold besselUnitConnectionLeading besselUnitConnectionLeadingDeriv
  calc
    _ = -2 * (Complex.exp z * Complex.exp (-z)) := by ring
    _ = -2 := by rw [← Complex.exp_add]; simp

theorem bessel_unit_connection_control_upper_phase (z : ℂ) :
    besselUnitConnectionLeading true z = Complex.exp z - Complex.I * Complex.exp (-z) ∧
    besselUnitConnectionLeadingDeriv true z = Complex.exp z + Complex.I * Complex.exp (-z) :=
  ⟨rfl, rfl⟩

theorem bessel_unit_connection_control_lower_phase (z : ℂ) :
    besselUnitConnectionLeading false z = Complex.exp z + Complex.I * Complex.exp (-z) ∧
    besselUnitConnectionLeadingDeriv false z = Complex.exp z - Complex.I * Complex.exp (-z) := by
  simp [besselUnitConnectionLeading, besselUnitConnectionLeadingDeriv, besselUnitConnectionPhase,
    sub_eq_add_neg]

/-- Swapping the phase is mathematically detectable for every finite z. -/
theorem bessel_unit_connection_control_wrong_phase (z : ℂ) :
    besselUnitConnectionLeading true z ≠ besselUnitConnectionLeading false z := by
  intro hh
  have he : 2 * Complex.I * Complex.exp (-z) = 0 := by
    dsimp [besselUnitConnectionLeading, besselUnitConnectionPhase] at hh
    linear_combination -hh
  exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (Complex.exp_ne_zero _)) he

/-- T1 is an abstract exponential frame with reciprocal entries 2 and 1/2. -/
theorem bessel_unit_connection_control_T1 :
    ((2 - Complex.I / 2 : ℂ) * (-(1 / 2)) - (2 + Complex.I / 2) * (1 / 2) = -2) ∧
    ((2 + Complex.I / 2 : ℂ) * (-(1 / 2)) - (2 - Complex.I / 2) * (1 / 2) = -2) ∧
    ((2 + Complex.I / 2 : ℂ) - (2 - Complex.I / 2) = Complex.I) ∧
    ((2 - Complex.I / 2 : ℂ) ≠ 2 + Complex.I / 2) := by
  refine ⟨by ring, by ring, by ring, ?_⟩
  intro hh
  have he : Complex.I = 0 := by linear_combination -hh
  exact Complex.I_ne_zero he

/-- The ACTUAL columns retain the frozen determinant. -/
theorem bessel_unit_connection_actual_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselSecondScaledRegularState besselK1UnitRecessiveState z = -2 :=
  bessel_second_scaled_basis_wronskian hz

/-- An actual upper connection with BOTH signs swapped contradicts the actual W. -/
theorem bessel_unit_connection_control_actual_wrong_phase {z : ℂ} (hz : 0 < z.im) :
    ¬(besselSecondScaledRegularState z =
        besselK1UnitRecessiveState (-z) + Complex.I * besselK1UnitRecessiveState z ∧
      deriv besselSecondScaledRegularState z =
        -deriv besselK1UnitRecessiveState (-z) + Complex.I * deriv besselK1UnitRecessiveState z) := by
  rintro ⟨hv, hd⟩
  have hV := bessel_unit_connection_upper hz
  have hD := bessel_unit_connection_deriv true hz
  change deriv besselSecondScaledRegularState z =
    -deriv besselK1UnitRecessiveState (-z) - Complex.I * deriv besselK1UnitRecessiveState z at hD
  have hcoef : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hv0 : besselK1UnitRecessiveState z = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * Complex.I * besselK1UnitRecessiveState z = 0 by
      linear_combination hV - hv)).resolve_left hcoef
  have hd0 : deriv besselK1UnitRecessiveState z = 0 := by
    apply (mul_eq_zero.mp (show (2 : ℂ) * Complex.I * deriv besselK1UnitRecessiveState z = 0 by
      linear_combination hD - hd)).resolve_left hcoef
  have hw := bessel_second_scaled_basis_wronskian (Or.inr (ne_of_gt hz))
  simp [besselSecondWronskian, hv0, hd0] at hw

end RWZ
