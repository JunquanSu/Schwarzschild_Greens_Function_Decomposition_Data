import RWZ.BesselBoundsSheets

/-! The frozen physically normalized basis inherits both actual state bounds.
No new normalization or infinity limit is introduced here. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

/-- Constant rescaling controls both actual rows. -/
theorem bessel_bounds_scaled_rows (second : Bool) (c : ℂ) {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖c * besselBoundsState second z‖ ≤ ‖c‖ * besselBoundsStripConstant second A ∧
      ‖deriv (fun w => c * besselBoundsState second w) z‖ ≤
        ‖c‖ * besselBoundsStripConstant second A := by
  have h := bessel_bounds_actual_strip_rows second hy hx
  have hd := ((bessel_bounds_state_analytic second z (bessel_bounds_strip_slit hy)).differentiableAt.hasDerivAt).const_mul c
  rw [hd.deriv, norm_mul, norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (norm_nonneg _), mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)⟩

/-- Actual unit-recessive column and its actual derivative on the full strips. -/
theorem bessel_bounds_unit_recessive_strip {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselK1UnitRecessiveState z‖ ≤
        ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A ∧
      ‖deriv besselK1UnitRecessiveState z‖ ≤
        ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A :=
  bessel_bounds_scaled_rows true besselSecondUnitConstant⁻¹ hy hx

/-- The actual regular comparison column with the frozen W=-2 normalization. -/
theorem bessel_bounds_scaled_regular_strip {A : ℝ} {z : ℂ}
    (hy : 1 ≤ |z.im|) (hx : |z.re| ≤ A) :
    ‖besselSecondScaledRegularState z‖ ≤
        ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A ∧
      ‖deriv besselSecondScaledRegularState z‖ ≤
        ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A :=
  bessel_bounds_scaled_rows false (2 * besselSecondUnitConstant) hy hx

/-- Physical half-chart derivative is taken with respect to the destination w=-z. -/
noncomputable def besselBoundsHalfPhysicalState (positive : Bool) (w : ℂ) : ℂ :=
  besselBoundsHalfState positive (-w)

theorem bessel_bounds_half_physical_hasDerivAt (positive : Bool) {w : ℂ}
    (hw : 1 ≤ |w.im|) :
    HasDerivAt (besselBoundsHalfPhysicalState positive)
      (-deriv (besselBoundsHalfState positive) (-w)) w := by
  have hz : -w ∈ Complex.slitPlane := by
    apply bessel_bounds_strip_slit
    simpa using hw
  have h := (bessel_bounds_half_hasDerivAt positive hz).differentiableAt.hasDerivAt
  simpa only [mul_neg_one] using h.comp w (hasDerivAt_id w).neg

/-- Thus both actual destination rows, on both half-circuit charts, are bounded. -/
theorem bessel_bounds_half_physical_rows (positive : Bool) {A : ℝ} {w : ℂ}
    (hy : 1 ≤ |w.im|) (hx : |w.re| ≤ A) :
    ‖besselBoundsHalfPhysicalState positive w‖ ≤ besselBoundsHalfConstant A ∧
      ‖deriv (besselBoundsHalfPhysicalState positive) w‖ ≤ besselBoundsHalfConstant A := by
  have h := bessel_bounds_actual_half_rows positive (z := -w) (by simpa using hy) (by simpa using hx)
  rw [(bessel_bounds_half_physical_hasDerivAt positive hy).deriv, norm_neg]
  exact h

#print axioms bessel_bounds_unit_recessive_strip
#print axioms bessel_bounds_scaled_regular_strip
#print axioms bessel_bounds_half_physical_rows

end RWZ
