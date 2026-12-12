import RWZ.BesselBoundsSheets
import RWZ.BesselSecondControls

/-! Controls are exact kernel proofs, not a numerically independent derivation.
The oscillatory free equation has constant two-row energy. Reversing the ODE
sign gives the actual exponential solution with strictly increasing energy. -/
namespace RWZ
open Complex Filter Set
open scoped Topology InnerProductSpace

noncomputable def besselBoundsFree (y : ℝ) : ℂ := Complex.exp (Complex.I * (y : ℂ))
noncomputable def besselBoundsFreeFirst (y : ℝ) : ℂ := Complex.I * besselBoundsFree y

theorem bessel_bounds_control_free_deriv (y : ℝ) :
    HasDerivAt besselBoundsFree (besselBoundsFreeFirst y) y := by
  convert (((hasDerivAt_id (y : ℂ)).const_mul Complex.I).cexp).comp_ofReal using 1
  dsimp [besselBoundsFreeFirst, besselBoundsFree]
  ring

theorem bessel_bounds_control_free_first_deriv (y : ℝ) :
    HasDerivAt besselBoundsFreeFirst (-besselBoundsFree y) y := by
  convert (bessel_bounds_control_free_deriv y).const_mul Complex.I using 1
  dsimp [besselBoundsFreeFirst]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

theorem bessel_bounds_control_free_energy (y : ℝ) :
    besselBoundsEnergy (besselBoundsFree y) (besselBoundsFreeFirst y) = 2 := by
  norm_num [besselBoundsEnergy, besselBoundsFreeFirst, besselBoundsFree, norm_mul, Complex.norm_exp]

theorem bessel_bounds_control_free_energy_deriv (y : ℝ) :
    HasDerivAt (fun t => besselBoundsEnergy (besselBoundsFree t) (besselBoundsFreeFirst t)) 0 y := by
  have hp : HasDerivAt besselBoundsFreeFirst
      (-besselBoundsFree y + (0 : ℝ) • besselBoundsFree y) y := by
    simpa using bessel_bounds_control_free_first_deriv y
  simpa using bessel_bounds_oscillatory_energy_deriv (bessel_bounds_control_free_deriv y) hp

noncomputable def besselBoundsGrowing (y : ℝ) : ℂ := (Real.exp y : ℂ)

theorem bessel_bounds_control_growing_deriv (y : ℝ) :
    HasDerivAt besselBoundsGrowing (besselBoundsGrowing y) y :=
  (Real.hasDerivAt_exp y).ofReal_comp

/-- Reversing the free differential sign destroys the energy cancellation. -/
theorem bessel_bounds_control_rejects_wrong_ode_sign :
    deriv (fun y => besselBoundsEnergy (besselBoundsGrowing y) (besselBoundsGrowing y)) 0 ≠ 0 := by
  have h := bessel_bounds_energy_hasDerivAt
    (bessel_bounds_control_growing_deriv 0) (bessel_bounds_control_growing_deriv 0)
  rw [h.deriv]
  norm_num [besselBoundsGrowing, real_inner_self_eq_norm_sq]

/-- Changing 3/(4z²) to -3/(4z²) fails for the actual regular column at z=1. -/
theorem bessel_bounds_control_rejects_scaled_potential_sign :
    deriv (deriv (besselBoundsState false)) 1 ≠
      (1 - 3 / (4 : ℂ)) * besselBoundsState false 1 := by
  have hz : (1 : ℂ) ∈ Complex.slitPlane := by left; norm_num
  have hs : besselSecondSqrt 1 ≠ 0 := by
    intro hzero
    have h := bessel_second_sqrt_sq hz
    rw [hzero] at h
    norm_num at h
  have hn : besselBoundsState false 1 ≠ 0 :=
    mul_ne_zero hs bessel_second_control_regular_one_ne_zero
  rw [bessel_bounds_state_deriv_two false hz]
  intro h
  norm_num at h
  exact hn h

/-- The exact deck mixing has opposite signs on the two adjacent full sheets. -/
theorem bessel_bounds_control_sheet_coefficients :
    besselBoundsSheetMix .above = -(2 * Real.pi * Complex.I) ∧
    besselBoundsSheetMix .below = 2 * Real.pi * Complex.I ∧
    besselBoundsHalfSign true = -Complex.I ∧ besselBoundsHalfSign false = Complex.I := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem bessel_bounds_control_rejects_zero_sheet_mixing :
    besselBoundsSheetMix .above ≠ 0 := by
  dsimp [besselBoundsSheetMix]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero)

#print axioms bessel_bounds_canonical_basis_strip
#print axioms bessel_bounds_actual_sheet_rows
#print axioms bessel_bounds_actual_half_rows
#print axioms bessel_bounds_control_free_energy_deriv
#print axioms bessel_bounds_control_rejects_wrong_ode_sign
#print axioms bessel_bounds_control_rejects_scaled_potential_sign
#print axioms bessel_bounds_control_rejects_zero_sheet_mixing

end RWZ
