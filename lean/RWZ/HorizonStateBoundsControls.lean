import RWZ.HorizonStateBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Exact normalization control: determinant alone cannot bound one column. -/
theorem horizon_state_bounds_control_rescaled_det (a : ℂ) (ha : a ≠ 0) :
    horizonStateDet (a,a) (a⁻¹,-a⁻¹) = -2 := by
  unfold horizonStateDet
  simp only
  field_simp
  <;> ring

theorem horizon_state_bounds_control_large_column :
    horizonStateDet ((100:ℂ),100) (1/100,-1/100) = -2 ∧
    ‖((100:ℂ),(100:ℂ))‖ = 100 ∧ ‖((1/100:ℂ),(-1/100:ℂ))‖ = 1/100 := by
  norm_num [horizonStateDet,Prod.norm_def,norm_div]

theorem horizon_state_bounds_control_missing_companion_rejected :
    ¬ ∀ H J : RadialState, horizonStateDet H J = -2 → ‖H‖ ≤ 2 := by
  intro he
  have hh := he ((100:ℂ),100) (1/100,-1/100) horizon_state_bounds_control_large_column.1
  rw [horizon_state_bounds_control_large_column.2.1] at hh
  norm_num at hh

theorem horizon_state_bounds_control_ratio :
    2*((3:ℝ)*5+5)/(5/2) = 4*(3+1) := by norm_num

theorem horizon_state_bounds_control_free_collar (s : ℂ) (hs : s ≠ 0) :
    Real.exp (-1) ≤ ‖Complex.exp ((-s)*((-1/‖s‖:ℝ):ℂ))‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hr : -1 ≤ s.re/‖s‖ := (le_div_iff₀ (norm_pos_iff.mpr hs)).mpr
    (by simpa using (abs_le.mp (Complex.abs_re_le_norm s)).1)
  convert hr using 1 <;> simp [Complex.mul_re] <;> ring

/-- Without a shifted-circle cutoff the exact multipliers do coincide. -/
theorem horizon_state_bounds_control_zero_gap :
    horizonFloquetMultiplier (0:ℂ)-horizonFloquetMultiplier (-(0:ℂ)) = 0 := by
  simp [horizonFloquetMultiplier]

theorem horizon_state_bounds_control_negative_real_gap_symmetry (k : ℂ) :
    ‖horizonMonodromyDifference (-((starRingEnd ℂ) k))‖ = ‖horizonMonodromyDifference k‖ :=
  horizon_state_bounds_difference_symmetry k

theorem horizon_state_bounds_control_mass_cutoff (p : Parity) :
    4*potentialMass (physicalPotential p 2) = 18 := by
  rw [physical_potential_mass p 2 (by norm_num)]
  norm_num [multipoleL]

end RWZ
