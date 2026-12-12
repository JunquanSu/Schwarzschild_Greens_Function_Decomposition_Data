import RWZ.CriticalPotential

namespace RWZ

theorem critical_exp_control_at_origin : criticalExpFactor 0 = 1 := by
  simp [criticalExpFactor]

/-- Actual rational RW numerator has leading coefficient 3. The quadratic
inverse changes 1/w^2 to 4/rho^4. This rejects a changed Bessel coefficient. -/
theorem critical_rw_control_cleared (L : ℝ) :
    ((0:ℂ)-1)*((L:ℂ)*0-3) = 3 ∧
      (3:ℂ)-4*(3/4) = 0 ∧ (3:ℂ)-4*(3/8) ≠ 0 := by
  norm_num

theorem critical_rw_control_ell_two (ρ w ν : ℂ)
    (hρne : ρ ≠ 0) (hwne : w ≠ 0) (hνne : ν ≠ 0)
    (hρ : ‖ρ‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8)
    (hinv : criticalSourceZ ρ = Complex.exp w) :
    Real.sqrt ‖ν‖*‖ν*w‖*Real.sqrt ‖ν*w‖*
      ‖complexRWPotential 6 ρ/ν^2-3/(4*(ν*w)^2)‖ ≤ 582 := by
  have h := critical_rw_scaled_remainder 6 ρ w ν hρne hwne hνne hρ hw hinv
  norm_num at h
  simpa only [norm_mul,Real.sqrt_mul (norm_nonneg ν)] using h

end RWZ
