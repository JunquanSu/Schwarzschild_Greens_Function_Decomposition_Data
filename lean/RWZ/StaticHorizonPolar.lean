import RWZ.StaticHorizonPolarPositive

namespace RWZ
set_option maxHeartbeats 1500000

theorem static_polar_lambda_bound (ell : ℕ) (hell : 2 ≤ ell) : 2 ≤ (multipoleL ell-2)/2 := by
  have hL := multipole_L_bound ell hell
  linarith

/-- Actual canonical Zerilli zero-frequency solution, from the constructed
RW static polynomial, ordinary Darboux ODE and ordinary zero-state limits. -/
theorem static_polar_canonical (ell : ℕ) (hell : 2 ≤ ell) :
    canonicalHorizon (physicalZerilliExpansion ((multipoleL ell-2)/2) (static_polar_lambda_bound ell hell)) 0 =
      staticPolarWave (multipoleL ell) := by
  apply static_horizon_zero_unique
  · intro x
    exact (static_polar_wave_derivative (multipole_L_bound ell hell) x).differentiableAt.hasDerivAt
  · exact static_polar_wave_ode (multipole_L_bound ell hell)
  · exact (static_polar_wave_unit_state (multipole_L_bound ell hell)).1
  · exact (static_polar_wave_unit_state (multipole_L_bound ell hell)).2
  · exact static_polar_wave_ne_zero ell hell

theorem static_polar_canonical_radius (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    canonicalHorizon (physicalZerilliExpansion ((multipoleL ell-2)/2) (static_polar_lambda_bound ell hell)) 0 x =
      ((staticPolarRadius ell (exteriorRho x):ℝ):ℂ) := by
  rw [static_polar_canonical ell hell]
  exact static_polar_wave_radius_formula ell hell x

end RWZ
