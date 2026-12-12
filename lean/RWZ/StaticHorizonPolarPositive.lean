import RWZ.StaticHorizonPolarState

namespace RWZ
open Polynomial Finset
set_option maxHeartbeats 1500000

theorem static_polar_aux_derivative_nonneg (d : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ (staticHorizonAux d).derivative.eval u := by
  rw [eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro n _
  apply mul_nonneg
  · rw [coeff_derivative,static_horizon_aux_coeff]
    exact mul_nonneg (static_horizon_coeff_nonneg d (n+1)) (by positivity)
  · exact pow_nonneg hu n

theorem static_polar_rw_radial_derivative_positive (d : ℕ) (r : ℝ) (hr : 1 < r) :
    0 < (staticRWPolynomial d).derivative.eval r := by
  have he : (staticRWPolynomial d).derivative.eval r =
      3*r^2*(staticHorizonAux d).eval (r-1)+r^3*(staticHorizonAux d).derivative.eval (r-1) := by
    norm_num [staticRWPolynomial,derivative_mul,derivative_pow,derivative_comp,eval_comp]
    <;> ring
  rw [he]
  apply add_pos_of_pos_of_nonneg
  · exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 2))
      (static_horizon_aux_pos d (r-1) (by linarith))
  · exact mul_nonneg (pow_nonneg (by linarith) 3) (static_polar_aux_derivative_nonneg d (r-1) (by linarith))

theorem static_polar_u_positive {L z : ℝ} (hL : 6 ≤ L) (hz : 0 < z) (hz1 : z < 1) :
    0 < darbouxU L z := by
  unfold darbouxU
  apply add_pos_of_pos_of_nonneg (static_polar_gamma_positive hL)
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg z)) (by linarith)
  · exact (darboux_denominator_positive hL hz).le

/-- Explicit rational Darboux coefficient in rho. -/
noncomputable def staticPolarURadius (L r : ℝ) : ℝ :=
  darbouxGamma L+3*(r-1)/(r^2*((L-2)*r+3))

theorem static_polar_u_radius {L r : ℝ} (hL : 6 ≤ L) (hr : 1 < r) :
    staticPolarURadius L r = darbouxU L r⁻¹ := by
  have hr0 : r ≠ 0 := by linarith
  have hd : (L-2)*r+3 ≠ 0 := ne_of_gt (by nlinarith)
  have hd' : L-2+3*r⁻¹ ≠ 0 := ne_of_gt (by have hi := inv_pos.mpr (show 0 < r by linarith); linarith)
  unfold staticPolarURadius darbouxU
  field_simp [hr0,hd,hd']
  <;> ring

/-- Finite rational formula: P is the frozen, fully explicit RW polynomial.
All denominators are nonzero on the physical ell>=2, rho>1 domain. -/
noncomputable def staticPolarRadius (ell : ℕ) (r : ℝ) : ℝ :=
  ((staticRWHorizonPolynomial ell).derivative.eval r*((r-1)/r)+
    staticPolarURadius (multipoleL ell) r*(staticRWHorizonPolynomial ell).eval r)/darbouxGamma (multipoleL ell)

theorem static_polar_wave_radius_formula (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    staticPolarWave (multipoleL ell) x = ((staticPolarRadius ell (exteriorRho x):ℝ):ℂ) := by
  have he : canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0 =
      staticHorizonWave (staticRWHorizonPolynomial ell) := funext (static_rw_canonical_ell ell hell)
  unfold staticPolarWave darbouxWave
  rw [he,(static_horizon_wave_derivative (staticRWHorizonPolynomial ell) x).deriv]
  unfold staticHorizonWave physicalDarbouxU exteriorZ staticPolarRadius
  rw [←static_polar_u_radius (multipole_L_bound ell hell) (exterior_rho_gt_one x)]
  push_cast
  ring

theorem static_polar_radius_positive (ell : ℕ) (hell : 2 ≤ ell) (r : ℝ) (hr : 1 < r) :
    0 < staticPolarRadius ell r := by
  unfold staticPolarRadius
  apply div_pos
  · apply add_pos_of_nonneg_of_pos
    · exact mul_nonneg (static_polar_rw_radial_derivative_positive (ell-2) r hr).le
        (div_nonneg (by linarith) (by linarith))
    · rw [static_polar_u_radius (multipole_L_bound ell hell) hr]
      exact mul_pos (static_polar_u_positive (multipole_L_bound ell hell)
        (inv_pos.mpr (by linarith)) ((inv_lt_one₀ (by linarith)).mpr hr))
        (static_rw_polynomial_positive (ell-2) r hr)
  · exact static_polar_gamma_positive (multipole_L_bound ell hell)

theorem static_polar_wave_ne_zero (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    staticPolarWave (multipoleL ell) x ≠ 0 := by
  rw [static_polar_wave_radius_formula ell hell x]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (static_polar_radius_positive ell hell _ (exterior_rho_gt_one x)))

end RWZ
