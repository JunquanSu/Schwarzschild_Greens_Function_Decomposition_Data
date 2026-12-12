import RWZ.StaticInfinityLeading

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def staticInfinityNormalization (ell : ℕ) : ℝ :=
  ((2*ell+1:ℕ):ℝ)*staticInfinityLeading ell

noncomputable def staticInfinityMode (p : Parity) (ell : ℕ) : ℝ → ℝ :=
  staticInfinityField (staticInfinityHorizon p ell) (staticInfinityNormalization ell)

theorem static_infinity_normalization_positive (ell : ℕ) : 0 < staticInfinityNormalization ell :=
  mul_pos (by positivity) (static_infinity_leading_positive ell)

theorem static_infinity_actual_tail_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    IntegrableOn (fun y => (staticInfinityHorizon p ell y^2)⁻¹) (Ioi x) :=
  static_infinity_tail_integrable (static_infinity_horizon_continuous p ell hell)
    (static_infinity_horizon_ge_cube p ell hell) x

theorem static_infinity_actual_mode_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    HasDerivAt (staticInfinityMode p ell)
      (staticInfinityFirst (staticInfinityHorizon p ell) (staticInfinityNormalization ell) x) x :=
  static_infinity_field_derivative (static_infinity_horizon_state p ell hell).1
    (static_infinity_horizon_ge_cube p ell hell) _ x

theorem static_infinity_actual_mode_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    HasDerivAt (deriv (staticInfinityMode p ell))
      (physicalPotential p ell x*staticInfinityMode p ell x) x :=
  static_infinity_field_ode (static_infinity_horizon_state p ell hell).1
    (static_infinity_horizon_state p ell hell).2
    (static_infinity_horizon_ge_cube p ell hell) _ x

theorem static_infinity_actual_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    staticInfinityHorizon p ell x*deriv (staticInfinityMode p ell) x-
      staticInfinityMode p ell x*deriv (staticInfinityHorizon p ell) x = -staticInfinityNormalization ell :=
  static_infinity_wronskian (static_infinity_horizon_state p ell hell).1
    (static_infinity_horizon_ge_cube p ell hell) _ x

theorem static_infinity_actual_mode_normalized (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x => exteriorRho x^ell*staticInfinityMode p ell x) atTop (𝓝 1) :=
  static_infinity_field_normalized (static_infinity_horizon_continuous p ell hell)
    (static_infinity_horizon_ge_cube p ell hell) ell (static_infinity_leading_positive ell)
    (static_infinity_horizon_leading p ell hell)

theorem static_infinity_actual_mode_derivative_decay (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (deriv (staticInfinityMode p ell)) atTop (𝓝 0) :=
  static_infinity_field_derivative_decay (static_infinity_horizon_state p ell hell).1
    (static_infinity_horizon_ge_cube p ell hell) ell (static_infinity_leading_positive ell)
    (static_infinity_horizon_leading p ell hell) (static_infinity_horizon_first_leading p ell hell) _

theorem static_infinity_actual_mode_decay (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (staticInfinityMode p ell) atTop (𝓝 0) := by
  have h := (static_infinity_actual_mode_normalized p ell hell).mul
    (static_infinity_rho_inv_limit ell (by omega))
  simp only [mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  have hr : exteriorRho x^ell ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one x)))
  rw [mul_comm (exteriorRho x^ell)]
  exact mul_inv_cancel_right₀ hr _

end RWZ
