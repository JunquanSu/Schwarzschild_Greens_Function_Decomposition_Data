import RWZ.HorizonExteriorStateLeft
import RWZ.HorizonExteriorStateRight
import RWZ.HorizonExteriorStateGeometry

/-! Exact producer controls. The rational Cramer rows below are synthetic
anchor data, NOT evaluated physical Jost data. -/
namespace RWZ
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

theorem horizon_exterior_state_control_real_zero :
    horizonExteriorStateRho 0=(exteriorRho 0:ℂ) := by
  simpa using horizon_exterior_state_rho_real 0

theorem horizon_exterior_state_control_real_rho_gt_one (X : ℝ) :
    1<(horizonExteriorStateRho (X:ℂ)).re := by
  rw [horizon_exterior_state_rho_real]
  exact exterior_rho_gt_one X

theorem horizon_exterior_state_control_wrong_inverse_orientation :
    ¬ HasDerivAt horizonExteriorStateRho
      ((1-horizonExteriorStateRho 0)/horizonExteriorStateRho 0) 0 := by
  have h0 : (0:ℂ)∈horizonExteriorStateStrip := by
    change -Real.pi<0 ∧ (0:ℝ)<Real.pi
    exact ⟨neg_neg_of_pos Real.pi_pos,Real.pi_pos⟩
  have hn := horizon_exterior_state_rho_nonzero h0
  intro hw
  have he := (horizon_exterior_state_rho_derivative h0).unique hw
  field_simp [hn] at he
  have hh := congrArg Complex.re he
  norm_num at hh
  have hp := horizon_exterior_state_control_real_rho_gt_one 0
  simp only [Complex.ofReal_zero] at hp
  linarith

theorem horizon_exterior_state_control_same_exp :
    Complex.exp (1+2*Real.pi*Complex.I)=Complex.exp (1:ℂ) := by
  rw [Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

/-- The actual exterior root is NONPERIODIC despite the same source exp.
The upper point is outside our open strip; no global Log lift is claimed. -/
theorem horizon_exterior_state_control_exterior_not_periodic :
    horizonExteriorStateRho (1+2*Real.pi*Complex.I)≠horizonExteriorStateRho 1 := by
  have h1 : (0:ℝ)<(1+2*Real.pi*Complex.I:ℂ).re := by norm_num
  have h0 : (0:ℝ)<(1:ℂ).re := by norm_num
  rw [horizon_exterior_state_rho_right h1,horizon_exterior_state_rho_right h0]
  intro h
  have hi := congrArg exteriorComplexTortoise h
  rw [(exterior_complex_inverse _ h1).2,(exterior_complex_inverse _ h0).2] at hi
  have hh := congrArg Complex.im hi
  norm_num at hh
  linarith [Real.pi_pos]

theorem horizon_exterior_state_control_strip_endpoint :
    (Real.pi:ℂ)*Complex.I∉horizonExteriorStateStrip := by
  simp [horizonExteriorStateStrip]

theorem horizon_exterior_state_control_cramer :
    RWZ.wronskian (2:ℂ) 4 (1/2) (-1)= -4 ∧
    (RWZ.wronskian (3:ℂ) 5 (1/2) (-1)/(-4))*2+
      (RWZ.wronskian (2:ℂ) 4 3 5/(-4))*(1/2)=3 ∧
    (RWZ.wronskian (3:ℂ) 5 (1/2) (-1)/(-4))*4+
      (RWZ.wronskian (2:ℂ) 4 3 5/(-4))*(-1)=5 := by
  norm_num [RWZ.wronskian]

theorem horizon_exterior_state_control_wrong_denominator :
    (RWZ.wronskian (3:ℂ) 5 (1/2) (-1)/4)*2+
      (RWZ.wronskian (2:ℂ) 4 3 5/4)*(1/2)≠3 := by
  norm_num [RWZ.wronskian]

theorem horizon_exterior_state_control_wrong_half :
    ((11/8:ℂ)/2)*4+((1/2:ℂ)/2)*(-1)≠5 := by norm_num

theorem horizon_exterior_state_control_wrong_derivative_flip :
    RWZ.wronskian (2:ℂ) (-4) (1/2) (-1)≠ -4 := by
  norm_num [RWZ.wronskian]

/-- A concrete ordinary BOTH-parity caller has no family, matching or
arbitrary-state premise. s=1-i, sigma=1 gives positive damping. -/
theorem horizon_exterior_state_control_actual_right (p : Parity) {X : ℂ} (hX : 0<X.re) :
    HasDerivAt (horizonExteriorStateRightH p 2 (by decide) 1 (1-Complex.I))
      (horizonExteriorStateRightFirst p 2 (by decide) 1 (1-Complex.I) X) X := by
  apply horizon_exterior_state_right_derivative p 2 (by decide) (Or.inl rfl) _ _ hX
  · intro he
    have hh := congrArg Complex.re he
    norm_num at hh
  · norm_num [damping,speed]

end RWZ
