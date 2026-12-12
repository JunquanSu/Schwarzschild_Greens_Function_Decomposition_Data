import RWZ.HorizonExteriorBridge

/-! Producer exact controls of actual path tangents and ordinary callers.
Synthetic free-model controls are separately labeled in the Notebook. -/
namespace RWZ
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

theorem horizon_exterior_bridge_control_initial (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    horizonExteriorBridgeState p ell hell s 0=canonicalHorizonState (horizonArcExpansion p ell hell) s 0 := by
  simpa using horizon_exterior_bridge_state_real p ell hell s 0

theorem horizon_exterior_bridge_control_actual_tangent (p : Parity) (ell : ℕ) (s : ℂ) (t : ℝ) :
    (horizonExteriorBridgeGenerator p ell s (Complex.I/2) t (0,1)).1=Complex.I/2 := by
  simp [horizon_exterior_bridge_generator_apply]

theorem horizon_exterior_bridge_control_dropped_tangent (p : Parity) (ell : ℕ) (s : ℂ) (t : ℝ) :
    (horizonExteriorBridgeGenerator p ell s (Complex.I/2) t (0,1)).1≠1 := by
  rw [horizon_exterior_bridge_control_actual_tangent]
  intro he
  have hh := congrArg Complex.re he
  norm_num at hh

theorem horizon_exterior_bridge_control_reversed_tangent (p : Parity) (ell : ℕ) (s : ℂ) (t : ℝ) :
    (horizonExteriorBridgeGenerator p ell s (Complex.I/2) t (0,1)).1≠ -Complex.I/2 := by
  rw [horizon_exterior_bridge_control_actual_tangent]
  intro he
  have hh := congrArg Complex.im he
  norm_num at hh

theorem horizon_exterior_bridge_control_clip :
    horizonExteriorBridgeClip (-2)=0 ∧ horizonExteriorBridgeClip 3=1 ∧
      horizonExteriorBridgeClip (1/2)=1/2 := by norm_num [horizonExteriorBridgeClip]

theorem horizon_exterior_bridge_control_actual_left (p : Parity) {X : ℂ}
    (hX : X∈horizonExteriorBridgeLeftDomain) :
    horizonExteriorBridgeState p 2 (by decide) (1-Complex.I) X=
      (horizonExteriorStateLeftH p 2 (by decide) (1-Complex.I) X,
       horizonExteriorStateLeftFirst p 2 (by decide) (1-Complex.I) X) := by
  apply horizon_exterior_bridge_matches_left p 2 (by decide) (1-Complex.I) _ hX
  exact (positive_parameter_nonresonant (1-Complex.I) (by norm_num)).2

theorem horizon_exterior_bridge_control_actual_right (p : Parity) {X : ℂ}
    (hX : X∈horizonExteriorBridgeRightDomain) :
    horizonExteriorBridgeState p 2 (by decide) (1-Complex.I) X=
      (horizonExteriorStateRightH p 2 (by decide) 1 (1-Complex.I) X,
       horizonExteriorStateRightFirst p 2 (by decide) 1 (1-Complex.I) X) := by
  apply horizon_exterior_bridge_matches_right p 2 (by decide) (Or.inl rfl) _ _ hX
  · exact (positive_parameter_nonresonant (1-Complex.I) (by norm_num)).1
  · norm_num [damping,speed]

end RWZ
