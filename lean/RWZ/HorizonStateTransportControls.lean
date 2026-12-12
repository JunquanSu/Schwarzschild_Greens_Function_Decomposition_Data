import RWZ.HorizonStateTransport
import RWZ.HorizonLowerPropagationControls

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_state_transport_control_reflected_energy (q p : ℂ) :
    horizonLowerEnergy q (-p) = horizonLowerEnergy q p := by
  simp [horizonLowerEnergy]

theorem horizon_state_transport_control_reflected_derivative (t : ℝ) :
    HasDerivAt (fun u : ℝ => -Complex.exp (-(u:ℂ))) (Complex.exp (-(t:ℂ))) t := by
  simpa using (((hasDerivAt_id t).ofReal_comp.neg).cexp).neg

/-- A real free canonical solution rules out signed backward distance. -/
theorem horizon_state_transport_control_signed_distance_rejected :
    ¬ horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion (-1) (-1))
      (deriv (canonicalHorizon horizonSplitFreeExpansion (-1)) (-1)/(-1)) ≤
    horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion (-1) 0)
      (deriv (canonicalHorizon horizonSplitFreeExpansion (-1)) 0/(-1))*Real.exp (-2) := by
  rw [horizon_lower_free_canonical_energy (by norm_num),horizon_lower_free_canonical_energy (by norm_num)]
  norm_num

theorem horizon_state_transport_control_free_zero (s : ℂ) (hs : s ≠ 0) :
    horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion s 0)
      (deriv (canonicalHorizon horizonSplitFreeExpansion s) 0/s) = 2 := by
  rw [horizon_lower_free_canonical_energy hs]
  simp

theorem horizon_state_transport_control_geometry :
    |(-3:ℝ)-(-(1/2:ℝ))| = (5/2:ℝ) ∧
      |(-3:ℝ)-(-(1/2:ℝ))| ≤ |(-3:ℝ)|+(1/2:ℝ) := by
  constructor <;> norm_num [abs_div]

theorem horizon_state_transport_control_collar_cost : (1:ℝ)+1/8 = 9/8 := by norm_num

theorem horizon_state_transport_control_endpoint_excluded : ¬ (Complex.I).re < 0 := by norm_num

theorem horizon_state_transport_control_constant_ratio (K : ℝ) :
    horizonStateTransportZeroConstant K/horizonStateBoundsConstant K = sqrt 2*Real.exp (9/8) := by
  unfold horizonStateTransportZeroConstant
  field_simp [(horizon_state_bounds_constant_positive K).ne']
  <;> ring

end RWZ
