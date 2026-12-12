import RWZ.JostCircleBounds
import RWZ.HorizonLowerPropagationControls

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem jost_circle_bounds_control_zero_mass : jostCircleHorizonUpperConstant 0 = 1 := by
  norm_num [jostCircleHorizonUpperConstant]

/-- Actual free canonical H has both normalized rows of norm one at X=0. -/
theorem jost_circle_bounds_control_free_horizon (s : ℂ) (hs : s ≠ 0) :
    canonicalHorizon horizonSplitFreeExpansion s 0 = 1 ∧
    deriv (canonicalHorizon horizonSplitFreeExpansion s) 0/s = 1 := by
  have hf : canonicalHorizon horizonSplitFreeExpansion s = fun X : ℝ => Complex.exp (s*(X:ℂ)) :=
    funext (horizon_split_free_horizon s)
  rw [hf,(complex_horizon_exp_derivative s 0).deriv]
  simp [hs]

theorem jost_circle_bounds_control_real_frequency (j : ℕ) :
    (Complex.I*(goodRadius j:ℂ)).re = 0 ∧ ‖Complex.I*(goodRadius j:ℂ)‖ = goodRadius j := by
  constructor
  · simp
  · simp [norm_mul,abs_of_pos (good_radius_positive j)]

theorem jost_circle_bounds_control_pole_rejected (j : ℕ) : ¬ ‖(-(1:ℂ)/2)‖ = goodRadius j := by
  intro he
  have hn := (jost_circle_bounds_pole_clearance j (-(1:ℂ)/2) he).2.1
  exact hn 1 (by omega) (by norm_num)

theorem jost_circle_bounds_control_outgoing_row (s E : ℂ) (hs : s ≠ 0) :
    (-s*E)/s = -E ∧ ‖(-s*E)/s‖ = ‖E‖ := by
  have he : (-s*E)/s = -E := by field_simp; ring
  exact ⟨he,by rw [he,norm_neg]⟩

theorem jost_circle_bounds_control_no_small_mass (p : Parity) :
    ¬ potentialMass (physicalPotential p 2) < 1 := by
  rw [physical_potential_mass p 2 (by omega)]
  norm_num [multipoleL]

/-- Bounded columns alone do not bound the inverse Green denominator. -/
theorem jost_circle_bounds_control_dependent_columns :
    ‖((1:ℂ),(1:ℂ))‖ = 1 ∧ RWZ.wronskian (1:ℂ) 1 1 1 = 0 := by
  norm_num [Prod.norm_def,RWZ.wronskian]

theorem jost_circle_bounds_control_inverse_W_rejected :
    ¬ ∀ h hp u up : ℂ, ‖(h,hp)‖ ≤ 1 → ‖(u,up)‖ ≤ 1 → RWZ.wronskian h hp u up ≠ 0 := by
  intro he
  have hz := he 1 1 1 1 (by norm_num [Prod.norm_def]) (by norm_num [Prod.norm_def])
  simp [RWZ.wronskian] at hz

end RWZ
