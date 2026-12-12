import RWZ.HorizonDiskBoundsInstances
import RWZ.HorizonFloquetControls
import RWZ.JostCircleBoundsControls

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_disk_bounds_control_quarter_gap :
    ‖horizonFloquetMultiplier (-(1/4:ℂ))-horizonFloquetMultiplier (1/4:ℂ)‖ = 2 := by
  rw [horizon_floquet_control_negative_quarter_phase,horizon_floquet_control_quarter_phase]
  have he : -Complex.I-Complex.I = (-2:ℂ)*Complex.I := by ring
  rw [he,norm_mul]
  norm_num

theorem horizon_disk_bounds_control_half_resonance :
    horizonFloquetMultiplier (-(1/2:ℂ))-horizonFloquetMultiplier (1/2:ℂ) = 0 := by
  have hp : horizonFloquetMultiplier (1/2:ℂ) = -1 := by
    unfold horizonFloquetMultiplier
    rw [show 2*(Real.pi:ℂ)*Complex.I*(1/2:ℂ) = (Real.pi:ℂ)*Complex.I by ring,Complex.exp_pi_mul_I]
  have hm : horizonFloquetMultiplier (-(1/2:ℂ)) = -1 := by
    unfold horizonFloquetMultiplier
    rw [show 2*(Real.pi:ℂ)*Complex.I*(-(1/2:ℂ)) = -((Real.pi:ℂ)*Complex.I) by ring,
      Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  rw [hp,hm,sub_self]

theorem horizon_disk_bounds_control_gap_premise_essential :
    ¬ (1/2:ℝ) ≤ ‖horizonFloquetMultiplier (-(1/2:ℂ))-horizonFloquetMultiplier (1/2:ℂ)‖ := by
  rw [horizon_disk_bounds_control_half_resonance,norm_zero]
  norm_num

theorem horizon_disk_bounds_control_off_circle :
    let s : ℂ := -(1/8:ℂ)+Complex.I*(1/64:ℂ)
    s ∈ closedBall (horizonDiskCenter 0 (1/8) 0) (1/32) ∧ ‖s‖ ≠ goodRadius 0 := by
  dsimp only
  constructor
  · rw [mem_closedBall,dist_eq_norm]
    have he : (-(1/8:ℂ)+Complex.I*(1/64:ℂ))-horizonDiskCenter 0 (1/8) 0 = Complex.I*(1/64:ℂ) := by
      simp [horizonDiskCenter]
    rw [he,norm_mul]
    norm_num
  · intro he
    have hh := Complex.sq_norm (-(1/8:ℂ)+Complex.I*(1/64:ℂ))
    rw [he] at hh
    norm_num [Complex.normSq_apply,goodRadius] at hh

theorem horizon_disk_bounds_control_good_radius :
    (1/16:ℝ) ≤ 1/8-1/32 ∧ (1/8:ℝ)+1/32 ≤ 7/16 := by norm_num

theorem horizon_disk_bounds_control_quarter_radius :
    (1/16:ℝ) ≤ 1/4-1/8 ∧ (1/4:ℝ)+1/8 ≤ 7/16 := by norm_num

/-- Enlarging a quarter disk all the way to radius1/4 reaches a resonance;
the stated smaller radius is a real safeguard, not a cosmetic assumption. -/
theorem horizon_disk_bounds_control_bad_radius :
    (-(1/2:ℂ)) ∈ closedBall (horizonDiskCenter 0 (1/4) 0) (1/4) ∧
      ¬ HorizonNonresonant (-(1/2:ℂ)) := by
  constructor
  · norm_num [mem_closedBall,dist_eq_norm,horizonDiskCenter,norm_div]
  · exact horizon_floquet_control_resonant_companion

theorem horizon_disk_bounds_control_free_rows (s : ℂ) (hs : s ≠ 0) :
    canonicalHorizon horizonSplitFreeExpansion s 0 = 1 ∧
      deriv (canonicalHorizon horizonSplitFreeExpansion s) 0/s = 1 :=
  jost_circle_bounds_control_free_horizon s hs

theorem horizon_disk_bounds_control_companion_sign_rejected :
    ((-(1:ℂ))*1)/(1:ℂ) ≠ 1 := by norm_num

end RWZ
