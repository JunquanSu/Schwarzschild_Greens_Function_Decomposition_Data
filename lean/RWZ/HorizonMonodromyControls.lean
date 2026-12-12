import RWZ.HorizonMonodromyProjector

namespace RWZ
open Complex

noncomputable def horizonMonodromyControlP : RadialState →L[ℂ] RadialState :=
  ((2:ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod ((3:ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem horizon_monodromy_control_known_projector :
    ((2-3:ℂ)⁻¹ • (horizonMonodromyControlP-(3:ℂ) • ContinuousLinearMap.id ℂ RadialState)) =
      horizonStateRankOne ((1:ℂ),0) (0,1) := by
  have hd : horizonStateDet ((1:ℂ),0) (0,1) ≠ 0 := by norm_num [horizonStateDet]
  have hH : horizonMonodromyControlP ((1:ℂ),0) = (2:ℂ) • ((1:ℂ),0) := by
    norm_num [horizonMonodromyControlP]
  have hJ : horizonMonodromyControlP (0,(1:ℂ)) = (3:ℂ) • (0,(1:ℂ)) := by
    norm_num [horizonMonodromyControlP]
  have h := horizon_state_projector_identity horizonMonodromyControlP ((1:ℂ),0) (0,1) 2 3 hd
    (by norm_num) hH hJ
  norm_num [horizonStateDet] at h ⊢
  exact h

theorem horizon_monodromy_control_state_convention :
    horizonStateDet ((1:ℂ),1) (1,-1) = -2 ∧
      horizonStateDet ((1:ℂ),-1) (1,1) = 2 := by norm_num [horizonStateDet]

theorem horizon_monodromy_control_rank_one :
    horizonStateRankOne ((1:ℂ),1) (1,-1) ((1:ℂ),0) = (-1,-1) := by
  rw [horizon_state_rank_one_apply]
  apply Prod.ext <;> norm_num [horizonStateDet,smul_eq_mul]

end RWZ
