import RWZ.HorizonCriticalCollar
import RWZ.ExteriorMatchingEndpointTransferUnique

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonCriticalTransferJ : RadialState →L[ℂ] RadialState :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (-ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem horizon_critical_transfer_J_apply (v : RadialState) : horizonCriticalTransferJ v=(v.1,-v.2) := by
  simp [horizonCriticalTransferJ]

theorem horizon_critical_transfer_J_twice (v : RadialState) : horizonCriticalTransferJ (horizonCriticalTransferJ v)=v := by
  simp [horizon_critical_transfer_J_apply]

theorem horizon_critical_transfer_J_norm (v : RadialState) : ‖horizonCriticalTransferJ v‖=‖v‖ := by
  simp [horizon_critical_transfer_J_apply,Prod.norm_def]

theorem horizon_critical_transfer_J_opnorm : ‖horizonCriticalTransferJ‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [horizon_critical_transfer_J_norm,one_mul]

noncomputable def horizonCriticalTransferStart (R : ℝ) : ℝ := Real.pi-1/sqrt R
noncomputable def horizonCriticalTransferEnd (R : ℝ) : ℝ := Real.pi+1/sqrt R
noncomputable def horizonCriticalTransferTheta (R t : ℝ) : ℝ := Real.pi+t/R
noncomputable def horizonCriticalTransferTime (R t : ℝ) : ℝ :=
  horizonCriticalTransferTheta R t-horizonCriticalTransferStart R

theorem horizon_critical_transfer_time_derivative (R t : ℝ) :
    HasDerivAt (horizonCriticalTransferTime R) (1/R) t := by
  simpa only [horizonCriticalTransferTime,horizonCriticalTransferTheta] using
    (((hasDerivAt_id t).div_const R).const_add Real.pi).sub_const (horizonCriticalTransferStart R)

theorem horizon_critical_transfer_sqrt_ratio {R : ℝ} (hR : 0<R) : sqrt R/R=1/sqrt R := by
  apply (div_eq_div_iff hR.ne' (sqrt_pos.mpr hR).ne').mpr
  nlinarith only [sq_sqrt hR.le]

theorem horizon_critical_transfer_start_time {R : ℝ} (hR : 0<R) :
    horizonCriticalTransferTime R (-sqrt R)=0 := by
  unfold horizonCriticalTransferTime horizonCriticalTransferTheta horizonCriticalTransferStart
  rw [neg_div,horizon_critical_transfer_sqrt_ratio hR]
  ring

theorem horizon_critical_transfer_end_time {R : ℝ} (hR : 0<R) :
    horizonCriticalTransferTime R (sqrt R)=horizonCriticalTransferEnd R-horizonCriticalTransferStart R := by
  unfold horizonCriticalTransferTime horizonCriticalTransferTheta horizonCriticalTransferStart horizonCriticalTransferEnd
  rw [horizon_critical_transfer_sqrt_ratio hR]

theorem horizon_critical_transfer_theta_dictionary (R t : ℝ) :
    horizonCriticalTransferStart R+horizonCriticalTransferTime R t=horizonCriticalTransferTheta R t := by
  unfold horizonCriticalTransferTime
  ring

theorem horizon_critical_transfer_potential_dictionary (ell : ℕ) (R t : ℝ) :
    horizonPeriodPotential .axial ell (1/R) (horizonCriticalTransferTheta R t)=
      horizonCriticalPotential ell (horizonCriticalCollarPoint R t) := by
  rw [horizon_critical_collar_floquet_path]
  rfl

end RWZ
