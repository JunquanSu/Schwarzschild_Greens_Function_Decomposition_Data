import RWZ.HorizonPeriodLeadingModel
import RWZ.HorizonCriticalTransfer

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_period_leading_plane_phase (s X : ℂ) (v : RadialState) :
    horizonCriticalTransferJ (horizonCriticalTransferPlane (-s*(X-Complex.I*Real.pi)) v)=
      horizonPeriodLeadingFrame s X
        ((horizonCriticalTransferHalfPhase s)⁻¹*v.1,horizonCriticalTransferHalfPhase s*v.2) := by
  obtain ⟨hp,hm⟩ := horizon_critical_transfer_phase_restore s X
  simp only [horizon_critical_transfer_physical_plane,horizon_period_leading_frame_apply,hp,hm]
  apply Prod.ext <;> dsimp only <;> ring

theorem horizon_period_leading_frame_to_plane (s X : ℂ) (v : RadialState) :
    horizonPeriodLeadingFrame s X v=
      horizonCriticalTransferJ (horizonCriticalTransferPlane (-s*(X-Complex.I*Real.pi))
        (horizonCriticalTransferHalfPhase s*v.1,(horizonCriticalTransferHalfPhase s)⁻¹*v.2)) := by
  have hn : horizonCriticalTransferHalfPhase s≠0 := Complex.exp_ne_zero _
  rw [horizon_period_leading_plane_phase]
  congr 1
  apply Prod.ext <;> dsimp only
  · rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  · rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem horizon_period_leading_scaled_start (s : ℂ) {R : ℝ} (hR : 0<R) :
    horizonCriticalScaled s R (-sqrt R)=
      -s*((-(1/(R:ℂ))+Complex.I*(Real.pi-1/sqrt R))-Complex.I*Real.pi) := by
  unfold horizonCriticalScaled horizonCriticalOffset
  rw [horizon_critical_collar_floquet_path,neg_div,horizon_critical_transfer_sqrt_ratio hR]
  unfold horizonFloquetPath horizonCriticalPoint
  push_cast
  ring

theorem horizon_period_leading_scaled_end (s : ℂ) {R : ℝ} (hR : 0<R) :
    horizonCriticalScaled s R (sqrt R)=
      -s*((-(1/(R:ℂ))+Complex.I*(Real.pi+1/sqrt R))-Complex.I*Real.pi) := by
  unfold horizonCriticalScaled horizonCriticalOffset
  rw [horizon_critical_collar_floquet_path,horizon_critical_transfer_sqrt_ratio hR]
  unfold horizonFloquetPath horizonCriticalPoint
  push_cast
  ring

theorem horizon_period_leading_inner_plane_map (s : ℂ) (R : ℝ) (v : RadialState) :
    horizonCriticalTransferLeadingOperator s R
      (horizonCriticalTransferJ (horizonCriticalTransferPlane (horizonCriticalScaled s R (-sqrt R)) v))=
      horizonCriticalTransferJ (horizonCriticalTransferPlane (horizonCriticalScaled s R (sqrt R))
        (horizonCriticalTransferWaveMap v)) := by
  simp only [horizonCriticalTransferLeadingOperator,ContinuousLinearMap.comp_apply,
    horizon_critical_transfer_J_twice,horizon_critical_transfer_plane_inverse]

/-- Both J factors, the independently fixed unit rows, and the positive
period winding determine this dictionary. No target model error is input. -/
theorem horizon_period_leading_inner_dictionary (s : ℂ) {R : ℝ} (hR : 0<R) :
    horizonCriticalTransferLeadingOperator s R=horizonPeriodLeadingInner s R := by
  let Xs := -(1/(R:ℂ))+Complex.I*(Real.pi-1/sqrt R)
  let Xe := -(1/(R:ℂ))+Complex.I*(Real.pi+1/sqrt R)
  let η := horizonCriticalTransferHalfPhase s
  have hη : η≠0 := Complex.exp_ne_zero _
  have hη2 : η^2=horizonPeriodLeadingMu s := horizon_critical_transfer_half_phase_square s
  have ht (v : RadialState) : horizonCriticalTransferLeadingOperator s R
      (horizonPeriodLeadingFrame s Xs v)=
      horizonPeriodLeadingFrame s Xe (horizonPeriodLeadingShear s v) := by
    rw [horizon_period_leading_frame_to_plane]
    rw [←horizon_period_leading_scaled_start s hR,horizon_period_leading_inner_plane_map,
      horizon_period_leading_scaled_end s hR,horizon_period_leading_plane_phase,
      horizon_critical_transfer_wave_map]
    apply congrArg (horizonPeriodLeadingFrame s Xe)
    rw [horizon_period_leading_shear_apply]
    change (η⁻¹*(η*v.1),η*(2*Complex.I*(η*v.1)+η⁻¹*v.2))=
      (v.1,2*Complex.I*horizonPeriodLeadingMu s*v.1+v.2)
    apply Prod.ext <;> dsimp only
    · rw [←mul_assoc,inv_mul_cancel₀ hη,one_mul]
    · calc
        _ = 2*Complex.I*η^2*v.1+v.2 := by
          rw [mul_add,←mul_assoc η η⁻¹,mul_inv_cancel₀ hη,one_mul]
          ring
        _ = _ := by rw [hη2]
  apply ContinuousLinearMap.ext
  intro v
  have he := ht (horizonPeriodLeadingInverse s Xs v)
  have hi : horizonPeriodLeadingFrame s Xs (horizonPeriodLeadingInverse s Xs v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v)
      (horizon_period_leading_inverse_right s Xs)
  rw [hi] at he
  simpa only [horizonPeriodLeadingInner,ContinuousLinearMap.comp_apply] using he

end RWZ
