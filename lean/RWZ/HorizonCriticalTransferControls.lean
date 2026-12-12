import RWZ.HorizonCriticalTransfer

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_critical_transfer_control_J_e1 : horizonCriticalTransferJ (1,0)=(1,0) := by
  simp [horizon_critical_transfer_J_apply]
theorem horizon_critical_transfer_control_J_e2 : horizonCriticalTransferJ (0,1)=(0,-1) := by
  simp [horizon_critical_transfer_J_apply]

theorem horizon_critical_transfer_control_e1 : horizonCriticalTransferWaveMap (1,0)=(1,2*Complex.I) := by
  simp [horizon_critical_transfer_wave_map]
theorem horizon_critical_transfer_control_e2 : horizonCriticalTransferWaveMap (0,1)=(0,1) := by
  simp [horizon_critical_transfer_wave_map]

theorem horizon_critical_transfer_control_wrong_sign : horizonCriticalTransferWaveMap (1,0)≠(1,-2*Complex.I) := by
  intro h
  have hh := congrArg (fun v : RadialState => v.2.im) h
  rw [horizon_critical_transfer_control_e1] at hh
  norm_num at hh

theorem horizon_critical_transfer_control_reverse_order :
    horizonCriticalTransferStartInverse (horizonCriticalTransferConnection false (1,0))=(3,2*Complex.I) := by
  rw [horizon_critical_transfer_connection_end]
  simp only [horizonCriticalTransferStartInverse,horizon_critical_transfer_matrix_apply]
  apply Prod.ext <;> dsimp only <;> ring_nf <;> simp <;> ring

theorem horizon_critical_transfer_control_reverse_rejected :
    horizonCriticalTransferStartInverse (horizonCriticalTransferConnection false (1,0))≠horizonCriticalTransferWaveMap (1,0) := by
  rw [horizon_critical_transfer_control_reverse_order,horizon_critical_transfer_control_e1]
  norm_num

theorem horizon_critical_transfer_control_missing_J :
    horizonCriticalTransferPlane 0 (1,0)≠horizonCriticalTransferJ (horizonCriticalTransferPlane 0 (1,0)) := by
  simp [horizonCriticalTransferPlane,horizon_critical_transfer_matrix_apply,horizon_critical_transfer_J_apply]
  norm_num [Complex.ext_iff]

theorem horizon_critical_transfer_control_physical_det :
    let a := horizonCriticalTransferJ (horizonCriticalTransferPlane 0 (1,0))
    let b := horizonCriticalTransferJ (horizonCriticalTransferPlane 0 (0,1))
    a.1*b.2-a.2*b.1=(-2:ℂ) := by
  simp [horizon_critical_transfer_physical_plane]
  ring

theorem horizon_critical_transfer_control_wrong_det :
    let a := horizonCriticalTransferJ (horizonCriticalTransferPlane 0 (1,0))
    let b := horizonCriticalTransferJ (horizonCriticalTransferPlane 0 (0,1))
    a.1*b.2-a.2*b.1≠(2:ℂ) := by
  have hh := horizon_critical_transfer_control_physical_det
  dsimp only at hh ⊢
  rw [hh]
  norm_num [Complex.ext_iff]

theorem horizon_critical_transfer_control_orientation {R : ℝ} (hR : 0<R) :
    horizonCriticalTransferStart R<horizonCriticalTransferEnd R := by
  have hh : 0<1/sqrt R := one_div_pos.mpr (sqrt_pos.mpr hR)
  unfold horizonCriticalTransferStart horizonCriticalTransferEnd
  linarith

theorem horizon_critical_transfer_control_s_zero {a R : ℝ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) : ¬‖(0:ℂ)+(R:ℂ)‖≤a := by
  intro hs
  have hh := (bessel_affine_frame_disk_ratio ha hR hs).1
  norm_num at hh

/-- A resonant multiplier is permitted by the inner theorem: no gap has
been divided out in either the definition or the exact model arithmetic. -/
theorem horizon_critical_transfer_control_resonant_model :
    horizonCriticalTransferMatrix 1 0 0 (1:ℂ)⁻¹ (1,2*Complex.I)=(1,2*Complex.I) := by
  simp [horizon_critical_transfer_matrix_apply]

/-- The actual period transition estimate includes the resonant disk center;
it does not assign a finite value to a canonical Frobenius pole. -/
theorem horizon_critical_transfer_control_disk_center (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R →
      ‖horizonCriticalInnerOperator ell R (-(R:ℂ))-
        horizonCriticalTransferLeadingOperator (-(R:ℂ)) R‖≤horizonCriticalTransferErrorConstant ell/sqrt R := by
  obtain ⟨R0,hR0,hb⟩ := horizon_critical_transfer_actual_leading_error ell hell (a:=0) (by norm_num)
  refine ⟨R0,hR0,?_⟩
  intro R hR
  exact hb R hR (-(R:ℂ)) (by simp)

end RWZ
