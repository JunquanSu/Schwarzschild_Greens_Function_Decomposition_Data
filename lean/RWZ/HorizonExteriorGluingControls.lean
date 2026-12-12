import RWZ.HorizonExteriorGluingGeometry

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_exterior_axis_real_anchor :
    horizonExteriorAxisRho 0=(exteriorRho 0:ℂ) := by
  apply exterior_tortoise_real_unique (horizon_exterior_axis_radial_slit (by
    constructor <;> linarith [Real.pi_pos]))
  simpa using horizon_exterior_axis_log_inverse (y:=0) (by
    constructor <;> linarith [Real.pi_pos])

theorem horizon_exterior_axis_source_periodic (y : ℝ) :
    horizonExteriorAxisSource (y+2*Real.pi)=horizonExteriorAxisSource y := by
  unfold horizonExteriorAxisSource
  rw [show ((y+2*Real.pi:ℝ):ℂ)*Complex.I=
    (y:ℂ)*Complex.I+2*Real.pi*Complex.I by push_cast; ring,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem horizon_exterior_axis_rho_periodic (y : ℝ) :
    horizonExteriorAxisRho (y+2*Real.pi)=horizonExteriorAxisRho y := by
  unfold horizonExteriorAxisRho
  rw [horizon_exterior_axis_source_periodic]

/-- Exact negative reset control, OUTSIDE the claimed open strip. -/
theorem horizon_exterior_periodic_reset_rejected :
    exteriorComplexTortoise (horizonExteriorAxisRho (2*Real.pi))≠(2*Real.pi:ℝ)*Complex.I := by
  rw [show 2*Real.pi=0+2*Real.pi by ring,horizon_exterior_axis_rho_periodic]
  have h0 := horizon_exterior_axis_log_inverse (y:=0) (by constructor <;> linarith [Real.pi_pos])
  rw [h0]
  simp only [Complex.ofReal_zero,zero_mul,ne_eq]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
  linarith [Real.pi_pos]

theorem horizon_exterior_axis_endpoint_positive : horizonExteriorAxisRho Real.pi=0 := by
  simp [horizonExteriorAxisRho,horizonExteriorAxisSource,Complex.exp_pi_mul_I,
    closed_complex_rho_critical]

theorem horizon_exterior_axis_endpoint_negative : horizonExteriorAxisRho (-Real.pi)=0 := by
  simp [horizonExteriorAxisRho,horizonExteriorAxisSource,Complex.ofReal_neg,neg_mul,
    Complex.exp_neg,Complex.exp_pi_mul_I,closed_complex_rho_critical]

theorem horizon_exterior_endpoint_slit_rejected :
    ¬(horizonExteriorAxisRho Real.pi-1 ∈ Complex.slitPlane) := by
  rw [horizon_exterior_axis_endpoint_positive]
  norm_num [Complex.mem_slitPlane_iff]

theorem horizon_exterior_wrong_lift_rejected {y : ℝ} (hy : y∈Ioo (-Real.pi) Real.pi) :
    exteriorComplexTortoise (horizonExteriorAxisRho y)≠(y:ℂ)*Complex.I+2*Real.pi*Complex.I := by
  rw [horizon_exterior_axis_log_inverse hy]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi
  linarith [Real.pi_pos]

end RWZ
