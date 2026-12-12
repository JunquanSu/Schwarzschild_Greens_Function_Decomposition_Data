import RWZ.QNMActualRadialRate
import Mathlib.Data.Real.Pi.Bounds

namespace RWZ.QNMActualRadial
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def qnmImagOffset : ℝ := Real.log 3/(4*Real.pi)

/-- A rational lower bound on log3 suffices; no numerical fit chooses the
bank of the model point. -/
theorem qnm_offset_clearance : (1/32:ℝ)<qnmImagOffset := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3)
  norm_num at hl
  have hp := Real.pi_pos
  have hpu := Real.pi_lt_four
  unfold qnmImagOffset
  apply (lt_div_iff₀ (by positivity : 0<4*Real.pi)).mpr
  nlinarith

/-- A complete disk around a negative-imaginary-s center stays on the
physical right-k bank. No root or QNM existence is asserted. -/
theorem shifted_disk_plus_guard {R kappa r : ℝ} {s : ℂ} (hr : r<kappa)
    (hs : ‖s-(-(R:ℂ)-Complex.I*(kappa:ℂ))‖≤r) :
    s.im<0 ∧ 0<(Complex.I*s).re ∧ 0<(ExteriorJost.damping s 1).re := by
  have hh := (Complex.abs_im_le_norm (s-(-(R:ℂ)-Complex.I*(kappa:ℂ)))).trans hs
  have hi : (s-(-(R:ℂ)-Complex.I*(kappa:ℂ))).im=s.im+kappa := by simp
  rw [hi] at hh
  have hneg : s.im<0 := by linarith [abs_le.mp hh]
  refine ⟨hneg,?_,?_⟩
  · simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using neg_pos.mpr hneg
  · simpa [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] using neg_pos.mpr hneg

theorem qnm_model_disk_plus_guard {R r : ℝ} {s : ℂ} (hr : r≤1/32)
    (hs : ‖s-(-(R:ℂ)-Complex.I*(qnmImagOffset:ℂ))‖≤r) :
    s.im<0 ∧ 0<(Complex.I*s).re ∧ 0<(ExteriorJost.damping s 1).re :=
  shifted_disk_plus_guard (hr.trans_lt qnm_offset_clearance) hs

/-- The shifted model disk is contained in an ordinary fixed-width disk,
so the actual AR1 theorem applies without a model-radial premise. -/
theorem shifted_disk_containment {R kappa r : ℝ} {s : ℂ}
    (hs : ‖s-(-(R:ℂ)-Complex.I*(kappa:ℂ))‖≤r) :
    ‖s+(R:ℂ)‖≤r+|kappa| := by
  have he : s+(R:ℂ)=(s-(-(R:ℂ)-Complex.I*(kappa:ℂ)))-Complex.I*(kappa:ℂ) := by ring
  rw [he]
  have hb := add_le_add_right hs ‖Complex.I*(kappa:ℂ)‖
  have hb' : ‖s-(-(R:ℂ)-Complex.I*(kappa:ℂ))‖+‖Complex.I*(kappa:ℂ)‖≤r+|kappa| := by
    simpa only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hb
  exact (norm_sub_le _ _).trans hb'

end RWZ.QNMActualRadial
