import RWZ.ExteriorCriticalReturnQnPIA

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter
open scoped Topology ComplexConjugate

theorem control_qn_model_lattice :
    (Real.exp 1:ℂ)*(qnModelValue 1-conj (qnModelValue 1))=Complex.I*4 := by
  simpa only [mul_one,Real.cos_two_pi,Complex.ofReal_ofNat] using qn_model_jump 1

theorem control_qn_jump_sign_rejected :
    (Real.exp 1:ℂ)*(qnModelValue 1-conj (qnModelValue 1)) ≠ -Complex.I*4 := by
  rw [control_qn_model_lattice]
  intro he
  have hi := congrArg Complex.im he
  norm_num [Complex.mul_im] at hi

theorem control_qn_denominator_guard : ¬ ‖(0:ℂ)-1‖ ≤ (1/2:ℝ) := by norm_num

theorem control_qn_without_guard : (100:ℝ) > 4*Real.exp 1*0+8*1 := by norm_num

theorem control_qn_z_factor : (4-8)/(4+8:ℝ) = -1/3 := by norm_num

theorem control_qn_AS_zero_factor : (4-4)/(4+4:ℝ)=0 := by norm_num

theorem control_qn_reverse_factor : (4-8)/(4+8:ℝ) ≠ (4+8)/(4-8) := by norm_num

end RWZ.ExteriorCriticalReturn
