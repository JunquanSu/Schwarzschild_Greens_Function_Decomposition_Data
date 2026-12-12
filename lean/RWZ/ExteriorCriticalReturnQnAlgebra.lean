import RWZ.ExteriorCriticalReturn
import RWZ.PIAEndpointConsumerFactor

namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric ExteriorMatchingEndpoint
open scoped Topology ComplexConjugate

noncomputable def qnModelValue (ν : ℝ) : ℂ :=
  Complex.exp 1+2*Complex.I*Complex.exp (-1)*Complex.exp (2*(Real.pi:ℂ)*Complex.I*(ν:ℂ))

theorem qn_model_cartesian (ν : ℝ) :
    qnModelValue ν =
      ((Real.exp 1-2*Real.exp (-1)*Real.sin (2*Real.pi*ν):ℝ):ℂ)+
      Complex.I*((2*Real.exp (-1)*Real.cos (2*Real.pi*ν):ℝ):ℂ) := by
  apply Complex.ext <;>
    simp only [qnModelValue,Complex.exp_re,Complex.exp_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,Complex.neg_re,
      Complex.neg_im]
  all_goals norm_num
  all_goals ring

theorem qn_model_jump (ν : ℝ) :
    (Real.exp 1:ℂ)*(qnModelValue ν-conj (qnModelValue ν)) =
      Complex.I*((4*Real.cos (2*Real.pi*ν):ℝ):ℂ) := by
  have he : Real.exp 1*Real.exp (-1)=1 := by rw [←Real.exp_add]; norm_num
  apply Complex.ext
  · simp only [qn_model_cartesian,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · simp only [qn_model_cartesian,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    linear_combination (4*Real.cos (2*Real.pi*ν))*he

/-- Finite scalar stability only. The actual bank jump, actual UP envelope
and actual return value will discharge EVERY premise in the physical client. -/
theorem qn_scalar_error {q q0 ε η : ℝ} {U V F : ℂ}
    (hjump : Complex.I*(q:ℂ)*F=(Real.exp 1:ℂ)*(U-conj U))
    (hmodel : (Real.exp 1:ℂ)*(V-conj V)=Complex.I*(q0:ℂ))
    (hU : ‖U-V‖ ≤ ε) (hF : ‖F-1‖ ≤ η) (hsmall : ‖F-1‖ ≤ 1/2)
    (hq0 : |q0| ≤ 4) : |q-q0| ≤ 4*Real.exp 1*ε+8*η := by
  have hl := norm_sub_norm_le (1:ℂ) F
  rw [norm_sub_rev] at hl
  norm_num only [norm_one] at hl
  have hFl : (1/2:ℝ) ≤ ‖F‖ := by linarith
  have he : Complex.I*((q-q0:ℝ):ℂ)*F =
      (Real.exp 1:ℂ)*((U-V)-conj (U-V))+Complex.I*(q0:ℂ)*(1-F) := by
    simp only [map_sub,Complex.ofReal_sub]
    linear_combination hjump+hmodel
  have hdelta : ‖(U-V)-conj (U-V)‖ ≤ 2*ε := by
    have hb := norm_sub_le (U-V) (conj (U-V))
    rw [Complex.norm_conj] at hb
    linarith
  have hsum : ‖(Real.exp 1:ℂ)*((U-V)-conj (U-V))+Complex.I*(q0:ℂ)*(1-F)‖ ≤
      Real.exp 1*(2*ε)+4*η := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hdelta (Real.exp_pos _).le
    · rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
      exact mul_le_mul hq0 hF (norm_nonneg _) (by norm_num)
  have hnorm : ‖Complex.I*((q-q0:ℝ):ℂ)*F‖=|q-q0| * ‖F‖ := by
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hres := hsum
  rw [←he,hnorm] at hres
  have hlow := mul_le_mul_of_nonneg_left hFl (abs_nonneg (q-q0))
  nlinarith only [hres,hlow]

end RWZ.ExteriorCriticalReturn
