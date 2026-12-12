import RWZ.PolynomialImaginaryConeBound

namespace RWZ.PolynomialImaginaryConeBound.Controls
open Complex Polynomial

theorem root_scale_one : rootScale (1:ℂ)=1/8 := by norm_num [rootScale]

theorem imaginary_scale_zero : rootScale Complex.I=0 := by norm_num [rootScale]

theorem linear_no_imag (y : ℝ) : (X-C 1 : ℂ[X]).eval (Complex.I*(y:ℂ))≠0 := by
  intro hz
  have he := congrArg Complex.re hz
  norm_num at he

theorem linear_nonzero : (X-C 1 : ℂ[X])≠0 := by
  intro he
  apply linear_no_imag 0
  rw [he]
  simp

theorem linear_lower_bound :
    ∃δ c : ℝ,0<δ ∧0<c ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      c*(1+‖w‖)^(X-C 1 : ℂ[X]).natDegree≤‖(X-C 1 : ℂ[X]).eval w‖ :=
  polynomial_lower_bound _ linear_nonzero linear_no_imag

theorem constant_coefficient (a : ℂ) : lowerCoefficient (C a)=‖a‖ := by
  simp [lowerCoefficient,factorProduct]

theorem constant_lower_bound :
    ∃δ c : ℝ,0<δ ∧0<c ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      c*(1+‖w‖)^(C (1/1000) : ℂ[X]).natDegree≤‖(C (1/1000) : ℂ[X]).eval w‖ := by
  apply polynomial_lower_bound
  · norm_num
  · intro y
    norm_num

theorem repeated_scaled_no_imag (y : ℝ) :
    (C (2*Complex.I)*(X-C 1)^2 : ℂ[X]).eval (Complex.I*(y:ℂ))≠0 := by
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] using
    mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) Complex.I_ne_zero)
      (pow_ne_zero 2 (linear_no_imag y))

theorem repeated_scaled_lower_bound :
    ∃δ c : ℝ,0<δ ∧0<c ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      c*(1+‖w‖)^(C (2*Complex.I)*(X-C 1)^2 : ℂ[X]).natDegree≤
        ‖(C (2*Complex.I)*(X-C 1)^2 : ℂ[X]).eval w‖ := by
  apply polynomial_lower_bound
  · intro he
    apply repeated_scaled_no_imag 0
    rw [he]
    simp
  · exact repeated_scaled_no_imag

theorem missing_leading_factor_rejected :
    ¬((1/8:ℝ)≤‖(1/1000:ℂ)*((0:ℂ)-1)‖) := by norm_num

theorem root_outside_wide_cone :
    (|(1:ℂ).re|≤(1/2:ℝ)*(1+‖(1:ℂ)‖)) ∧
      ¬((1/8:ℝ)*(1+‖(1:ℂ)‖)≤‖(1:ℂ)-1‖) := by norm_num

end RWZ.PolynomialImaginaryConeBound.Controls
