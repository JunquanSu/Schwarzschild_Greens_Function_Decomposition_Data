import RWZ.PolynomialImaginaryConeDerivative

namespace RWZ.PolynomialImaginaryConeDerivative.Controls
open Complex Polynomial

theorem constant_numerator_zero (a : ℂ) : numerator (Polynomial.C a)=0 :=
  numerator_zero_of_degree_zero _ (by simp)

theorem linear_numerator : numerator (X-Polynomial.C 1 : ℂ[X])=Polynomial.C (-1) := by
  unfold numerator
  rw [Polynomial.natDegree_X_sub_C,Polynomial.derivative_X_sub_C]
  simp

theorem quadratic_numerator : numerator ((X-Polynomial.C 1)^2 : ℂ[X])=Polynomial.C 2-Polynomial.C 2*X := by
  have hd : ((X-Polynomial.C 1)^2 : ℂ[X]).natDegree=2 := by
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C]
  unfold numerator
  rw [hd,Polynomial.derivative_pow,Polynomial.derivative_X_sub_C]
  norm_num
  ring

theorem linear_no_imag (y : ℝ) : (X-Polynomial.C 1 : ℂ[X]).eval (Complex.I*(y:ℂ))≠0 := by
  intro hz
  have he := congrArg Complex.re hz
  norm_num at he

theorem constant_decay_bound :
    ∃δ C : ℝ,0<δ ∧0<C ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      ‖(numerator (Polynomial.C (1/1000):ℂ[X])).eval w/(Polynomial.C (1/1000):ℂ[X]).eval w‖≤C/(1+‖w‖) := by
  apply quotient_bound
  · norm_num
  · intro y
    norm_num

theorem linear_decay_bound :
    ∃δ C : ℝ,0<δ ∧0<C ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      ‖(1:ℂ)-w*((X-Polynomial.C 1 : ℂ[X]).derivative.eval w/(X-Polynomial.C 1 : ℂ[X]).eval w)‖≤C/(1+‖w‖) := by
  have hn := degree_corrected_log_derivative_bound (X-Polynomial.C 1 : ℂ[X]) (by
    intro he
    apply linear_no_imag 0
    rw [he]
    simp) linear_no_imag
  simpa only [Polynomial.natDegree_X_sub_C,Nat.cast_one] using hn

theorem repeated_scaled_no_imag (y : ℝ) :
    (Polynomial.C (2*Complex.I)*(X-Polynomial.C 1)^2 : ℂ[X]).eval (Complex.I*(y:ℂ))≠0 := by
  simpa only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] using
    mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ)≠0) Complex.I_ne_zero)
      (pow_ne_zero 2 (linear_no_imag y))

theorem repeated_scaled_decay_bound :
    ∃δ C : ℝ,0<δ ∧0<C ∧∀w : ℂ,|w.re|≤δ*(1+‖w‖) →
      ‖(numerator (Polynomial.C (2*Complex.I)*(X-Polynomial.C 1)^2 : ℂ[X])).eval w/
        (Polynomial.C (2*Complex.I)*(X-Polynomial.C 1)^2 : ℂ[X]).eval w‖≤C/(1+‖w‖) := by
  apply quotient_bound
  · intro he
    apply repeated_scaled_no_imag 0
    rw [he]
    simp
  · exact repeated_scaled_no_imag

theorem constant_mass_zero (a : ℂ) : coefficientMass (numerator (Polynomial.C a))=0 := by
  rw [constant_numerator_zero]
  simp [coefficientMass]

end RWZ.PolynomialImaginaryConeDerivative.Controls
