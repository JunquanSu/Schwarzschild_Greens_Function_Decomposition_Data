import RWZ.PolynomialImaginaryConeBound

namespace RWZ.PolynomialImaginaryConeDerivative
open Complex Polynomial

noncomputable def numerator (P : ℂ[X]) : ℂ[X] :=
  C (P.natDegree:ℂ)*P-X*P.derivative

/-- Every finite coefficient is explicit; the top coefficient cancels. -/
theorem numerator_coeff (P : ℂ[X]) (j : ℕ) :
    (numerator P).coeff j=((P.natDegree:ℂ)-(j:ℂ))*P.coeff j := by
  cases j with
  | zero => simp [numerator]
  | succ j =>
    simp only [numerator,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    ring

theorem numerator_zero_of_degree_zero (P : ℂ[X]) (hn : P.natDegree=0) :
    numerator P=0 := by
  simp [numerator,hn,Polynomial.derivative_of_natDegree_zero hn]

/-- The degree drop is unconditional, including the totalized natDegree0
of the zero polynomial. The preceding theorem separately handles n=0. -/
theorem numerator_degree (P : ℂ[X]) : (numerator P).natDegree≤P.natDegree-1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [numerator_coeff]
  by_cases he : j=P.natDegree
  · subst j
    simp
  · have hn : P.natDegree<j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn,mul_zero]

theorem numerator_eval (P : ℂ[X]) (w : ℂ) :
    (numerator P).eval w=(P.natDegree:ℂ)*P.eval w-w*P.derivative.eval w := by
  simp [numerator]

theorem quotient_identity (P : ℂ[X]) (w : ℂ) (hp : P.eval w≠0) :
    (numerator P).eval w/P.eval w=(P.natDegree:ℂ)-w*(P.derivative.eval w/P.eval w) := by
  rw [numerator_eval]
  field_simp [hp]

end RWZ.PolynomialImaginaryConeDerivative
