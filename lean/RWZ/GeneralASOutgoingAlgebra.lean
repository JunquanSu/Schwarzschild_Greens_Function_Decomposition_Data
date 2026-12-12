import RWZ.GeneralASPrimitive

namespace RWZ
open Polynomial Finset

noncomputable def asExpCoefficient (v : ℝ) (j : ℕ) : ℝ := (-v)^j/(j.factorial:ℝ)
noncomputable def asExpTrunc (v : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n+1), C (asExpCoefficient v j)*X^j

theorem as_exp_trunc_zero (v : ℝ) (n : ℕ) : (asExpTrunc v n).eval 0=1 := by
  induction n with
  | zero => simp [asExpTrunc,asExpCoefficient]
  | succ n ih =>
    have hs : asExpTrunc v (n+1)=asExpTrunc v n+C (asExpCoefficient v (n+1))*X^(n+1) := by
      simp only [asExpTrunc,sum_range_succ]
    simp [hs,ih]

theorem as_exp_coefficient_cancel (v : ℝ) (j : ℕ) :
    v*asExpCoefficient v j+asExpCoefficient v (j+1)*(j+1:ℕ) = 0 := by
  have hf : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hj : ((j+1:ℕ):ℝ) ≠ 0 := by positivity
  simp only [asExpCoefficient,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp
  <;> ring

theorem as_exp_trunc_identity (v : ℝ) (n : ℕ) :
    derivative (asExpTrunc v n)+C v*asExpTrunc v n =
      C (v*asExpCoefficient v n)*X^n := by
  induction n with
  | zero => simp [asExpTrunc,asExpCoefficient]
  | succ n ih =>
    have hs : asExpTrunc v (n+1)=asExpTrunc v n+C (asExpCoefficient v (n+1))*X^(n+1) := by
      simp only [asExpTrunc,sum_range_succ]
    rw [hs,derivative_add,derivative_C_mul,derivative_X_pow,mul_add]
    have hc : C (v*asExpCoefficient v n)+C (asExpCoefficient v (n+1))*C ((n+1:ℕ):ℝ) = (0:ℝ[X]) := by
      rw [← C_mul,← C_add,as_exp_coefficient_cancel,C_0]
    simp only [Nat.add_sub_cancel,map_mul] at ih ⊢
    simp only [map_mul] at hc
    linear_combination ih+hc*X^n

/-- Polynomial first-order operator for K=(rho-a)*exp(-N*rho)*Omega. -/
noncomputable def asKOperator (v c : ℝ) (K : ℝ[X]) : ℝ[X] :=
  (X+C c)*derivative K+(C v*(X+C c)-1)*K

theorem as_k_operator_kernel {v c : ℝ} (hv : v ≠ 0) (K : ℝ[X])
    (h : asKOperator v c K=0) : K=0 := by
  by_contra hK
  let m := K.natDegree
  have h1 : K.coeff (m+1)=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [m]; omega)
  have h2 : K.coeff (m+2)=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [m]; omega)
  have he := congrArg (fun P : ℝ[X] => P.coeff (m+1)) h
  have ht : asKOperator v c K =
      X*derivative K+C c*derivative K+C v*(X*K)+C (v*c-1)*K := by
    simp only [asKOperator,map_sub,map_mul,C_1]
    ring
  rw [ht] at he
  simp only [coeff_add,coeff_C_mul,coeff_X_mul,coeff_derivative,h1,h2,coeff_zero,
    mul_zero,zero_add,add_zero] at he
  have hm : K.coeff m ≠ 0 := by simpa [m,coeff_natDegree] using leadingCoeff_ne_zero.mpr hK
  exact (mul_ne_zero hv hm) (by simpa using he)

theorem as_k_operator_injective {v c : ℝ} (hv : v ≠ 0) (P Q : ℝ[X])
    (h : asKOperator v c P=asKOperator v c Q) : P=Q := by
  apply sub_eq_zero.mp
  apply as_k_operator_kernel (c := c) hv
  dsimp [asKOperator] at h ⊢
  rw [derivative_sub]
  linear_combination h

end RWZ
