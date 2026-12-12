import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite inverse of D+v. No integration or matching assumption. -/
namespace RWZ
open Polynomial Finset

noncomputable def asInverseWeight (v : ℝ) (j : ℕ) : ℝ := (-v⁻¹)^j*v⁻¹

noncomputable def asFiniteInverse (v : ℝ) (n : ℕ) (Q : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (n+1), C (asInverseWeight v j)*(derivative^[j] Q)

theorem as_inverse_weight_explicit (v : ℝ) (j : ℕ) :
    asInverseWeight v j = (-1:ℝ)^j/v^(j+1) := by
  unfold asInverseWeight
  rw [neg_pow,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem as_inverse_weight_cancel {v : ℝ} (hv : v ≠ 0) (j : ℕ) :
    asInverseWeight v j+v*asInverseWeight v (j+1) = 0 := by
  simp only [asInverseWeight,pow_succ]
  field_simp
  ring

theorem as_finite_inverse_remainder {v : ℝ} (hv : v ≠ 0)
    (n : ℕ) (Q : ℝ[X]) :
    derivative (asFiniteInverse v n Q)+C v*asFiniteInverse v n Q =
      Q+C (asInverseWeight v n)*(derivative^[n+1] Q) := by
  induction n with
  | zero =>
    simp only [asFiniteInverse,zero_add,sum_range_one,asInverseWeight,pow_zero,
      one_mul,Function.iterate_zero_apply,derivative_C_mul,Function.iterate_one]
    rw [← mul_assoc,← C_mul,mul_inv_cancel₀ hv,C_1,one_mul,add_comm]
  | succ n ih =>
    have hs : asFiniteInverse v (n+1) Q = asFiniteInverse v n Q+
        C (asInverseWeight v (n+1))*(derivative^[n+1] Q) := by
      simp only [asFiniteInverse,show n+1+1 = (n+1)+1 by omega,sum_range_succ]
    rw [hs,derivative_add,derivative_C_mul,mul_add]
    have ht : derivative (derivative^[n+1] Q) = derivative^[n+1+1] Q :=
      (Function.iterate_succ_apply' derivative (n+1) Q).symm
    rw [ht]
    have hc : C (asInverseWeight v n)+C v*C (asInverseWeight v (n+1)) = (0:ℝ[X]) := by
      rw [← C_mul,← C_add,as_inverse_weight_cancel hv,C_0]
    linear_combination ih+hc*(derivative^[n+1] Q)

theorem as_finite_inverse_identity {v : ℝ} (hv : v ≠ 0)
    (n : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree ≤ n) :
    derivative (asFiniteInverse v n Q)+C v*asFiniteInverse v n Q = Q := by
  rw [as_finite_inverse_remainder hv,iterate_derivative_eq_zero (by omega),mul_zero,add_zero]

end RWZ
