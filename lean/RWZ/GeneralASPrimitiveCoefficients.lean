import RWZ.GeneralASPrimitiveCentered

namespace RWZ
open Polynomial Finset

theorem as_centered_numerator (N : ℕ) (a : ℝ) :
    taylor a (asNumerator N) = (X+C (a-1))^(N-1)*(X+C a)^3 := by
  simp only [asNumerator,taylor_apply,mul_comp,pow_comp,sub_comp,X_comp,one_comp]
  congr 2
  rw [map_sub,C_1]
  ring

/-- Every input p_j is a closed finite binomial convolution. Nat subtraction
is truncated; choose=0 supplies every out-of-range coefficient. -/
theorem as_centered_coeff_explicit (N : ℕ) (a : ℝ) (j : ℕ) :
    (taylor a (asNumerator N)).coeff j =
      ∑ uv ∈ antidiagonal j,
        ((a-1)^(N-1-uv.1)*((N-1).choose uv.1:ℝ))*
          (a^(3-uv.2)*((3:ℕ).choose uv.2:ℝ)) := by
  rw [as_centered_numerator,coeff_mul]
  simp only [coeff_X_add_C_pow]

/-- A coefficient formula involving only finite sums, powers and falling
factorials; no recurrence has to be solved by the consumer. -/
theorem as_inverse_coeff_explicit (v : ℝ) (n : ℕ) (Q : ℝ[X]) (m : ℕ) :
    (asFiniteInverse v n Q).coeff m =
      ∑ j ∈ range (n+1), asInverseWeight v j*
        ((m+j).descFactorial j:ℝ)*Q.coeff (m+j) := by
  simp only [asFiniteInverse,finset_sum_coeff,coeff_C_mul,coeff_iterate_derivative,
    nsmul_eq_mul,Nat.cast_id,mul_assoc]

/-- Fully expanded finite inputs of the primitive's polynomial factor. -/
theorem as_primitive_coeff_explicit (N : ℕ) (a b : ℝ) (m : ℕ) :
    (asFiniteInverse (N:ℝ) N (asCenteredTail (asNumerator N) a b)).coeff m =
      ∑ j ∈ range (N+1), asInverseWeight (N:ℝ) j*((m+j).descFactorial j:ℝ)*
        ((b^2)⁻¹*∑ uv ∈ antidiagonal (m+j+2),
          ((a-1)^(N-1-uv.1)*((N-1).choose uv.1:ℝ))*
            (a^(3-uv.2)*((3:ℕ).choose uv.2:ℝ))) := by
  rw [as_inverse_coeff_explicit]
  apply Finset.sum_congr rfl
  intro j _
  rw [as_centered_tail_coeff,as_centered_coeff_explicit]

end RWZ
