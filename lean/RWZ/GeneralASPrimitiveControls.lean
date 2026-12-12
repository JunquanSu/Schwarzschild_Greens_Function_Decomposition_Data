import RWZ.GeneralASPrimitive

namespace RWZ
open Polynomial Finset

theorem as_control_zero (v : ℝ) (n : ℕ) : asFiniteInverse v n 0 = 0 := by
  simp [asFiniteInverse,iterate_derivative_zero]

theorem as_control_quadratic :
    asFiniteInverse 2 2 (X^2) = C (1/2:ℝ)*X^2-C (1/2:ℝ)*X+C (1/4:ℝ) := by
  have h1 : C (1/2:ℝ)^2*C 2 = (C (1/2:ℝ):ℝ[X]) := by
    rw [← C_pow,← C_mul]; norm_num
  have h2 : C (1/2:ℝ)^3*C 2 = (C (1/4:ℝ):ℝ[X]) := by
    rw [← C_pow,← C_mul]; norm_num
  calc
    _ = C (1/2:ℝ)*X^2-(C (1/2:ℝ)^2*C 2)*X+C (1/2:ℝ)^3*C 2 := by
      norm_num [asFiniteInverse,asInverseWeight,sum_range_succ,Function.iterate_succ_apply,
        derivative_pow,derivative_mul,derivative_add,derivative_sub,derivative_C_mul]
      <;> ring
    _ = _ := by rw [h1,h2]

theorem as_control_quadratic_inverse :
    derivative (asFiniteInverse 2 2 (X^2))+C 2*asFiniteInverse 2 2 (X^2) = X^2 :=
  as_finite_inverse_identity (by norm_num) _ _ (by simp)

theorem as_control_RW2_index : removableASIndex 2 = 8 := by decide
theorem as_control_RW3_index : removableASIndex 3 = 40 := by decide
theorem as_control_RW4_index : removableASIndex 4 = 120 := by decide
theorem as_control_RW2_pole : asPole 6 = -(3/4:ℝ) := by norm_num [asPole]

theorem as_control_RW2_constant : (asNumerator 8).eval (asPole 6) = (22235661/1048576:ℝ) := by
  norm_num [asNumerator,asPole]

theorem as_control_RW2_first : (derivative (asNumerator 8)).eval (asPole 6) = -(22235661/131072:ℝ) := by
  rw [as_numerator_derivative 8 (by omega)]
  norm_num [asPole]

theorem as_control_RW2_residue :
    (derivative (asNumerator 8)).eval (asPole 6)+8*(asNumerator 8).eval (asPole 6) = 0 :=
  as_vanished_residue (by norm_num) _ (by omega) (by norm_num)

theorem as_control_wrong_half_index :
    (derivative (asNumerator 8)).eval (asPole 6)+4*(asNumerator 8).eval (asPole 6) ≠ 0 := by
  rw [as_control_RW2_first,as_control_RW2_constant]
  norm_num

theorem as_control_wrong_sign :
    (derivative (asNumerator 8)).eval (asPole 6)-8*(asNumerator 8).eval (asPole 6) ≠ 0 := by
  rw [as_control_RW2_first,as_control_RW2_constant]
  norm_num

theorem as_control_scalar_pole :
    (2:ℝ)*(0-1/4^2/3)+(0-(-1/4^2)/3^2) = -5/(4^2*3^2) := by norm_num

theorem as_control_wrong_pole_sign :
    (2:ℝ)*(0+1/4^2/3)+(0-(1/4^2)/3^2) ≠ -5/(4^2*3^2) := by norm_num

theorem as_control_RW2_quadrature (X : ℝ) :
    chIntegral 6 X = asOmega 6 8 (exteriorRho X)-asOmega 6 8 1 :=
  as_actual_quadrature (by norm_num) _ (by omega) (by norm_num) X

theorem as_control_RW3_quadrature (X : ℝ) :
    chIntegral 12 X = asOmega 12 40 (exteriorRho X)-asOmega 12 40 1 :=
  as_actual_quadrature (by norm_num) _ (by omega) (by norm_num) X

end RWZ
