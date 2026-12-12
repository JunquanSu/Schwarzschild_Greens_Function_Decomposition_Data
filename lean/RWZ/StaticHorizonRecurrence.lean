import Mathlib.Analysis.Calculus.Deriv.Polynomial
import RWZ.StaticHorizonBoundary

namespace RWZ
open Polynomial Finset
set_option maxHeartbeats 1500000

/-- d=ell-2. The recurrence is derived from the exact cleared static ODE
in u=rho-1, not from a static matching premise. -/
noncomputable def staticHorizonCoeff (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => (((d:ℝ)-n)*((d:ℝ)+5+n)/(n+1)^2)*staticHorizonCoeff d n

theorem static_horizon_coeff_zero (d : ℕ) : staticHorizonCoeff d 0 = 1 := rfl

theorem static_horizon_coeff_step (d n : ℕ) :
    ((n:ℝ)+1)^2*staticHorizonCoeff d (n+1) =
      ((d:ℝ)-n)*((d:ℝ)+5+n)*staticHorizonCoeff d n := by
  rw [staticHorizonCoeff]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp

theorem static_horizon_coeff_tail (d n : ℕ) (hn : d < n) : staticHorizonCoeff d n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [staticHorizonCoeff]
    by_cases he : d = n
    · simp [he]
    · rw [ih (by omega),mul_zero]

theorem static_horizon_coeff_pos (d n : ℕ) (hn : n ≤ d) : 0 < staticHorizonCoeff d n := by
  induction n with
  | zero => norm_num [staticHorizonCoeff]
  | succ n ih =>
    rw [staticHorizonCoeff]
    have hnd : (n:ℝ) < (d:ℝ) := by exact_mod_cast (show n < d by omega)
    have hp := ih (by omega)
    exact mul_pos (div_pos (mul_pos (sub_pos.mpr hnd) (by positivity)) (by positivity)) hp

theorem static_horizon_coeff_nonneg (d n : ℕ) : 0 ≤ staticHorizonCoeff d n := by
  by_cases hn : n ≤ d
  · exact (static_horizon_coeff_pos d n hn).le
  · rw [static_horizon_coeff_tail d n (by omega)]

noncomputable def staticHorizonAux (d : ℕ) : ℝ[X] :=
  ∑ m ∈ range (d+1), C (staticHorizonCoeff d m)*X^m

theorem static_horizon_aux_coeff (d n : ℕ) : (staticHorizonAux d).coeff n = staticHorizonCoeff d n := by
  classical
  simp only [staticHorizonAux,finset_sum_coeff,coeff_C_mul_X_pow]
  by_cases hn : n < d+1
  · simp [hn]
  · simp [hn,static_horizon_coeff_tail d n (by omega)]

theorem static_horizon_aux_unit (d : ℕ) : (staticHorizonAux d).eval 0 = 1 := by
  rw [←coeff_zero_eq_eval_zero,static_horizon_aux_coeff,static_horizon_coeff_zero]

theorem static_horizon_aux_pos (d : ℕ) (u : ℝ) (hu : 0 ≤ u) : 0 < (staticHorizonAux d).eval u := by
  have h := single_le_sum (fun m (_ : m ∈ range (d+1)) =>
    mul_nonneg (static_horizon_coeff_nonneg d m) (pow_nonneg hu m))
    (show 0 ∈ range (d+1) by simp)
  have he : (staticHorizonAux d).eval u = ∑ m ∈ range (d+1), staticHorizonCoeff d m*u^m := by
    simp [staticHorizonAux,eval_finset_sum]
  rw [he]
  simp only [static_horizon_coeff_zero,pow_zero,mul_one] at h
  exact lt_of_lt_of_le zero_lt_one h

noncomputable def staticHorizonTheta (P : ℝ[X]) : ℝ[X] := X*P.derivative

theorem static_horizon_theta_coeff (P : ℝ[X]) (n : ℕ) :
    (staticHorizonTheta P).coeff n = (n:ℝ)*P.coeff n := by
  cases n with
  | zero => simp [staticHorizonTheta]
  | succ n => simp [staticHorizonTheta,coeff_X_mul,coeff_derivative,Nat.cast_add]; ring

theorem static_horizon_aux_operator (d : ℕ) :
    staticHorizonTheta (staticHorizonTheta (staticHorizonAux d))+
      (staticHorizonTheta (staticHorizonAux d)).derivative+
      C 5*staticHorizonTheta (staticHorizonAux d)-C ((d:ℝ)*((d:ℝ)+5))*staticHorizonAux d = 0 := by
  ext n
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_zero,static_horizon_theta_coeff,
    coeff_derivative,static_horizon_aux_coeff,Nat.cast_add,Nat.cast_one]
  have h := static_horizon_coeff_step d n
  linear_combination h

/-- Exact finite polynomial static equation in the horizon coordinate u. -/
theorem static_horizon_aux_ode (d : ℕ) (u : ℝ) :
    u*(u+1)*(staticHorizonAux d).derivative.derivative.eval u+
      (6*u+1)*(staticHorizonAux d).derivative.eval u-
      (d:ℝ)*((d:ℝ)+5)*(staticHorizonAux d).eval u = 0 := by
  have h := congrArg (Polynomial.eval u) (static_horizon_aux_operator d)
  simp [staticHorizonTheta,derivative_mul] at h
  linear_combination h

end RWZ
