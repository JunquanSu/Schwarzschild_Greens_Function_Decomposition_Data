import RWZ.LowFrequencyActualUP

/-! Exact spherical modified-Bessel reference, independent of physical UP.
The raising operator produces a finite polynomial for every natural ell.
No matching or actual Jost amplitude is a premise or conclusion here. -/
namespace RWZ
open Polynomial

noncomputable def lowFrequencyAmplitudeRaise (ell : ℕ) (P : ℝ[X]) : ℝ[X] :=
  (X+C (2*(ell:ℝ)+1))*P-X*P.derivative

noncomputable def lowFrequencyAmplitudePolynomial : ℕ → ℝ[X]
  | 0 => 1
  | ell+1 => lowFrequencyAmplitudeRaise ell (lowFrequencyAmplitudePolynomial ell)

noncomputable def lowFrequencyAmplitudeOperator (ell : ℕ) (P : ℝ[X]) : ℝ[X] :=
  X*P.derivative.derivative-C 2*(X+C (ell:ℝ))*P.derivative+C (2*(ell:ℝ))*P

theorem low_frequency_amplitude_operator_raise (ell : ℕ) (P : ℝ[X]) :
    lowFrequencyAmplitudeOperator (ell+1) (lowFrequencyAmplitudeRaise ell P) =
      (X+C (2*(ell:ℝ)+2))*lowFrequencyAmplitudeOperator ell P-
        X*(lowFrequencyAmplitudeOperator ell P).derivative := by
  simp [lowFrequencyAmplitudeOperator,lowFrequencyAmplitudeRaise,derivative_mul,
    derivative_sub,derivative_add,derivative_C,derivative_X,C_add,C_mul,map_ofNat]
  ring

theorem low_frequency_amplitude_polynomial_ode (ell : ℕ) :
    lowFrequencyAmplitudeOperator ell (lowFrequencyAmplitudePolynomial ell) = 0 := by
  induction ell with
  | zero => simp [lowFrequencyAmplitudePolynomial,lowFrequencyAmplitudeOperator]
  | succ ell ih =>
    rw [lowFrequencyAmplitudePolynomial,low_frequency_amplitude_operator_raise,ih]
    simp

theorem low_frequency_amplitude_polynomial_zero (ell : ℕ) :
    (lowFrequencyAmplitudePolynomial ell).eval 0 =
      (Nat.doubleFactorial (2*ell-1):ℝ) := by
  induction ell with
  | zero => norm_num [lowFrequencyAmplitudePolynomial,Nat.doubleFactorial]
  | succ ell ih =>
    have hn : 2*(ell+1)-1 = 2*ell+1 := by omega
    rw [lowFrequencyAmplitudePolynomial]
    simp only [lowFrequencyAmplitudeRaise,eval_sub,eval_mul,eval_add,eval_X,eval_C,
      zero_add,zero_mul,sub_zero,ih,hn,Nat.doubleFactorial_add_one]
    push_cast
    ring

/-- Exact radial polynomial ODE for exp(-z) z^(-ell) Q_ell(z). -/
theorem low_frequency_amplitude_polynomial_eval_ode (ell : ℕ) (z : ℝ) :
    z*(lowFrequencyAmplitudePolynomial ell).derivative.derivative.eval z-
      2*(z+(ell:ℝ))*(lowFrequencyAmplitudePolynomial ell).derivative.eval z+
      (2*(ell:ℝ))*(lowFrequencyAmplitudePolynomial ell).eval z = 0 := by
  have h := congrArg (Polynomial.eval z) (low_frequency_amplitude_polynomial_ode ell)
  simpa only [lowFrequencyAmplitudeOperator,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_zero] using h

theorem low_frequency_amplitude_polynomial_ell1 :
    lowFrequencyAmplitudePolynomial 1 = X+1 := by
  norm_num [lowFrequencyAmplitudePolynomial,lowFrequencyAmplitudeRaise]

theorem low_frequency_amplitude_polynomial_ell2 :
    lowFrequencyAmplitudePolynomial 2 = X^2+3*X+3 := by
  rw [lowFrequencyAmplitudePolynomial,low_frequency_amplitude_polynomial_ell1]
  norm_num [lowFrequencyAmplitudeRaise,map_ofNat]
  ring

theorem low_frequency_amplitude_polynomial_ell3 :
    lowFrequencyAmplitudePolynomial 3 = X^3+6*X^2+15*X+15 := by
  rw [lowFrequencyAmplitudePolynomial,low_frequency_amplitude_polynomial_ell2]
  norm_num [lowFrequencyAmplitudeRaise,derivative_pow,map_ofNat]
  ring

/-- Exact ascending coefficient recursion, including the terminating tail. -/
theorem low_frequency_amplitude_coeff_succ (ell n : ℕ) :
    (lowFrequencyAmplitudePolynomial (ell+1)).coeff (n+1) =
      (lowFrequencyAmplitudePolynomial ell).coeff n+
        (2*(ell:ℝ)+1-((n:ℝ)+1))*(lowFrequencyAmplitudePolynomial ell).coeff (n+1) := by
  simp only [lowFrequencyAmplitudePolynomial,lowFrequencyAmplitudeRaise,add_mul,
    coeff_sub,coeff_add,coeff_X_mul,coeff_C_mul,coeff_derivative]
  ring

theorem low_frequency_amplitude_coeff_tail (ell n : ℕ) (hn : ell < n) :
    (lowFrequencyAmplitudePolynomial ell).coeff n = 0 := by
  induction ell generalizing n with
  | zero =>
    rw [lowFrequencyAmplitudePolynomial]
    exact coeff_eq_zero_of_natDegree_lt (by simpa using hn)
  | succ ell ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [low_frequency_amplitude_coeff_succ,ih n (by omega),ih (n+1) (by omega)]
      ring

theorem low_frequency_amplitude_coeff_top (ell : ℕ) :
    (lowFrequencyAmplitudePolynomial ell).coeff ell = 1 := by
  induction ell with
  | zero => simp [lowFrequencyAmplitudePolynomial]
  | succ ell ih =>
    rw [low_frequency_amplitude_coeff_succ,ih,low_frequency_amplitude_coeff_tail ell (ell+1) (by omega)]
    ring

theorem low_frequency_amplitude_polynomial_degree (ell : ℕ) :
    (lowFrequencyAmplitudePolynomial ell).natDegree = ell := by
  apply le_antisymm
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => low_frequency_amplitude_coeff_tail ell n hn)
  · exact le_natDegree_of_ne_zero (by rw [low_frequency_amplitude_coeff_top]; norm_num)

theorem low_frequency_amplitude_polynomial_monic (ell : ℕ) :
    (lowFrequencyAmplitudePolynomial ell).Monic := by
  change (lowFrequencyAmplitudePolynomial ell).leadingCoeff = 1
  rw [←coeff_natDegree,low_frequency_amplitude_polynomial_degree,low_frequency_amplitude_coeff_top]

theorem low_frequency_amplitude_coeff_nonneg (ell n : ℕ) :
    0 ≤ (lowFrequencyAmplitudePolynomial ell).coeff n := by
  induction ell generalizing n with
  | zero =>
    cases n with
    | zero => norm_num [lowFrequencyAmplitudePolynomial]
    | succ n => rw [low_frequency_amplitude_coeff_tail 0 (n+1) (by omega)]
  | succ ell ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_eval_zero,low_frequency_amplitude_polynomial_zero]
      positivity
    | succ n =>
      by_cases hn : ell < n
      · rw [low_frequency_amplitude_coeff_tail (ell+1) (n+1) (by omega)]
      · rw [low_frequency_amplitude_coeff_succ]
        have hb : (n:ℝ) ≤ (ell:ℝ) := by exact_mod_cast (le_of_not_gt hn)
        exact add_nonneg (ih n) (mul_nonneg (by nlinarith) (ih (n+1)))

end RWZ
