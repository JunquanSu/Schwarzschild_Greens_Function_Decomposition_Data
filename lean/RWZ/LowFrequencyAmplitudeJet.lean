import RWZ.LowFrequencyAmplitudeApproach

namespace RWZ
open Polynomial Filter
open scoped Topology

theorem low_frequency_amplitude_complex_first_zero (ell : ℕ) (hell : 1 ≤ ell) :
    (lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval 0 = lowFrequencyActualUPConstant ell := by
  have h := low_frequency_amplitude_complex_ode ell 0
  rw [low_frequency_amplitude_complex_zero] at h
  have hn : (2*(ell:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : ell ≠ 0))
  apply mul_left_cancel₀ hn
  linear_combination -h

theorem low_frequency_amplitude_coeff_one (ell : ℕ) (hell : 1 ≤ ell) :
    (lowFrequencyAmplitudePolynomial ell).coeff 1 = (lowFrequencyAmplitudePolynomial ell).coeff 0 := by
  have h := low_frequency_amplitude_polynomial_eval_ode ell 0
  have hn : (2*(ell:ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : ell ≠ 0))
  have he : (lowFrequencyAmplitudePolynomial ell).derivative.eval 0 =
      (lowFrequencyAmplitudePolynomial ell).eval 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -h
  simpa only [←coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_zero,zero_add,mul_one] using he

noncomputable def lowFrequencyAmplitudeResidualRatio (ell : ℕ) (z : ℂ) : ℂ :=
  ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval z/
    (lowFrequencyAmplitudeComplexPolynomial ell).eval z

theorem low_frequency_amplitude_residual_ratio_derivative_zero (ell : ℕ) (hell : 1 ≤ ell) :
    HasDerivAt (lowFrequencyAmplitudeResidualRatio ell) (2*(ell:ℂ)+1) 0 := by
  let P := (lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)
  let Q := lowFrequencyAmplitudeComplexPolynomial ell
  let c := lowFrequencyActualUPConstant ell
  have hc : c ≠ 0 := by
    unfold c lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hQ : Q.eval 0=c := low_frequency_amplitude_complex_zero ell
  have hQ' : Q.derivative.eval 0=c := low_frequency_amplitude_complex_first_zero ell hell
  have hP : P.eval 0=(3-(ell:ℂ)*((ell:ℂ)+2))*c := by
    simp only [P,←coeff_zero_eq_eval_zero,coeff_map,low_frequency_amplitude_residual_coeff,
      Nat.cast_zero,sub_zero]
    rw [coeff_zero_eq_eval_zero,low_frequency_amplitude_polynomial_zero]
    push_cast
    rfl
  have hP' : P.derivative.eval 0=(3-((ell:ℂ)-1)*((ell:ℂ)+1))*c := by
    simp only [P,←coeff_zero_eq_eval_zero,coeff_derivative,zero_add,Nat.cast_one,one_mul,
      coeff_map,low_frequency_amplitude_residual_coeff]
    rw [low_frequency_amplitude_coeff_one ell hell,coeff_zero_eq_eval_zero,
      low_frequency_amplitude_polynomial_zero]
    push_cast
    dsimp [c,lowFrequencyActualUPConstant]
    ring
  have h := P.hasDerivAt 0 |>.div (Q.hasDerivAt 0) (hQ ▸ hc)
  rw [hP,hP',hQ,hQ'] at h
  convert h using 1
  · apply (eq_div_iff (pow_ne_zero 2 hc)).mpr
    ring

/-- The actual RW comparison residual, expressed with its finite
polynomial quotient. This identity keeps the exact tortoise phase. -/
theorem low_frequency_amplitude_perturbation_ratio (ell : ℕ) (s : ℂ) (X : ℝ) :
    lowFrequencyAmplitudePerturbation ell s X =
      lowFrequencyAmplitudeF (exteriorRho X:ℂ)/(exteriorRho X:ℂ)^3*
        lowFrequencyAmplitudeResidualRatio ell (s*(exteriorRho X:ℂ)) := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  unfold lowFrequencyAmplitudePerturbation lowFrequencyAmplitudeResidualRatio
    lowFrequencyAmplitudeResidualEnvelope lowFrequencyAmplitudeEnvelope
  rw [div_div_div_cancel_right₀ (pow_ne_zero ell hr)]

/-- Exact first parameter jet of the ACTUAL RW residual. This is an ODE
input for Coulomb renormalization, not a low-qN remainder theorem. -/
theorem low_frequency_amplitude_actual_residual_first_jet (ell : ℕ) (hell : 1 ≤ ell) (X : ℝ) :
    HasDerivAt (fun s => lowFrequencyAmplitudePerturbation ell s X)
      ((2*(ell:ℂ)+1)*lowFrequencyAmplitudeF (exteriorRho X:ℂ)/(exteriorRho X:ℂ)^2) 0 := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have hlin : HasDerivAt (fun s : ℂ => s*(exteriorRho X:ℂ)) (exteriorRho X:ℂ) 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).mul_const (exteriorRho X:ℂ)
  have hout : HasDerivAt (lowFrequencyAmplitudeResidualRatio ell) (2*(ell:ℂ)+1)
      ((fun s : ℂ => s*(exteriorRho X:ℂ)) 0) := by
    simpa using low_frequency_amplitude_residual_ratio_derivative_zero ell hell
  have h := (hout.comp 0 hlin).const_mul
    (lowFrequencyAmplitudeF (exteriorRho X:ℂ)/(exteriorRho X:ℂ)^3)
  convert h using 1
  · funext s
    exact low_frequency_amplitude_perturbation_ratio ell s X
  · field_simp [hr]
    ring

end RWZ
