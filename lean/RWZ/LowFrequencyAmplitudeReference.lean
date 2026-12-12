import RWZ.LowFrequencyAmplitudePolynomial

namespace RWZ
open Polynomial Filter
open scoped Topology

noncomputable def lowFrequencyAmplitudeComplexPolynomial (ell : ℕ) : ℂ[X] :=
  (lowFrequencyAmplitudePolynomial ell).map (algebraMap ℝ ℂ)

theorem low_frequency_amplitude_complex_ode (ell : ℕ) (z : ℂ) :
    z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval z-
      2*(z+(ell:ℂ))*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z+
      (2*(ell:ℂ))*(lowFrequencyAmplitudeComplexPolynomial ell).eval z = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℝ ℂ))
    (low_frequency_amplitude_polynomial_ode ell)
  have he := congrArg (Polynomial.eval z) h
  simpa [lowFrequencyAmplitudeOperator,lowFrequencyAmplitudeComplexPolynomial,
    ←derivative_map] using he

theorem low_frequency_amplitude_complex_zero (ell : ℕ) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval 0 = lowFrequencyActualUPConstant ell := by
  have h := congrArg (fun x : ℝ => (x:ℂ)) (low_frequency_amplitude_polynomial_zero ell)
  simpa [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyActualUPConstant] using h

noncomputable def lowFrequencyAmplitudeEnvelope (ell : ℕ) (s r : ℂ) : ℂ :=
  (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r)/r^ell

noncomputable def lowFrequencyAmplitudeEnvelopeFirst (ell : ℕ) (s r : ℂ) : ℂ :=
  (s*r*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (s*r)-
    (ell:ℂ)*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r))/r^(ell+1)

noncomputable def lowFrequencyAmplitudeEnvelopeSecond (ell : ℕ) (s r : ℂ) : ℂ :=
  (s^2*r^2*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval (s*r)-
    2*(ell:ℂ)*s*r*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (s*r)+
    (ell:ℂ)*((ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r))/r^(ell+2)

theorem low_frequency_amplitude_inverse_power_derivative (ell : ℕ) {r : ℂ} (hr : r ≠ 0) :
    HasDerivAt (fun z : ℂ => 1/z^ell) (-((ell:ℂ)/r^(ell+1))) r := by
  induction ell with
  | zero => simpa using (hasDerivAt_const r (1:ℂ))
  | succ ell ih =>
    have h := ih.div (hasDerivAt_id r) hr
    convert h using 1
    · funext z
      simp [pow_succ,div_div,div_eq_mul_inv,mul_comm]
    · push_cast
      field_simp [hr,pow_succ]
      ring

theorem low_frequency_amplitude_envelope_derivative (ell : ℕ) (s : ℂ)
    {r : ℂ} (hr : r ≠ 0) :
    HasDerivAt (lowFrequencyAmplitudeEnvelope ell s)
      (lowFrequencyAmplitudeEnvelopeFirst ell s r) r := by
  have hQ := ((lowFrequencyAmplitudeComplexPolynomial ell).hasDerivAt (s*r)).comp r
    ((hasDerivAt_id r).const_mul s)
  have h := (low_frequency_amplitude_inverse_power_derivative ell hr).mul hQ
  convert h using 1
  · funext z
    simp [lowFrequencyAmplitudeEnvelope,div_eq_mul_inv,mul_comm]
  · dsimp [lowFrequencyAmplitudeEnvelopeFirst]
    field_simp [hr,pow_succ]
    ring

theorem low_frequency_amplitude_envelope_second_derivative (ell : ℕ) (s : ℂ)
    {r : ℂ} (hr : r ≠ 0) :
    HasDerivAt (lowFrequencyAmplitudeEnvelopeFirst ell s)
      (lowFrequencyAmplitudeEnvelopeSecond ell s r) r := by
  let Q := lowFrequencyAmplitudeComplexPolynomial ell
  have hQ := (Q.hasDerivAt (s*r)).comp r ((hasDerivAt_id r).const_mul s)
  have hP := (Q.derivative.hasDerivAt (s*r)).comp r ((hasDerivAt_id r).const_mul s)
  have hN := ((((hasDerivAt_id r).const_mul s).mul hP).sub (hQ.const_mul (ell:ℂ)))
  have h := (low_frequency_amplitude_inverse_power_derivative (ell+1) hr).mul hN
  convert h using 1
  · funext z
    simp [lowFrequencyAmplitudeEnvelopeFirst,Q,div_eq_mul_inv,mul_comm]
  · dsimp [lowFrequencyAmplitudeEnvelopeSecond,Q]
    push_cast
    field_simp [hr,pow_succ,pow_add]
    ring

/-- Exact flat centrifugal equation; the reference is still distinct from physical UP. -/
theorem low_frequency_amplitude_envelope_flat_ode (ell : ℕ) (s : ℂ)
    {r : ℂ} (hr : r ≠ 0) :
    lowFrequencyAmplitudeEnvelopeSecond ell s r-2*s*lowFrequencyAmplitudeEnvelopeFirst ell s r-
      ((ell:ℂ)*((ell:ℂ)+1)/r^2)*lowFrequencyAmplitudeEnvelope ell s r = 0 := by
  have h := low_frequency_amplitude_complex_ode ell (s*r)
  calc
    _ = (s*r)*(r*s*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval (s*r)-
      2*(s*r+(ell:ℂ))*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (s*r)+
      2*(ell:ℂ)*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r))/r^(ell+2) := by
      dsimp [lowFrequencyAmplitudeEnvelopeSecond,lowFrequencyAmplitudeEnvelopeFirst,
        lowFrequencyAmplitudeEnvelope]
      rw [show r^(ell+1) = r^ell*r by rw [pow_succ],
        show r^(ell+2) = r^ell*r^2 by rw [pow_add]]
      generalize hd : r^ell = d
      have hd0 : d ≠ 0 := hd ▸ pow_ne_zero ell hr
      field_simp [hr,hd0]
      ring
    _ = 0 := by rw [mul_comm r s,h]; ring

noncomputable def lowFrequencyAmplitudeReference (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (-s*(X:ℂ))*lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ)

noncomputable def lowFrequencyAmplitudeReferenceFirst (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  Complex.exp (-s*(X:ℂ))*(((exteriorRho X-1)/exteriorRho X:ℝ)*
    lowFrequencyAmplitudeEnvelopeFirst ell s (exteriorRho X:ℂ)-
      s*lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ))

theorem low_frequency_amplitude_reference_derivative (ell : ℕ) (s : ℂ) (X : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeReference ell s)
      (lowFrequencyAmplitudeReferenceFirst ell s X) X := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have hy := (low_frequency_amplitude_envelope_derivative ell s hr).comp X
    (exterior_rho_derivative X).ofReal_comp
  have h := (complex_horizon_exp_derivative (-s) X).mul hy
  convert h using 1
  dsimp [lowFrequencyAmplitudeReferenceFirst]
  ring

end RWZ
