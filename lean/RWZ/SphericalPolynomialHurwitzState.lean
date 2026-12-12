import RWZ.LowFrequencyAmplitudeReference

namespace RWZ.SphericalPolynomialHurwitz
open Complex

/-- Actual flat centrifugal recessive function; distinct from physical UP. -/
noncomputable def freeValue (ell : ℕ) (s : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-s*(r:ℂ))*lowFrequencyAmplitudeEnvelope ell s (r:ℂ)

noncomputable def freeFirst (ell : ℕ) (s : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-s*(r:ℂ))*(lowFrequencyAmplitudeEnvelopeFirst ell s (r:ℂ)-
    s*lowFrequencyAmplitudeEnvelope ell s (r:ℂ))

theorem free_value_hasDerivAt (ell : ℕ) (s : ℂ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (freeValue ell s) (freeFirst ell s r) r := by
  have hy := (low_frequency_amplitude_envelope_derivative ell s
    (Complex.ofReal_ne_zero.mpr hr)).comp_ofReal
  have h := (complex_horizon_exp_derivative (-s) r).mul hy
  convert h using 1
  dsimp [freeFirst]
  ring

theorem free_first_hasDerivAt (ell : ℕ) (s : ℂ) {r : ℝ} (hr : r≠0) :
    HasDerivAt (freeFirst ell s)
      ((s^2+((ell:ℂ)*((ell:ℂ)+1)/(r:ℂ)^2))*freeValue ell s r) r := by
  have hr0 := Complex.ofReal_ne_zero.mpr hr
  have hy := (low_frequency_amplitude_envelope_derivative ell s hr0).comp_ofReal
  have hj := (low_frequency_amplitude_envelope_second_derivative ell s hr0).comp_ofReal
  have h := (complex_horizon_exp_derivative (-s) r).mul (hj.sub (hy.const_mul s))
  convert h using 1
  have ho := low_frequency_amplitude_envelope_flat_ode ell s hr0
  dsimp [freeValue]
  linear_combination -Complex.exp (-s*(r:ℂ))*ho

end RWZ.SphericalPolynomialHurwitz
