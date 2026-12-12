import RWZ.SphericalPolynomialHurwitzState
import RWZ.LowFrequencyAmplitudeVerticalAsymptotic

namespace RWZ.SphericalPolynomialHurwitz
open Set Filter Polynomial
open scoped Topology

private noncomputable def positiveRadius (r : ℝ) : ℂ := ((max r 1:ℝ):ℂ)

private theorem positive_radius_ne_zero (r : ℝ) : positiveRadius r≠0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right r 1))

private theorem positive_radius_norm_atTop :
    Tendsto (fun r => ‖positiveRadius r‖) atTop atTop := by
  apply tendsto_atTop_mono (fun r => ?_) tendsto_id
  dsimp [positiveRadius]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_trans zero_le_one (le_max_right r 1))]
  exact le_max_left r 1

/-- Genuine nonzero asymptotic amplitude of the finite spherical envelope. -/
theorem free_envelope_unit (ell : ℕ) (s : ℂ) :
    Tendsto (fun r : ℝ => lowFrequencyAmplitudeEnvelope ell s (r:ℂ)) atTop (𝓝 (s^ell)) := by
  have h := low_frequency_amplitude_envelope_complex_infinity ell s
    positive_radius_ne_zero positive_radius_norm_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  simp only [positiveRadius,max_eq_left hr]

/-- The ordinary radial envelope derivative tends to zero. -/
theorem free_envelope_first_zero (ell : ℕ) (s : ℂ) :
    Tendsto (fun r : ℝ => lowFrequencyAmplitudeEnvelopeFirst ell s (r:ℂ)) atTop (𝓝 0) := by
  let P : ℝ[X] := staticHorizonTheta (lowFrequencyAmplitudePolynomial ell)-
    C (ell:ℝ)*lowFrequencyAmplitudePolynomial ell
  have hdeg : P.natDegree≤ell := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [P,coeff_sub,coeff_C_mul,static_horizon_theta_coeff,
      low_frequency_amplitude_coeff_tail ell n hn,mul_zero,sub_zero]
  have h := low_frequency_amplitude_complex_polynomial_ratio_zero
    (P.map (algebraMap ℝ ℂ)) (ell+1)
    (natDegree_map_le.trans_lt (hdeg.trans_lt (Nat.lt_succ_self ell))) s
    positive_radius_ne_zero positive_radius_norm_atTop
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  dsimp [lowFrequencyAmplitudeEnvelopeFirst,P,lowFrequencyAmplitudeComplexPolynomial]
  simp only [positiveRadius,max_eq_left hr,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_C,staticHorizonTheta,Polynomial.map_X,derivative_map,
    eval_sub,eval_mul,eval_C,eval_X]
  push_cast
  rfl

/-- Both actual free-state rows decay for every open-RHP frequency. -/
theorem free_state_decay (ell : ℕ) {s : ℂ} (hs : 0<s.re) :
    Tendsto (freeValue ell s) atTop (𝓝 0) ∧
      Tendsto (freeFirst ell s) atTop (𝓝 0) := by
  have he : Tendsto (fun r : ℝ => Complex.exp (-s*(r:ℂ))) atTop (𝓝 0) := by
    have h := (complex_horizon_exp_atBot hs).comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def,Complex.ofReal_neg,mul_neg,neg_mul] using h
  have hy := free_envelope_unit ell s
  have hj := free_envelope_first_zero ell s
  constructor
  · simpa only [freeValue,zero_mul] using he.mul hy
  · simpa only [freeFirst,mul_zero,zero_mul] using he.mul (hj.sub (hy.const_mul s))

end RWZ.SphericalPolynomialHurwitz
