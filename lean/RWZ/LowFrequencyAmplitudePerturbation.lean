import RWZ.LowFrequencyAmplitudeResidual
import RWZ.LowFrequencyAmplitudeSector
import RWZ.LowFrequencyAmplitudeTail

namespace RWZ
open Polynomial Finset Filter Set MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeResidualPolynomial (ell : ℕ) : ℝ[X] :=
  -staticHorizonTheta (staticHorizonTheta (lowFrequencyAmplitudePolynomial ell))+
    C (2*(ell:ℝ)+2)*staticHorizonTheta (lowFrequencyAmplitudePolynomial ell)+
    C (3-(ell:ℝ)*((ell:ℝ)+2))*lowFrequencyAmplitudePolynomial ell

noncomputable def lowFrequencyAmplitudeResidualConstant (ell : ℕ) : ℝ :=
  (ell:ℝ)*((ell:ℝ)+2)+3

theorem low_frequency_amplitude_residual_coeff (ell n : ℕ) :
    (lowFrequencyAmplitudeResidualPolynomial ell).coeff n =
      (3-((ell:ℝ)-(n:ℝ))*((ell:ℝ)-(n:ℝ)+2))*(lowFrequencyAmplitudePolynomial ell).coeff n := by
  simp only [lowFrequencyAmplitudeResidualPolynomial,coeff_add,coeff_neg,coeff_C_mul,
    static_horizon_theta_coeff]
  ring

theorem low_frequency_amplitude_residual_degree (ell : ℕ) :
    (lowFrequencyAmplitudeResidualPolynomial ell).natDegree ≤ ell := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [low_frequency_amplitude_residual_coeff,low_frequency_amplitude_coeff_tail ell n hn,mul_zero]

theorem low_frequency_amplitude_residual_coeff_bound (ell n : ℕ) :
    |(lowFrequencyAmplitudeResidualPolynomial ell).coeff n| ≤
      lowFrequencyAmplitudeResidualConstant ell*(lowFrequencyAmplitudePolynomial ell).coeff n := by
  by_cases hn : ell < n
  · rw [low_frequency_amplitude_residual_coeff,low_frequency_amplitude_coeff_tail ell n hn]
    simp
  · have hn' : (n:ℝ) ≤ (ell:ℝ) := by exact_mod_cast le_of_not_gt hn
    have h0 : 0 ≤ (n:ℝ) := by positivity
    have he : 0 ≤ (ell:ℝ) := by positivity
    have hb : |3-((ell:ℝ)-(n:ℝ))*((ell:ℝ)-(n:ℝ)+2)| ≤
        lowFrequencyAmplitudeResidualConstant ell := by
      dsimp [lowFrequencyAmplitudeResidualConstant]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg h0 (show 0 ≤ 2*(ell:ℝ)-(n:ℝ)+2 by linarith),
        mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (ell:ℝ)-(n:ℝ)+2 by linarith)]
    rw [low_frequency_amplitude_residual_coeff,abs_mul,
      abs_of_nonneg (low_frequency_amplitude_coeff_nonneg ell n)]
    exact mul_le_mul_of_nonneg_right hb (low_frequency_amplitude_coeff_nonneg ell n)

noncomputable def lowFrequencyAmplitudeResidualEnvelope (ell : ℕ) (s r : ℂ) : ℂ :=
  ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval (s*r)/r^ell

theorem low_frequency_amplitude_residual_envelope_identity (ell : ℕ) (s r : ℂ) (hr : r ≠ 0) :
    lowFrequencyAmplitudeResidualEnvelope ell s r =
      -r^2*lowFrequencyAmplitudeEnvelopeSecond ell s r+
        r*lowFrequencyAmplitudeEnvelopeFirst ell s r+3*lowFrequencyAmplitudeEnvelope ell s r := by
  have he : ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval (s*r) =
      -(s*r)^2*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval (s*r)+
      (2*(ell:ℂ)+1)*(s*r)*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (s*r)+
      (3-(ell:ℂ)*((ell:ℂ)+2))*(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r) := by
    simp [lowFrequencyAmplitudeResidualPolynomial,staticHorizonTheta,
      lowFrequencyAmplitudeComplexPolynomial,←derivative_map]
    ring
  dsimp [lowFrequencyAmplitudeResidualEnvelope]
  rw [he]
  dsimp [lowFrequencyAmplitudeEnvelopeSecond,lowFrequencyAmplitudeEnvelopeFirst,lowFrequencyAmplitudeEnvelope]
  rw [show r^(ell+1) = r^ell*r by rw [pow_succ],show r^(ell+2) = r^ell*r^2 by rw [pow_add]]
  generalize hd : r^ell = d
  have hd0 : d ≠ 0 := hd ▸ pow_ne_zero ell hr
  field_simp [hr,hd0]
  ring

theorem low_frequency_amplitude_residual_envelope_norm (ell : ℕ) (s : ℂ) {r : ℝ} (hr : 0 < r) :
    ‖lowFrequencyAmplitudeResidualEnvelope ell s (r:ℂ)‖ ≤
      lowFrequencyAmplitudeResidualConstant ell*lowFrequencyAmplitudeMajorant ell s r := by
  have hr0 : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hf : lowFrequencyAmplitudeResidualEnvelope ell s (r:ℂ) =
      ∑ j ∈ range (ell+1), ((lowFrequencyAmplitudeResidualPolynomial ell).coeff j:ℂ)*s^j/(r:ℂ)^(ell-j) := by
    dsimp [lowFrequencyAmplitudeResidualEnvelope]
    rw [eval_map,eval₂_eq_sum_range' (algebraMap ℝ ℂ)
      ((low_frequency_amplitude_residual_degree ell).trans_lt (Nat.lt_succ_self ell)),sum_div]
    apply sum_congr rfl
    intro j hj
    have hjl : j ≤ ell := by have := mem_range.mp hj; omega
    rw [mul_pow,show (r:ℂ)^ell = (r:ℂ)^j*(r:ℂ)^(ell-j) by rw [←pow_add,Nat.add_sub_of_le hjl]]
    field_simp [hr0]
    ring
  rw [hf]
  apply (norm_sum_le _ _).trans
  rw [lowFrequencyAmplitudeMajorant,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr]
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (low_frequency_amplitude_residual_coeff_bound ell j) (show 0 ≤ ‖s‖^j by positivity)) (pow_pos hr (ell-j)).le
  exact h.trans_eq (by ring)

/-- The actual difference between the reference potential and physical RW. -/
noncomputable def lowFrequencyAmplitudePerturbation (ell : ℕ) (s : ℂ) (X : ℝ) : ℂ :=
  lowFrequencyAmplitudeF (exteriorRho X:ℂ)/(exteriorRho X:ℂ)^3*
    (lowFrequencyAmplitudeResidualEnvelope ell s (exteriorRho X:ℂ)/
      lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ))

theorem low_frequency_amplitude_perturbation_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) :
    ‖lowFrequencyAmplitudePerturbation ell s X‖ ≤
      (2*lowFrequencyAmplitudeResidualConstant ell)*(exteriorRho X-1)/exteriorRho X^4 := by
  let r := exteriorRho X
  have hr : 0 < r := lt_trans zero_lt_one (exterior_rho_gt_one X)
  have hr1 : 0 ≤ r-1 := by dsimp [r]; linarith [exterior_rho_gt_one X]
  have hB : 0 ≤ lowFrequencyAmplitudeResidualConstant ell := by
    dsimp [lowFrequencyAmplitudeResidualConstant]; positivity
  have hl := low_frequency_amplitude_envelope_sector_lower ell hs hr
  have hu := low_frequency_amplitude_residual_envelope_norm ell s hr
  have hn := low_frequency_amplitude_envelope_ne_zero ell hs hr
  have hq : ‖lowFrequencyAmplitudeResidualEnvelope ell s (r:ℂ)/
      lowFrequencyAmplitudeEnvelope ell s (r:ℂ)‖ ≤ 2*lowFrequencyAmplitudeResidualConstant ell := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    apply hu.trans
    have h := mul_le_mul_of_nonneg_left hl hB
    have hh := mul_le_mul_of_nonneg_left (Complex.re_le_norm (lowFrequencyAmplitudeEnvelope ell s (r:ℂ)))
      (show 0 ≤ 2*lowFrequencyAmplitudeResidualConstant ell by positivity)
    nlinarith
  have hF : ‖lowFrequencyAmplitudeF (r:ℂ)/(r:ℂ)^3‖ = (r-1)/r^4 := by
    have he : lowFrequencyAmplitudeF (r:ℂ)/(r:ℂ)^3 = (((r-1)/r^4:ℝ):ℂ) := by
      dsimp [lowFrequencyAmplitudeF]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      ring_nf
      simp
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr1 (pow_pos hr _).le)]
  unfold lowFrequencyAmplitudePerturbation
  rw [norm_mul,hF]
  exact (mul_le_mul_of_nonneg_left hq (div_nonneg hr1 (pow_pos hr _).le)).trans_eq (by dsimp [r]; ring)

end RWZ
