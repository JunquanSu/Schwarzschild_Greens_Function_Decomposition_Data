import RWZ.LowFrequencyAmplitudeActualBounds

namespace RWZ
open Set Filter Finset Polynomial GreenKernel
open scoped Topology

theorem low_frequency_amplitude_polynomial_ratio_zero (P : ℂ[X]) (N : ℕ)
    (hN : P.natDegree < N) (s : ℂ) :
    Tendsto (fun X => P.eval (s*(exteriorRho X:ℂ))/(exteriorRho X:ℂ)^N) atTop (𝓝 0) := by
  have ht (j : ℕ) (hj : j ∈ range (P.natDegree+1)) :
      Tendsto (fun X => P.coeff j*s^j/(exteriorRho X:ℂ)^(N-j)) atTop (𝓝 0) := by
    have hn : N-j ≠ 0 := by have := mem_range.mp hj; omega
    have h := ((static_infinity_rho_inv_limit (N-j) hn).ofReal).const_mul (P.coeff j*s^j)
    simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_zero,mul_zero,div_eq_mul_inv] using h
  have h := tendsto_finset_sum (range (P.natDegree+1)) ht
  simp only [sum_const_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro X
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  dsimp only
  rw [eval_eq_sum_range,sum_div]
  apply sum_congr rfl
  intro j hj
  have hjN : j ≤ N := by have := mem_range.mp hj; omega
  rw [mul_pow,show (exteriorRho X:ℂ)^N = (exteriorRho X:ℂ)^j*(exteriorRho X:ℂ)^(N-j) by
    rw [←pow_add,Nat.add_sub_of_le hjN]]
  field_simp [hr]
  ring

theorem low_frequency_amplitude_reference_radial_first_infinity (ell : ℕ) (s : ℂ) :
    Tendsto (fun X => lowFrequencyAmplitudeEnvelopeFirst ell s (exteriorRho X:ℂ)) atTop (𝓝 0) := by
  let P : ℝ[X] := staticHorizonTheta (lowFrequencyAmplitudePolynomial ell)-
    C (ell:ℝ)*lowFrequencyAmplitudePolynomial ell
  have hdeg : P.natDegree ≤ ell := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [P,coeff_sub,coeff_C_mul,static_horizon_theta_coeff,
      low_frequency_amplitude_coeff_tail ell n hn,mul_zero,sub_zero]
  have h := low_frequency_amplitude_polynomial_ratio_zero (P.map (algebraMap ℝ ℂ)) (ell+1)
    ((natDegree_map_le).trans_lt (hdeg.trans_lt (Nat.lt_succ_self ell))) s
  apply h.congr'
  apply Eventually.of_forall
  intro X
  dsimp [lowFrequencyAmplitudeEnvelopeFirst,P,lowFrequencyAmplitudeComplexPolynomial]
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,staticHorizonTheta,
    Polynomial.map_X,derivative_map,eval_sub,eval_mul,eval_C,eval_X]
  push_cast
  rfl

/-- Both explicit reference rows decay for every fixed Re(s)>0. No frequency
limit, physical matching assumption or inverse incidence estimate is used. -/
theorem low_frequency_amplitude_reference_state_decay (ell : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (lowFrequencyAmplitudeReference ell s) atTop (𝓝 0) ∧
      Tendsto (lowFrequencyAmplitudeReferenceFirst ell s) atTop (𝓝 0) := by
  have he : Tendsto (fun X : ℝ => Complex.exp (-s*(X:ℂ))) atTop (𝓝 0) := by
    have h := (complex_horizon_exp_atBot hs).comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def,Complex.ofReal_neg,mul_neg,neg_mul] using h
  have hy := low_frequency_amplitude_reference_envelope_infinity ell s
  have hj := low_frequency_amplitude_reference_radial_first_infinity ell s
  have hf := static_infinity_rho_first_limit.ofReal
  constructor
  · simpa only [lowFrequencyAmplitudeReference,zero_mul] using he.mul hy
  · have h := he.mul ((hf.mul hj).sub (hy.const_mul s))
    simpa only [lowFrequencyAmplitudeReferenceFirst,mul_zero,zero_mul] using h

/-- The actual comparison flux has its genuine zero endpoint, derived from
the actual physical UP state decay and the explicit two-row reference. -/
theorem low_frequency_amplitude_actual_flux_infinity (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    Tendsto (lowFrequencyAmplitudeActualFlux ell σ s) atTop (𝓝 0) := by
  have hp := low_frequency_amplitude_sector_re_pos (show 1 ≤ ell by omega) hs hs0
  have hu := Volt.upClassical_decay hp (physical_potential_properties .axial ell hell).2.1
    (physical_potential_properties .axial ell hell).1
  have hv : Tendsto (ContinuedUP.value .axial ell σ s) atTop (𝓝 0) := by
    rw [ContinuedUP.value_eq_UP_closed .axial ell hell hσ hp.le hs0 hd]
    exact hu.1
  have hj : Tendsto (ContinuedUP.first .axial ell σ s) atTop (𝓝 0) := by
    apply hu.2.congr'
    exact Eventually.of_forall (fun X => (ContinuedUP.first_eq_UP_closed .axial ell hell hσ hp.le hs0 hd X).symm)
  have hm := low_frequency_amplitude_reference_state_decay ell hp
  have h := (hm.1.mul (hj.const_mul (s^ell))).sub ((hv.const_mul (s^ell)).mul hm.2)
  simpa only [lowFrequencyAmplitudeActualFlux,mul_zero,zero_mul,sub_zero] using h

end RWZ
