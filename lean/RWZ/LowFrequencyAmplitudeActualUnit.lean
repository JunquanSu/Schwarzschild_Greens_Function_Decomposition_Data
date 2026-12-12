import RWZ.LowFrequencyAmplitudeComparison
import RWZ.ContinuedUPKernel

namespace RWZ
open Set Filter Finset GreenKernel
open scoped Topology

theorem low_frequency_amplitude_reference_envelope_infinity (ell : ℕ) (s : ℂ) :
    Tendsto (fun X => lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ)) atTop (𝓝 (s^ell)) := by
  have ht (j : ℕ) (hj : j ∈ range (ell+1)) :
      Tendsto (fun X => ((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j/
        (exteriorRho X:ℂ)^(ell-j)) atTop (𝓝 (if j=ell then s^ell else 0)) := by
    by_cases he : j=ell
    · subst j
      simpa only [low_frequency_amplitude_coeff_top,Nat.sub_self,pow_zero,Complex.ofReal_one,one_mul,div_one,ite_true]
        using (tendsto_const_nhds (x:=s^ell) : Tendsto (fun _ : ℝ => s^ell) atTop (𝓝 (s^ell)))
    · have hn : ell-j ≠ 0 := by have := mem_range.mp hj; omega
      have h := ((static_infinity_rho_inv_limit (ell-j) hn).ofReal).const_mul
        (((lowFrequencyAmplitudePolynomial ell).coeff j:ℂ)*s^j)
      simpa only [Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_zero,mul_zero,
        div_eq_mul_inv,if_neg he] using h
  have h := tendsto_finset_sum (range (ell+1)) ht
  have hs : (∑ j ∈ range (ell+1), if j=ell then s^ell else 0) = s^ell := by simp
  rw [hs] at h
  apply h.congr'
  exact Eventually.of_forall (fun X => (low_frequency_amplitude_envelope_finite ell s
    (lt_trans zero_lt_one (exterior_rho_gt_one X))).symm)

/-- Actual unchanged UP has the outgoing unit on every admissible closed-UHP
bank. This statement concerns the spatial endpoint, not a frequency limit. -/
theorem low_frequency_amplitude_actual_up_unit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    Tendsto (fun X => ContinuedUP.value .axial ell σ s X/Complex.exp (-s*(X:ℂ)))
      atTop (𝓝 1) := by
  rw [ContinuedUP.value_eq_UP_closed .axial ell hell hσ hs hs0 hd]
  have hi := reflectedPotential_integrable (physical_potential_properties .axial ell hell).2.1
  have hc := (physical_potential_properties .axial ell hell).1.comp continuous_neg
  have h := (Volt.in_unit_boundary hs hs0 hi hc).comp tendsto_neg_atTop_atBot
  convert h using 1
  funext X
  simp only [Volt.upClassical,Complex.ofReal_neg,mul_neg,neg_mul,Function.comp_apply]

/-- Identification with the SAME actual Jost at its unit endpoint. This
fixes the comparison amplitude; no desired low-frequency limit is assumed. -/
theorem low_frequency_amplitude_actual_ratio_unit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    Tendsto (lowFrequencyAmplitudeActualRatio ell σ s) atTop (𝓝 1) := by
  have hu := low_frequency_amplitude_actual_up_unit ell hell hσ hs.1 hs0 hd
  have he := low_frequency_amplitude_reference_envelope_infinity ell s
  have h := (hu.const_mul (s^ell)).div he (pow_ne_zero ell hs0)
  simp only [mul_one,div_self (pow_ne_zero ell hs0)] at h
  apply h.congr'
  apply Eventually.of_forall
  intro X
  dsimp [lowFrequencyAmplitudeActualRatio,lowFrequencyAmplitudeReference]
  field_simp [Complex.exp_ne_zero _,low_frequency_amplitude_envelope_ne_zero ell hs
    (lt_trans zero_lt_one (exterior_rho_gt_one X))]

end RWZ
