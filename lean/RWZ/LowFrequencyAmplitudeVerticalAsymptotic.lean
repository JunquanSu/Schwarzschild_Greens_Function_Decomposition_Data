import RWZ.LowFrequencyAmplitudeLateralUnit

namespace RWZ
open Set Filter Finset Polynomial ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_complex_polynomial_ratio_zero (P : ℂ[X]) (N : ℕ)
    (hN : P.natDegree < N) (s : ℂ) {α : Type*} {l : Filter α} {r : α → ℂ}
    (hr : ∀ a, r a ≠ 0) (ht : Tendsto (fun a => ‖r a‖) l atTop) :
    Tendsto (fun a => P.eval (s*r a)/(r a)^N) l (𝓝 0) := by
  have hc (j : ℕ) (hj : j ∈ range (P.natDegree+1)) :
      Tendsto (fun a => P.coeff j*s^j/(r a)^(N-j)) l (𝓝 (0:ℂ)) := by
    have hn : N-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    have hi : Tendsto (fun a => ((r a)^(N-j))⁻¹) l (𝓝 (0:ℂ)) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_inv,norm_pow] using
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hn).comp ht)
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (P.coeff j*s^j)
  have h := tendsto_finset_sum (range (P.natDegree+1)) hc
  simp only [sum_const_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun a => by
    dsimp only
    rw [eval_eq_sum_range,sum_div]
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
    rw [mul_pow,show (r a)^N=(r a)^j*(r a)^(N-j) by rw [←pow_add,Nat.add_sub_of_le hjN]]
    field_simp [hr a]
    ring)

theorem low_frequency_amplitude_vertical_radial_first_zero (ell : ℕ) (s : ℂ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t => lowFrequencyAmplitudeEnvelopeFirst ell s
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))) atTop (𝓝 0) := by
  let P : ℝ[X] := staticHorizonTheta (lowFrequencyAmplitudePolynomial ell)-
    C (ell:ℝ)*lowFrequencyAmplitudePolynomial ell
  have hdeg : P.natDegree ≤ ell := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [P,coeff_sub,coeff_C_mul,static_horizon_theta_coeff,
      low_frequency_amplitude_coeff_tail ell n hn,mul_zero,sub_zero]
  have hr (t : ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ t) ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl
      (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA))).1
  have h := low_frequency_amplitude_complex_polynomial_ratio_zero (P.map (algebraMap ℝ ℂ)) (ell+1)
    (natDegree_map_le.trans_lt (hdeg.trans_lt (Nat.lt_succ_self ell))) s hr
    (low_frequency_amplitude_actual_ray_rho_norm hA hσ)
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp [lowFrequencyAmplitudeEnvelopeFirst,P,lowFrequencyAmplitudeComplexPolynomial]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,staticHorizonTheta,
      Polynomial.map_X,derivative_map,eval_sub,eval_mul,eval_C,eval_X]
    push_cast
    rfl)

/-- The exact two ordinary spatial reference rows at the fixed-frequency
vertical endpoint. There is no nu->0 matching assumption in this result. -/
theorem low_frequency_amplitude_vertical_reference_unit_rows (ell : ℕ) (s : ℂ)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t => lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t)/
      Complex.exp (-s*exteriorRayPoint A 0 σ t)) atTop (𝓝 (s^ell)) ∧
    Tendsto (fun t => lowFrequencyAmplitudeSheetFirst ell s (exteriorRayPoint A 0 σ t)/
      Complex.exp (-s*exteriorRayPoint A 0 σ t)) atTop (𝓝 (-s*s^ell)) := by
  have hr (t : ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ t) ≠ 0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl
      (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA))).1
  have hn := low_frequency_amplitude_actual_ray_rho_norm hA hσ
  have hy := low_frequency_amplitude_envelope_complex_infinity ell s hr hn
  have hj := low_frequency_amplitude_vertical_radial_first_zero ell s hA hσ
  have hi : Tendsto (fun t => (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))⁻¹) atTop (𝓝 (0:ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv] using tendsto_inv_atTop_zero.comp hn
  have hF := (tendsto_const_nhds (x:=(1:ℂ))).sub hi
  simp only [sub_zero] at hF
  have hd := (hF.mul hj).sub (hy.const_mul s)
  simp only [mul_zero,zero_sub] at hd
  rw [show -(s*s^ell)= -s*s^ell by ring] at hd
  constructor
  · apply hy.congr'
    exact Eventually.of_forall (fun t => by
      dsimp only [lowFrequencyAmplitudeSheetReference]
      rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)])
  · apply hd.congr'
    exact Eventually.of_forall (fun t => by
      dsimp [lowFrequencyAmplitudeSheetFirst,lowFrequencyAmplitudeF]
      field_simp [Complex.exp_ne_zero _])

end RWZ
